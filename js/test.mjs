// End-to-end headless verification for blood-web:
// 1. Size report (raw / gzip / brotli) for counter.wasm, todo.wasm, blood-dom.js, blood-dom.min.js
// 2. counter.wasm: 0 imports, SPA mount, 1-op diff, SSR resume (0 createElement calls!)
// 3. todo.wasm: 0 imports, SPA mount, input payload, submit add, toggle, keyed delete preserves DOM identity, filter
// 4. Tier 1 ClientOps: tabs, platform detection, copy, theme toggle, toggle-hidden
// 5. Built landing site (target/landing-dist): Tier 0/1/2 script invariants, hashed asset links, sitemap/robots/manifest
import { readFileSync, existsSync, readdirSync, statSync } from "node:fs";
import { createConnection } from "node:net";
import { join, resolve } from "node:path";
import { gzipSync, brotliCompressSync, constants } from "node:zlib";
import { mountWasm, createHost, connectLive, decodeBase64, selectTab, guessPlatform } from "./blood-dom.js";
import { resolveSafePath, startServer } from "./serve.mjs";

function assert(cond, msg) {
  if (!cond) throw new Error(`FAIL: ${msg}`);
}

class FakeNode {
  constructor(tag, text = "") {
    this.tag = tag;
    this.tagName = tag.toUpperCase();
    this.nodeType = tag === "#text" ? 3 : tag === "#comment" ? 8 : 1;
    this._text = text;
    this.data = tag === "#comment" ? text : undefined;
    this.attrs = new Map();
    this.children = [];
    this.parentNode = null;
    this.handlers = new Map();
    this.value = "";
    this.checked = false;
    this.type = "";
    this.innerHTML = "";
  }
  get nextSibling() {
    if (!this.parentNode) return null;
    const kids = this.parentNode.children;
    const i = kids.indexOf(this);
    return i >= 0 && i + 1 < kids.length ? kids[i + 1] : null;
  }
  get textContent() {
    if (this.nodeType === 8) return "";
    if (this.nodeType === 3) return this._text;
    return this.children.map((c) => c.textContent).join("");
  }
  set textContent(v) {
    if (this.nodeType === 8) return;
    if (this.nodeType === 3) this._text = v;
    else this.children = v ? [new FakeNode("#text", v)] : [];
  }
  setAttribute(k, v) { this.attrs.set(k, String(v)); if (k === "type") this.type = String(v); }
  getAttribute(k) { return this.attrs.has(k) ? this.attrs.get(k) : null; }
  hasAttribute(k) { return this.attrs.has(k); }
  removeAttribute(k) { this.attrs.delete(k); }
  appendChild(ch) {
    if (ch.parentNode) ch.parentNode.removeChild(ch);
    ch.parentNode = this;
    this.children.push(ch);
  }
  insertBefore(ch, ref) {
    if (ch.parentNode) ch.parentNode.removeChild(ch);
    ch.parentNode = this;
    const i = ref ? this.children.indexOf(ref) : -1;
    if (i >= 0) this.children.splice(i, 0, ch); else this.children.push(ch);
  }
  removeChild(ch) {
    this.children = this.children.filter((c) => c !== ch);
    ch.parentNode = null;
  }
  addEventListener(name, fn) { this.handlers.set(name, fn); }
  querySelectorAll(sel) {
    const out = [];
    const eq = sel.match(/^\[([a-z0-9-]+)="([^"]*)"\]$/i);
    const pre = sel.match(/^\[([a-z0-9-]+)\^="([^"]*)"\]$/i);
    const bare = sel.match(/^\[([a-z0-9-]+)\]$/i);
    const walk = (n) => {
      if (n.nodeType === 1) {
        if (eq && n.attrs.get(eq[1]) === eq[2]) out.push(n);
        else if (pre && (n.attrs.get(pre[1]) || "").startsWith(pre[2])) out.push(n);
        else if (bare && n.attrs.has(bare[1])) out.push(n);
      }
      for (const c of n.children) walk(c);
    };
    walk(this);
    return out;
  }
  querySelector(sel) { return this.querySelectorAll(sel)[0] || null; }
  dispatch(name, target = this, extra = {}) {
    const fn = this.handlers.get(name);
    if (fn) fn({ target, preventDefault() {}, ...extra });
  }
}

function makeDoc() {
  const doc = {
    creates: 0,
    createElement(t) { doc.creates++; return new FakeNode(t); },
    createElementNS(_ns, t) { doc.creates++; return new FakeNode(t); },
    createTextNode(t) { doc.creates++; return new FakeNode("#text", t); },
    createComment(t) { doc.creates++; return new FakeNode("#comment", t); },
  };
  return doc;
}

function countComments(node) {
  let n = node.nodeType === 8 ? 1 : 0;
  for (const c of node.children) n += countComments(c);
  return n;
}

function encodeVarint(n) {
  const out = [];
  n >>>= 0;
  do {
    let b = n & 127;
    n >>>= 7;
    if (n) b |= 128;
    out.push(b);
  } while (n);
  return out;
}

function bwopFrame(ops, arena = "") {
  const opsBytes = [];
  for (let i = 0; i < ops.length; ) {
    const op = ops[i++];
    opsBytes.push(op);
    if (op === 27) {
      opsBytes.push(ops[i++]);
      for (let k = 0; k < 3; k++) opsBytes.push(...encodeVarint(ops[i++]));
    } else if (op === 9) {
      opsBytes.push(...encodeVarint(ops[i++]), ops[i++], ...encodeVarint(ops[i++]));
    } else if (op === 15) {
      for (let k = 0; k < 5; k++) opsBytes.push(...encodeVarint(ops[i++]));
    } else if (op === 13 || op === 3) {
      opsBytes.push(...encodeVarint(ops[i++]));
      if (op === 3) {
        opsBytes.push(...encodeVarint(ops[i++]));
        opsBytes.push(...encodeVarint(ops[i++]));
      }
    }
  }
  const strBytes = new TextEncoder().encode(arena);
  const out = new Uint8Array(16 + opsBytes.length + strBytes.length);
  const dv = new DataView(out.buffer);
  dv.setUint32(0, 0x504f5742, true);
  dv.setUint16(4, 1, true);
  dv.setUint16(6, 1, true);
  dv.setUint32(8, opsBytes.length, true);
  dv.setUint32(12, strBytes.length, true);
  out.set(opsBytes, 16);
  out.set(strBytes, 16 + opsBytes.length);
  return out;
}

// Hand-encoded tiny zero-import WASM module whose bw_notify turns each
// HOST_CUSTOM payload into a BWOP SET_TEXT(0, payload) frame on root.
function stickyWasm() {
  const sleb = (v) => {
    const out = [];
    v |= 0;
    let more = true;
    while (more) {
      let b = v & 127;
      v >>= 7;
      if ((v === 0 && (b & 64) === 0) || (v === -1 && (b & 64) !== 0)) more = false;
      else b |= 128;
      out.push(b);
    }
    return out;
  };
  const section = (id, body) => [id, ...encodeVarint(body.length), ...body];
  const vec = (items) => [...encodeVarint(items.length), ...items.flat(Infinity)];
  const type = (params, results) => [0x60, ...encodeVarint(params.length), ...params, ...encodeVarint(results.length), ...results];
  const str = (s) => [...encodeVarint(s.length), ...[...s].map((c) => c.charCodeAt(0))];

  const types = [
    type([0x7f, 0x7f], [0x7f]), // 0: (i32,i32)->i32 blood_alloc/bw_open
    type([0x7f, 0x7f], []),     // 1: (i32,i32)->() blood_free
    type([0x7f, 0x7f, 0x7f], [0x7f]), // 2: (i32,i32,i32)->i32 bw_mount/bw_resume
    type([0x7f], [0x7f]),       // 3: (i32)->i32 bw_close
    type([0x7f, 0x7f, 0x7f, 0x7f, 0x7f, 0x7f, 0x7f], [0x7f]), // 4: bw_notify
  ];
  const funcs = [0, 1, 0, 2, 2, 3, 4];
  const exports = [
    ["memory", 0x02, 0],
    ["blood_alloc", 0x00, 0],
    ["blood_free", 0x00, 1],
    ["bw_open", 0x00, 2],
    ["bw_mount", 0x00, 3],
    ["bw_resume", 0x00, 4],
    ["bw_close", 0x00, 5],
    ["bw_notify", 0x00, 6],
  ];
  const expBytes = vec(exports.map(([name, kind, idx]) => [...str(name), kind, ...encodeVarint(idx)]));

  // Locals: none. Instructions:
  const i32Const = (n) => [0x41, ...sleb(n)];
  const localGet = (i) => [0x20, i];
  const store = (off) => [0x36, 2, ...encodeVarint(off)];
  const bodies = [];
  // 0: blood_alloc(size, align): return old global; global += (size + 15) & ~15
  bodies.push([
    0x23, 0,
    0x23, 0, 0x20, 0, 0x6a, ...i32Const(15), 0x6a, ...i32Const(-16), 0x71,
    0x24, 0,
    0x0b,
  ]);
  // 1: blood_free(ptr, size): no-op
  bodies.push([0x0b]);
  // 2: bw_open(a, b): return 1
  bodies.push([...i32Const(1), 0x0b]);
  // 3, 4: bw_mount / bw_resume: return 0
  bodies.push([...i32Const(0), 0x0b], [...i32Const(0), 0x0b]);
  // 5: bw_close(handle): return 1
  bodies.push([...i32Const(1), 0x0b]);
  // 6: bw_notify(handle, kind, reqId, inPtr, inLen, outPtr, outCap):
  //    write BWOP frame with SET_TEXT(0, payload copied from inPtr)
  bodies.push([
    ...localGet(5), ...i32Const(0x504f5742), ...store(0),     // magic
    ...localGet(5), ...i32Const(0x00010001), ...store(4),      // ver=1, flags=1
    ...localGet(5), ...i32Const(4), ...store(8),               // opsLen=4
    ...localGet(5), ...localGet(4), ...store(12),              // strLen=inLen
    ...localGet(5), ...i32Const(3), ...localGet(4), ...i32Const(24), 0x74, 0x72, ...store(16), // [3,0,0,inLen]
    ...localGet(5), ...i32Const(20), 0x6a,
    ...localGet(3), ...localGet(4),
    0xfc, 0x0a, 0x00, 0x00,                                    // memory.copy
    ...localGet(4), ...i32Const(20), 0x6a,
    0x0b,
  ]);
  const codeBytes = vec(bodies.map((ins) => [...encodeVarint(1 + ins.length), 0x00, ...ins]));

  const bytes = [
    0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00,
    ...section(1, vec(types)),
    ...section(3, vec(funcs.map((t) => [...encodeVarint(t)].flat()))),
    ...section(5, [1, 0, 1]),
    ...section(6, [1, 0x7f, 0x01, 0x41, ...sleb(1024), 0x0b]),
    ...section(7, expBytes),
    ...section(10, codeBytes),
  ];
  return new Uint8Array(bytes);
}

function reportSize(label, path) {
  const buf = readFileSync(path);
  const gz = gzipSync(buf, { level: 9 }).byteLength;
  const br = brotliCompressSync(buf, { params: { [constants.BROTLI_PARAM_QUALITY]: 11 } }).byteLength;
  console.log(`${label.padEnd(20)} raw=${String(buf.byteLength).padStart(7)} B  gzip=${String(gz).padStart(6)} B (${(gz/1024).toFixed(1)} KiB)  brotli=${String(br).padStart(6)} B (${(br/1024).toFixed(1)} KiB)`);
}

console.log("=== Sizes ===");
reportSize("counter.wasm", "target/counter.wasm");
reportSize("todo.wasm", "target/todo.wasm");
reportSize("blood-dom.js", "js/blood-dom.js");
if (existsSync("js/blood-dom.min.js")) reportSize("blood-dom.min.js", "js/blood-dom.min.js");

// 1. Counter SPA mount + 1-op diff
{
  const doc = makeDoc();
  const root = new FakeNode("div");
  const app = await mountWasm(readFileSync("target/counter.wasm"), root, { state: "10", doc, initialOutCap: 8 });
  assert(root.textContent === "-10+", `counter mount got ${root.textContent}`);
  const [dec, , inc] = root.children[0].children;
  root.dispatch("click", inc);
  assert(root.textContent === "-11+" && app.lastOps === 1, `counter inc got ${root.textContent} ops=${app.lastOps}`);
  root.dispatch("click", dec);
  root.dispatch("click", dec);
  assert(root.textContent === "-9+" && app.lastOps === 1, `counter dec got ${root.textContent}`);
  app.close();
  console.log("PASS counter SPA mount + 1-op diff");
}

// 2. Counter SSR resume (0 createElement/createTextNode calls!)
{
  const doc = makeDoc();
  const root = new FakeNode("div");
  const el = (tag, id) => {
    const n = new FakeNode(tag);
    n.setAttribute("data-b", String(id));
    return n;
  };
  const addText = (parent, id, text) => {
    const marker = new FakeNode("#comment", `b:${id}`);
    const tn = new FakeNode("#text", text);
    parent.appendChild(marker);
    parent.appendChild(tn);
    return tn;
  };
  const wrap = el("div", 1);
  const dec = el("button", 2); const decTxt = addText(dec, 3, "-");
  const val = el("span", 4); const valTxt = addText(val, 5, "7");
  const inc = el("button", 6); const incTxt = addText(inc, 7, "+");
  wrap.appendChild(dec); wrap.appendChild(val); wrap.appendChild(inc);
  root.appendChild(wrap);
  assert(root.textContent === "-7+" && countComments(root) === 3, "bad SSR tree fixture");

  const app = await mountWasm(readFileSync("target/counter.wasm"), root, { state: "7", resume: true, doc });
  assert(doc.creates === 0, `resume should create 0 DOM nodes, got ${doc.creates}`);
  assert(countComments(root) === 0, "resume should remove all b: comment markers");
  assert(app.host.nodes.get(3) === decTxt && app.host.nodes.get(5) === valTxt && app.host.nodes.get(7) === incTxt, "resume should adopt SSR text nodes");
  root.dispatch("click", inc);
  assert(root.textContent === "-8+" && app.lastOps === 1, `resumed inc got ${root.textContent} ops=${app.lastOps}`);
  assert(incTxt.textContent === "+" && decTxt.textContent === "-" && valTxt.textContent === "8", "adopted text nodes not updated in place");
  assert(doc.creates === 0, "resumed click should still create 0 DOM nodes");
  app.close();
  console.log("PASS counter SSR resume (0 DOM nodes created, comment-marked text adopted)");
}

// 2b. createHost comment-marker text adoption (adjacent + empty markers)
{
  const doc = makeDoc();
  const root = new FakeNode("div");
  const t1 = new FakeNode("#text", "hi");
  const t2 = new FakeNode("#text", "there");
  root.appendChild(new FakeNode("#comment", "b:1"));
  root.appendChild(t1);
  root.appendChild(new FakeNode("#comment", "b:2"));
  root.appendChild(t2);
  root.appendChild(new FakeNode("#comment", "b:3"));

  const host = createHost(root, () => {}, doc);
  const arena = "HI" + "THERE" + "X";
  // ADOPT 1/2/3, then SET_TEXT 1=HI, 2=THERE, 3=X
  const frame = bwopFrame([13, 1, 13, 2, 13, 3, 3, 1, 0, 2, 3, 2, 2, 5, 3, 3, 7, 1], arena);
  host.apply(frame);
  assert(host.nodes.get(1) === t1 && host.nodes.get(2) === t2, "adjacent text nodes not adopted independently");
  assert(t1.textContent === "HI" && t2.textContent === "THERE", `text updates got ${t1.textContent}/${t2.textContent}`);
  const t3 = host.nodes.get(3);
  assert(t3 && t3.nodeType === 3 && t3.textContent === "X" && t3.parentNode === root, "empty marker text node not created/updated");
  assert(root.children.length === 3 && root.children[2] === t3, "unexpected root children after marker adoption");
  assert(countComments(root) === 0, "leftover comment markers after adoption");
  console.log("PASS createHost comment-marker text adoption");
}

// 2c. Sticky broadcast (CMD_BROADCAST_STICKY=27) retained per document, plain broadcast=16 not retained
{
  const mod = await WebAssembly.compile(stickyWasm());
  const doc = makeDoc();
  const root1 = new FakeNode("div");
  const app1 = await mountWasm(mod, root1, { doc });
  const bc = (cmd, arena) => bwopFrame([27, cmd, 0, 0, arena.length], arena);

  app1.host.apply(bc(27, "topic\n42"));
  assert(root1.textContent === "topic\n42", `sticky broadcast not delivered live: ${JSON.stringify(root1.textContent)}`);

  const root2 = new FakeNode("div");
  const app2 = await mountWasm(mod, root2, { doc });
  assert(root2.textContent === "topic\n42", `sticky broadcast not replayed on mount: ${JSON.stringify(root2.textContent)}`);

  app1.host.apply(bc(16, "topic\n99"));
  assert(root1.textContent === "topic\n99" && root2.textContent === "topic\n99", "plain broadcast not delivered live");
  const root3 = new FakeNode("div");
  const app3 = await mountWasm(mod, root3, { doc });
  assert(root3.textContent === "topic\n42", `late island should get last sticky value, got ${JSON.stringify(root3.textContent)}`);

  const otherDoc = makeDoc();
  const root4 = new FakeNode("div");
  const app4 = await mountWasm(mod, root4, { doc: otherDoc });
  assert(root4.textContent === "", "sticky state must be scoped per document");

  app1.close(); app2.close(); app3.close(); app4.close();
  console.log("PASS sticky broadcast retention + late-mount replay");
}

// 2d. createHost event delivery: enter/leave only on the target, click modifiers, stale slots
{
  const doc = makeDoc();
  const root = new FakeNode("div");
  const card = new FakeNode("div"); card.setAttribute("data-b", "1");
  const kid = new FakeNode("span"); kid.setAttribute("data-b", "2");
  card.appendChild(kid);
  root.appendChild(card);
  const got = [];
  const host = createHost(root, (slot, kind, value) => got.push([slot, kind, kind === 1 ? value : ""]), doc);
  host.apply(bwopFrame([13, 1, 13, 2, 9, 1, 13, 0, 9, 1, 14, 1, 9, 1, 1, 2]));
  for (const [name, target] of [["pointerenter", card], ["pointerenter", kid], ["pointerleave", kid], ["pointerleave", card]]) root.dispatch(name, target);
  root.dispatch("click", kid, { shiftKey: true, metaKey: true, button: 0 });
  assert(JSON.stringify(got) === '[[0,13,""],[1,14,""],[2,1,"9,0"]]', `event delivery got ${JSON.stringify(got)}`);
  assert(host.slotOf(card, 1) === 2 && host.slotOf(kid, 1) === undefined, "slotOf should report live bindings only");
  host.apply(bwopFrame([12]));
  assert(host.slotOf(card, 1) === undefined, "slotOf should forget nodes cleared from the root");
  console.log("PASS createHost enter/leave targeting + click payload");
}

// 2e. Hydration mismatch warning
{
  const root = new FakeNode("div");
  root.setAttribute("data-bw-island", "cart");
  const el = new FakeNode("p"); el.setAttribute("data-b", "1");
  root.appendChild(el);
  const warnings = [];
  const warn = console.warn;
  console.warn = (msg) => warnings.push(msg);
  try { createHost(root, () => {}, makeDoc()).apply(bwopFrame([13, 1, 13, 7, 13, 8])); } finally { console.warn = warn; }
  assert(warnings.length === 1 && warnings[0].includes('"cart"') && warnings[0].includes("2 id(s): 7, 8"), `mismatch warning got ${JSON.stringify(warnings)}`);
  console.log("PASS hydration mismatch warning");
}

// Helper for arbitrary BWOP frames with explicit flags.
function makeFrame(ops, flags = 0) {
  const te = new TextEncoder();
  const out = [], arena = [];
  for (const [op, ...args] of ops) {
    out.push(op);
    for (const a of args) {
      if (typeof a === "number") out.push(...encodeVarint(a));
      else if (a && a.u8 !== undefined) out.push(a.u8);
      else {
        const raw = typeof a === "string" ? te.encode(a) : a;
        out.push(...encodeVarint(arena.length), ...encodeVarint(raw.length));
        arena.push(...raw);
      }
    }
  }
  const f = new Uint8Array(16 + out.length + arena.length);
  const dv = new DataView(f.buffer);
  dv.setUint32(0, 0x504f5742, true);
  dv.setUint16(4, 1, true);
  dv.setUint16(6, flags, true);
  dv.setUint32(8, out.length, true);
  dv.setUint32(12, arena.length, true);
  f.set(out, 16);
  f.set(arena, 16 + out.length);
  return f;
}

// 2f. String decoding: FLAG_NON_ASCII (2), short-ASCII fallback, BOM preservation
{
  const doc = makeDoc();
  const root = new FakeNode("div");
  const host = createHost(root, () => {}, doc);
  const origDecode = TextDecoder.prototype.decode;
  const decodedLens = [];
  TextDecoder.prototype.decode = function (input, ...rest) {
    decodedLens.push(input?.byteLength ?? 0);
    return origDecode.call(this, input, ...rest);
  };
  try {
    // flags=2 (FLAG_NON_ASCII): short ASCII "div", "hello-16-chars!!" skip TextDecoder completely;
    // BOM-prefixed UTF-8 string and non-ASCII string go through TextDecoder without stripping BOM.
    const f = makeFrame([
      [1, 1, "div"],
      [2, 2, "0123456789abcdef"],
      [2, 3, "\uFEFFhi"],
      [2, 4, "café"],
      [6, 1, 2], [6, 1, 3], [6, 1, 4], [6, 0, 1],
    ], 2);
    host.apply(f);
    assert(host.nodes.get(2).textContent === "0123456789abcdef", "short ASCII 16-byte decode");
    assert(host.nodes.get(3).textContent === "\uFEFFhi", `BOM stripped: ${JSON.stringify(host.nodes.get(3).textContent)}`);
    assert(host.nodes.get(4).textContent === "café", "UTF-8 decode");
    // Only the two non-ASCII strings (5 bytes each: 3+2 and 3+2) should have called TextDecoder.decode.
    assert(JSON.stringify(decodedLens) === "[5,5]", `expected [5,5] decode calls, got ${JSON.stringify(decodedLens)}`);

    // Also verify BOM preserved when flags=0 (no FLAG_NON_ASCII hint).
    host.apply(makeFrame([[3, 3, "\uFEFFok"]], 0));
    assert(host.nodes.get(3).textContent === "\uFEFFok", "BOM preserved with flags=0");
  } finally {
    TextDecoder.prototype.decode = origDecode;
  }
  console.log("PASS string decoding (FLAG_NON_ASCII, short-ASCII fast path, BOM preserved)");
}

// 2f2. FLAG_UTF16_OFFSETS (4 | 2 | 1): single decode, surrogate pairs, BOM, trailing binary cmdBytes
{
  const te = new TextEncoder();
  const makeUtf16Frame = (ops, flags = 4 | 2 | 1) => {
    const out = [], cmdArena = [];
    let strArena = "";
    for (const [op, ...args] of ops) {
      out.push(op);
      for (const a of args) {
        if (typeof a === "number") out.push(...encodeVarint(a));
        else if (a && a.u8 !== undefined) out.push(a.u8);
        else if (typeof a === "string") {
          out.push(...encodeVarint(strArena.length), ...encodeVarint(a.length));
          strArena += a;
        } else {
          out.push(...encodeVarint(cmdArena.length), ...encodeVarint(a.length));
          cmdArena.push(...a);
        }
      }
    }
    const strBytes = te.encode(strArena);
    const f = new Uint8Array(16 + out.length + strBytes.length + cmdArena.length);
    const dv = new DataView(f.buffer);
    dv.setUint32(0, 0x504f5742, true);
    dv.setUint16(4, 1, true);
    dv.setUint16(6, flags, true);
    dv.setUint32(8, out.length, true);
    dv.setUint32(12, strBytes.length, true);
    f.set(out, 16);
    f.set(strBytes, 16 + out.length);
    f.set(cmdArena, 16 + out.length + strBytes.length);
    return { f, strByteLen: strBytes.length };
  };

  const doc = makeDoc();
  const root = new FakeNode("div");
  const cmds = [];
  const host = createHost(root, () => {}, doc, (kind, reqId, payload) => cmds.push([kind, reqId, Array.from(payload)]));
  const rawBin = new Uint8Array([0xff, 0x00, 0xfe, 0x80, 0x42]); // invalid UTF-8 bytes
  const { f, strByteLen } = makeUtf16Frame([
    [1, 1, "div"],
    [2, 2, "ascii"],
    [2, 3, "é"],
    [2, 4, "—"],
    [2, 5, "\uFEFFbom"],
    [2, 6, "😀"],
    [2, 7, "tail"],
    [2, 8, ""],
    [6, 0, 1],
    [27, { u8: 99 }, 7, rawBin],
  ], 4 | 2 | 1);

  const origDecode = TextDecoder.prototype.decode;
  const decodedLens = [];
  TextDecoder.prototype.decode = function (input, ...rest) {
    decodedLens.push(input?.byteLength ?? 0);
    return origDecode.call(this, input, ...rest);
  };
  try {
    host.apply(f);
  } finally {
    TextDecoder.prototype.decode = origDecode;
  }
  assert(decodedLens.length === 1 && decodedLens[0] === strByteLen, `expected single decode of ${strByteLen}, got ${JSON.stringify(decodedLens)}`);
  assert(host.nodes.get(2).textContent === "ascii", "utf16 ascii");
  assert(host.nodes.get(3).textContent === "é", "utf16 2-byte");
  assert(host.nodes.get(4).textContent === "—", "utf16 3-byte");
  assert(host.nodes.get(5).textContent === "\uFEFFbom", "utf16 BOM preserved");
  assert(host.nodes.get(6).textContent === "😀" && host.nodes.get(6).textContent.length === 2, "utf16 surrogate pair");
  assert(host.nodes.get(7).textContent === "tail", "utf16 trailing ascii");
  assert(host.nodes.get(8).textContent === "", "utf16 empty string");
  assert(JSON.stringify(cmds) === JSON.stringify([[99, 7, [0xff, 0x00, 0xfe, 0x80, 0x42]]]), `utf16 cmdBytes got ${JSON.stringify(cmds)}`);

  let threw = false;
  try {
    host.apply(f.subarray(0, f.byteLength - 1));
  } catch (e) {
    threw = String(e.message).includes("truncated cmd");
  }
  assert(threw, "truncated cmdBytes must throw");
  console.log("PASS FLAG_UTF16_OFFSETS (single decode, surrogate pair, BOM, trailing cmdBytes)");
}

// 2f3. SET_PROP_STR detaches custom prop when v.length >= 13 && strLen > 1024 (leaves value alone)
{
  const doc = makeDoc();
  const root = new FakeNode("div");
  const host = createHost(root, () => {}, doc);
  const pad = "x".repeat(1100);
  const customVal = "custom-prop-13+";
  const shortVal = "short-12char";
  const inputVal = "input-value-13+";
  const f = makeFrame([
    [1, 1, "input"],
    [2, 2, pad],
    [15, 1, "customProp", customVal],
    [15, 1, "shortProp", shortVal],
    [15, 1, "value", inputVal],
    [6, 0, 1],
  ], 0);
  const origEncode = TextEncoder.prototype.encode;
  const encoded = [];
  TextEncoder.prototype.encode = function (s) {
    encoded.push(s);
    return origEncode.call(this, s);
  };
  try {
    host.apply(f);
  } finally {
    TextEncoder.prototype.encode = origEncode;
  }
  const el = host.nodes.get(1);
  assert(el.customProp === customVal, "customProp value preserved");
  assert(el.shortProp === shortVal, "shortProp value preserved");
  assert(el.value === inputVal, "input.value preserved");
  assert(JSON.stringify(encoded) === JSON.stringify([customVal]), `expected only customProp detached, got ${JSON.stringify(encoded)}`);
  console.log("PASS SET_PROP_STR detaches long custom prop from large arena");
}

// 2f4. OP_CLEAR_CHILDREN (30) on non-root element and on root
{
  const destroyed = [];
  const doc = makeDoc();
  doc.defaultView = {
    __bw_hooks: {
      h: { destroyed(el) { destroyed.push(el.getAttribute("id")); } },
    },
  };
  const root = new FakeNode("div");
  const host = createHost(root, () => {}, doc);
  host.apply(makeFrame([
    [1, 1, "ul"],
    [1, 2, "li"], [4, 2, "id", "c2"], [4, 2, "data-bw-hook", "h"],
    [1, 3, "span"], [4, 3, "id", "c3"], [4, 3, "data-bw-hook", "h"],
    [1, 4, "p"], [4, 4, "id", "sib"], [4, 4, "data-bw-hook", "h"],
    [6, 2, 3], [6, 1, 2], [6, 0, 1], [6, 0, 4],
    [9, 2, { u8: 1 }, 5],
  ]));
  const ul = host.nodes.get(1);
  const li = host.nodes.get(2);
  const sib = host.nodes.get(4);
  assert(host.slotOf(li, 1) === 5, "li bound before CLEAR_CHILDREN");

  // Clear non-root (ul): removes 2 & 3, destroys their hooks, keeps 1 (ul) and 4 (sib).
  host.apply(makeFrame([[30, 1]]));
  assert(ul.children.length === 0, "ul children cleared");
  assert(!host.nodes.has(2) && !host.nodes.has(3), "cleared descendants dropped from nodes");
  assert(host.slotOf(li, 1) === undefined, "cleared descendant binding invalidated");
  assert(host.nodes.get(1) === ul && host.nodes.get(4) === sib, "parent and sibling stay in nodes");
  assert(root.children.length === 2, "root still holds ul and sibling");
  assert(JSON.stringify(destroyed) === '["c2","c3"]', `expected c2,c3 destroyed, got ${JSON.stringify(destroyed)}`);

  // Clear root (0): destroys remaining hook, clears root and nodes except 0.
  host.apply(makeFrame([[30, 0]]));
  assert(root.children.length === 0, "root children cleared");
  assert(host.nodes.size === 1 && host.nodes.get(0) === root, "only root remains in nodes");
  assert(JSON.stringify(destroyed) === '["c2","c3","sib"]', `expected sib destroyed, got ${JSON.stringify(destroyed)}`);
  console.log("PASS OP_CLEAR_CHILDREN (non-root + root, hooks destroyed, siblings intact)");
}

// 2g. data-bw-hook lifecycle (mounted / updated / destroyed / ctx.push / CMD_PORT)
{
  const log = [];
  const win = {
    __bw_hooks: {
      chart: {
        mounted(el, ctx) { log.push(`mount:${el.getAttribute("data-v")}`); ctx.push("ready", "1"); },
        updated(el) { log.push(`update:${el.getAttribute("data-v")}:${el.value}:${el.checked}`); },
        destroyed(el) { log.push(`destroy:${el.getAttribute("id")}`); },
        onPort(_el, data) { log.push(`port:${data}`); },
      },
    },
  };
  const doc = makeDoc();
  doc.defaultView = win;
  const root = new FakeNode("div");
  const pushed = [];
  const host = createHost(root, () => {}, doc, null, (k, r, p) => pushed.push([k, r, p]));
  // Create element with id, data-v, data-bw-hook -> mounted once (not updated in same frame).
  host.apply(makeFrame([
    [1, 1, "div"],
    [4, 1, "id", "c1"],
    [4, 1, "data-v", "a"],
    [4, 1, "data-bw-hook", "chart"],
    [6, 0, 1],
  ]));
  const el = host.nodes.get(1);
  el.id = "c1";
  // Multiple attr/prop updates in one frame -> single updated() call; re-setting same hook name doesn't remount.
  host.apply(makeFrame([
    [4, 1, "data-bw-hook", "chart"],
    [4, 1, "data-v", "b"],
    [15, 1, "value", "v2"],
    [11, 1, "checked", { u8: 1 }],
  ]));
  // Remove -> destroyed() called and removed from activeHooks.
  host.apply(makeFrame([[8, 1]]));
  assert(!host.activeHooks.has(el), "hook should be removed on REMOVE");
  // Mount another and verify detach() destroys it.
  host.apply(makeFrame([[1, 2, "div"], [4, 2, "id", "c2"], [4, 2, "data-v", "z"], [4, 2, "data-bw-hook", "chart"], [6, 0, 2]]));
  host.detach();
  assert(
    JSON.stringify(log) === '["mount:a","update:b:v2:true","destroy:c1","mount:z","destroy:c2"]',
    `hook lifecycle got ${JSON.stringify(log)}`,
  );
  assert(pushed.length === 2 && pushed[0][0] === 20 && pushed[0][2] === "\nready\n1", `hook push got ${JSON.stringify(pushed)}`);
  console.log("PASS data-bw-hook lifecycle (mounted/updated/destroyed/push)");
}

// 2h. on_scroll target-only + KeyEvent isComposing (element + CMD_SUBSCRIBE)
{
  const doc = makeDoc();
  const root = new FakeNode("div");
  const outer = new FakeNode("div"); outer.setAttribute("data-b", "1"); outer.scrollTop = 10; outer.scrollHeight = 100; outer.clientHeight = 50;
  const inner = new FakeNode("div"); inner.setAttribute("data-b", "2"); inner.scrollTop = 25; inner.scrollHeight = 200; inner.clientHeight = 40;
  outer.appendChild(inner);
  root.appendChild(outer);
  const got = [];
  const host = createHost(root, (slot, kind, value) => got.push([slot, kind, value]), doc);
  host.apply(makeFrame([
    [13, 1], [13, 2],
    [9, 1, { u8: 17 }, 0], // scroll on outer
    [9, 1, { u8: 5 }, 1],  // keydown on outer
    [9, 1, { u8: 8 }, 2],  // keyup on outer
  ]));
  root.dispatch("scroll", inner);
  root.dispatch("scroll", outer);
  root.dispatch("keydown", outer, { key: "Enter", code: "Enter", isComposing: true });
  root.dispatch("keyup", outer, { key: "a", code: "KeyA", shiftKey: true, repeat: true, isComposing: false });
  assert(
    JSON.stringify(got) === '[[0,17,"10,0,100,50"],[1,5,"Enter\\tEnter\\t0\\t0\\t1"],[2,8,"a\\tKeyA\\t1\\t1\\t0"]]',
    `scroll/key got ${JSON.stringify(got)}`,
  );

  // CMD_SUBSCRIBE keydown -> HOST_WINDOW_KEY includes isComposing 5th field.
  const winHandlers = new Map();
  const doc2 = makeDoc();
  doc2.defaultView = {
    addEventListener(n, fn) { winHandlers.set(n, fn); },
    removeEventListener(n) { winHandlers.delete(n); },
  };
  const root2 = new FakeNode("div");
  const app = await mountWasm(await WebAssembly.compile(stickyWasm()), root2, { doc: doc2 });
  app.host.apply(makeFrame([[27, { u8: 22 }, 0, "keydown"]]));
  winHandlers.get("keydown")({ key: "Process", code: "KeyK", isComposing: true });
  assert(root2.textContent === "Process\tKeyK\t0\t0\t1", `window key got ${JSON.stringify(root2.textContent)}`);
  app.close();
  console.log("PASS on_scroll target-only + KeyEvent isComposing");
}

// 2i. loadModule retries after a failed WASM fetch
{
  const origFetch = globalThis.fetch;
  const url = "https://blood-web.invalid/retry-test.wasm";
  let calls = 0;
  const wasmBytes = stickyWasm();
  globalThis.fetch = async (u, ...rest) => {
    if (u === url) {
      calls++;
      if (calls === 1) throw new Error("transient network error");
      return new Response(wasmBytes, { headers: { "content-type": "application/wasm" } });
    }
    return origFetch(u, ...rest);
  };
  try {
    let failed = false;
    try {
      await mountWasm(url, new FakeNode("div"), { doc: makeDoc() });
    } catch {
      failed = true;
    }
    assert(failed && calls === 1, "first mountWasm should fail");
    const app = await mountWasm(url, new FakeNode("div"), { doc: makeDoc() });
    assert(calls === 2, `expected retry fetch (calls=2), got ${calls}`);
    app.close();
  } finally {
    globalThis.fetch = origFetch;
  }
  console.log("PASS loadModule retry after failed fetch");
}

// 2j. Readable WASM trap diagnostics via __blood_last_trap_ptr
{
  const emptyMod = new WebAssembly.Module(new Uint8Array([0, 97, 115, 109, 1, 0, 0, 0]));
  const origInst = WebAssembly.instantiate;
  const origErr = console.error;
  const logged = [];
  console.error = (...a) => logged.push(String(a[0]));
  WebAssembly.instantiate = async (m, imports) => {
    if (m !== emptyMod) return origInst.call(WebAssembly, m, imports);
    const memory = new WebAssembly.Memory({ initial: 1 });
    const fnBytes = new TextEncoder().encode("app.boom");
    new Uint8Array(memory.buffer, 128, fnBytes.length).set(fnBytes);
    const dv = new DataView(memory.buffer, 64, 16);
    dv.setUint32(0, 4, true); // bounds_check
    dv.setInt32(4, 42, true);
    dv.setUint32(8, 128, true);
    dv.setUint32(12, fnBytes.length, true);
    let top = 1024;
    return {
      exports: {
        memory,
        __blood_last_trap_ptr: () => 64,
        blood_alloc(n) { const p = top; top += (n + 15) & ~15; return p; },
        blood_free() {},
        bw_open: () => 1,
        bw_mount: () => { throw new WebAssembly.RuntimeError("unreachable"); },
      },
    };
  };
  try {
    const root = new FakeNode("div");
    root.setAttribute("data-bw-island", "demo");
    let caught = null;
    try {
      await mountWasm(emptyMod, root, { doc: makeDoc() });
    } catch (e) {
      caught = e;
    }
    assert(caught && caught.message.includes("[demo:bw_mount]") && caught.message.includes("bounds_check (kind=4)") && caught.message.includes("expr=42") && caught.message.includes("in app.boom"), `trap msg got ${caught?.message}`);
    assert(caught.cause instanceof WebAssembly.RuntimeError, "trap error should preserve cause");
    assert(logged.length === 1 && logged[0] === caught.message, "trap should log via console.error");
  } finally {
    WebAssembly.instantiate = origInst;
    console.error = origErr;
  }
  console.log("PASS readable WASM trap diagnostics");
}
// 3. Todo WASM: input, submit, toggle, keyed delete preserving DOM node identity, filter
{
  const doc = makeDoc();
  const root = new FakeNode("div");
  const app = await mountWasm(readFileSync("target/todo.wasm"), root, { doc });
  const todoEl = root.children[0];
  const [form, ul, foot] = todoEl.children;
  assert(ul.children.length === 3, `expected 3 seeded todos, got ${ul.children.length}`);
  const li1 = ul.children[0];
  const li2 = ul.children[1];
  const li3 = ul.children[2];

  // Delete middle item (li2) -> li1 and li3 MUST be the exact same JS object references!
  const del2 = li2.children[1];
  root.dispatch("click", del2);
  assert(ul.children.length === 2, "expected 2 todos after delete");
  assert(ul.children[0] === li1 && ul.children[1] === li3, "keyed diff lost sibling DOM identity!");

  // Type into input and submit form.
  const input = form.children[0];
  input.value = "Ship blood-web";
  root.dispatch("input", input);
  root.dispatch("submit", form);
  assert(ul.children.length === 3, `expected 3 todos after add, got ${ul.children.length}`);
  assert(ul.children[2].textContent.includes("Ship blood-web"), "new todo missing");
  assert(input.value === "", `expected draft cleared, got "${input.value}"`);
  assert(foot.textContent.includes("2 left"), `expected 2 left, got ${foot.textContent}`);

  // Toggle li3 checkbox (done -> true).
  const cb3 = li3.children[0].children[0];
  cb3.checked = true;
  root.dispatch("change", cb3);
  assert(foot.textContent.includes("1 left"), `expected 1 left after toggle, got ${foot.textContent}`);

  // Click "Active" filter button (composed via View.scope!).
  const activeBtn = foot.children[1].children[1];
  root.dispatch("click", activeBtn);
  assert(ul.children.length === 1 && ul.children[0].textContent.includes("Ship blood-web"), "Active filter failed");

  app.close();
  console.log("PASS todo WASM (keyed identity, input/submit, toggle, View.scope filter)");
}

// 4. Tier 1 helpers + base64 BWOP decode
{
  assert(guessPlatform("Mozilla/5.0 (X11; Linux x86_64)") === "linux", "linux detect");
  assert(guessPlatform("Windows NT 10.0") === "windows", "win detect");
  assert(guessPlatform("Macintosh; Intel Mac OS X") === "mac", "mac detect");
  const root = new FakeNode("div");
  const t1 = new FakeNode("button"); t1.setAttribute("data-bw-tab", "os:mac");
  const t2 = new FakeNode("button"); t2.setAttribute("data-bw-tab", "os:linux");
  const p1 = new FakeNode("div"); p1.setAttribute("data-bw-panel", "os:mac");
  const p2 = new FakeNode("div"); p2.setAttribute("data-bw-panel", "os:linux"); p2.setAttribute("hidden", "");
  root.appendChild(t1); root.appendChild(t2); root.appendChild(p1); root.appendChild(p2);
  selectTab(root, "os", "linux");
  assert(t2.getAttribute("aria-selected") === "true" && p1.hasAttribute("hidden") && !p2.hasAttribute("hidden"), "selectTab");
  const raw = decodeBase64("QldPUA==");
  assert(String.fromCharCode(...raw) === "BWOP", "decodeBase64");
  console.log("PASS Tier 1 helpers + base64 BWOP");
}

{
  const { fetch: realFetch, EventSource: realEventSource } = globalThis;
  const requests = [];
  let onFrame;
  globalThis.fetch = (_url, { body, signal }) => new Promise((resolve, reject) => {
    requests.push({ events: JSON.parse(body), reply: (seq, ok = true) => resolve({ ok, text: async () => String(seq) }) });
    signal.addEventListener("abort", () => reject(signal.reason));
  });
  globalThis.EventSource = class {
    addEventListener(name, fn) { if (name === "bw-op") onFrame = fn; }
    close() {}
  };
  const frame = (seq, ops, arena) => {
    onFrame({ data: Buffer.from(bwopFrame(ops, arena)).toString("base64"), lastEventId: String(seq) });
  };
  const settle = () => new Promise((r) => setTimeout(r, 0));

  const root = new FakeNode("div");
  const input = new FakeNode("input"); input.setAttribute("data-b", "1");
  const button = new FakeNode("button"); button.setAttribute("data-b", "2");
  root.appendChild(input); root.appendChild(button);
  const type = (text) => { input.value = text; root.dispatch("input", input); };
  const click = () => root.dispatch("click", button);
  const failed = () => root.getAttribute("data-bw-live") === "failed";

  connectLive("/stream", "/events", root, { doc: makeDoc(), timeout: 200 });
  frame(1, [13, 1, 13, 2, 9, 1, 2, 0, 9, 2, 1, 7]);
  type("a");
  await settle();
  type("ab"); type("abc"); click();
  assert(requests.length === 1 && requests[0].events[0].value === "a", "live sends one request at a time");
  frame(2, [15, 1, 0, 5, 5, 1, 9, 2, 1, 8], "valuea");
  requests[0].reply(2);
  await settle();
  assert(input.value === "abc", "live keeps text typed ahead of the server");
  assert(JSON.stringify(requests[1].events) === JSON.stringify([
    { slot: 0, kind: 2, value: "abc" },
    { slot: 8, kind: 1, value: "0,0" },
  ]), "live sends waiting events in order, with their current slots");
  requests[1].reply(3);
  await settle();
  assert(input.value === "abc", "live waits for the frame the reply names");
  frame(3, [15, 1, 0, 5, 5, 0], "value");
  assert(input.value === "", "live applies the server's value once it has answered the last edit");
  type("x"); click();
  await settle();
  requests[2].reply(3, false);
  await settle();
  assert(failed() && requests.length === 3, "live marks a refused request and does not retry by itself");
  click();
  await settle();
  assert(requests[3].events.map((e) => e.kind).join() === "2,1" && requests[3].events[0].value === "x", "live resends text before the next event");
  requests[3].reply(3);
  await settle();
  assert(!failed(), "live clears the mark once a request succeeds");
  click();
  await new Promise((r) => setTimeout(r, 300));
  assert(failed(), "live marks an unanswered request");
  click();
  await settle();
  assert(requests.length === 6, "live sends again after an unanswered request");

  globalThis.fetch = realFetch;
  globalThis.EventSource = realEventSource;
  console.log("PASS live event order, typing ahead, failed requests");
}

// 5. Built landing site invariants
const dist = "target/landing-dist";
if (existsSync(dist)) {
  const manifest = JSON.parse(readFileSync(join(dist, "build-manifest.json"), "utf8"));
  const home = readFileSync(join(dist, "index.html"), "utf8");
  const demo = readFileSync(join(dist, "demo/index.html"), "utf8");
  const priv = readFileSync(join(dist, "privacy/index.html"), "utf8");
  const nf = readFileSync(join(dist, "404.html"), "utf8");
  const sm = readFileSync(join(dist, "sitemap.xml"), "utf8");

  assert(!priv.includes("<script"), "/privacy must be Tier 0 (0 <script> tags)");
  assert(!nf.includes("<script"), "/404.html must be Tier 0 (0 <script> tags)");
  assert(home.includes(manifest.runtime), "/ must load hashed blood-dom.js");
  assert(!home.includes(".wasm"), "/ must ship 0 KB WASM");
  assert(home.includes("application/ld+json"), "/ must include JSON-LD");
  assert(demo.includes("data-bw-island=\"counter\"") && demo.includes("data-bw-island=\"todo\""), "/demo must have both islands");
  assert(!sm.includes("404"), "sitemap must exclude 404.html");
  assert(existsSync(join(dist, "favicon.svg")), "public/favicon.svg copied");
  assert(existsSync(join(dist, "llms.txt")), "llms.txt written");
  assert(existsSync(join(dist, "_headers")), "_headers written");
  assert(existsSync(join(dist, "robots.txt")), "robots.txt written");

  // Verify every hashed asset in manifest exists on disk.
  for (const [k, url] of Object.entries(manifest.assets)) {
    const rel = url.replace(/^\/+/, "");
    assert(existsSync(join(dist, rel)), `missing asset ${k} -> ${rel}`);
  }

  // Regression check (anomalyco/blood-web#3): emitted files must respect umask read bits (not 0600).
  if (process.platform !== "win32") {
    const u = process.umask(0o022);
    process.umask(u);
    const wantRead = 0o044 & ~u;
    if (wantRead !== 0) {
      const checkModes = (dir) => {
        for (const entry of readdirSync(dir, { withFileTypes: true })) {
          const full = join(dir, entry.name);
          if (entry.isDirectory()) {
            checkModes(full);
          } else if (entry.isFile()) {
            const st = statSync(full);
            const mode = st.mode & 0o777;
            assert(
              (st.mode & wantRead) === wantRead,
              `${full} has mode 0${mode.toString(8).padStart(3, "0")} (expected read bits 0${wantRead.toString(8).padStart(3, "0")} under umask 0${u.toString(8).padStart(3, "0")})`,
            );
          }
        }
      };
      checkModes(dist);
    }
  }
  console.log("PASS landing-dist invariants (Tier 0/1/2, hashed assets, sitemap, headers)");
}

// 6. Static preview server path-safety + 127.0.0.1 HTTP smoke test
{
  const fakeRoot = resolve("target", "landing-dist");
  const okTargets = ["/", "/index.html", "/demo/", "/demo/index.html", "/favicon.svg?v=1", "/.well-known/info.txt", "/console.html", "/com10.txt"];
  for (const t of okTargets) {
    const r = resolveSafePath(fakeRoot, t);
    assert(r.status === 200 && r.path, `expected 200 for ${t}, got ${r.status}`);
  }
  const badTargets = [
    "",
    "index.html",
    "/..",
    "/../landing-dist-secret/x",
    "/a/../../landing-dist-secret/x",
    "/%2e%2e/landing-dist-secret/x",
    "/a/./b",
    "/%2e/index.html",
    "/a\\b",
    "/..%5csecret",
    "/..%5Csecret",
    "/%5c%5cevil%5cshare",
    "/a%2fb",
    "/index.html%00.png",
    "//evil/share",
    "\\\\evil\\share",
    "/\\evil/share",
    "\\/evil/share",
    "\\??\\UNC\\evil\\share",
    "/??/UNC/evil/share",
    "/??\\UNC\\evil\\share",
    "/%3f%3f/UNC/evil/share",
    "/%5c%3f%3f%5cC:%5cWindows",
    "/a//b",
    "/demo//",
    "/index.html::$DATA",
    "/index.html:stream",
    "/C:foo",
    "/index.html.",
    "/index.html ",
    "/index.html%20",
    "/demo./index.html",
    "/demo%20/index.html",
    "/CON",
    "/con.txt",
    "/CON .txt",
    "/CON%20.txt",
    "/CON%20%20.tar.gz",
    "/PRN",
    "/AUX.html",
    "/NUL",
    "/COM1",
    "/com9.js",
    "/LPT1",
    "/lpt9%20.css",
    "/COM%C2%B9.txt",
    "/LPT%C2%B2",
    "/COM%C2%B3",
    "http://127.0.0.1:4173//evil/share",
    "http://127.0.0.1:4173/../landing-dist-secret/x",
    "http://127.0.0.1:4173/..%5csecret",
    "http://127.0.0.1:4173/??/UNC/evil/share",
  ];
  for (const t of badTargets) {
    const r = resolveSafePath(fakeRoot, t);
    assert(r.status === 403, `expected 403 for ${JSON.stringify(t)}, got ${r.status}`);
  }
  assert(resolveSafePath(fakeRoot, "/%E0%A4%A").status === 400, "malformed UTF-8 percent escape must return 400");
  assert(resolveSafePath(fakeRoot, "/%ZZ").status === 400, "invalid percent escape must return 400");

  if (existsSync(dist)) {
    const rawHttpStatus = (port, target) => new Promise((res, rej) => {
      const sock = createConnection({ host: "127.0.0.1", port }, () => {
        sock.write(`GET ${target} HTTP/1.1\r\nHost: 127.0.0.1:${port}\r\nConnection: close\r\n\r\n`);
      });
      let buf = "";
      sock.setTimeout(5000, () => { sock.destroy(); rej(new Error(`timeout for ${target}`)); });
      sock.on("data", (d) => { buf += d.toString("latin1"); });
      sock.on("end", () => {
        const m = buf.match(/^HTTP\/1\.[01] (\d{3})/);
        res(m ? Number(m[1]) : 0);
      });
      sock.on("error", rej);
    });

    const manifest = JSON.parse(readFileSync(join(dist, "build-manifest.json"), "utf8"));
    const server = startServer(dist, 0);
    try {
      const base = `http://127.0.0.1:${server.port}`;
      const rHome = await fetch(`${base}/`);
      assert(rHome.status === 200 && (await rHome.text()).includes("blood-web"), "GET / failed");
      const rDemo = await fetch(`${base}/demo/`);
      assert(rDemo.status === 200, "GET /demo/ failed");
      const rPriv = await fetch(`${base}/privacy/`);
      assert(rPriv.status === 200 && !(await rPriv.text()).includes("<script"), "GET /privacy/ failed");
      const rWasm = await fetch(`${base}${manifest.assets["counter.wasm"]}`);
      assert(rWasm.status === 200 && rWasm.headers.get("content-type") === "application/wasm", "GET counter.wasm MIME failed");
      const rNf = await fetch(`${base}/does-not-exist`);
      assert(rNf.status === 404 && (await rNf.text()).includes("404"), "GET /does-not-exist should serve 404.html");

      for (const target of [
        "/..%5c..%5csecret",
        "/%2e%2e/landing-dist-secret/x",
        "/index.html::$DATA",
        "/index.html.",
        "/index.html%20",
        "/CON%20.txt",
        "/NUL",
        "/%3f%3f/UNC/evil/share",
        "/%5c%5cevil%5cshare",
        "//evil/share",
        "/a%2fb",
      ]) {
        const code = await rawHttpStatus(server.port, target);
        assert(code === 400 || code === 403 || code === 404, `expected rejection for ${target}, got ${code}`);
        assert(code !== 200, `must never return 200 for ${target}`);
      }
      for (const target of ["/index.html::$DATA", "/index.html.", "/index.html%20", "/CON%20.txt", "/..%5csecret", "/%3f%3f/UNC/evil/share"]) {
        const code = await rawHttpStatus(server.port, target);
        assert(code === 403 || code === 400, `expected 400/403 for ${target}, got ${code}`);
      }
      const badPct = await rawHttpStatus(server.port, "/%E0%A4%A");
      assert(badPct === 400, `expected 400 for malformed percent encoding, got ${badPct}`);
    } finally {
      server.stop(true);
    }
  }
  console.log("PASS serve.mjs path safety + 127.0.0.1 HTTP smoke");
}
