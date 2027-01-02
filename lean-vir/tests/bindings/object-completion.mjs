/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

// Asks the Lean server for completions at each `|` below.
import assert from "node:assert/strict";
import { spawn } from "node:child_process";

const cases = [
  ["a partial name", "def t (v : Js.String) : RuntimeM Options := js%{ displ| := v }", ["display"]],
  ["a partial name alone", "def t : RuntimeM Options := js%{ displ| }", ["display"]],
  ["an unfinished literal", "def t : RuntimeM Options := js%{ displ|", ["display"]],
  ["an empty object", "def t : RuntimeM Options := js%{ | }", ["preventScroll", "focusVisible"]],
  ["after a comma", "def t : RuntimeM Options := js%{ preventScroll := true, | }", ["focusVisible"]],
  ["a new line", "def t : RuntimeM Options := js%{\n  preventScroll := true,\n  |\n}", ["focusVisible"]],
  ["an inherited name", "def t : RuntimeM Options := js%{ beh| }", ["behavior"]],
  ["a value that may be missing", "def t (v : Option Bool) : RuntimeM Options := js%{ prevent| := v }", ["preventScroll"]],
  ["through `←`", "def t (e : Js.Object) : RuntimeM Unit := do\n  let o : Options ← js%{ prev| }\n  discard (pure (e, o))", ["preventScroll"]],
  ["as an argument", "def f (_ : Options) : RuntimeM Unit := pure ()\n\ndef t : RuntimeM Unit := do\n  f (← js%{ prev| })", ["preventScroll"]],
  ["an optional argument", "def t (e : HTMLElement) : DomM Unit := do\n  e.focus (← js%{ prev| })", ["preventScroll"]],
  ["a type in this file", "js_object Local where\n  someTitle : Js.String\n\ndef t : RuntimeM Local := js%{ some| }", ["someTitle"]],
  ["a component prop", "js_object BP where\n  someTitle : Js.String\n\ndef t (B : FunctionComponent BP) (x : Js.String) : ReactM Node := jsx%{<B someT|={x}/>}", ["someTitle"]],
  ["the space for a prop", "js_object BP where\n  someTitle : Js.String\n\ndef t (B : FunctionComponent BP) : ReactM Node := jsx%{<B |/>}", ["someTitle"]],
  ["a choice", "open Lean.Vir.Browser in\ndef t : RuntimeM RequestInit := js%{ mode := .same| }", ["sameOrigin"]],
  ["a private type", "private js_object Hidden where\n  someTitle : Js.String\n\nprivate def t : RuntimeM Hidden := js%{ some| }", ["someTitle"]],
];

const server = spawn("lake", ["env", "lean", "--server"], { stdio: ["pipe", "pipe", "inherit"] });
let buffer = Buffer.alloc(0), id = 0;
const replies = new Map(), finished = new Map(), errors = new Map();
server.stdout.on("data", chunk => {
  buffer = Buffer.concat([buffer, chunk]);
  for (;;) {
    const split = buffer.indexOf("\r\n\r\n");
    if (split < 0) return;
    const end = split + 4 + Number(/Content-Length: (\d+)/i.exec(buffer.subarray(0, split))[1]);
    if (buffer.length < end) return;
    const message = JSON.parse(buffer.subarray(split + 4, end));
    buffer = buffer.subarray(end);
    if (message.method === "$/lean/fileProgress" && message.params.processing.length === 0)
      finished.get(message.params.textDocument.uri)?.();
    else if (message.method === "textDocument/publishDiagnostics")
      errors.set(message.params.uri, message.params.diagnostics.filter(({ severity }) => severity === 1));
    else if (!message.method) replies.get(message.id)?.(message);
  }
});
const send = message => {
  const text = JSON.stringify({ jsonrpc: "2.0", ...message });
  server.stdin.write(`Content-Length: ${Buffer.byteLength(text)}\r\n\r\n${text}`);
};
const request = (method, params) => new Promise(resolve => {
  replies.set(++id, resolve);
  send({ id, method, params });
});
await request("initialize", { capabilities: {}, rootUri: null });
send({ method: "initialized", params: {} });

const header = `import Vir.ProofWidgets.Jsx
open Lean.Vir Lean.Vir.Browser Lean.Vir.React
open scoped Lean.Vir.Js

js_object Base where
  behavior? : Js.String

/-- A comment. -/
js_object Options extends Base where
  display? : Js.String
  preventScroll? : Bool
  focusVisible? : Bool

`;
let failures = 0;
// A few files at a time: each one is a Lean process.
const queue = cases.entries();
await Promise.all(Array.from({ length: 4 }, async () => {
  for (const [index, [name, source, expected]] of queue) {
    const marked = header + source;
    const at = marked.indexOf("|");
    const before = marked.slice(0, at).split("\n");
    const uri = `file://${process.cwd()}/Completion${index}.lean`;
    const ready = new Promise(resolve => finished.set(uri, resolve));
    send({ method: "textDocument/didOpen", params: { textDocument:
      { uri, languageId: "lean4", version: 1, text: marked.slice(0, at) + marked.slice(at + 1) } } });
    await ready;
    const reply = await request("textDocument/completion", { textDocument: { uri },
      position: { line: before.length - 1, character: before.at(-1).length } });
    const labels = (reply.result?.items ?? reply.result ?? []).map(item => item.label);
    // A declaration that does not parse must not pass because Lean skipped a part of it.
    const declaration = marked.slice(0, at).lastIndexOf("def ");
    const line = marked.slice(0, declaration).split("\n").length - 1;
    const broken = (errors.get(uri) ?? []).filter(({ range }) => range.start.line < line);
    const good = broken.length === 0 && expected.every(label => labels.includes(label));
    for (const { message } of broken) console.log(`     ${message}`);
    if (!good) failures += 1;
    console.log(`${good ? "ok  " : "FAIL"} ${name}: ${labels.length} (${labels.slice(0, 4).join(", ")})`);
    send({ method: "textDocument/didClose", params: { textDocument: { uri } } });
  }
}));
server.kill();
assert.equal(failures, 0, `${failures} completion cases failed`);
