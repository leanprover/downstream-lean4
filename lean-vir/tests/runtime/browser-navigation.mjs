/* Copyright (c) 2026 Lean FRO LLC. Released under Apache 2.0. */
// Runs against real Chromium history on a local HTTP origin.
import assert from "node:assert/strict";
import { mkdtemp, readFile, rm } from "node:fs/promises";
import { createServer } from "node:http";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { build } from "esbuild";
import { evaluate, launchChromium, navigate, openChromiumPage } from "../browser/harness.mjs";
import { generateIrPackage } from "./shared.mjs";

async function checkNavigation(runtime) {
  function check(condition, message) {
    if (!condition) throw new Error(message);
  }
  function same(actual, expected, message) {
    check(JSON.stringify(actual) === JSON.stringify(expected),
      message + ": " + JSON.stringify(actual));
  }
  const call = (name, ...args) => runtime.call("Vir.Fixtures.BrowserNavigation." + name, ...args);
  const atHash = hash => {
    const url = new URL(location.href);
    url.hash = hash;
    return url.href;
  };

  const length = call("historyLength");
  const initialUrl = location.href;
  const initialState = { id: 1 };
  const storedState = call("writeHistory", false, initialState, null);
  same(storedState, initialState, "replace without a URL");
  check(storedState !== initialState, "history applies native state cloning");
  check(location.href === initialUrl, "native null keeps the current URL");
  same(call("writeHistory", true, { id: 2 }, atHash("push")), { id: 2 }, "push state");
  check(location.hash === "#push" && call("historyLength") === length + 1, "push adds one entry");
  same(call("writeHistory", false, { id: 3 }, atHash("replaced")), { id: 3 }, "replace state");
  check(location.hash === "#replaced" && call("historyLength") === length + 1,
    "replace changes the current entry without inserting");
  try {
    call("writeHistory", true, null, "https://example.invalid/");
    throw new Error("cross-origin history URL was accepted");
  } catch (error) {
    check(error instanceof DOMException && error.name === "SecurityError",
      "history propagates native same-origin checks");
  }

  const states = [];
  const listener = call("listenPopState", state => { states.push(state); });
  async function traverse(action, expected) {
    let timer;
    await new Promise((resolve, reject) => {
      timer = setTimeout(() => reject(new Error("popstate did not arrive")), 5000);
      window.addEventListener("popstate", resolve, { once: true });
      action();
    }).finally(() => clearTimeout(timer));
    same(states.at(-1), expected, "Lean popstate callback observed state");
  }
  try {
    await traverse(() => call("back"), { id: 1 });
    await traverse(() => call("forward"), { id: 3 });
    await traverse(() => call("go", -1), { id: 1 });
    await traverse(() => call("go", 1), { id: 3 });
  } finally {
    window.removeEventListener("popstate", listener);
  }

  call("writeLocation", "hash", "hash");
  check(location.hash === "#hash", "Location.setHash");
  call("writeLocation", "replace", atHash("replace"));
  check(location.hash === "#replace", "Location.replace");
  call("writeLocation", "assign", atHash("assign"));
  check(location.hash === "#assign", "Location.assign");
  call("writeLocation", "href", atHash("href"));
  check(location.hash === "#href", "Location.setHref");
  same(call("locationParts"), [
    location.href, location.hash, location.pathname, location.search, location.origin,
    location.host, location.hostname, location.protocol, location.port,
  ], "location URL components");

  const anchor = document.createElement("a");
  const div = document.createElement("div");
  check(call("isAnchor", anchor) && !call("isAnchor", div) && !call("isAnchor", null),
    "anchor cast checks the native brand");
  const base = location.origin + "/assets/";
  const url = new URL("guide?p=1#old", base);
  url.hash = "#fixed";
  const parts = [url.href, url.hash, url.pathname, url.search, url.origin, url.host,
    url.hostname, url.protocol, url.port];
  same(call("anchorParts", document, anchor, "guide?p=1#old", "#fixed"),
    { kind: "some", value: [base, base, ...parts, ...parts] },
    "Document and Element inherit Node.baseURI for anchor and URL resolution");
  same(call("anchorParts", document, div, "unused", ""), { kind: "none" }, "non-anchor narrowing");

  check(call("firstIndex", "🦀/x/🦀", "/").value === 2n, "first index is UTF-16");
  check(call("lastIndex", "🦀/x/🦀", "/").value === 4n, "last index is UTF-16");
  same(call("firstIndex", "🦀", "/"), { kind: "none" }, "first index miss");
  same(call("lastIndex", "🦀", "/"), { kind: "none" }, "last index miss");
  same(call("split", "node/slug/", "/"), ["node", "slug", ""], "native string split");
  same(call("replace", "a/a/a", "/", "$&x"), ["a/xa/a", "a/xa/xa"], "replacement substitutions");
  const encoded = call("encode", "a/🦀 b");
  check(encoded === "a%2F%F0%9F%A6%80%20b" && call("decode", encoded) === "a/🦀 b",
    "native URI component round trip");
  try {
    call("decode", "%E0%A4%A");
    throw new Error("malformed URI was accepted");
  } catch (error) {
    check(error instanceof URIError, "malformed URI propagates native URIError");
  }

  let reads = 0;
  const receiver = {
    total: 3,
    get add() {
      reads++;
      return function (a, b) { this.total += a + b; return this; };
    },
  };
  check(call("callMethod", receiver, "add", [4, 5]) === receiver &&
    receiver.total === 12 && reads === 1, "callMethod reads once and binds the receiver");
  try {
    call("callMethod", receiver, "total", []);
    throw new Error("non-callable property was accepted");
  } catch (error) {
    check(error instanceof TypeError, "native TypeError for a non-callable property");
  }

  const reason = { message: "no" };
  const settled = [];
  check(await call("onSettled", Promise.resolve(receiver),
    value => settled.push(value), value => settled.push(value)) === undefined, "fulfilled native chain");
  check(await call("onSettled", Promise.reject(reason),
    value => settled.push(value), value => settled.push(value)) === undefined, "rejected native chain");
  check(settled.length === 2 && settled[0] === receiver && settled[1] === reason,
    "DOM callbacks preserve exact fulfillment and rejection values");
  let actions = 0;
  const action = call("makeAction", () => { actions++; });
  check(action() === undefined && actions === 1, "DOM zero-argument action");
}

const directory = await mkdtemp(join(tmpdir(), "vir-browser-navigation-"));
const server = createServer((_request, reply) => {
  reply.setHeader("Content-Type", "text/html");
  reply.end('<!doctype html><base href="/assets/"><title>VIR navigation smoke</title>');
});
let chromium;
let cdp;

try {
  const pkg = join(directory, "navigation.irpkg");
  const source = fileURLToPath(new URL("../../fixtures/runtime/BrowserNavigation.lean", import.meta.url));
  await generateIrPackage("BrowserNavigation", source, pkg, "marked");
  const report = await readFile(join(directory, "navigation.report.md"), "utf8");
  assert.doesNotMatch(report, / from `Init\.Data\.String(?:\.|\x60)/,
    "native string operations should not load Lean string IR");
  const [packageBytes, bundle] = await Promise.all([
    readFile(pkg),
    build({
      entryPoints: [fileURLToPath(new URL("../../web/src/vir-runtime.js", import.meta.url))],
      bundle: true, write: false, format: "iife", globalName: "virBrowserNavigation",
      platform: "browser", target: "chrome120",
    }),
  ]);

  await new Promise((resolve, reject) => server.once("error", reject).listen(0, "127.0.0.1", resolve));
  chromium = await launchChromium();
  cdp = await openChromiumPage(chromium);
  for (const profile of ["vir-upstream.wasm", "vir-upstream.dev.wasm"]) {
    await navigate(cdp, "http://127.0.0.1:" + server.address().port + "/page?profile=" + profile);
    await evaluate(cdp, bundle.outputFiles[0].text + "\nvoid 0;");
    const wasm = await readFile(new URL("../../web/public/" + profile, import.meta.url));
    const result = await evaluate(cdp, `(async () => {
      const bytes = encoded => Uint8Array.from(atob(encoded), c => c.charCodeAt(0));
      try {
        const runtime = await virBrowserNavigation.createVirRuntime({
          wasmBytes: bytes("${wasm.toString("base64")}"),
          irPackageSet: [bytes("${packageBytes.toString("base64")}")],
        });
        try { await (${checkNavigation})(runtime); }
        finally { runtime.dispose(); }
        return { ok: true };
      } catch (error) { return { ok: false, error: error.stack ?? String(error) }; }
    })()`);
    assert.equal(result.ok, true, `${profile}: ${result.error}`);
    console.log(`Chromium browser navigation and string APIs passed on ${profile}`);
  }
} finally {
  cdp?.close();
  await chromium?.close();
  if (server.listening) await new Promise(resolve => server.close(resolve));
  await rm(directory, { recursive: true, force: true });
}
