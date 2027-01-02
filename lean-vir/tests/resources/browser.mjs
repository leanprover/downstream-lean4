/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

// Real interpreter gate. Requires an exact-toolchain release Wasm and compiled
// generator/FormatPretty fixture; it never installs a SDK or rebuilds Wasm.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { readFile, writeFile, mkdir, mkdtemp } from "node:fs/promises";
import { createServer } from "node:http";
import { gzipSync } from "node:zlib";
import { join, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { build } from "esbuild";
import { readIrPackageInfo } from "../../scripts/packages/irpkg-format.mjs";
import { packFixture } from "./pack-fixture.mjs";
import { buildRuntimeModule } from "../../scripts/resources/runtime-module.mjs";
import { buildInfoviewWidget } from "../../scripts/build-infoview-widget.mjs";
import { checkLeanWorkers } from "./lean-workers.mjs";
import { measureResourceRetention } from "./retention.mjs";
import {
  descriptorContentId,
  encodeDescriptor,
  validateDescriptor,
} from "../../web/src/resources/descriptor.js";
import {
  VIR_COMPATIBILITY_VERSION,
} from "../../web/src/runtime/versions.js";
import {
  launchChromium,
  openChromiumPage,
  navigate,
  evaluate,
} from "../browser/harness.mjs";
import { resolveLeanSource } from "../../scripts/wasm-build-identity.mjs";

const root = fileURLToPath(new URL("../../", import.meta.url));
const { leanSourcePath } = resolveLeanSource(root);
const digest = (bytes) => createHash("sha256").update(bytes).digest("hex");
const outputRoot = join(root, "build/resources-browser");
await mkdir(outputRoot, { recursive: true });
const output = await mkdtemp(join(outputRoot, "run-"));
async function generateProgram(name, moduleName) {
  const programDir = join(output, name);
  await mkdir(programDir);
  const generated = execFileSync(
    "lake",
    [
      "env",
      join(root, ".lake/build/bin/vir_irpkg"),
      join(programDir, "root.irpkg"),
      join(programDir, "program.report.md"),
      "--module-set-output",
      join(programDir, "set.json"),
      join(programDir, "parts"),
      moduleName,
      "root.irpkg",
      "parts",
      "--target-marked-module",
      moduleName,
    ],
    { cwd: root, encoding: "utf8" },
  );
  await writeFile(join(programDir, "generator.log"), generated);
  return programDir;
}

const programDir = await generateProgram("program", "tests.resources.BrowserProgram");
const compiled = await buildRuntimeModule(root);
const wasm = await readFile(join(root, "web/public/vir-upstream.wasm"));
const buildIdentity = JSON.parse(
  await readFile(join(root, "build/upstream-probe/wasm-build-identity.json")),
);
const leanRevision = execFileSync("lean", ["--githash"], {
  cwd: root,
  encoding: "utf8",
}).trim();
assert.equal(buildIdentity.leanSource.commit, leanRevision);
assert.equal(buildIdentity.leanSource.dirty, false);
const compatibility = {
  leanRevision,
  virVersion: VIR_COMPATIBILITY_VERSION,
};
const inventory = new Map();
async function bundle(kind, entries, fileEntries, name = kind, profile = compatibility) {
  const descriptor = validateDescriptor({
    schemaVersion: 2,
    logicalId: `vir/test/${name}`,
    kind,
    compatibility: profile,
    files: entries.map(([path, bytes, mediaType]) => ({
      path,
      mediaType,
      byteLength: bytes.length,
      sha256: digest(bytes),
    })),
    fileEntries,
  });
  const envelope = {
    contentId: await descriptorContentId(descriptor),
    descriptor,
  };
  if (kind === "program") {
    const files = new Map(entries.map(([path, bytes]) => [path, bytes]));
    inventory.set(`${name}.virres`, {
      bytes: packFixture(descriptor, files), mediaType: "application/octet-stream",
    });
    if (name === "program")
      for (const [path, bytes, mediaType] of entries)
        inventory.set(`worker-input/${path}`, { bytes, mediaType });
    return { ...envelope, files };
  }
  for (const [path, bytes, mediaType] of entries)
    inventory.set(`${name}/${path}`, { bytes, mediaType });
  inventory.set(`${name}/bundle.json`, {
    bytes: Buffer.from(JSON.stringify(envelope)),
    mediaType: "application/json",
  });
  return envelope;
}
const runtime = await bundle(
  "runtime",
  [
    ["runtime.js", compiled.outputFiles[0].contents, "text/javascript"],
    ["runtime.wasm", wasm, "application/wasm"],
    ["vir-infoview-widget.js", (await buildInfoviewWidget()).contents, "text/javascript"],
    ["LICENSE", await readFile(join(root, "LICENSE")), "text/plain"],
    ["NOTICE", await readFile(join(root, "NOTICE")), "text/plain"],
    [
      "lean-LICENSE",
      await readFile(join(leanSourcePath, "LICENSE")),
      "text/plain",
    ],
    [
      "lean-LICENSES",
      await readFile(join(leanSourcePath, "LICENSES")),
      "text/plain",
    ],
  ],
  [
    { role: "runtimeModule", path: "runtime.js" },
    { role: "wasm", path: "runtime.wasm" },
    { role: "infoviewWidget", path: "vir-infoview-widget.js" },
  ],
);
async function bundleProgram(directory, name, profile) {
  const setBytes = await readFile(join(directory, "set.json"));
  const set = JSON.parse(setBytes);
  const envelope = await bundle(
    "program",
    [
      ["set.json", setBytes, "application/json"],
      ...(await Promise.all(
        set.packages.map(async (member) => [
          member.path,
          await readFile(join(directory, member.path)),
          "application/octet-stream",
        ]),
      )),
    ],
    [{ role: "programSet", path: "set.json" }],
    name,
    profile,
  );
  return { set, envelope };
}
const { set, envelope: program } = await bundleProgram(programDir, "program");
const hostImports = (await Promise.all(set.packages.map(async ({ path }) =>
  readIrPackageInfo(await readFile(join(programDir, path))).manifest.hostImports.length
))).reduce((total, count) => total + count, 0);
assert(hostImports > 128, 'the combined browser program must exercise more than 128 host imports');
const compat10Name = "compat10-dom";
const compat10Dir = await generateProgram(compat10Name, "tests.resources.BrowserCompat10Program");
const { set: compat10Set } = await bundleProgram(
  compat10Dir, compat10Name, { ...compatibility, virVersion: 10 },
);
const compat10Imports = (await Promise.all(compat10Set.packages.map(async ({ path }) =>
  readIrPackageInfo(await readFile(join(compat10Dir, path))).manifest.hostImports
))).flat();
assert.deepEqual(compat10Imports.map(({ target }) => target), ["browser.element.contains"]);

// A real module worker imports the public browser entry, independently of the
// URL loader bundle. It receives already acquired bytes through structured clone.
const worker = await build({
  absWorkingDir: root,
  entryPoints: ["tests/resources/owned-program-worker.js"],
  bundle: true,
  format: "esm",
  platform: "browser",
  target: "es2022",
  write: false,
});
inventory.set("owned-program-worker.js", {
  bytes: worker.outputFiles[0].contents,
  mediaType: "text/javascript",
});
const sdk = await build({
  absWorkingDir: root,
  entryPoints: ["web/src/vir-runtime.js"],
  bundle: true,
  format: "esm",
  platform: "browser",
  target: "es2022",
  write: false,
});
inventory.set("sdk/vir-runtime.js", {
  bytes: sdk.outputFiles[0].contents,
  mediaType: "text/javascript",
});
inventory.set("mandelbrot-worker.js", {
  bytes: await readFile(join(root, "tests/resources/mandelbrot-worker.js")),
  mediaType: "text/javascript",
});
for (const [path, { bytes }] of inventory) {
  const destination = join(output, "site", path);
  await mkdir(resolve(destination, ".."), { recursive: true });
  await writeFile(destination, bytes);
}
await writeFile(
  join(output, "identities.json"),
  JSON.stringify(
    {
      leanRevision,
      wasmSha256: digest(wasm),
      runtime: runtime.contentId,
      program: program.contentId,
      packages: set.packages.length,
      hostImports,
    },
    null,
    2,
  ),
);
for (const envelope of [runtime, program]) {
  const kind = envelope.descriptor.kind;
  const descriptorPath = join(output, `${kind}.descriptor.json`);
  await writeFile(descriptorPath, encodeDescriptor(envelope.descriptor));
  execFileSync(
    join(root, ".lake/build/bin/vir_resource_pack"),
    [
      "pack",
      descriptorPath,
      kind === "runtime" ? join(output, "site", kind) : programDir,
      join(output, `${kind}.virres`),
    ],
    { cwd: root, stdio: "pipe" },
  );
}
const nativeProgram = await readFile(join(output, "program.virres"));
assert.deepEqual(nativeProgram, inventory.get("program.virres").bytes);
inventory.get("program.virres").bytes = nativeProgram;

// Same inventory under two unrelated URL roots, without rebuilding or rewriting.
const requests = [];
let override = null;
const server = createServer((req, res) => {
  const echo = new URL(req.url, "http://localhost").pathname;
  if (echo === "/echo") {
    // Everything the page chose about a request, with a stable multipart boundary.
    const chunks = [];
    req.on("data", chunk => chunks.push(chunk)).on("end", () => {
      const { "content-type": type, "x-a": a, cookie, "cache-control": cache, "sec-fetch-mode": mode, priority, referer } = req.headers;
      const stable = text => text?.replace(/-{4,}\w+/g, "BOUNDARY");
      res.writeHead(200, { "content-type": "application/json" });
      res.end(JSON.stringify({ url: req.url, method: req.method, type: stable(type), a, cookie, cache, mode, priority, referer,
        body: stable(Buffer.concat(chunks).toString("latin1")) }));
    });
    return;
  }
  if (echo === "/echo/reply") {
    res.writeHead(302, { location: "/echo/final" }).end();
    return;
  }
  if (echo === "/echo/final") {
    res.writeHead(203, "Changed", { "content-type": "text/x", "x-reply": "yes" }).end(Buffer.from([104, 195, 169]));
    return;
  }
  if (echo === "/echo/slow") return; // Answers only by being aborted.
  requests.push(req.url);
  let path = new URL(req.url, "http://localhost").pathname;
  if (path.startsWith("/talk/nested/"))
    path = path.slice("/talk/nested/".length);
  else path = path.slice(1);
  if (path === "") {
    res.setHeader("Content-Type", "text/html");
    res.end("<!doctype html><title>resources</title>");
    return;
  }
  const item = override?.(path) ?? inventory.get(path);
  if (!item) {
    res.writeHead(404);
    res.end();
    return;
  }
  res.writeHead(item.status ?? 200, {
    // Match GitHub Pages: the declared text/javascript inventory is served
    // using its application/javascript response alias, including bootstrap.
    "content-type": item.mediaType === "text/javascript"
      ? "application/javascript" : item.mediaType,
    "content-length": item.bytes.length,
    ...item.headers,
  });
  res.end(item.bytes);
});
await new Promise((r) => server.listen(0, "127.0.0.1", r));
const origin = `http://127.0.0.1:${server.address().port}`;
const noticePaths = ["LICENSE", "NOTICE", "lean-LICENSE", "lean-LICENSES"]
  .map((name) => `runtime/${name}`);
let chromium, cdp;
const outcomes = [];
try {
  chromium = await launchChromium({ webgl: true });
  cdp = await openChromiumPage(chromium);
  // Distribution notices remain present, but unavailable notice responses must
  // not participate in program startup. Exercise the actual minimized module.
  const wasmItem = inventory.get("runtime/runtime.wasm");
  const gzipWasm = gzipSync(wasmItem.bytes, { level: 0 });
  assert.ok(gzipWasm.length > wasmItem.bytes.length, "wire length must exceed decoded inventory length");
  for (const prefix of ["/", "/talk/nested/"]) {
    override = path => noticePaths.includes(path)
      ? { ...inventory.get(path), status: 503 }
      : prefix !== "/" && path === "runtime/runtime.wasm"
        ? { ...wasmItem, bytes: gzipWasm, headers: { "content-encoding": "gzip" } }
        : null;
    await navigate(cdp, origin + prefix);
    const requestStart = requests.length;
    const result = await evaluate(
      cdp,
      `(async () => {
      const {createProgram} = await import('./runtime/runtime.js');
      const options = {runtimeManifestUrl: new URL('runtime/bundle.json', location.href),
        programPackUrl: new URL('program.virres', location.href)};
      const controller = new AbortController();
      const checkedOptions = {
        ...options,
        signal: controller.signal,
        expectedExports: {
          'Vir.Resources.Test.prettyScore': {
            args: [],
            result: {native: {type: {tag: 'nat'}}, value: {tag: 'bigint'}},
            effect: 'pure',
          },
        },
      };
      const first = await createProgram(checkedOptions);
      controller.abort(); // A handed-off instance belongs to the facade, not this signal.
      const second = await createProgram(options);
      // Assert native result types here; CDP carries only JSON observations.
      const score = 'Vir.Resources.Test.prettyScore';
      const values = [first.call(score), second.call(score)];
      let unknown = false; try {first.call('missing')} catch(e) {unknown = /unknown.*program export/.test(e.message)};
      first.dispose(); first.dispose();
      let disposed = false; try {first.call(score)} catch(e) {disposed = /disposed/.test(e.message)};
      values.push(second.call(score)); second.dispose();
      const remounted = await createProgram(options); values.push(remounted.call(score)); remounted.dispose();
      globalThis.openResourceProgram = (extra = {}) => createProgram({...options, ...extra});
      return {correctValues: values.map(value => value === 6093n), unknown, disposed,
        loaderCallable: typeof createProgram === 'function'};
    })()`,
    );
    assert.deepEqual(result, {
      correctValues: [true, true, true, true],
      unknown: true,
      disposed: true,
      loaderCallable: true,
    });
    const creationPaths = requests.slice(requestStart);
    assert.ok(set.packages.length > 1, "the fetched program has multiple package members");
    assert.equal(creationPaths.filter(path => path === prefix + "program.virres").length, 3,
      "the three creations require one program request each");
    assert.ok(creationPaths.every(path => !/\.irpkg$|set\.json$/.test(path)));
    outcomes.push(
      `${prefix}: JavaScript MIME alias, ${prefix === "/" ? "plain" : "gzip"} Wasm, full-name call, independent instance, disposal, remount PASS`,
    );
  }
  assert.equal(requests.some((path) => noticePaths.some((notice) =>
    path === `/${notice}` || path === `/talk/nested/${notice}`)), false);
  override = null;
  inventory.set("cached-program.virres", {
    ...inventory.get("program.virres"), headers: { "cache-control": "public, max-age=3600, immutable" },
  });
  const cacheStart = requests.length;
  assert.equal(await evaluate(cdp, `(async () => {
    const options = {programPackUrl: new URL('cached-program.virres', location.href)};
    for (let i = 0; i < 2; i++) {
      const program = await openResourceProgram(options);
      try {
        if (program.call('Vir.Resources.Test.prettyScore') !== 6093n) return false;
      } finally { program.dispose(); }
    }
    return true;
  })()`), true);
  assert.equal(requests.slice(cacheStart).filter(path => path.endsWith("/cached-program.virres")).length, 1);
  outcomes.push("fresh HTTP cache: second creation reuses the multi-member program response PASS");
  outcomes.push("minimized runtime: callable export retained, no notice startup requests PASS");
  const hostOptions = await evaluate(cdp, `(async () => {
    const label = 'Vir.Resources.Test.readHostLabel';
    const readDocument = 'Vir.Resources.Test.readDocument';
    const hostBindings = { 'test.resources.hostLabel': () => 'user' };
    const basic = await openResourceProgram({hostBindings, imports: {}});
    const withoutDefaults = await openResourceProgram({hostBindings, defaultHostBindings: null});
    const disposer = Symbol.for('lean-vir.hostDispose');
    let disposed = 0;
    const defaultHostBindings = () => ({
      'test.resources.hostLabel': () => 'default',
      [disposer]: () => { disposed++; },
    });
    const owned = await openResourceProgram({hostBindings, defaultHostBindings});
    const primary = new Error('test imports factory failed');
    let startupError, missing;
    try {
      try { await openResourceProgram({defaultHostBindings, imports: () => { throw primary; }}); }
      catch (error) { startupError = error.phase === 'runtime-creation' && error.cause === primary; }
      try { withoutDefaults.call(readDocument); }
      catch (error) { missing = /browser.document.current/.test(error.message); }
      const observed = {
        browserDefault: basic.call(readDocument) === document,
        absentDefault: missing,
        userLabels: [basic.call(label), withoutDefaults.call(label), owned.call(label)],
        startupError,
        failureDisposal: disposed,
      };
      owned.dispose();
      owned.dispose();
      return {...observed, ownedDisposal: disposed};
    } finally {
      basic.dispose();
      withoutDefaults.dispose();
      owned.dispose();
    }
  })()`);
  assert.deepEqual(hostOptions, {
    browserDefault: true, absentDefault: true, userLabels: ["user", "user", "user"],
    startupError: true, failureDisposal: 1, ownedDisposal: 2,
  });
  outcomes.push("URL loader: custom host imports, disabled defaults, precedence, failure and ownership PASS");
  inventory.set("priority.json", { bytes: Buffer.from('{"label":"VIR"}'), mediaType: "application/json" });
  const typedFetch = await evaluate(cdp, `(async () => {
    const program = await openResourceProgram();
    const nativeFetch = globalThis.fetch;
    try {
      document.cookie = 'who=lean; path=/';
      const address = new URL('/echo', location.href).href;
      // JavaScript converts a URL with its own toString.
      const url = new class extends URL {
        toString() { return super.toString() + '&page=2'; }
      }('/echo?from=url', location.href);
      const form = document.createElement('form');
      form.innerHTML = '<input name="title" value="é"><input name="off" type="checkbox"><textarea name="t">x</textarea>';
      const file = document.createElement('input');
      file.type = 'file'; file.name = 'upload';
      const transfer = new DataTransfer();
      transfer.items.add(new File(['file text'], 'a.txt', { type: 'text/plain' }));
      file.files = transfer.files;
      form.append(file);
      const headers = new Headers({ 'X-A': 'h' });
      const bytes = new Uint8Array([9, 0, 255, 10, 9]);
      const view = bytes.subarray(1, 4);
      const pairs = [['Content-Type', 'application/json'], ['X-A', '1'], ['X-A', '2']];
      const data = () => { const d = new FormData(); d.append('k', 'v'); return d; };
      const files = () => {
        const d = new FormData(), csv = new Blob(['a,b'], { type: 'text/csv' });
        d.append('k', 'old'); d.set('k', csv); d.append('k', csv); d.append('k', csv, 'é.csv');
        d.append('other', 'old'); d.set('other', csv, 'b.csv');
        return d;
      };
      // Records the options each side passes, then makes the real request.
      const record = async run => {
        const options = [], slow = new AbortController();
        globalThis.fetch = (target, init) => {
          options.push(Object.fromEntries(Object.entries(init ?? {}).filter(([key]) => !['body', 'headers', 'signal'].includes(key))));
          return nativeFetch(target, init);
        };
        const pending = run(new AbortController().signal, slow.signal);
        globalThis.fetch = nativeFetch;
        setTimeout(() => slow.abort(), 200);
        const results = (await Promise.allSettled(pending)).map(({ status, value, reason }) =>
          status === 'fulfilled' ? value : reason.message.startsWith('HTTP ') ? reason.message : reason.name + ': ' + reason.message);
        return { options, results };
      };
      const lean = await record((signal, slow) =>
        [...program.call('Vir.Resources.Test.fetchRequests', address, url, form, headers, bytes.buffer, view, signal, slow)]);
      const post = (body, rest) => [url, { method: 'POST', body, ...rest }];
      const js = await record((signal, slow) => [
        [address], [address, { method: 'GET', integrity: '' }], [address, { method: 'DELETE' }],
        post('{"é":1}', { headers: pairs, signal }),
        post(new FormData(form)), post(data(), { headers }),
        [url, { method: 'PUT', body: new URLSearchParams([['q', 'a b&c'], ['q', 'é']]), headers: new Headers(pairs.slice(1)) }],
        post(new Blob(['é'], { type: 'text/csv' })), post(new Blob([new Uint8Array([1, 200])])),
        post(new Uint8Array([0, 255, 10])), post(address), post(bytes.buffer), post(view, { headers: { 'X-A': 'list' } }),
        [url, { credentials: 'omit', cache: 'no-store', priority: 'low' }],
        [url, { credentials: 'include', mode: 'same-origin', cache: 'reload', redirect: 'error', keepalive: true, priority: 'high', integrity: 'sha256-AAAA' }],
        post(files()), [url, { referrer: '' }],
        [url, { referrer: address + '/from', referrerPolicy: 'unsafe-url' }], [url, { referrerPolicy: 'no-referrer' }],
        [url, { body: 'x' }], [url, { method: 'not valid' }],
        [address + '/missing'], [address + '/slow', { signal: slow }],
      ].map(args => fetch(...args).then(response => {
        if (!response.ok) throw new Error('HTTP ' + response.status);
        return response.json();
      })));
      const objects = await Promise.all(program.call('Vir.Resources.Test.requestObjects', new Blob(['hé'], { type: 'text/x' })));
      const replied = await fetch('/echo/reply');
      const list = async read => { const b = new Uint8Array(await read); return b.length + ' [' + [...b].join(', ') + ']'; };
      const native = replied.clone(), used = replied.clone();
      used.text();
      const message = run => { try { run(); return 'done'; } catch (error) { return error.message; } };
      const failed = message(() => used.clone()), fixed = message(() => native.headers.set('x-a', '1'));
      const response = {
        js: [native.headers.get('x-reply'), native.headers.get('x-none'), native.url, native.redirected, native.statusText, native.type,
          await list(native.clone().arrayBuffer()), await list(native.clone().bytes()), (await native.clone().blob()).type, await native.text(), failed, fixed],
        lean: await Promise.all(program.call('Vir.Resources.Test.readResponse', replied)),
      };
      return { lean, js, objects, response };
    } finally { globalThis.fetch = nativeFetch; program.dispose(); }
  })()`);
  assert.equal(typedFetch.js.results.length, 23);
  assert.deepEqual(typedFetch.lean.results, typedFetch.js.results);
  assert.deepEqual(typedFetch.lean.options, typedFetch.js.options);
  const failures = typedFetch.js.results.filter(result => typeof result === "string").map(result => result.split(":")[0]);
  assert.deepEqual(failures, ["TypeError", "TypeError", "TypeError", "HTTP 404", "AbortError"]);
  assert.match(typedFetch.js.results[4].body, /filename="a\.txt"/u);
  assert.deepEqual(typedFetch.objects, ["1, 2", "b, c", null, true, "a=1&a=3&b=2&c=%C3%A9+", ["1", "3"], null, 4,
    true, "text/x", 3, "hé", true, 0, "", "!hé"]);
  assert.match(typedFetch.js.results[15].body, /filename="blob"[^]*filename="\u00c3\u00a9\.csv"[^]*filename="b\.csv"/u);
  assert.deepEqual(typedFetch.js.results.slice(16, 19).map(({ referer }) => referer?.replace(/^.*\//u, "/")), [undefined, "/from", undefined]);
  assert.deepEqual(typedFetch.response.lean, typedFetch.response.js);
  assert.deepEqual(typedFetch.response.js.slice(3, 10), [true, "Changed", "basic", "3 [104, 195, 169]", "3 [104, 195, 169]", "text/x", "hé"]);
  assert.equal(typedFetch.response.js[0], "yes");
  assert.ok(!typedFetch.response.js.slice(10).includes("done"));
  outcomes.push("fetch options, headers, bodies, responses and failures match JavaScript PASS");
  const browserBindings = await evaluate(cdp, `(async () => {
    const program = await openResourceProgram();
    const call = (name, ...args) => program.call('Vir.Resources.Test.' + name, ...args);
    const parent = document.createElement('section');
    const child = document.createElement('input');
    parent.className = 'vir-priority-parent';
    parent.dataset.marker = 'original';
    parent.style.cssText = 'width: 120px; height: 23px; color: red';
    child.id = 'vir-priority-child';
    parent.append(child);
    const frame = document.createElement('iframe');
    document.body.append(parent, frame);
    const originalUrl = location.href;
    history.replaceState(null, '', '#layout');
    let observer, timer;
    const events = [];
    function listener(event) { events.push([this, event.target]); }
    try {
      const layout = call('inspectLayout', parent);
      const rect = parent.getBoundingClientRect();
      const nativeLayout = [rect.left, rect.top, rect.right, rect.bottom, rect.width,
        rect.height, rect.x, rect.y, innerWidth, innerHeight, scrollX, scrollY];
      const expectedAttributes = parent.getAttributeNames();
      const [body, root, found, focused, blurred, matches, closest, contains,
        clone, parentElement, hasClass, computedColor, removedColor,
        hadAttribute, hasAttribute, hidden, dataset, hash, narrowed, attributeNames] =
        call('inspectDOM', parent, child);
      const dom = body === document.body && root === document.documentElement &&
        found === child && focused === child && blurred !== child &&
        matches && closest === parent && contains && clone !== parent &&
        clone.firstElementChild?.id === child.id &&
        parentElement === parent && hasClass && computedColor === getComputedStyle(parent).color &&
        removedColor === 'red' && hadAttribute && !hasAttribute && hidden === 'until-found' &&
        parent.hidden === false && dataset === parent.dataset && hash === '#layout' &&
        narrowed === parent;
      const nativeAttributes = JSON.stringify(attributeNames) === JSON.stringify(expectedAttributes);
      const foreignInput = frame.contentDocument.createElement('input');
      const narrowInput = !(foreignInput instanceof HTMLInputElement) &&
        call('narrowInputElement', foreignInput) === foreignInput &&
        call('narrowInputElement', child) === child &&
        call('narrowInputElement', Object.create(HTMLInputElement.prototype)) === null &&
        call('narrowInputElement', parent) === null;
      call('replaceContent', parent, child);
      const byType = document.createElement('div');
      const nodes = ['a', 'b'].map((text) => Object.assign(document.createElement('b'), { textContent: text }));
      const texts = ['<i>', 'x'];
      const contents = call('replaceContentByType', byType, nodes, texts);
      const replacement = parent.textContent === 'VIR' && parent.lastChild === child &&
        contents.join('|') === 'ab|<i>x|' && byType.childNodes.length === 0 &&
        nodes.length === 2 && nodes.every((node) => node instanceof HTMLElement) && texts.join() === '<i>,x';

      const typedRoot = document.createElement('section');
      typedRoot.innerHTML = '<svg><a></a></svg><canvas></canvas>';
      const xml = new DOMParser().parseFromString('<x/>', 'application/xml');
      const [canvas, custom, foundCanvas, svg, missing, closestSection, link, foreign, untyped] =
        call('typedElements', typedRoot, xml);
      const typedElements = canvas instanceof HTMLCanvasElement && canvas.width === 7 &&
        custom.localName === 'vir-custom' && foundCanvas === typedRoot.lastChild &&
        svg === typedRoot.firstChild && missing === null && closestSection === typedRoot &&
        link instanceof TypeError && link.message === 'the "a" element is not of type HTMLAnchorElement' &&
        foreign instanceof TypeError && foreign.message === 'the "canvas" element is not of type HTMLCanvasElement' &&
        untyped.constructor === Element;

      const listRoot = document.createElement('section');
      listRoot.innerHTML = '<img><img><a></a><svg><a></a></svg>';
      const before = performance.now();
      const [images, plainLinks, every, last, wrongLink, badSelector, svgImage, svgOther, paragraph, bare, math, badName, now] =
        call('typedQueries', listRoot);
      const typedQueries = images instanceof NodeList && images.length === 2 && images[1] === listRoot.children[1] &&
        plainLinks.length === 2 && every.length === document.querySelectorAll('canvas').length && last === images[1] &&
        wrongLink instanceof TypeError && wrongLink.message === 'the "a" element is not of type HTMLAnchorElement' &&
        badSelector.name === 'SyntaxError' && svgImage instanceof SVGImageElement &&
        svgOther.constructor === SVGElement && svgOther.localName === 'vir-other' && paragraph instanceof HTMLParagraphElement &&
        bare.namespaceURI === null && bare.localName === 'plain' && math instanceof MathMLElement &&
        badName.name === 'InvalidCharacterError' && now >= before && now <= performance.now();

      const loops = run => {
        const root = document.createElement('section');
        root.innerHTML = '<img><img skip><img>';
        document.body.append(root);
        const values = [1, , null, 'x', root, 'after'];
        const seen = [...run(root, root.childNodes, values)];
        root.remove();
        // Nodes differ between the two runs, so compare their places.
        return JSON.stringify([seen.map(value => value instanceof Node ? 'node ' + [...root.childNodes].indexOf(value) : String(value)),
          root.childNodes.length, values.length]);
      };
      const nativeLoops = loops((root, live, values) => {
        const seen = [];
        for (const image of root.querySelectorAll('img')) { if (image.hasAttribute('skip')) continue; seen.push(image); }
        for (const node of live) { seen.push(node); if (live.length < 6) root.append(document.createElement('i')); }
        for (const value of values) { if (value === root) break; seen.push(value); if (values.length < 6) values.push(value); }
        for (const value of values) { seen.push(value); if (values.length < 8) values.push(value); }
        for (const rect of root.getClientRects()) seen.push(rect.width);
        return seen;
      });
      const drain = run => {
        const root = document.createElement('p');
        root.innerHTML = '<b></b><i></i><u></u><s></s><q></q>';
        return [...run(root, root.childNodes)].map(node => node.localName).join();
      };
      const nativeDrain = drain((root, live) => {
        const seen = [];
        for (const node of live) { seen.push(node); node.remove(); }
        return seen;
      });
      const listLoops = nativeLoops.includes('undefined') && JSON.parse(nativeLoops).slice(1).join() === '6,8' &&
        loops((...args) => call('loopLists', ...args)) === nativeLoops &&
        nativeDrain === 'b,u,q' && drain((...args) => call('drainList', ...args)) === nativeDrain;

      const appRoot = document.createElement('main');
      appRoot.innerHTML = '<p data-item-id="7" data-old="1"></p><input class="field">' +
        '<div class="mixed"><input><b></b></div>';
      const [appItem, appField] = appRoot.children;
      const {field, noField, items, wrongField, wrongList, nativeField, plainItems} =
        call('appSelectors', appRoot);
      const appSelectors = field === appField && noField === null && items instanceof NodeList &&
        items.length === 1 && items[0] === appItem && wrongField instanceof TypeError &&
        wrongField.message === 'the ".field" element is not of type HTMLAnchorElement' &&
        wrongList instanceof TypeError && wrongList.message === 'the ".mixed *" element is not of type HTMLInputElement' &&
        nativeField === appField && plainItems[0] === appItem;

      const markupResult = call('appMarkup', appRoot);
      const {opened, forcedOn, forcedOff, stillOff, itemId, inherited, ownEntry, badEntry} = markupResult;
      const appMarkup = appRoot.firstChild.outerHTML === '<i>first</i>' &&
        appRoot.lastChild.outerHTML === '<i>last</i>' &&
        opened === true && forcedOn === true && forcedOff === false && stillOff === false &&
        itemId === '7' && Object.hasOwn(markupResult, 'inherited') && inherited === undefined &&
        ownEntry === 'own' && badEntry.name === 'SyntaxError' &&
        appItem.outerHTML === '<p data-item-id="8" class="" data-new-name="x"></p>';

      const storageKey = 'vir-app-bindings';
      localStorage.removeItem(storageKey);
      sessionStorage.setItem('vir-app-existing', 'x');
      const dateBefore = Date.now();
      const {emptyItem, savedItem, removedItem, sessionLength, firstKey, secondKey, clock} =
        call('appStorage', storageKey);
      const appStorage = emptyItem === null && savedItem === JSON.stringify({ at: 'é', list: [storageKey] }) &&
        sessionLength === 1 && firstKey === storageKey && secondKey === null && removedItem === null &&
        localStorage.getItem(storageKey) === null && sessionStorage.getItem(storageKey) === storageKey &&
        clock >= dateBefore && clock <= Date.now();
      sessionStorage.clear();

      const cycle = {};
      cycle.self = cycle;
      const jsonResult = call('appJson', cycle, { toJSON: () => undefined });
      const {undefinedJson, noJson, cyclic, exactNoJson, exactCyclic} = jsonResult;
      const appJson = [undefinedJson, noJson].every(error => error.message === 'JSON.stringify: the value has no JSON text') &&
        cyclic instanceof TypeError && Object.hasOwn(jsonResult, 'exactNoJson') &&
        exactNoJson === undefined && exactCyclic instanceof TypeError;

      const eventChild = document.createElement('b');
      appRoot.append(eventChild);
      const bubbled = [], eventReports = [];
      for (const name of ['vir-plain', 'vir-custom']) appRoot.addEventListener(name, event => bubbled.push(event));
      call('customEvents', eventChild, cycle, value => { eventReports.push(value); });
      const [plainEvent, customEvent] = bubbled;
      const customEvents = eventReports.length === 6 && eventReports[0] === cycle &&
        eventReports[1] === true && eventReports[2] === null && eventReports[3] === false && eventReports[4] === true && eventReports[5] === customEvent &&
        bubbled.length === 2 && plainEvent.constructor === Event && !plainEvent.cancelable && !plainEvent.composed &&
        customEvent instanceof CustomEvent && customEvent.detail === null && customEvent.composed;

      const optionTarget = new EventTarget();
      const optionLog = [], optionReports = [];
      const nativeAdd = optionTarget.addEventListener;
      optionTarget.addEventListener = function (type, handler, options) {
        optionLog.push([type, Object.entries(options).map(([key, value]) => key + '=' + (value instanceof AbortSignal ? 'signal' : value)).join()]);
        return nativeAdd.call(this, type, handler, options);
      };
      let clicks = 0;
      const optionController = new AbortController();
      call('listenOptions', optionTarget, optionController.signal, () => { clicks++; }, value => { optionReports.push(value); });
      for (const key of ['a', 'b']) optionTarget.dispatchEvent(new KeyboardEvent('keydown', { key }));
      const turn = () => !optionTarget.dispatchEvent(new WheelEvent('wheel', { cancelable: true }));
      const prevented = turn();
      optionController.abort();
      // Only the passive listener is left, and it cannot prevent the default.
      const preventedAfter = turn();
      optionTarget.dispatchEvent(new KeyboardEvent('keyup', { key: 'c' }));
      for (let i = 0; i < 2; i++) optionTarget.dispatchEvent(new MouseEvent('click'));
      // Repeating a listener does not change its options, so it keeps running.
      const listenerOptions = optionReports.join() === 'a' && prevented && !preventedAfter && clicks === 2 &&
        JSON.stringify(optionLog) === JSON.stringify([
          ['keydown', 'capture=false,once=true'], ['wheel', 'capture=false,passive=true'],
          ['wheel', 'capture=true,signal=signal,passive=false'],
          ['keyup', 'capture=false,signal=signal,once=true'], ['click', 'capture=false'],
          ['click', 'capture=false,once=true,passive=true']]);

      const typedTarget = new EventTarget();
      const typedController = new AbortController();
      const reported = [];
      const uncaught = [];
      const onError = event => { uncaught.push(event.error); event.preventDefault(); };
      window.addEventListener('error', onError);
      call('listenTyped', typedTarget, typedController.signal, value => { reported.push(value); });
      const plainPointer = new Event('pointerdown');
      const typedEvents = [new KeyboardEvent('keydown', { key: 'a' }), new MouseEvent('click', { clientX: 5 }),
        new PointerEvent('click', { clientX: 6 }), plainPointer, new Event('click')];
      for (const event of typedEvents) typedTarget.dispatchEvent(event);
      typedController.abort();
      for (const event of typedEvents) typedTarget.dispatchEvent(event);
      window.removeEventListener('error', onError);
      const typedListeners = reported.length === 4 && reported.slice(0, 3).join() === 'a,5,6' &&
        reported[3] === plainPointer && uncaught.length === 1 && uncaught[0] instanceof TypeError &&
        uncaught[0].message === 'the "click" event is not of type MouseEvent';

      call('addPriorityListeners', listener);
      window.dispatchEvent(new Event('vir-priority'));
      document.dispatchEvent(new Event('vir-priority'));
      call('removePriorityListeners', listener);
      window.dispatchEvent(new Event('vir-priority'));
      document.dispatchEvent(new Event('vir-priority'));
      const listenerIdentity = events.length === 2 &&
        events[0][0] === window && events[0][1] === window &&
        events[1][0] === document && events[1][1] === document;

      const captureTrace = [];
      const capture = event => captureTrace.push(event.eventPhase);
      child.addEventListener('vir-capture', event => captureTrace.push(event.eventPhase));
      call('addCapture', parent, 'vir-capture', capture);
      child.dispatchEvent(new Event('vir-capture', { bubbles: true }));
      call('removeCapture', parent, 'vir-capture', capture);
      child.dispatchEvent(new Event('vir-capture', { bubbles: true }));

      const div = document.createElement('div');
      const appended = call('appendNominalChild', parent, div);
      const moved = call('moveNominalChild', parent, div, child);
      let nativeError = false;
      try { call('appendNominalChild', div, div); }
      catch (error) { nativeError = error.name === 'HierarchyRequestError'; }
      const nominalChild = appended === div && moved === div && div.nextSibling === child &&
        call('sameNode', parent, parent) && !call('sameNode', parent, child) && nativeError;
      const [mouseTarget, focusTarget, mouseDetail, focusDetail, x, y] = call(
        'inspectNominalEvents',
        new MouseEvent('click', {relatedTarget: parent, detail: 4, clientX: 12, clientY: 23}),
        new FocusEvent('focus', {relatedTarget: child, detail: 2}),
      );
      const nominalEvents = mouseTarget === parent && focusTarget === child &&
        [mouseDetail, focusDetail, x, y].join() === '4,2,12,23' &&
        call('inspectNominalEvents', new Event('click'), new FocusEvent('focus')).length === 0;
      const details = parent.appendChild(document.createElement('details'));
      const [closed, open, connected, offset, metrics, clientRect] =
        call('inspectNominalGeometry', child, details);
      const nativeRects = child.getClientRects();
      const nativeMetrics = [
        child.tabIndex, child.clientLeft, child.clientTop, child.scrollLeft, child.scrollTop,
        nativeRects.length,
      ];
      const nominalGeometry = !closed && open && details.open && connected &&
        offset === child.offsetParent && child.tabIndex === 3 &&
        metrics.join() === nativeMetrics.join() && clientRect?.width === nativeRects[0]?.width &&
        call('inspectNominalGeometry', child, div).length === 0;

      let notifications = 0;
      const entry = await new Promise((resolve, reject) => {
        timer = setTimeout(() => reject(new Error('no ResizeObserver delivery')), 5000);
        observer = call('observePrioritySize', parent, (entries, source) => {
          notifications++;
          resolve(source === observer ? entries[0] : null);
        });
      });
      clearTimeout(timer);
      const [observed, observedWidth] = call('inspectResizeEntry', entry);
      call('unobservePrioritySize', observer, parent);
      const delivered = notifications;
      parent.style.width = '200px';
      await new Promise(resolve => requestAnimationFrame(() => requestAnimationFrame(resolve)));
      call('disconnectPrioritySize', observer);

      const relative = './priority.json?wire=exact#hash';
      const url = new URL(relative, originalUrl);
      const urlFields = call('inspectURL', relative, originalUrl);
      const fetchPromise = call('fetchPriority', url.href, {});
      const response = await fetchPromise;
      const [ok, status] = call('inspectResponse', response);
      const jsonPromise = call('jsonResponse', response);
      const json = await jsonPromise;
      const textResponse = await call('fetchPriority', url.href, {});
      const textPromise = call('textResponse', textResponse);
      const text = await textPromise;
      let usedBodyRejected = false;
      try { await call('textResponse', response); }
      catch (error) { usedBodyRejected = error instanceof TypeError; }
      const controller = new AbortController();
      controller.abort();
      let signalRetained = false;
      try { await call('fetchPriority', url.href, {signal: controller.signal}); }
      catch (error) { signalRetained = error.name === 'AbortError'; }
      return {
        layout: layout.every((value, i) => value === nativeLayout[i]) && layout.length === nativeLayout.length,
        dom, nativeAttributes, narrowInput, replacement, typedElements, typedQueries,
        appSelectors, appMarkup, appStorage, appJson, customEvents, listLoops, listenerOptions, typedListeners, listenerIdentity, nominalChild, nominalEvents, nominalGeometry,
        capture: captureTrace.join() === '1,2,2',
        resize: observed === parent && observedWidth === entry.contentRect.width &&
          observer instanceof ResizeObserver && notifications === delivered,
        url: JSON.stringify(urlFields) === JSON.stringify([url.href, url.pathname, url.search, url.hash]),
        fetch: fetchPromise instanceof Promise && response instanceof Response && ok && status === 200,
        nativeBodies: jsonPromise instanceof Promise && textPromise instanceof Promise &&
          json.label === 'VIR' && text === '{"label":"VIR"}' && usedBodyRejected,
        signalRetained,
      };
    } finally {
      clearTimeout(timer);
      if (observer) observer.disconnect();
      window.removeEventListener('vir-priority', listener);
      document.removeEventListener('vir-priority', listener);
      parent.remove();
      frame.remove();
      history.replaceState(null, '', originalUrl);
      program.dispose();
    }
  })()`);
  assert.deepEqual(browserBindings, {
    layout: true, dom: true, nativeAttributes: true, narrowInput: true,
    replacement: true, typedElements: true, typedQueries: true,
    appSelectors: true, appMarkup: true, appStorage: true, appJson: true, customEvents: true, listLoops: true, listenerOptions: true, typedListeners: true, listenerIdentity: true,
    nominalChild: true, nominalEvents: true, nominalGeometry: true, capture: true,
    resize: true, url: true, fetch: true, nativeBodies: true, signalRetained: true,
  });
  outcomes.push("generated browser bindings: native DOM/layout, listeners, resize, URL, and Fetch PASS");
  const standardBindings = await evaluate(cdp, `(async () => {
    const program = await openResourceProgram();
    const call = (name, ...args) => program.call('Vir.Resources.Test.' + name, ...args);
    try {
      const htmlText = '<article title="😀">text</article>';
      const parsed = call('parseMarkup', htmlText, 'text/html');
      const xml = call('parseMarkup', '<Book/>', 'application/xml');
      const element = parsed.querySelector('article');
      const badXml = call('parseMarkup', '<Book>', 'application/xml');
      let invalidMime = false;
      try { call('parseMarkup', htmlText, 'unsupported/type'); }
      catch (error) { invalidMime = error instanceof TypeError; }
      const absolute = 'https://example.test/a?query=1#old';
      const hash = 'a b😀';
      const expected = new URL(absolute);
      expected.hash = hash;
      const fields = call('inspectMarkup', document, element, absolute, hash);
      const expectedFields = [document.baseURI, element.tagName, element.outerHTML, location.href, expected.href];
      const messages = [];
      const receiver = { error(message) { messages.push([this, message]); } };
      call('logBrowserError', receiver, 'test error');
      const reason = { get then() { throw new Error('must never read rejection reason'); } };
      const pending = call('domPromisePipeline', element, 'exact😀', reason);
      const async = pending instanceof Promise && !element.hasAttribute('data-value');
      const settled = await pending;
      return {
        parser: parsed instanceof Document && element?.textContent === 'text' &&
          xml.documentElement.tagName === 'Book' && badXml.querySelector('parsererror') !== null &&
          invalidMime,
        fields: JSON.stringify(fields) === JSON.stringify(expectedFields),
        console: messages.length === 1 && messages[0][0] === receiver && messages[0][1] === 'test error',
        promise: async && settled === undefined && element.dataset.value === 'exact😀' &&
          element.dataset.tag === 'ARTICLE',
      };
    } finally { program.dispose(); }
  })()`);
  assert.deepEqual(standardBindings, { parser: true, fields: true, console: true, promise: true });
  outcomes.push("VIR-2b DOMParser, markup, URL, Console and DomM Promise composition PASS");

  const promiseCallbacks = await evaluate(cdp, `(async () => {
    const program = await openResourceProgram();
    try {
      const reason = new RangeError('no');
      const settle = async promises => (await Promise.allSettled(promises)).map(({ status, value, reason: why }) =>
        status === 'fulfilled' ? ['value', value] : why === reason ? ['same reason'] : ['error', why.message]);
      const leanSeen = [];
      const lean = program.call('Vir.Resources.Test.promiseCallbacks', 'Ab', reason, leanSeen);
      const native = lean.every(promise => promise instanceof Promise) && leanSeen.length === 0;
      const actual = await settle(lean);
      const seen = [];
      const promise = Promise.resolve('Ab'), rejected = Promise.reject(reason);
      const expected = await settle([
        promise.then(s => s.toUpperCase()),
        promise.then(() => Promise.resolve('Ab')),
        promise.then(() => Promise.resolve('Ab').then(s => s.concat(s))),
        promise.then(() => promise),
        promise.then(() => null),
        promise.then(() => { seen.push('nothing'); }),
        rejected.then(() => { seen.push('not reached'); }),
        rejected.catch(e => { seen.push(e.message); throw e; }),
        rejected.catch(() => 'Ab'),
        rejected.catch(() => Promise.resolve('Ab')),
        promise.catch(() => { seen.push('not reached'); return 'Ab'; }),
        promise.then(() => { throw new Error('from then'); }),
        promise.then(() => { throw new Error('caught'); }).catch(e => e.message),
        promise.then(() => { throw new Error('logged'); }).catch(e => { seen.push(e.message); }),
      ]);
      const undefinedIsKept = actual[5].length === 2 && actual[5][1] === undefined;
      // After disposal a handler that would enter Lean rejects, and a skipped one still passes the result on.
      const retired = await openResourceProgram();
      const lateSeen = [];
      const pending = retired.call('Vir.Resources.Test.promiseCallbacks', 'Ab', reason, lateSeen);
      retired.dispose();
      const late = await settle(pending);
      return { native, undefinedIsKept, actual, expected, leanSeen, seen, late, lateSeen };
    } finally { program.dispose(); }
  })()`);
  assert.equal(promiseCallbacks.native, true);
  assert.equal(promiseCallbacks.undefinedIsKept, true);
  assert.equal(promiseCallbacks.expected.length, 14);
  assert.deepEqual(promiseCallbacks.lateSeen, []);
  assert.deepEqual([promiseCallbacks.late[6], promiseCallbacks.late[10]], [["same reason"], ["value", "Ab"]]);
  for (const index of [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13]) {
    assert.equal(promiseCallbacks.late[index][0], "error", `callback ${index} ran after disposal`);
    assert.match(promiseCallbacks.late[index][1], /disposed/u);
  }
  assert.deepEqual(promiseCallbacks.actual, promiseCallbacks.expected);
  assert.deepEqual(promiseCallbacks.seen, ["nothing", "no", "logged"]);
  assert.deepEqual(promiseCallbacks.leanSeen, promiseCallbacks.seen);
  outcomes.push("Promise then and catch match JavaScript for values, promises, nothing and errors PASS");

  const drawingInputs = await evaluate(cdp, `(async () => {
    const program = await openResourceProgram();
    const call = (name, ...args) => program.call('Vir.Resources.Test.' + name, ...args);
    try {
      const bytes = new Uint8Array([0, 128, 255]);
      const [floats, u16, u32, data, clamped, buffer, restored, allocated] = call('numericBuffers', bytes);
      bytes.fill(42);
      const view = new Uint16Array(new Uint8Array([1, 2, 3, 4, 5, 6]).buffer, 2, 1);
      const viewBytes = call('bufferViewBytes', view);
      const pointer = new PointerEvent('pointerdown', {clientX: 12, clientY: 23, buttons: 3, pointerId: 7});
      const wheel = new WheelEvent('wheel', {deltaX: 0.25, deltaY: -9.5, ctrlKey: true});
      const events = call('inspectDrawingEvents', pointer, wheel);
      return {
        floats: floats instanceof Float32Array && floats[0] === Math.fround(1 / 3) &&
          Object.is(floats[1], -0) && floats[2] === -2.5 &&
          allocated instanceof Float32Array && allocated.join() === "0,0,0",
        unsigned: u16 instanceof Uint16Array && u16[1] === 65535 &&
          u32 instanceof Uint32Array && u32[1] === 4294967295,
        bytes: data instanceof Uint8Array && clamped instanceof Uint8ClampedArray &&
          buffer instanceof ArrayBuffer && restored instanceof Uint8Array &&
          [data, clamped, new Uint8Array(buffer), restored].every(value => value.join() === '0,128,255'),
        subview: viewBytes instanceof Uint8Array && viewBytes.join() === '3,4',
        events: events.join() === [12, 23, 3, 7, 0.25, -9.5, true, devicePixelRatio].join() &&
          call('inspectDrawingEvents', wheel, pointer).length === 0,
      };
    } finally { program.dispose(); }
  })()`);
  assert.deepEqual(drawingInputs, { floats: true, unsigned: true, bytes: true, subview: true, events: true });
  outcomes.push("generated drawing inputs: typed-array copies, view offsets, pointer/wheel brands and DPR PASS");
  const drawing2D = await evaluate(cdp, `(async () => {
    const program = await openResourceProgram();
    const call = (name, ...args) => program.call('Vir.Resources.Test.' + name, ...args);
    const canvas = document.createElement('canvas');
    canvas.width = 3;
    canvas.height = 2;
    const stamp = document.createElement('canvas');
    stamp.width = stamp.height = 1;
    const stampContext = stamp.getContext('2d');
    stampContext.fillStyle = '#010203';
    stampContext.fillRect(0, 0, 1, 1);
    const destination = document.createElement('canvas');
    destination.width = 4;
    destination.height = 1;
    const mount = document.body.appendChild(document.createElement('div'));
    try {
      const [pixels, blue, dataUrl, curves] = call('canvasDrawing', canvas);
      const imageOverloads = call('canvasImageOverloads', destination, stamp);
      const [gradient, sameStyle, noText, color, literalNotBoolean, hiddenIsBoolean] =
        call('unionNarrowing', canvas);
      const [svg, rect, viewBox, original, bounds, updated] = call('svgDrawing', mount);
      return {
        canvas: pixels instanceof Uint8ClampedArray &&
          pixels.join() === [0,255,0,255, 255,0,0,255, 255,0,0,255, 0,0,255,255, 0,0,255,255, 0,0,0,0].join(),
        image: blue instanceof Uint8ClampedArray && blue.join() === '0,0,255,255' &&
          dataUrl.startsWith('data:image/png;base64,') &&
          imageOverloads.join() === [1,2,3,255, 1,2,3,255, 1,2,3,255, 1,2,3,255].join(),
        unions: gradient instanceof CanvasGradient && gradient === sameStyle && noText &&
          color === '#ff0000' && literalNotBoolean && hiddenIsBoolean,
        curves: curves[0] === 255 && curves[1] === 0 && curves[4] === 255 && curves[5] > 0,
        svg: svg instanceof SVGSVGElement && rect instanceof SVGRectElement &&
          svg === mount.firstChild && rect === svg.firstChild &&
          original.join() === '1,4,20,30' && bounds.join() === '2,3,5,7',
        liveViewBox: viewBox === svg.viewBox.baseVal && updated.join() === '6,8,40,50',
      };
    } finally { mount.remove(); program.dispose(); }
  })()`);
  assert.deepEqual(drawing2D, { canvas: true, image: true, unions: true, curves: true, svg: true, liveViewBox: true });
  outcomes.push("generated Canvas and SVG: transform, path clipping, gradients, RGBA8 and geometry PASS");
  // Records the arguments of each native call, then makes the call. The history
  // functions are not called, because they would navigate the test page.
  const more = await evaluate(cdp, `(async () => {
    const program = await openResourceProgram();
    const calls = [];
    const record = (object, names, call = true) => {
      for (const name of names) {
        const native = object[name];
        object[name] = function (...args) {
          calls.push([name, ...args.map(arg => typeof arg === 'object' ? '<object>' : arg === undefined ? '<undefined>' : arg)]);
          return call ? native.apply(this, args) : undefined;
        };
      }
      return object;
    };
    const frame = document.body.appendChild(document.createElement('iframe'));
    const mount = document.body.appendChild(document.createElement('div'));
    try {
      const context = record(document.createElement('canvas').getContext('2d'),
        ['arc', 'ellipse', 'roundRect', 'clip', 'fill', 'strokeText']);
      const history = record({}, ['pushState', 'replaceState', 'go'], false);
      const style = record(mount.style, ['setProperty']);
      const params = record(new URLSearchParams('a=1&a=2'), ['has', 'delete']);
      const tokens = record(mount.classList, ['toggle']);
      const input = record(Object.assign(document.createElement('input'), { value: 'abc' }), ['setSelectionRange']);
      const view = record({ getComputedStyle: (...args) => window.getComputedStyle(...args) }, ['getComputedStyle']);
      program.call('Vir.Resources.Test.moreOptionalArguments', context, new Path2D(), history, style, params,
        tokens, input, view, mount);
      // Leaving out the URL keeps it, exactly as null does.
      const native = frame.contentWindow.history;
      const url = () => frame.contentWindow.location.href;
      const before = url();
      native.replaceState(1, '');
      const omitted = url();
      native.replaceState(1, '', null);
      return { calls, priority: mount.style.getPropertyPriority('color'), params: params.toString(),
        token: mount.classList.contains('a'), direction: input.selectionDirection,
        sameUrl: omitted === before && url() === before };
    } finally { frame.remove(); mount.remove(); program.dispose(); }
  })()`);
  assert.deepEqual(more, {
    calls: [
      ["arc", 1, 1, 1, 0, 3], ["arc", 1, 1, 1, 0, 3, true],
      ["ellipse", 1, 1, 1, 1, 0, 0, 3], ["ellipse", 1, 1, 1, 1, 0, 0, 3, true],
      ["roundRect", 0, 0, 2, 2], ["roundRect", 0, 0, 2, 2, 0.5],
      ["clip"], ["clip", "evenodd"],
      ["fill", "<object>"], ["fill", "<object>", "evenodd"],
      ["clip", "<object>"], ["clip", "<object>", "nonzero"],
      ["strokeText", "a", 0, 1], ["strokeText", "a", 0, 1, 9],
      ["pushState", "a", "a"], ["pushState", "a", "a", "#pushed"],
      ["replaceState", "a", "a"], ["replaceState", "a", "a", "#replaced"],
      ["go"], ["go", -1],
      ["setProperty", "color", "red"], ["setProperty", "color", "blue", "important"],
      ["has", "a"], ["has", "a", "2"], ["delete", "a", "2"], ["delete", "a"],
      ["toggle", "a"], ["toggle", "a", true], ["toggle", "a", false],
      ["setSelectionRange", 1, 2], ["setSelectionRange", 1, 2, "backward"],
      ["getComputedStyle", "<object>"], ["getComputedStyle", "<object>", "::before"],
    ],
    priority: "important", params: "", token: false, direction: "backward", sameUrl: true,
  });
  const optional = await evaluate(cdp, `(async () => {
    const program = await openResourceProgram();
    const { port1, port2 } = new MessageChannel();
    const calls = [];
    const record = (object, name) => {
      const native = object[name];
      object[name] = function (...args) {
        calls.push([name, ...args.map(arg => arg === undefined ? '<undefined>' : arg instanceof ArrayBuffer ? '<buffer>' :
          Array.isArray(arg) ? arg.map(() => '<buffer>') : arg)]);
        return native.apply(this, args);
      };
      return object;
    };
    try {
      const canvas = record(document.createElement('canvas'), 'toDataURL');
      const context = record(canvas.getContext('2d'), 'fill');
      const controllers = [record(new AbortController(), 'abort'), record(new AbortController(), 'abort')];
      record(port1, 'postMessage');
      const buffer = new ArrayBuffer(8);
      for (const rule of [true, false]) {
        program.call('Vir.Resources.Test.optionalArguments', context, canvas, ...controllers, port1,
          rule ? new ArrayBuffer(8) : buffer, rule);
      }
      return { calls, reasons: controllers.map(({ signal }) => signal.reason?.name ?? signal.reason), moved: buffer.byteLength === 0 };
    } finally { port1.close(); port2.close(); program.dispose(); }
  })()`);
  const optionalCalls = (...ruled) => [
    ["fill"], ["fill", "evenodd"], ["fill", ...ruled],
    ["toDataURL"], ["toDataURL", "image/jpeg"], ["toDataURL", "image/jpeg", 0.5], ["toDataURL", "<undefined>", 0.5],
    ["abort"], ["abort", "image/jpeg"],
    ["postMessage", "image/jpeg"], ["postMessage", "<buffer>", ["<buffer>"]],
  ];
  assert.deepEqual(optional, {
    calls: [...optionalCalls("nonzero"), ...optionalCalls()],
    reasons: ["AbortError", "image/jpeg"], moved: true,
  });
  outcomes.push("optional arguments: a call passes exactly the arguments given PASS");
  const scrolling = await evaluate(cdp, `(async () => {
    const program = await openResourceProgram();
    const box = document.body.appendChild(document.createElement('div'));
    try {
      box.style.cssText = 'height:100px;width:200px;overflow:auto;position:relative';
      box.innerHTML = '<div style="height:300px"></div><div style="height:20px;width:50px;transform:scale(2)"></div><div style="height:300px"></div>';
      const item = box.children[1];
      const options = [];
      const native = item.scrollIntoView;
      item.scrollIntoView = function (...args) { options.push(args); return native.apply(this, args); };
      const run = (step) => {
        program.call('Vir.Resources.Test.scrollBindings', step, item);
        return Math.round(box.scrollTop);
      };
      const size = () => ['offsetHeight', 'offsetWidth'].map(name => program.call('Vir.Resources.Test.' + name, item));
      const first = run(1);
      const again = run(1);
      const start = run(0);
      const end = run(2);
      const shown = size();
      item.tabIndex = 0;
      const focus = [];
      const nativeFocus = item.focus;
      item.focus = function (...args) { focus.push(args); return nativeFocus.apply(this, args); };
      const focused = [4, 3].map(step => {
        item.blur();
        box.scrollTop = 0;
        const top = run(step);
        return [document.activeElement === item, top > 0];
      });
      item.style.display = 'none';
      return { first, again, start, end, shown, hidden: size(), options, focus, focused };
    } finally { box.remove(); program.dispose(); }
  })()`);
  // The box is 100px high and the item starts at 300px. A transform changes where
  // the item is scrolled to, but not its layout size of 20 by 50.
  assert.deepEqual(scrolling.options, [[{ block: "nearest" }], [{ block: "nearest" }], [],
    [{ block: "end", inline: "center", behavior: "instant" }]]);
  assert.deepEqual(scrolling.focus, [[{ preventScroll: true }], []]);
  assert.deepEqual(scrolling.focused, [[true, false], [true, true]]);
  assert.deepEqual(scrolling.shown, [20, 50]);
  assert.deepEqual(scrolling.hidden, [0, 0]);
  assert.equal(scrolling.first, 230);
  assert.equal(scrolling.again, scrolling.first, "an element in view does not move");
  assert.equal(scrolling.start, 290);
  assert.equal(scrolling.end, 230);
  outcomes.push("scrollIntoView and focus options, layout sizes PASS");
  const selectAndOption = await evaluate(cdp, `(async () => {
    const program = await openResourceProgram();
    const box = document.body.appendChild(document.createElement('div'));
    try {
      box.innerHTML = '<select><option value="graph" label="Graph view">Graph</option><option value="tree">Tree</option></select><input value="other">';
      const select = box.querySelector('select');
      const option = select.querySelector('option');
      const input = box.querySelector('input');
      const result = program.call('Vir.Resources.Test.selectAndOptionBindings', select, option, input);
      return { result, domValue: select.value };
    } finally { box.remove(); program.dispose(); }
  })()`);
  assert.deepEqual(selectAndOption, {
    result: ["graph", "tree", "graph", "Graph view", ["graph", "tree"], ["Graph view", "Tree"], true, true, true, true],
    domValue: "tree",
  });
  outcomes.push("HTMLSelectElement and HTMLOptionElement narrowing and accessors PASS");
  const drawing3D = await evaluate(cdp, `(async () => {
    const program = await openResourceProgram();
    const canvas = document.createElement('canvas');
    canvas.width = canvas.height = 32;
    try {
      const [vertex, fragment, link, logs, error, center, corner] =
        program.call('Vir.Resources.Test.webglTriangle', canvas);
      return {
        vertex, fragment, link, logs, error,
        center: center instanceof Uint8Array ? Array.from(center) : null,
        corner: corner instanceof Uint8Array ? Array.from(corner) : null,
      };
    } finally { program.dispose(); }
  })()`);
  const { logs: webglLogs, ...drawingResult } = drawing3D;
  assert.deepEqual(drawingResult, {
    vertex: true, fragment: true, link: true, error: 0,
    center: [255, 0, 0, 255], corner: [0, 0, 255, 255],
  }, `WebGL2 triangle failed: ${JSON.stringify({ ...drawingResult, logs: webglLogs })}`);
  outcomes.push("generated WebGL2: shader/program, typed vertex and matrix upload, triangle and readPixels PASS");
  const webglConstants = await evaluate(cdp, `(async () => {
    const program = await openResourceProgram();
    try {
      const gl = document.createElement('canvas').getContext('webgl2');
      const names = ['FLOAT_MAT2x3', 'FLOAT_MAT2x4', 'FLOAT_MAT3x2',
        'FLOAT_MAT3x4', 'FLOAT_MAT4x2', 'FLOAT_MAT4x3'];
      return {
        values: program.call('Vir.Resources.Test.webglMatrixEnums'),
        native: names.map(name => gl[name]),
      };
    } finally { program.dispose(); }
  })()`);
  const matrixEnums = [35685, 35686, 35687, 35688, 35689, 35690];
  assert.deepEqual(webglConstants, {
    values: matrixEnums, native: matrixEnums,
  });
  outcomes.push("generated WebGL2 constants: six generated matrix enums match native PASS");

  for (const [failure, label, expectedAttempts] of [
    ["Program", "program", ["Shader", "Shader", "Program"]],
    ["VertexArray", "vertex array", ["Shader", "Shader", "Program", "Buffer", "VertexArray"]],
  ]) {
    const allocation = await evaluate(cdp, `(async () => {
      const fail = ${JSON.stringify(failure)};
      const attempts = [], acquired = [], released = [];
      const hostBindings = {};
      for (const kind of ['Shader', 'Program', 'Buffer', 'VertexArray']) {
        const create = 'create' + kind;
        const remove = 'delete' + kind;
        hostBindings['browser.webgl2.' + create] = (gl, ...args) => {
          attempts.push(kind);
          if (fail === kind) return null;
          const object = gl[create](...args);
          if (object !== null) acquired.push({ kind, object });
          return object;
        };
        hostBindings['browser.webgl2.' + remove] = (gl, object) => {
          released.push({ kind, object });
          gl[remove](object);
        };
      }
      const program = await openResourceProgram({
        hostBindings,
      });
      try {
        const canvas = document.createElement('canvas');
        const result = program.call('Vir.Resources.Test.webglTriangle', canvas);
        return {
          result, attempts, acquired: acquired.map(entry => entry.kind),
          releasedAll: acquired.length === released.length && acquired.every(
            ({kind, object}, i) => released.at(-i - 1).kind === kind && released.at(-i - 1).object === object,
          ),
        };
      } finally { program.dispose(); }
    })()`);
    assert.deepEqual(allocation, {
      result: [`WebGL allocation failed: ${label}`],
      attempts: expectedAttempts,
      acquired: expectedAttempts.slice(0, -1),
      releasedAll: true,
    });
    outcomes.push(`generated WebGL2 allocation: create${failure} null stops drawing and releases acquired objects PASS`);
  }
  const packageBase = await evaluate(cdp, `(async () => {
    const { createVirRuntimeFactory } = await import('./sdk/vir-runtime.js');
    const base = document.createElement('base');
    // The page is under /talk/nested/. Using location.href for members must fail.
    base.href = '/';
    document.head.append(base);
    try {
      const factory = createVirRuntimeFactory({ wasmUrl: 'runtime/runtime.wasm' });
      const pending = factory.createRuntime({ irPackageSet: 'worker-input/set.json' });
      base.href = '/moved/';
      const runtime = await pending;
      try {
        return runtime.call('Vir.Resources.Test.prettyScore') === 6093n &&
          runtime.packageInfo.packageSet.members.every(member =>
            new URL(member.url).pathname.startsWith('/worker-input/'));
      } finally { runtime.dispose(); }
    } finally { base.remove(); }
  })()`);
  assert.equal(packageBase, true);
  outcomes.push("SDK package members and lazy Wasm keep their original document base PASS");
  const ownedWorker = await evaluate(cdp, `(async () => {
    const readBytes = async url => new Uint8Array(await (await fetch(url)).arrayBuffer());
    const setUrl = new URL('worker-input/set.json', location.href);
    const [runtimeManifest, wasmBytes, packageSet] = await Promise.all([
      fetch('runtime/bundle.json').then(response => response.json()),
      readBytes('runtime/runtime.wasm'),
      fetch(setUrl).then(response => response.json()),
    ]);
    const irPackageSet = await Promise.all(packageSet.packages.map(member =>
      readBytes(new URL(member.path, setUrl))));
    const worker = new Worker(new URL('owned-program-worker.js', location.href), {type: 'module'});
    let timeout;
    try {
      return await new Promise((resolve, reject) => {
        timeout = setTimeout(() => reject(new Error('owned-program worker timeout')), 30000);
        worker.onerror = event => reject(new Error(event.message));
        worker.onmessageerror = () => reject(new Error('owned-program worker message error'));
        worker.onmessage = ({data}) => data.ok ? resolve(data.result) : reject(new Error(JSON.stringify(data.error)));
        worker.postMessage({wasmBytes, runtimeManifest, irPackageSet,
          expectedRuntimeContentId: ${JSON.stringify(runtime.contentId)}});
      });
    } finally {
      clearTimeout(timeout);
      worker.terminate();
    }
  })()`);
  assert.deepEqual(ownedWorker, {
    preparedWithoutInstance: true, sameModule: true, separateMemories: true,
    values: [true, true, true], disposedCallRejected: true, peerActive: true,
    bothDisposed: true, hostReferencesCleared: true,
  });
  outcomes.push("module worker: prepared public byte API, exact calls, independent instances, post-handoff abort and disposal PASS");
  await checkLeanWorkers(cdp);
  outcomes.push("Lean worker: Mandelbrot pixels, stale result, termination, restart and port transfers PASS");
  const sharedStart = requests.length;
  const sharedWorkers = await evaluate(cdp, `(async () => {
    const { prepareProgramAssets } = await import('./runtime/runtime.js');
    const assets = await prepareProgramAssets({
      runtimeManifestUrl: new URL('runtime/bundle.json', location.href),
      programPackUrl: new URL('program.virres', location.href),
    });
    async function runWorker() {
      const worker = new Worker(new URL('owned-program-worker.js', location.href), {type: 'module'});
      const port = assets.share();
      let timeout;
      try {
        return await new Promise((resolve, reject) => {
          timeout = setTimeout(() => reject(new Error('shared asset worker timeout')), 30000);
          worker.onerror = event => reject(new Error(event.message));
          worker.onmessageerror = () => reject(new Error('shared asset worker message error'));
          worker.onmessage = ({data}) => data.ok ? resolve(data.result) : reject(new Error(JSON.stringify(data.error)));
          worker.postMessage({prepared: port}, [port]);
        });
      } finally {
        clearTimeout(timeout);
        worker.terminate();
      }
    }
    return Promise.all([runWorker(), runWorker()]);
  })()`);
  assert.deepEqual(sharedWorkers, [
    { value: true, status: "disposed" },
    { value: true, status: "disposed" },
  ]);
  const sharedRequests = requests.slice(sharedStart);
  for (const suffix of ["/runtime/bundle.json", "/program.virres", "/runtime/runtime.wasm"])
    assert.equal(sharedRequests.filter(path => path.endsWith(suffix)).length, 1, suffix);
  outcomes.push("shared prepared assets: one download, two real worker calls and disposal without fetching, hashing or compiling PASS");
  const preparedRuntimeStart = requests.length;
  const preparedRuntimeWorkers = await evaluate(cdp, `(async () => {
    const readBytes = async url => new Uint8Array(await (await fetch(url)).arrayBuffer());
    const setUrl = new URL('worker-input/set.json', location.href);
    const [runtimeManifest, wasmBytes, packageSet] = await Promise.all([
      fetch('runtime/bundle.json').then(response => response.json()),
      readBytes('runtime/runtime.wasm'),
      fetch(setUrl).then(response => response.json()),
    ]);
    const irPackageSet = await Promise.all(packageSet.packages.map(member =>
      readBytes(new URL(member.path, setUrl))));
    const { prepareRuntime } = await import('./sdk/vir-runtime.js');
    const originalCompile = WebAssembly.compile;
    let compileCalls = 0;
    WebAssembly.compile = (...args) => { compileCalls++; return originalCompile(...args); };
    let prepared;
    try {
      prepared = await prepareRuntime({
        wasmBytes, runtimeManifest,
        expectedRuntimeContentId: ${JSON.stringify(runtime.contentId)},
      });
    } finally {
      WebAssembly.compile = originalCompile;
    }
    async function runWorker() {
      const worker = new Worker(new URL('owned-program-worker.js', location.href), {type: 'module'});
      const snapshot = prepared.share();
      let timeout;
      try {
        return await new Promise((resolve, reject) => {
          timeout = setTimeout(() => reject(new Error('prepared runtime worker timeout')), 30000);
          worker.onerror = event => reject(new Error(event.message));
          worker.onmessageerror = () => reject(new Error('prepared runtime worker message error'));
          worker.onmessage = ({data}) => data.ok ? resolve(data.result) : reject(new Error(JSON.stringify(data.error)));
          worker.postMessage({
            preparedRuntime: snapshot,
            expectedRuntimeContentId: ${JSON.stringify(runtime.contentId)},
            irPackageSet,
          });
        });
      } finally {
        clearTimeout(timeout);
        worker.terminate();
      }
    }
    const results = await Promise.all([runWorker(), runWorker()]);
    return { compileCalls, results };
  })()`);
  assert.deepEqual(preparedRuntimeWorkers, {
    compileCalls: 1,
    // Both workers must match the independent byte-based preparation above.
    results: [ownedWorker, ownedWorker],
  });
  const preparedRuntimeRequests = requests.slice(preparedRuntimeStart);
  for (const suffix of ["/runtime/bundle.json", "/runtime/runtime.wasm"])
    assert.equal(preparedRuntimeRequests.filter(path => path.endsWith(suffix)).length, 1, suffix);
  outcomes.push("prepared runtime handoff: one verified compile, two real workers with isolated Lean instances, worker-side compile/fetch/hash disabled PASS");
  const localPreparedStart = requests.length;
  const localPreparedPrograms = await evaluate(cdp, `(async () => {
    const { prepareProgramAssets, createProgram } = await import('./runtime/runtime.js');
    const prepared = await prepareProgramAssets({
      runtimeManifestUrl: new URL('runtime/bundle.json', location.href),
      programPackUrl: new URL('program.virres', location.href),
    });
    const first = await createProgram({prepared});
    const second = await createProgram({prepared});
    const score = 'Vir.Resources.Test.prettyScore';
    const firstValue = first.call(score);
    const secondValue = second.call(score);
    first.dispose();
    let firstDisposed = false;
    try { first.call(score); } catch (error) { firstDisposed = /disposed/.test(error.message); }
    const secondAfterFirstDispose = second.call(score);
    second.dispose();
    let secondDisposed = false;
    try { second.call(score); } catch (error) { secondDisposed = /disposed/.test(error.message); }
    return {
      firstCorrect: firstValue === 6093n,
      secondCorrect: secondValue === 6093n,
      peerRemainsActive: secondAfterFirstDispose === 6093n,
      firstDisposed,
      secondDisposed,
    };
  })()`);
  assert.deepEqual(localPreparedPrograms, {
    firstCorrect: true,
    secondCorrect: true,
    peerRemainsActive: true,
    firstDisposed: true,
    secondDisposed: true,
  });
  const localPreparedRequests = requests.slice(localPreparedStart);
  for (const suffix of ["/runtime/bundle.json", "/program.virres", "/runtime/runtime.wasm"])
    assert.equal(localPreparedRequests.filter(path => path.endsWith(suffix)).length, 1, suffix);
  outcomes.push("local prepared assets: two real runtimes share the frozen root with independent calls and disposal PASS");
  const browserVersion = await cdp.send("Browser.getVersion");
  await measureResourceRetention(cdp, async (observations) => {
    await writeFile(join(output, "retention.json"), JSON.stringify({
      browserVersion,
      scope: `Lean revision ${runtime.descriptor.compatibility.leanRevision} resource instances; scalar Format score, not dynamic PrettyM or callbacks`,
      method: "WeakRef memories after explicit CDP GC; heap/capacity are observations, not leak thresholds",
      observations,
    }, null, 2));
  });
  outcomes.push("retention: live control, 300 scalar calls, 12 released instances PASS");
  const cancelledCreation = await evaluate(cdp, `(async () => {
    const original = WebAssembly.Instance, controller = new AbortController();
    const memories = []; let cancelNext = true, handedOff = false, name, cause;
    WebAssembly.Instance = new Proxy(original, {construct(target, args) {
      const instance = Reflect.construct(target, args);
      memories.push(new WeakRef(instance.exports.memory));
      if (cancelNext) { cancelNext = false; controller.abort('cancel actual creation'); }
      return instance;
    }});
    try {
      try { const program = await openResourceProgram({signal: controller.signal}); handedOff = true; program.dispose(); }
      catch (error) { name = error.name; cause = error.cause; }
      const fresh = await openResourceProgram();
      let value;
      try { value = fresh.call('Vir.Resources.Test.prettyScore'); }
      finally { fresh.dispose(); }
      globalThis.cancelledCreationMemories = memories;
      return {handedOff, name, cause, created: memories.length, correctValue: value === 6093n};
    } finally { WebAssembly.Instance = original; }
  })()`);
  assert.deepEqual(cancelledCreation, {handedOff: false, name: "AbortError", cause: "cancel actual creation", created: 2, correctValue: true});
  await cdp.send("HeapProfiler.enable");
  await cdp.send("HeapProfiler.collectGarbage");
  assert.equal(await evaluate(cdp, "cancelledCreationMemories.filter(ref => ref.deref()).length"), 0,
    "cancelled real-Wasm creation and fresh disposed peer release their memories");
  await evaluate(cdp, "delete globalThis.cancelledCreationMemories");
  await cdp.send("HeapProfiler.disable");
  outcomes.push("abort during actual Wasm creation: no handoff, memory released, independent recovery PASS");
  // Route one normal facade call into an actual Wasm out-of-bounds access.
  // The existing runtime guard, not the facade, must record/retire that failure.
  const status = await evaluate(cdp, `(async () => {
    const original = WebAssembly.Instance;
    let trapNext = false, boundaryCalls = 0;
    WebAssembly.Instance = new Proxy(original, {construct(target, args) {
      const instance = Reflect.construct(target, args);
      return {exports: {...instance.exports, vir_call_resolved_objects(...args) {
        boundaryCalls++;
        if (trapNext) { trapNext = false; return instance.exports.vir_obj_nat(0xfffffff0, 32); }
        return instance.exports.vir_call_resolved_objects(...args);
      }}};
    }});
    let program, peer, fresh;
    try {
      program = await openResourceProgram(); peer = await openResourceProgram();
      const initial = program.status;
      let startupError = false;
      try { program.call('Vir.Resources.Test.manualStartup'); }
      catch (e) { startupError = /startup requires an explicit call/.test(e.message); }
      const afterStartup = program.status;
      let ioError = false;
      try { program.call('Vir.Resources.Test.leanError'); }
      catch (e) { ioError = /resource recoverable error/.test(e.message); }
      const afterIo = program.status;
      const score = 'Vir.Resources.Test.prettyScore';
      const afterIoValue = program.call(score);
      let invalidName = false;
      try { program.call('missing'); } catch { invalidName = true; }
      const afterInvalidRole = program.status;
      const immutable = !Reflect.set(program, 'status', 'disposed') && program.status === 'active';
      trapNext = true;
      let failure;
      try { program.call(score); } catch (error) { failure = error; }
      const failed = program.status;
      const callsAtFailure = boundaryCalls;
      let retired = false;
      try { program.call(score); } catch (error) { retired = error.cause === failure; }
      const noReplay = boundaryCalls === callsAtFailure;
      const peerState = peer.status, peerValue = peer.call(score);
      let dependencyHidden = false;
      try { program.call('Vir.Fixtures.FormatPretty.formatPrettyScore'); }
      catch (e) { dependencyHidden = /unknown program export/.test(e.message); }
      program.dispose(); program.dispose();
      const disposed = program.status;
      fresh = await openResourceProgram();
      return {initial, startupError, afterStartup, ioError, afterIo, afterIoCorrect: afterIoValue === 6093n, invalidName, dependencyHidden, afterInvalidRole,
        immutable, realTrap: failure instanceof WebAssembly.RuntimeError, failed,
        retired, noReplay, peerState, peerCorrect: peerValue === 6093n, disposed,
        freshState: fresh.status, freshCorrect: fresh.call(score) === 6093n};
    } finally {
      program?.dispose(); peer?.dispose(); fresh?.dispose();
      WebAssembly.Instance = original;
    }
  })()`);
  assert.deepEqual(status, {
    initial: "active", startupError: true, afterStartup: "active", ioError: true,
    afterIo: "active", afterIoCorrect: true, invalidName: true, dependencyHidden: true,
    afterInvalidRole: "active", immutable: true,
    realTrap: true, failed: "failed", retired: true, noReplay: true,
    peerState: "active", peerCorrect: true, disposed: "disposed",
    freshState: "active", freshCorrect: true,
  });
  outcomes.push("status: recoverable IO, real Wasm trap, no replay, independent recovery, disposal PASS");
  const jsonItem = (value) => ({
    bytes: Buffer.from(JSON.stringify(value)),
    mediaType: "application/json",
  });
  await evaluate(
    cdp,
    `(() => {
    globalThis.resourceInstances = 0;
    WebAssembly.Instance = new Proxy(WebAssembly.Instance, {construct(target, args) {
      resourceInstances++; return Reflect.construct(target, args);
    }});
  })()`,
  );
  async function rejected(name, change, expected, phase) {
    override = change;
    const result = await evaluate(
      cdp,
      `(async () => {
      try {const p = await openResourceProgram(); p.dispose(); return 'unexpected success'}
      catch(e) {return {message: e.message, cause: e.cause?.message, phase: e.phase}}
    })()`,
    );
    override = null;
    assert.match(result.cause, expected, name);
    assert.equal(result.phase, phase, name);
    assert.equal(
      await evaluate(cdp, "resourceInstances"),
      0,
      `${name}: reject before Lean instantiation`,
    );
    outcomes.push(`${name}: PASS (${result.phase})`);
  }
  const unavailableCrypto = await evaluate(cdp, `(async () => {
    const originalCrypto = Object.getOwnPropertyDescriptor(globalThis, 'crypto');
    const originalFetch = globalThis.fetch;
    let requests = 0;
    globalThis.fetch = (...args) => { requests++; return originalFetch(...args); };
    try {
      Object.defineProperty(globalThis, 'crypto', {value: {}, configurable: true});
      try { await openResourceProgram(); return {unexpected: true, requests}; }
      catch (error) { return {message: error.cause?.message, phase: error.phase, requests}; }
    } finally {
      Object.defineProperty(globalThis, 'crypto', originalCrypto);
      globalThis.fetch = originalFetch;
    }
  })()`);
  assert.match(unavailableCrypto.message, /WebCrypto SHA-256.*secure context/);
  assert.equal(unavailableCrypto.phase, "runtime-creation");
  assert.equal(unavailableCrypto.requests, 0, "capability rejection before acquisition");
  assert.equal(await evaluate(cdp, "resourceInstances"), 0);
  outcomes.push("unavailable WebCrypto: reject before requests/instantiation PASS");
  const programItem = (descriptor, encoded) => ({
    bytes: packFixture(descriptor, program.files, encoded),
    mediaType: "application/octet-stream",
  });
  const changed = (f) => {
    const descriptor = structuredClone(program.descriptor);
    f(descriptor);
    return programItem(descriptor);
  };
  await rejected(
    "runtime envelope identity",
    (path) => path === "runtime/bundle.json"
      ? jsonItem({ ...runtime, contentId: "0".repeat(64) }) : null,
    /CONTENT_ID_MISMATCH/,
    "integrity",
  );
  const incompatible = await changed(
    (d) => (d.compatibility.virVersion += 1),
  );
  await rejected(
    "compatibility",
    (path) => (path === "program.virres" ? incompatible : null),
    /incompatible/,
    "compatibility",
  );
  // Older runtimes may lack providers that programs built with this SDK use.
  for (const version of [8, 9, 11, 14]) {
    const requestStart = requests.length;
    const oldProgram = await changed((d) => (d.compatibility.virVersion = version));
    await rejected(
      `version ${version} program compatibility`,
      (path) => (path === "program.virres" ? oldProgram : null),
      /incompatible runtime and program resource bundles/,
      "compatibility",
    );
    assert(requests.slice(requestStart).every((url) =>
      /(?:bundle\.json|program\.virres)$/.test(new URL(url, origin).pathname)),
      `version ${version}: reject before fetching any payloads`);
  }
  const compatibilityRequests = requests.length;
  await rejected(
    "version 10 DOM program with retired containment import",
    (path) => path === "program.virres" ? inventory.get(compat10Name + ".virres") : null,
    /incompatible runtime and program resource bundles/,
    "compatibility",
  );
  const compatibilityPaths = requests.slice(compatibilityRequests)
    .map((url) => new URL(url, origin).pathname);
  assert(compatibilityPaths.some((path) => path.endsWith("/program.virres")));
  assert(compatibilityPaths.every((path) => /(?:bundle\.json|program\.virres)$/.test(path)),
    "reject the old program before fetching runtime payloads");
  const missingExport = await evaluate(cdp, `(async () => {
    const expectedExports = {'Missing.export': {
      args: [], result: {native: {type: {tag: 'nat'}}, value: {tag: 'bigint'}}, effect: 'pure'}};
    try { await openResourceProgram({expectedExports}); return {unexpected: true}; }
    catch (error) { return {message: error.cause?.message, phase: error.phase}; }
  })()`);
  assert.match(missingExport.message, /missing program export Missing\.export/);
  assert.equal(missingExport.phase, "program-validation");
  assert.equal(await evaluate(cdp, "resourceInstances"), 0);
  outcomes.push("unknown expected declaration: reject before runtime instantiation PASS");
  await rejected(
    "JavaScript MIME",
    (path) => path === "runtime/runtime.js"
      ? { ...inventory.get(path), mediaType: "text/plain" } : null,
    /Content-Type/,
    "resource-fetch",
  );
  await rejected(
    "JavaScript alias integrity",
    (path) => path === "runtime/runtime.js"
      ? { ...inventory.get(path), bytes: Buffer.alloc(compiled.outputFiles[0].contents.length) } : null,
    /integrity mismatch/,
    "integrity",
  );
  await rejected(
    "JavaScript alias is not Wasm MIME",
    (path) => path === "runtime/runtime.wasm"
      ? { ...inventory.get(path), mediaType: "application/javascript" } : null,
    /Content-Type/,
    "resource-fetch",
  );
  await rejected(
    "Wasm integrity",
    (path) =>
      path === "runtime/runtime.wasm"
        ? { ...inventory.get(path), bytes: Buffer.alloc(wasm.length) }
        : null,
    /integrity mismatch/,
    "integrity",
  );
  await rejected(
    "Wasm MIME",
    (path) =>
      path === "runtime/runtime.wasm"
        ? { ...inventory.get(path), mediaType: "text/html" }
        : null,
    /Content-Type/,
    "resource-fetch",
  );
  const canonicalDescriptor = Buffer.from(encodeDescriptor(program.descriptor)).toString("utf8");
  const duplicate = programItem(program.descriptor,
    Buffer.from(`{"logicalId":"duplicate",${canonicalDescriptor.slice(1)}`));
  await rejected(
    "duplicate pack descriptor key",
    (path) => path === "program.virres" ? duplicate : null,
    /duplicate JSON key/,
    "integrity",
  );
  const missingMember = await changed(
    (d) => (d.files = d.files.filter((f) => f.path !== "root.irpkg")),
  );
  await rejected(
    "undeclared member",
    (path) => (path === "program.virres" ? missingMember : null),
    /outside verified inventory/,
    "program-validation",
  );
  const nested = programItem(program.descriptor, Buffer.from("[".repeat(17) + "0" + "]".repeat(17)));
  await rejected(
    "nested pack descriptor JSON",
    (path) => path === "program.virres" ? nested : null,
    /nesting limit/,
    "integrity",
  );
  await rejected(
    "redirect",
    (path) =>
      path === "program.virres"
        ? {
            bytes: Buffer.alloc(0),
            mediaType: "application/json",
            status: 302,
            headers: { location: "/elsewhere" },
          }
        : null,
    /fetch/i,
    "program-pack",
  );
  assert.equal(requests.includes("/elsewhere"), false);
  const strict = await evaluate(cdp, `(async () => {
    const expectation = {'Vir.Resources.Test.prettyScore':
      {args: [], result: {native: {type: {tag: 'string'}}, value: {tag: 'string'}}, effect: 'pure'}};
    let phase;
    try { await openResourceProgram({expectedExports: expectation}); }
    catch (error) { phase = error.phase; }
    const controller = new AbortController(); controller.abort('preabort');
    let abort;
    try { await openResourceProgram({signal: controller.signal}); }
    catch (error) { abort = {name: error.name, cause: error.cause}; }
    return {phase, abort, instances: resourceInstances};
  })()`);
  assert.deepEqual(strict, {phase: "program-validation", abort: {name: "AbortError", cause: "preabort"}, instances: 0});
  outcomes.push("strict actual-ABI mismatch and preabort: zero Wasm creations PASS");
  assert.ok(requests.every(path => !path.endsWith("/vir-infoview-widget.js")),
    "ordinary program acquisition must not fetch the widget role");
  outcomes.push("widget role in runtime inventory: no browser payload requests PASS");
  await writeFile(
    join(output, "acceptance.json"),
    JSON.stringify({ outcomes, requests, ownedWorker }, null, 2),
  );
  console.log(`resource browser: ${outcomes.length} checks passed; ${output}`);
} finally {
  cdp?.close();
  await chromium?.close();
  await new Promise((r) => server.close(r));
  console.log(`resource browser evidence retained: ${output}`);
}
