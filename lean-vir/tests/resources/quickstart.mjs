// Execute the authored tutorial, not a reconstructed greeting fixture.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { cpSync, mkdirSync, mkdtempSync, readdirSync, readFileSync, writeFileSync } from "node:fs";
import { basename, join } from "node:path";
import { fileURLToPath } from "node:url";
import { decodeResourcePack } from "../../web/src/resources/descriptor.js";
import { replaceFixture } from "./fixture-edit.mjs";
import { launchChromium, openChromiumPage, navigate, evaluate, serveDist } from "../browser/harness.mjs";
import { waitForBrowserState } from "../browser/page-actions.mjs";

const root = fileURLToPath(new URL("../../", import.meta.url));
const browser = process.argv.includes("--browser");
mkdirSync(join(root, "build"), { recursive: true });
const evidence = mkdtempSync(join(root, "build/quickstart-"));
console.log(`quickstart evidence: ${evidence}`);
const app = join(evidence, "application");
cpSync(join(root, "examples/tutorials/quickstart"), app, {
  recursive: true,
  filter: path => ![".lake", "_site", "lake-manifest.json"].includes(basename(path)),
});
// Test the authored app with the candidate dependency and toolchain.
cpSync(join(root, "lean-toolchain"), join(app, "lean-toolchain"));
const lakefile = join(app, "lakefile.lean");
const lakefileSource = readFileSync(lakefile, "utf8");
const dependency = lakefileSource.match(/^require lean_vir from git .+ @\n  "[^"\n]+"$/m);
assert.ok(dependency, "authored quickstart must pin a published VIR revision");
writeFileSync(lakefile, replaceFixture(lakefileSource, dependency[0],
  `require lean_vir from ${JSON.stringify(root)}`));
const entry = join(app, "web/main.js");
const site = join(evidence, "site");
function publish(label) {
  const result = spawnSync("lake", ["exe", "publish", site], {
    cwd: app, encoding: "utf8", timeout: 240000,
  });
  const log = `${result.stdout ?? ""}${result.stderr ?? ""}`;
  writeFileSync(join(evidence, `${label}.log`), log);
  assert.ifError(result.error);
  assert.equal(result.status, 0, log);
  return log;
}
async function identities() {
  const config = JSON.parse(readFileSync(join(site, "app.json")));
  const runtime = JSON.parse(readFileSync(join(site, config.runtimeManifest)));
  const program = await decodeResourcePack(readFileSync(join(site, config.programPack)));
  assert.equal(program.descriptor.kind, "program");
  assert.equal(config.programPack.split("/").at(-1), `${program.contentId}.virres`);
  return [runtime.contentId, program.contentId];
}
publish("cold");
const initial = await identities();
const config = JSON.parse(readFileSync(join(site, "app.json"), "utf8"));
assert.deepEqual(readdirSync(site, { recursive: true }).filter(path => /\.(irpkg|virres)$/.test(path)),
  [config.programPack], "a fresh site must serve only the single program pack");
publish("warm");
assert.deepEqual(await identities(), initial);

const entrySource = readFileSync(entry, "utf8");
writeFileSync(entry, entrySource + "\n// Authored frontend edit.\n");
const frontendEdit = publish("frontend-edit");
assert.equal(readFileSync(join(site, "main.js"), "utf8"), readFileSync(entry, "utf8"),
  "ordinary build must refresh the embedded frontend");
assert.deepEqual(await identities(), initial);
assert.doesNotMatch(frontendEdit, /Built.*:virProgram/);

const program = join(app, "QuickstartApp/Program.lean");
const programSource = readFileSync(program, "utf8");
writeFileSync(program, replaceFixture(programSource, '"Hello, "', '"Hello again, "'));
publish("program-edit");
const edited = await identities();
assert.equal(edited[0], initial[0], "program edit must not change the runtime");
assert.notEqual(edited[1], initial[1]);

// VIR builds this tutorial too, but must not claim modules that an app adds below it.
mkdirSync(join(app, "QuickstartApp/Program"));
writeFileSync(join(app, "QuickstartApp/Program/Greeting.lean"),
  'module\npublic def QuickstartApp.Program.greeting : String := "Hello again, "\n');
writeFileSync(program, replaceFixture(programSource, '"Hello, "', "QuickstartApp.Program.greeting")
  .replace(/^module$/m, "module\npublic import QuickstartApp.Program.Greeting\n" +
    "meta import QuickstartApp.Program.Greeting -- for #eval"));
publish("added-module");
assert.equal((await identities())[0], initial[0]);

if (browser) {
  const prefix = "/nested/quickstart/";
  const server = await serveDist(site, prefix);
  let chromium;
  try {
    chromium = await launchChromium();
    const cdp = await openChromiumPage(chromium);
    await navigate(cdp, server.origin + prefix);
    const observed = await waitForBrowserState(cdp, `(() => {
      const text = document.getElementById("result")?.textContent ?? "";
      return { ready: text !== "" && text !== "Loading Lean…", value: text };
    })()`, { timeoutMessage: "authored tutorial did not finish", timeoutMs: 15000 });
    assert.equal(observed, "Hello again, world");
    async function checkFailure(folder, appConfig) {
      const broken = join(site, folder);
      mkdirSync(broken);
      for (const name of ["index.html", "main.js"]) cpSync(join(site, name), join(broken, name));
      writeFileSync(join(broken, "app.json"), JSON.stringify(appConfig));
      await navigate(cdp, server.origin + prefix + folder + "/index.html");
      const failure = await waitForBrowserState(cdp, `(() => {
        const text = document.getElementById("result")?.textContent ?? "";
        return { ready: text.startsWith("Lean failed:"), value: text };
      })()`, { timeoutMessage: "tutorial initialization failure was not reported", timeoutMs: 15000 });
      assert.equal(await evaluate(cdp, "document.querySelectorAll('button').length"), 0);
      return failure;
    }
    // First omit all assets, then let the runtime report a missing program.
    const missingRuntime = await checkFailure("missing-runtime", config);
    assert.ok(missingRuntime.includes(config.runtimeModule), missingRuntime);
    const missingPack = "missing-program.virres";
    const failure = await checkFailure("missing-pack", {
      runtimeModule: `../${config.runtimeModule}`,
      runtimeManifest: `../${config.runtimeManifest}`,
      programPack: missingPack,
    });
    assert.match(failure, /^Lean failed: .*program-pack/);
    assert.ok(failure.includes(`${missingPack}: HTTP 404`), failure);
    writeFileSync(join(evidence, "browser.log"), `${observed}\n${missingRuntime}\n${failure}\n`);
    cdp.close();
  } finally {
    try { await chromium?.close(); }
    finally { await server.close(); }
  }
}
writeFileSync(program, programSource);
writeFileSync(entry, entrySource);
publish("restored");
assert.deepEqual(await identities(), initial);
console.log(`authored quickstart: cold/warm, frontend/program edits${browser ? ", nested real-Wasm call and initialization failure" : ""} PASS`);
