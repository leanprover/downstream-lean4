/* Copyright (c) 2026 Lean FRO LLC. Released under Apache 2.0. */
import { check } from "../runtime/generation-gc-cases.js";

// The real Lean factory calls test.shell.capture. Exercise host reentry there,
// and the microtask window after the factory but before the next React commit.
export async function checkPublication({
  mountShell, states, transport, harness, boundaryErrors, allowRetirementDiagnostic,
  packageDescription, trapRuntime, tick, until,
}) {
  for (const outcome of ["trap", "remove", "hide", "suspend", "supersede", "candidate-trap", "accept"]) {
    for (const queued of [false, true]) {
      if (!queued && (outcome === "accept" || outcome === "candidate-trap")) continue;
      const shell = await mountShell({}, { activity: outcome === "hide", suspense: outcome === "suspend" });
      const errors = boundaryErrors.length;
      try {
        await shell.ready();
        const old = states.at(-1);
        const runtime = old.runtime.deref();
        const before = states.length;
        let candidateFailure;
        const interrupt = () => {
          if (outcome === "candidate-trap") {
            const replacement = states[before].runtime.deref();
            trapRuntime(replacement);
            candidateFailure = replacement.failure;
          }
          if (outcome === "trap") trapRuntime(runtime);
          if (outcome === "remove") shell.unmountNow();
          if (outcome === "hide" || outcome === "suspend") shell.hideNow();
          if (outcome === "supersede") shell.updateNow({ irPackage: packageDescription("newer") });
        };
        if (outcome === "trap") allowRetirementDiagnostic();
        harness.duringFactory = () => {
          harness.duringFactory = null;
          if (queued) queueMicrotask(interrupt);
          else interrupt();
        };
        transport.packageBase64 = transport.manifestPackageBase64;
        await shell.update({ irPackage: packageDescription("replacement") });
        await until(() => states[before]?.factoryCalls === 1, "replacement factory called");
        await tick();
        const candidate = states[before];
        if (outcome === "suspend") {
          check(shell.container.querySelector("[data-test-fallback]") && candidate.contexts.length === 0 &&
            candidate.disposed === 0, "Suspense holds the prepared candidate");
          await shell.update({});
          await until(() => shell.container.textContent.includes(candidate.label), "reveal publishes the held candidate");
        }
        check(boundaryErrors.length === errors, "replacement never escapes to the outer boundary");
        if (outcome === "accept" || outcome === "suspend") {
          check(candidate.contexts.length > 0 && candidate.disposed === 0 &&
            shell.container.textContent.includes(candidate.label), "healthy replacement rendered");
          continue;
        }
        check(candidate.contexts.length === 0 && candidate.disposed === 1,
          `${outcome} (${queued ? "queued" : "synchronous"}) releases the unpublished replacement once`);
        if (outcome === "trap") {
          check(old.disposed === 1 && shell.container.textContent.includes(runtime.failure.message) &&
            shell.container.textContent.includes("Reload the Infoview panel"), "original failure stays visible");
          await shell.update({ irPackage: packageDescription("recovery") });
        } else {
          check(old.disposed === 0, "interruption leaves the healthy generation usable");
          if (outcome === "candidate-trap") {
            check(old.cleanups === 0 && shell.container.textContent.includes(old.label) &&
              shell.container.textContent.includes(candidateFailure.message),
              "failure before publication keeps the last healthy widget and shows the error");
            await shell.update({ irPackage: packageDescription("retry-after-factory") });
          }
          if (outcome === "remove") {
            check(!shell.container.firstChild, "no UI after interrupted removal");
            continue;
          }
          if (outcome === "hide") await shell.update({});
        }
        await until(() => states.length === before + 2 &&
          shell.container.textContent.includes(states.at(-1).label), "only the current replacement renders");
        check(candidate.disposed === 1 && states.at(-1).factoryCalls === 1,
          "recovery neither reuses nor releases the rejected candidate again");
      } finally {
        harness.duringFactory = null;
        transport.packageBase64 = transport.basePackageBase64;
        await shell.unmount();
      }
    }
  }
}
