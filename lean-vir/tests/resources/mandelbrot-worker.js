/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/

import { createProgram } from "./runtime/runtime.js";

// One job per worker. Hold a completed tile to force stale delivery.
const release = Promise.withResolvers();
self.onmessage = async ({ data }) => {
  if (data === "release") return release.resolve();
  const { prepared, jobId, hold, large } = data;
  let program;
  try {
    program = await createProgram({ prepared });
    self.postMessage({ kind: "started", jobId });
    const pixels = program.call(large
      ? "Vir.Resources.Test.mandelbrotTileLarge"
      : "Vir.Resources.Test.mandelbrotTile");
    if (hold) {
      self.postMessage({ kind: "held", jobId });
      await release.promise;
    }
    self.postMessage({ kind: "result", jobId, pixels }, [pixels]);
    self.postMessage({ kind: "sent", jobId, remaining: pixels.byteLength });
  } catch (error) {
    self.postMessage({ kind: "error", jobId, message: String(error) });
  } finally {
    program?.dispose();
  }
};
