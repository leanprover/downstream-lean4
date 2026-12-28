/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import assert from "node:assert/strict";
import { evaluate } from "../browser/harness.mjs";

export async function checkLeanWorkers(cdp) {
  const leanWorkers = await evaluate(cdp, `(async () => {
    const { prepareProgramAssets } = await import('./runtime/runtime.js');
    const assets = await prepareProgramAssets({
      runtimeManifestUrl: new URL('runtime/bundle.json', location.href),
      programPackUrl: new URL('program.virres', location.href),
    });
    const program = await openResourceProgram();
    const call = (name, ...args) => program.call('Vir.Resources.Test.' + name, ...args);
    const workerUrl = new URL('mandelbrot-worker.js', location.href).href;
    const accepted = [], completed = [], detached = [], active = new Set();
    let generation = 0;
    function start(hold = false, large = false) {
      const worker = call('startPreparedMandelbrotWorker', workerUrl, assets.share(),
        ++generation, hold, large);
      active.add(worker);
      const capture = {};
      call('captureMessageData', worker, capture);
      worker.addEventListener('message', ({data}) => {
        if (data.kind === 'sent') detached.push(data.remaining);
        if (data.kind !== 'result') return;
        completed.push(data.jobId);
        if (data.jobId === generation) accepted.push(data.jobId);
      });
      return { worker, capture };
    }
    function receive(target, kind) {
      return new Promise((resolve, reject) => {
        const timeout = setTimeout(() => finish(reject, new Error('message timeout: ' + kind)), 15000);
        function finish(done, result) {
          clearTimeout(timeout);
          target.removeEventListener('message', onMessage);
          target.removeEventListener('error', fail);
          target.removeEventListener('messageerror', fail);
          done(result);
        }
        const fail = event => finish(reject, new Error(event.message || event.type));
        function onMessage({data}) {
          if (data.kind === 'error') finish(reject, new Error(data.message));
          else if (!kind || data.kind === kind) finish(resolve, data);
        }
        target.addEventListener('message', onMessage);
        target.addEventListener('error', fail);
        target.addEventListener('messageerror', fail);
      });
    }
    try {
      const old = start(true);
      await receive(old.worker, 'held');
      const current = start();
      const tile = await receive(current.worker, 'result');
      const typed = current.capture.last === tile;
      await receive(current.worker, 'sent');
      call('releaseTile', old.worker);
      await receive(old.worker, 'sent');

      const slow = start(false, true);
      await receive(slow.worker, 'started');
      const terminate = slow.worker.terminate.bind(slow.worker);
      let stopped = false;
      slow.worker.terminate = () => { stopped = true; terminate(); };
      call('stopWorker', slow.worker);
      if (stopped) active.delete(slow.worker);
      const fresh = start();
      const next = await receive(fresh.worker, 'result');
      await receive(fresh.worker, 'sent');

      const source = new Uint8Array([1, 3, 5, 7]).buffer;
      const channel = call('startPixelPortRoundTrip', source);
      try {
        const plain = await receive(channel.port2);
        const moved = await receive(channel.port2);
        const duplicateBuffer = new ArrayBuffer(8);
        let duplicateTransferError = false;
        try {
          call('postDuplicateTransfer', channel.port1, duplicateBuffer);
        } catch (error) {
          duplicateTransferError = error instanceof DOMException && error.name === 'DataCloneError';
        }
        return {
          accepted, completed, detached, stopped, typed,
          pixels: [...new Uint8Array(tile.pixels)],
          restarted: [...new Uint8Array(next.pixels)],
          plain, moved: [...new Uint8Array(moved.pixels)],
          portDetached: source.byteLength === 0,
          typedPort: channel.capture.last === moved,
          errorMessage: call('workerErrorMessage', new ErrorEvent('error', {message: 'tile failed'})),
          plainError: call('workerErrorMessage', new Event('error')),
          duplicateTransferError,
          duplicateBufferAttached: duplicateBuffer.byteLength === 8,
        };
      } finally {
        call('closePort', channel.port1);
        call('closePort', channel.port2);
      }
    } finally {
      for (const worker of active) call('stopWorker', worker);
      program.dispose();
    }
  })()`);
  // Independent escape-time reference for the 24 × 16 RGBA image.
  const expectedPixels = [];
  for (let y = 0; y < 16; y++) for (let x = 0; x < 24; x++) {
    const cx = x / 24 * 3.2 - 2.2, cy = y / 16 * 2.2 - 1.1;
    let real = 0, imaginary = 0, n = 0;
    while (n < 48 && real ** 2 + imaginary ** 2 <= 4) {
      [real, imaginary] = [real ** 2 - imaginary ** 2 + cx, 2 * real * imaginary + cy];
      n++;
    }
    const shade = Math.floor(n * 255 / 48);
    expectedPixels.push(shade, (shade * 2) & 255, 255 - shade, 255);
  }
  assert.deepEqual(leanWorkers, {
    accepted: [2, 4], completed: [2, 1, 4], detached: [0, 0, 0], stopped: true, typed: true,
    pixels: expectedPixels, restarted: expectedPixels, plain: "plain-message", moved: [1, 3, 5, 7],
    portDetached: true, typedPort: true,
    errorMessage: "tile failed", plainError: null,
    duplicateTransferError: true, duplicateBufferAttached: true,
  });
}
