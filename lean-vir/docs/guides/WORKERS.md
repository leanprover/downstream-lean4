# Web Workers from Lean

`Vir.Browser.Workers` exposes native `Worker`, `MessageChannel`,
`MessagePort`, `MessageEvent`, and `ErrorEvent` handles and is re-exported by
`Vir.Browser`. Worker scripts remain ordinary browser scripts. VIR does not
add a worker scheduler or own application playback policy.

Workers use the browser's structured-clone rules. Pass native values in the
message, and supply a native transfer list when ownership should move. A
transfer detaches the sender's `ArrayBuffer`; it does not copy its bytes.
Converting a Lean `ByteArray` to a native buffer with
`Js.ArrayBuffer.ofBytes` makes one owned copy before the browser transfer.

A `TransferList` accepts any JavaScript value, so Lean does not check that a value
can be transferred. The browser does: `postMessage` throws a `TypeError` for a string
in the transfer list, and a `DataCloneError` DOMException for a port sent through
itself. Include a transferred buffer in the message, so that the receiver can read it
through `event.data`. Transferred ports are also available through `event.ports`.

```lean
import Vir.Browser

open Lean.Vir Lean.Vir.Browser
open scoped Lean.Vir.Js

def startTileWorker (url : Js.String) (pixels : ByteArray) : DomM Worker := do
  let buffer ← Js.ArrayBuffer.ofBytes pixels
  let payload ← Js.Object.empty
  payload.set (← js#"kind") (← js#"render")
  payload.set (← js#"pixels") buffer
  let transfer : TransferList ← js#[buffer]
  let worker ← Worker.createModule url
  try
    Worker.postMessage worker payload (transfer := transfer)
    return worker
  catch error =>
    Worker.terminate worker
    throw error

def stopTileWorker (worker : Worker) : DomM Unit :=
  Worker.terminate worker
```

The function creates the worker last and stops it if the message cannot be sent. The
caller owns the worker only after a successful start.

Use the native `addEventListener` API for worker events. The generated event
map gives `message` and `messageerror` callbacks a `MessageEvent`. Inside an
effect callback that receives a native `signal`, pass it to each listener so
the browser removes both registrations when that effect ends.

```lean
worker.addEventListener "message" (signal := signal) fun (event : MessageEvent) => do
  let data ← MessageEvent.getData event
  processMessage data

worker.addEventListener "messageerror" (signal := signal) fun (event : MessageEvent) =>
  reportUnclonableMessage event
```

The caller owns each worker and port. Aborting a listener's signal removes
the listener. Call `MessagePort.close port` to close a channel endpoint.
Call `Worker.terminate worker` for a hard stop. Termination discards pending
work and skips cleanup in that worker. Start a new worker to resume.

The native `error` event reports script loading and worker failures. Narrow
its event with `event.as? ErrorEvent` before calling `ErrorEvent.getMessage`.
On a `MessagePort`, call `MessagePort.start port` after registering listeners.

Give each render a generation or job ID and ignore results from older jobs.

## Sharing prepared work

- To send a prepared program, use `PreparedProgramAssets.share()` to create a
  one-shot `MessagePort`. Include the port in the message and transfer list.
  The worker calls `createProgram({ prepared: port })`. Create a fresh port
  from the same assets for each restart.
- To share only the compiled runtime, send a [`PreparedRuntime.share()`
  snapshot](../reference/RESOURCE_LIFETIME.md#share-verified-runtime-preparation-with-workers)
  in the message. The worker checks the expected runtime ID and supplies
  its own IR package set. Each program has independent state.

The browser resource test exercises a Lean-generated Mandelbrot RGBA tile
inside a worker, transfers the returned pixel buffer, filters an older job,
terminates a worker during a large computation, and restarts with a fresh
prepared handoff.
