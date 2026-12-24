/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

// Public error classes. Each SDK copy and resource bundle has its own classes,
// so `name` is the part of this contract that holds across copies. Set it here:
// minified bundles rename classes.
function setErrorName(errorClass, name) {
  Object.defineProperty(errorClass.prototype, "name", {
    value: name, writable: true, configurable: true,
  });
}

/** Lean code raised an error that it did not catch. */
export class LeanError extends Error {}
setErrorName(LeanError, "LeanError");

/** An argument of a call does not fit its Lean type, so that function did not run. */
export class LeanArgumentError extends TypeError {
  constructor(message, argument, index, options) {
    super(message, options);
    this.argument = argument;
    this.index = index;
  }
}
setErrorName(LeanArgumentError, "LeanArgumentError");

/** Preparing a runtime, or loading or creating a program, failed. */
export class ProgramCreationError extends Error {
  constructor(message, { phase, context, cause, name }) {
    super(message, { cause });
    // Cancellation and deadlines keep the names that web APIs use.
    if (name !== undefined) this.name = name;
    this.phase = phase;
    this.context = Object.freeze({ ...context });
  }
}
setErrorName(ProgramCreationError, "ProgramCreationError");
