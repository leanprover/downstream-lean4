module

public import Vir.Runtime
public meta import Vir.Attributes

public section

namespace MonoClock

open Lean.Vir

-- Exercises the WASI monotonic clock behind Lean's own `IO` clock, which module
-- initializers can read. Exports cannot run `IO`, so this test casts the action:
-- both monads compile to the same calling convention, and a clock never fails.
@[noinline] unsafe def readClock (clock : IO Nat) : RuntimeM Nat := unsafeCast clock

@[vir_export] unsafe def nanos (_ : Unit) : RuntimeM Nat := readClock (liftM IO.monoNanosNow)

@[vir_export] unsafe def millis (_ : Unit) : RuntimeM Nat := readClock (liftM IO.monoMsNow)

end MonoClock
