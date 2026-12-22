module

public import Vir.Runtime
public meta import Vir.Attributes

public section

namespace MonoClock

-- Exercises the WASI monotonic clock behind Lean's own `IO` clock. `RuntimeM`
-- cannot run `IO`, so both exports are plain `IO`.
@[vir_export] def nanos (_ : Unit) : IO Nat := liftM IO.monoNanosNow

@[vir_export] def millis (_ : Unit) : IO Nat := liftM IO.monoMsNow

end MonoClock
