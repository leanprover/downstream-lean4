module

public import Vir.Runtime
public meta import Vir.Attributes

public section

namespace MonoClock

@[vir_export] def nanos (_ : Unit) : Lean.Vir.RuntimeM Nat := by
  unfold Lean.Vir.RuntimeM
  exact liftM IO.monoNanosNow

@[vir_export] def millis (_ : Unit) : IO Nat := liftM IO.monoMsNow

end MonoClock
