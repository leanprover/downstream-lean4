module

public import Vir.Runtime

public section

abbrev AliasUserId := Nat
abbrev AliasNatArray := Array AliasUserId
abbrev AliasCallback := AliasUserId -> AliasUserId
abbrev AliasRuntime (α : Type) := Lean.Vir.RuntimeM α

def aliasArraySum (xs : AliasNatArray) : AliasUserId :=
  xs.foldl (fun acc n => acc + n) 0

def aliasCallbackApply (callback : AliasCallback) (n : AliasUserId) : AliasUserId :=
  callback n

def aliasRuntimeBump (n : AliasUserId) : AliasRuntime AliasUserId :=
  pure (n + 1)
