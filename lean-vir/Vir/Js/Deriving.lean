/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Vir.Js.Types
meta import Vir.Compiler.Interface.JsonSafeDecoder
meta import Vir.Compiler.Interface.JsonSafeDeriving

meta initialize
  Lean.Elab.registerDerivingHandler ``Lean.Vir.Js.FromJsonSafe <|
    Vir.Interface.JsonSafeDeriving.deriveClosed ``Lean.Vir.Js.FromJsonSafe
      Vir.Interface.JsonSafeDecoder.generateInstance
