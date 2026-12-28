/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/

module

public import Vir.Compiler.Interface.Model
public meta import Lean.ToExpr
meta import Lean.Elab.Deriving

public section

namespace Vir.Interface

open Lean

meta section

deriving instance ToExpr for FieldLayout
deriving instance ToExpr for InterfaceEffect
deriving instance ToExpr for ConstructorStorage
deriving instance ToExpr for FieldCheck
deriving instance ToExpr for JsKind
deriving instance ToExpr for InductiveField, InductiveConstructor, StructureField,
  StructureDescriptor, LibraryAdapterDescriptor, InterfaceArg, InterfaceType
deriving instance ToExpr for ExpectedSignature

end

end Vir.Interface
