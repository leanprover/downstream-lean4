module

public import Vir.React

public section

inductive IndexedPair : Nat → Type where
  | mk (left : Nat) (right : Nat) : IndexedPair 0

def indexedPairIdentity (box : IndexedPair 0) : IndexedPair 0 := box
def implicitBump {offset : Nat} (n : Nat) : Nat := n + offset
def polymorphicJsIdentity {α : Type} (value : Lean.Vir.Js α) : Lean.Vir.Js α := value
def wrappedElementIdentity (element : Lean.Vir.Js Lean.Vir.Browser.Element) : Lean.Vir.Js Lean.Vir.Browser.Element := element
def wrappedReactRootIdentity (root : Lean.Vir.Js Lean.Vir.React.Root) : Lean.Vir.Js Lean.Vir.React.Root := root
def wrappedReactRefIdentity
    (ref : Lean.Vir.Js (Lean.Vir.React.Ref (Lean.Vir.Js Nat))) :
    Lean.Vir.Js (Lean.Vir.React.Ref (Lean.Vir.Js Nat)) := ref
def wrappedPropsWithDataIdentity
    (props : Lean.Vir.Js (Lean.Vir.React.Props.WithData Nat)) :
    Lean.Vir.Js (Lean.Vir.React.Props.WithData Nat) := props
