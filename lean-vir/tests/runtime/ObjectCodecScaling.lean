module

public meta import Vir.Attributes

public section

namespace ObjectCodecScaling

inductive RpcJson where
  | null
  | bool (value : Bool)
  | number (mantissa : Int) (exponent : Nat)
  | string (value : String)
  | array (items : Array RpcJson)
  | object (keys : Array String) (values : Array RpcJson)

inductive Document where
  | text (value : String)
  | heading (title : String) (level : Nat) (children : Array Document)
  | group (items : Array Document)

@[vir_export] def rpcWidth : RpcJson → Nat
  | .array items => items.size
  | _ => 0

@[vir_export] def documentWidth : Document → Nat
  | .group items => items.size
  | _ => 0

@[vir_export] def rpcIdentity (input : RpcJson) : RpcJson := input

@[vir_export] def documentIdentity (input : Document) : Document := input

end ObjectCodecScaling
