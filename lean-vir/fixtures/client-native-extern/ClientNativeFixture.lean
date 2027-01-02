module

public import Vir

public section

namespace ClientNativeFixture

@[extern "vir_client_native_constant"]
opaque unsupportedConstant : UInt32

@[extern "vir_client_native_increment"]
def increment (value : UInt32) : UInt32 := value + 1

-- A leading proof shifts the boxed value argument but disappears from the C call.
@[extern "vir_client_native_increment"]
def incrementWithProof (_ : True) (value : UInt32) : UInt32 := value + 1

@[extern "vir_client_native_quoted_dot"]
def «quoted.dot» (value : UInt32) : UInt32 := value + 10

@[extern "vir_client_native_quoted_numeral"]
def «1» (value : UInt32) : UInt32 := value + 20

-- The compiler escapes the separator before the boxed suffix for this name.
@[extern "vir_client_native_ending"]
def ending_ (value : UInt32) : UInt32 := value + 40

@[extern "vir_client_native_cafe"]
def café (value : UInt32) : UInt32 := value + 30

@[extern "vir_client_native_increment"]
def incompatibleIncrement (value extra : UInt32) : UInt32 := value + extra

-- These externs all have the same object-shaped result at the IR level.
abbrev AppM := Lean.Vir.RuntimeM

@[extern "vir_client_native_action"]
def runtimeAction (n : UInt32) : AppM UInt32 := pure n

@[extern "vir_client_native_action"]
def domAction (n : UInt32) : Lean.Vir.Browser.DomM UInt32 := pure n

@[extern "vir_client_native_action"]
def reactAction (n : UInt32) : Lean.Vir.React.ReactM UInt32 := pure n

@[extern "vir_client_native_action"]
def ioAction (n : UInt32) : IO UInt32 := pure n

vir_extern_fallback ClientNativeFixture.increment
vir_extern_fallback ClientNativeFixture.incrementWithProof
vir_extern_fallback ClientNativeFixture.«quoted.dot»
vir_extern_fallback ClientNativeFixture.«1»
vir_extern_fallback ClientNativeFixture.ending_
vir_extern_fallback ClientNativeFixture.café

@[vir_export]
def exportedIncrement (value : UInt32) : UInt32 := increment value

@[vir_export]
def exportedIncrementWithProof (value : UInt32) : UInt32 := incrementWithProof trivial value

@[vir_export]
def exportedQuotedDot (value : UInt32) : UInt32 := «quoted.dot» value

@[vir_export]
def exportedQuotedNumeral (value : UInt32) : UInt32 := «1» value

@[vir_export]
def exportedCafe (value : UInt32) : UInt32 := café value

@[vir_export]
def exportedEnding (value : UInt32) : UInt32 := ending_ value

end ClientNativeFixture
