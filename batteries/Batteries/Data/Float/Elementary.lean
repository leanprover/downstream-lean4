/-
 Copyright (c) 2026 François G. Dorais. All rights reserved.
 Released under Apache 2.0 license as described in the file LICENSE.
 Authors: François G. Dorais
-/
module

public import Batteries.Data.Float.ErrorFree
public import Batteries.Data.Float.Scale

/-!
# Elementary functions for `Float` and `Float32` missing from core

* `hypot x y`, `sqrt (x * x + y * y)` without undue overflow or underflow, as in IEEE 754-2019
  §9.2 and C. It uses only arithmetic with a logical model.
* `expm1 x = exp x - 1`, accurate also for small `x`. It is computed from core's `exp` and `log`,
  which are opaque external functions.

## References

* [IEEE754] *IEEE Standard for Floating-Point Arithmetic*, IEEE Std 754-2019.
* [Borges2020] C. F. Borges, *Algorithm 1014: An Improved Algorithm for `hypot(x, y)`*, ACM
  Transactions on Mathematical Software 47 (2020), no. 1, Article 9, doi:10.1145/3428446.
* [Higham2002] N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., SIAM,
  2002.
-/

namespace Float

/--
`sqrt (a * a + b * b)` for `a ≥ b ≥ 0` in a range where the squares neither overflow nor
underflow, with the fused multiply-add correction step of [Borges2020], which makes the result
correctly rounded in almost all cases.
-/
@[expose] public def hypotCore (a b : Float) : Float :=
  let h := sqrt (fma a a (b * b))
  let x := fma (-b) b (h * h - a * a) + mulErr h h - mulErr a a
  h - x / (2 * h)

end Float

namespace Float32

@[inherit_doc Float.hypotCore, expose] public def hypotCore (a b : Float32) : Float32 :=
  let h := sqrt (fma a a (b * b))
  let x := fma (-b) b (h * h - a * a) + mulErr h h - mulErr a a
  h - x / (2 * h)

end Float32
