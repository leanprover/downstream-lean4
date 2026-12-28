module

public import Illuminate.Diagram.Basic
public import Illuminate.Diagram.Compile
public import Illuminate.Backend.SVG
import Illuminate.Geometry.Matrix

/-!
Deterministic pure-Lean diagram scenes over unmodified upstream
`leanprover/illuminate` (`81c656a1af8a`). Shared identically by the native
oracle and VIR/FIR entry wrappers.
-/

public section

namespace VirSliceIlluminate

open Illuminate

private def badgeScene (count : Nat) : Diagram SVG :=
  let box : Diagram SVG :=
    Diagram.roundedRect 140.0 48.0 8.0
      (.solid { color := { r := 41, g := 92, b := 173, a := 1.0 } })
      { color := { r := 20, g := 46, b := 92, a := 1.0 }, width := 2.0 }
  let label : Diagram SVG :=
    Diagram.text s!"VIR & FIR <{count}>"
      { fontSize := 14.0, color := { r := 255, g := 255, b := 255, a := 1.0 } }
  .compose box label

private def gridScene (count : Nat) : Diagram SVG := Id.run do
  let cols : Nat := 4
  let mut acc : Diagram SVG := .empty
  for i in [:count] do
    let colNat := i % cols
    let col := colNat.toFloat
    let row := (i / cols).toFloat
    let x := col * 64.0
    let y := -(row * 44.0)
    let rChan : UInt8 := (50 + 15 * colNat).toUInt8
    let tile : Diagram SVG :=
      Diagram.roundedRect 48.0 28.0 5.0
        (.solid { color := { r := rChan, g := 115, b := 191, a := 0.9 } })
        { color := { r := 26, g := 51, b := 89, a := 1.0 }, width := 1.5 }
    let txt : Diagram SVG :=
      Diagram.text s!"n{i}" { fontSize := 11.0, color := { r := 255, g := 255, b := 255, a := 1.0 } }
    let node := Diagram.transform (Matrix.translate x y) (.compose tile txt)
    acc := .compose acc node
    if i > 0 then
      let prevCol := ((i - 1) % cols).toFloat
      let prevRow := ((i - 1) / cols).toFloat
      let edge : Diagram SVG :=
        Diagram.line ⟨prevCol * 64.0, -(prevRow * 44.0)⟩ ⟨x, y⟩
          { color := { r := 77, g := 77, b := 77, a := 0.6 }, width := 1.0 }
      acc := .compose acc edge
  return acc

private def ringScene (count : Nat) : Diagram SVG := Id.run do
  let n := if count == 0 then 1 else count
  let radius : Float := 120.0
  let step : Float := 6.283185307179586 / n.toFloat
  let mut acc : Diagram SVG := .empty
  for i in [:n] do
    let angle := i.toFloat * step
    let x := radius * Float.cos angle
    let y := radius * Float.sin angle
    let rect : Diagram SVG :=
      Diagram.rect 18.0 10.0
        (.solid { color := { r := 217, g := 89, b := 56, a := 0.85 } })
        { color := { r := 89, g := 31, b := 20, a := 1.0 }, width := 1.0 }
    let placed := Diagram.transform (Matrix.translate x y) rect
    let spoke : Diagram SVG :=
      Diagram.line ⟨0.0, 0.0⟩ ⟨x, y⟩
        { color := { r := 102, g := 102, b := 115, a := 0.5 }, width := 0.8 }
    acc := .compose (.compose acc spoke) placed
  return acc

def buildScene (sceneId count : Nat) : Diagram SVG :=
  match sceneId with
  | 0 => badgeScene count
  | 1 => gridScene count
  | _ => ringScene count

def renderSceneSvg (sceneId count : Nat) : String :=
  Diagram.renderDiagram (buildScene sceneId count) 4.0

end VirSliceIlluminate
