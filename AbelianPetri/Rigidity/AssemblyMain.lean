/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Rigidity.AssemblyCentre
import AbelianPetri.Rigidity.AssemblyAction
import AbelianPetri.Rigidity.AssemblyContract

/-!
# Rigidity (R) from four named statements

The assembly of `CountSplit.Rigidity X L n`: the special dual curves on an abelian surface are
countably many (paper, Theorem `thm:T2`), by the argument with regular `1`-forms over a countable
field of definition (Theorem A: `no_generic_datum`).

## What is proved

* `rigidity_of_formsDescend`: (R) from (D) `FormsDescend`, (Z) `CountableZeroCurves`,
  (E) `DualCurveDetermined` and (G0). The hypotheses (C), (A), (N) of `rigidity_of` are
  `hasCentres`, `actsThroughX`, `notContracted`.
* `rigidity`: (R) on an abelian surface with `NS = ℤ[L]` from (F) `FormsInvariant`,
  (F) ⟹ (D), (Z) and (E); (G0) is `DualCurveInfinite.globalDualCurveInfinite`.

## What is not proved here

* (F) is `Rigidity.formsInvariant` (`AssemblyForms.lean`), (F) ⟹ (D) is
  `formsDescend_of_formsInvariant` (`SpreadCharts.lean`) and (Z) is `countableZeroCurves`
  (`ZeroCurves.lean`): all three are proved, in files that import this one.
* (E): a special dual curve is determined up to countably many choices by the point of `X`
  under its datum. It is not proved, and it is no longer needed: the count of
  `AssemblyCount.lean` is indexed by the generic point of the image of the incidence curve and
  not by the dual curve as a set, and the degree `g - 1` statement rests on
  `SplitThinPoint` alone (`FixedCurveCount.lean`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory TopologicalSpace

namespace AbelianPetri.Rigidity

open DegreeGMinusOne CountSplit

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L] {n : ℕ}

/-- **Rigidity (R) from (D), (Z), (E), (G0)**: the hypotheses (C), (A), (N) of `rigidity_of` are
proved. -/
theorem rigidity_of_formsDescend (hD : FormsDescend X L) (hZ : CountableZeroCurves X)
    (hE : DualCurveDetermined X L n) (hG0 : GlobalDualCurveInfinite X L n) : Rigidity X L n :=
  rigidity_of hD (hasCentres X) (actsThroughX X L) (notContracted X) hZ hE hG0

/-- **Rigidity (R) from (F), (F) ⟹ (D), (Z), (E)**, on an abelian surface with `NS = ℤ[L]`: the
special dual curves are countably many. -/
theorem rigidity (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (hF : FormsInvariant X L) (hS : FormsInvariant X L → FormsDescend X L)
    (hZ : CountableZeroCurves X) (hE : DualCurveDetermined X L n) : Rigidity X L n :=
  rigidity_of_formsDescend (hS hF) hZ hE
    (DualCurveInfinite.globalDualCurveInfinite L hdim hamp n hn hh0 hNS)

end AbelianPetri.Rigidity
