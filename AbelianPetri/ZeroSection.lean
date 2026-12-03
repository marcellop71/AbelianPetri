/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.CurveQuotientZero

/-!
# The zero section

A curve of `|L|` is the zero scheme of a *nonzero* section. The zero section cuts out all of
`X`, which is smooth (`smooth_curveOf_zero`) but not a curve (`ne_zero_of_isCurve`). So part 1
of `MainTheorem` and `Adjunction` quantify over `t ≠ 0`: without that hypothesis both are false
on every abelian surface (`not_isSmoothCurveOfGenus_zero`), and every reduction to the named
statements was vacuous. Corrected on 2026-12-03.
-/

open AlgebraicGeometry CategoryTheory

namespace AbelianPetri

variable (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]

/-- **The zero section's "curve" is smooth**: it is all of `X`. -/
theorem smooth_curveOf_zero (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] :
    Smooth (curveOf X L 0) := by
  have h0 : Stacks.RegularSectionSequence.zeroScheme X.left L 0 = ⊥ :=
    @AlgebraicGeometry.zeroScheme_zero X.left L
      ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).1 ‹_›)
  have key : ∀ I : X.left.IdealSheafData, I = ⊥ → Smooth (I.subschemeι ≫ X.hom) := by
    rintro I rfl
    have := smooth_hom X
    infer_instance
  exact key _ h0

/-- **Why `t ≠ 0` is in the statement.** Without it, part 1 of the theorem and `Adjunction`
would claim that `C_0 = X` is a curve: false on every abelian surface. -/
theorem not_isSmoothCurveOfGenus_zero (hdim : topologicalKrullDim X.left = 2)
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] (g : ℕ) :
    Smooth (curveOf X L 0) ∧ ¬ IsSmoothCurveOfGenus X L 0 g := by
  refine ⟨smooth_curveOf_zero X L, fun ⟨⟨_, _, hc, _⟩, _⟩ => ?_⟩
  exact ne_zero_of_isCurve X L hdim 0 rfl

end AbelianPetri
