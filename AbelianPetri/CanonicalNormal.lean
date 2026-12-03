/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.NormalSections
import MMP.AlgebraicGeometry.Divisor.Canonical.SmoothAdjunction
import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.DualizingSheafSmoothCurve
import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.DualizingSheafDuality
import StacksFrontier.AlgebraicGeometry.Variety.Curve.SmoothRelativeDimension
import StacksFrontier.AlgebraicGeometry.CurveDegreeDeterminant

/-!
# The normal bundle of `C ⊂ X` is the dualizing sheaf

`i^*L ≅ ω_C` on every smooth `C = V(t)` (`normalIsCanonical`): `L ≅ Ω²_X ⊗ L` (`K_X` trivial,
`canonical_iso_unit`), adjunction `i^*(Ω²_X ⊗ L) ≅ Ω¹_C` (MMP), and `Ω_C ≅ ω_C` on a smooth
curve (Stacks). So the isomorphism `α` that `Pareschi18Normal` asks for exists.
-/


open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

namespace AbelianPetri
namespace InfBN

variable (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- **Adjunction on `C_t ⊂ X`**: `N_C = i^*L ≅ ω_C` for every smooth `C_t`. -/
theorem normalIsCanonical (hdim : topologicalKrullDim X.left = 2) : NormalIsCanonical X L := by
  intro t _ _ _ _
  have ht : t ≠ 0 := ne_zero_of_isCurve X L hdim t
  have := smoothOfRelativeDimension_two X hdim
  have hsm : Smooth ((Stacks.Divisors.zeroScheme X.left L t).subschemeι ≫ X.hom) :=
    inferInstanceAs (Smooth (curveOf X L t))
  -- MMP adjunction: `i^*(Ω²_X ⊗ L) ≅ Ω¹_C`
  obtain ⟨e₁⟩ := MMP.Mori.nonempty_pullback_canonical_twist_iso_zeroScheme (n := 1) X.hom L t ht
  -- `Ω²_X ≅ 𝒪_X`
  obtain ⟨e₂⟩ := canonical_iso_unit X hdim
  -- `Ω¹_C ≅ ω_C`
  have := smoothOfRelativeDimension_one_of_isCurve ℂ (curveOf X L t)
  obtain ⟨e₃⟩ := Stacks.Duality.nonempty_dualizingSheafOverField_iso_relativeDifferentials
    (curveOf X L t)
  have hω := Stacks.Duality.dualizingSheafOverField_eq_relativeDualizingModule (curveOf X L t)
    (IsCurve.topologicalKrullDim_eq_one (f := curveOf X L t))
  refine ⟨?_⟩
  refine (Scheme.Modules.pullback (curveι L t)).mapIso ((λ_ L).symm ≪≫ whiskerRightIso e₂.symm L) ≪≫
    e₁ ≪≫ Scheme.Modules.exteriorPowerOneIsoSelf _ ≪≫ e₃.symm ≪≫ eqToIso ?_
  exact hω

end InfBN
end AbelianPetri
