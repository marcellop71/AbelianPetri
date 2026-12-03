/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.TrivialSemistable
import StacksFrontier.AlgebraicGeometry.TensorEulerZeroDim.Basic

/-!
# The quotient of a sheaf on the curve by a nonzero subsheaf

`CurveQuotientDegree` (for a nonzero coherent `Q ⊆ i_* A`, `c₁(i_* A / Q) · H = 0`) derived
(`curveQuotientDegree_of`) from one statement about supports:

* `CurveQuotientZeroDim`: `i_* A / Q` has support of dimension at most `0`. (`A` is invertible
  on the integral curve `C`, so `Q` and `i_* A` agree at the generic point of `C`; the quotient
  lives on a proper closed subset of `C`, a finite set of points.)

Proved here: a coherent sheaf `F` of rank `0` with zero-dimensional support has `c₁ · H = 0`
(`degH_eq_zero_of_supp`): `χ(L ⊗ F) = χ(F)` by Stacks 0AYT (5)
(`exists_eulerCharacteristic_tensorSheaf_eq_mul_of_isInvertible`). The quotient has rank `0`
because `i_* A` has (`PushedRankZero`) and rank is additive.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Zeta

namespace AbelianPetri

/-- `i_* A / Q` has zero-dimensional support for a nonzero coherent `Q ⊆ i_* A`. -/
def CurveQuotientZeroDim (X : Over (Spec (.of ℂ))) [IsIntegral X.left] (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)]
    [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (Q : X.left.Modules) (ι : Q ⟶ pushedLineBundle L t D), Mono ι → Q.IsCoherent →
    ¬ IsZero Q → topologicalKrullDim (SheafOfModules.supp (cokernel ι)) ≤ 0

variable {X : Over (Spec (.of ℂ))} [IsIntegral X.left] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- **A coherent sheaf of rank `0` with zero-dimensional support has `c₁ · H = 0`.** -/
theorem degH_eq_zero_of_supp [IsProper X.hom] {F : X.left.Modules} (hF : F.IsCoherent)
    (hr : rk X F = 0) (hdim : topologicalKrullDim (SheafOfModules.supp F) ≤ 0) :
    degH X L F = 0 := by
  have hA : AlgebraicGeometry.SheafOfModules.IsInvertible X.left.presheaf
      X.left.ringCatSheaf.2 L := inferInstance
  obtain ⟨hT, h⟩ := @exists_eulerCharacteristic_tensorSheaf_eq_mul_of_isInvertible ℂ _ X.left
    X.hom _ L F hA hF hdim
  have h' : chi X (Scheme.Modules.tensorProductModule X.left L F) = chi X F := by
    rw [one_mul] at h; exact h
  unfold degH
  rw [h', hr]
  simp

/-- **`CurveQuotientDegree`** from `PushedRankZero` and `CurveQuotientZeroDim`. -/
theorem curveQuotientDegree_of [IsProper X.hom] [IsLocallyNoetherian X.left]
    (hR : PushedRankZero X L) (hZ : CurveQuotientZeroDim X L) : CurveQuotientDegree X L := by
  intro t _ _ _ _ D Q ι hι hQc hQnz
  have hM := pushedCoherent X L t D
  let S : ShortComplex X.left.Modules := ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel ι }
  have hC : (cokernel ι).IsCoherent := @SheafOfModules.cokernel_isCoherent _ _ _ _ _ hQc hM ι
  have hrk := rankAdditive X S hS hQc hM hC
  change rk X (pushedLineBundle L t D) = rk X Q + rk X (cokernel ι) at hrk
  have h0 := hR t D
  exact degH_eq_zero_of_supp L hC (by omega) (hZ t D Q ι hι hQc hQnz)

/-- `SurfaceBackground26` with `CurveQuotientDegree` replaced by `CurveQuotientZeroDim`. -/
def SurfaceBackground27 (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ) : Prop :=
  Adjunction X L n ∧ chi X L = n ∧ DegreeDivisible X L ∧ BogomolovSemistable X L ∧
    LMConstruction X L n ∧ FlatInTrivial X L ∧
    ChiStructureZero X ∧ PushedDegree X L ∧ CurveQuotientZeroDim X L ∧
    TorsionDegreeNonneg X L ∧ LMStableE X L n ∧ ElementaryKernel X L n ∧ ImageOnCurve X L ∧
    MukaiKernelHomogeneous X L ∧ CanonicalMap X L ∧ Prop314 X L ∧ ExtensionStable X L ∧
    Prop315 X L ∧ StableIsSimple X L ∧ HomCount X L ∧ InfinitesimalCriterion X L n

/-- **The thesis's theorem from the named statements**, with `CurveQuotientDegree` reduced to
a statement about supports. -/
theorem mainTheorem_of_27
    (hX : ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
      topologicalKrullDim X.left = 2 →
      ∀ (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L],
      Scheme.Modules.IsAmple X.left L →
      ∀ n : ℕ, 2 ≤ n → Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n →
      (∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) →
      SurfaceBackground27 X L n) :
    MainTheorem :=
  mainTheorem_of_26 fun X _ _ hdim L _ hamp n hn hh0 hNS => by
    obtain ⟨hAdj, hχ, hdiv, hBog, hcon, hF, hO, hPD, hZ, hD, hE, hKer, hImg, hM,
      hcan, h314, hext, h315, hsimple, hcount, h1⟩ := hX X hdim L hamp n hn hh0 hNS
    have : IsProper X.hom := inferInstance
    have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
    exact ⟨hAdj, hχ, hdiv, hBog, hcon, hF, hO, hPD,
      curveQuotientDegree_of L (pushedRankZero_of L hdim) hZ, hD, hE, hKer, hImg, hM, hcan,
      h314, hext, h315, hsimple, hcount, h1⟩

end AbelianPetri
