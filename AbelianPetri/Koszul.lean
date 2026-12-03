/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.LengthBound
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.DivisorIntersectionProper
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.PositivityDivisor
import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionCorrespondence
import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionIntegral
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeRegular

/-!
# `KoszulIdentity` reduced to a cut on a curve

`L·L = (L · C₁)` with `C₁ = Z(s₁)` ([Stacks 0BEU] on `X`), so `KoszulIdentity` reduces to the
curve statement `CurveCut`: `(L · C₁) = χ(𝒪_{C₁ ∩ C₂})`.
-/

open AlgebraicGeometry CategoryTheory Opposite Topology

namespace AbelianPetri.Koszul

open LengthBoundProof BasePointsClosedProof

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]

/-- `Z(s)` is an effective Cartier divisor for `s ≠ 0`. -/
theorem isEffectiveCartierDivisor_zeroScheme (s : Γ(L, ⊤)) (hs : s ≠ 0) :
    Stacks.Divisors.IsEffectiveCartierDivisor (zeroScheme X.left L s) := by
  have hev := Stacks.SheafOfModules.sectionsOfTop_eval_top L s
  have hreg := isRegularSection_of_eval_top_ne_zero L (Stacks.SheafOfModules.sectionsOfTop L s)
    (by rw [hev]; exact hs)
  have := (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X.left L _).2 hreg
  rwa [hev] at this

/-- `𝒪_X(Z(s)) ≅ L` for `s ≠ 0`. -/
theorem nonempty_iso_zeroScheme (s : Γ(L, ⊤)) (hs : s ≠ 0) :
    Nonempty ((Scheme.Modules.pullback (𝟙 X.left)).obj L ≅
      Stacks.Divisors.invertibleSheaf (zeroScheme X.left L s)) := by
  have hev := Stacks.SheafOfModules.sectionsOfTop_eval_top L s
  have hreg := isRegularSection_of_eval_top_ne_zero L (Stacks.SheafOfModules.sectionsOfTop L s)
    (by rw [hev]; exact hs)
  obtain ⟨e, -⟩ := (existsUnique_invertibleSheafIso_zeroScheme X.left L _ hreg).exists
  rw [hev] at e
  exact ⟨(Scheme.Modules.pullbackId X.left).app L ≪≫ e.symm⟩

/-- **`L · L = (L · C₁)`**, [Stacks 0BEU] with `C₁ = Z(s₁)`. -/
theorem selfIntersection_eq_curve (hd : topologicalKrullDim X.left ≤ ((2 : ℕ) : WithBot ℕ∞))
    (s : Γ(L, ⊤)) (hs : s ≠ 0) :
    haveI := isEffectiveCartierDivisor_zeroScheme L s hs
    intersectionNumber ℂ X.hom (𝟙 X.left) 2 hd ![L, L] =
      intersectionNumber ℂ X.hom ((zeroScheme X.left L s).subschemeι ≫ 𝟙 X.left) 1
        (topologicalKrullDim_subscheme_le_of_isEffectiveCartierDivisor_of_isProper ℂ X.hom
          (𝟙 X.left) 1 hd (zeroScheme X.left L s)) (fun t : Fin 1 => ![L, L] t.succ) := by
  haveI := isEffectiveCartierDivisor_zeroScheme L s hs
  exact intersectionNumber_eq_of_isEffectiveCartierDivisor' ℂ X.hom (𝟙 X.left) 1 hd ![L, L]
    (zeroScheme X.left L s) (nonempty_iso_zeroScheme L s hs).some

/-- **The curve cut (open).** On `C₁ = Z(s₁)`, `(L|_{C₁} · C₁) = χ(𝒪_{C₁ ∩ C₂})`. This is
[Stacks 0BEU] once more, on `C₁` with the divisor `Z(s₂|_{C₁})`, whose two inputs are open:
(R) `s₂|_{C₁}` is a regular section of `L|_{C₁}` (at `x ∈ C₁ ∩ C₂`, `f₂` is a nonzerodivisor
mod `f₁` in `𝒪_{X,x}`: a UFD since regular, and `f₁, f₂` share no prime factor since the
intersection is zero-dimensional), and (I) the composite `Z(s₂|_{C₁}) → C₁ → X` is the closed
subscheme `C₁ ∩ C₂ = meet`, so their `χ(𝒪)` agree. -/
def CurveCut (hd : topologicalKrullDim X.left ≤ ((2 : ℕ) : WithBot ℕ∞)) : Prop :=
  ∀ (s₁ s₂ : Γ(L, ⊤)) (hs₁ : s₁ ≠ 0), s₂ ≠ 0 →
    (∀ x ∈ ((meet L s₁ s₂).support : Set X.left), IsClosed ({x} : Set X.left)) →
    haveI := isEffectiveCartierDivisor_zeroScheme L s₁ hs₁
    intersectionNumber ℂ X.hom ((zeroScheme X.left L s₁).subschemeι ≫ 𝟙 X.left) 1
        (topologicalKrullDim_subscheme_le_of_isEffectiveCartierDivisor_of_isProper ℂ X.hom
          (𝟙 X.left) 1 hd (zeroScheme X.left L s₁)) (fun t : Fin 1 => ![L, L] t.succ) =
      chi X (structSheaf (meet L s₁ s₂))

/-- **`KoszulIdentity` from the curve cut.** -/
theorem koszulIdentity_of (hd : topologicalKrullDim X.left ≤ ((2 : ℕ) : WithBot ℕ∞))
    (h : CurveCut L hd) : KoszulIdentity L hd := by
  intro s₁ s₂ hs₁ hs₂ hcl
  rw [selfIntersection_eq_curve L hd s₁ hs₁]
  exact (h s₁ s₂ hs₁ hs₂ hcl).symm

end AbelianPetri.Koszul
