/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Rigidity.AssemblyRigidity
import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-!
# Centres of valuation rings on a proper variety

## What is proved

`hasCentres`: hypothesis (C) `HasCentres X` of `AssemblyRigidity.lean` for `X` proper over `ℂ`.
For an integral `W`, a morphism `p : W ⟶ X` and a valuation ring `R` of `ℂ(W)` containing `ℂ`,
Mathlib's valuative criterion (`UniversallyClosed.eq_valuativeCriterion`) lifts
`Spec ℂ(W) ⟶ W ⟶ X` to `ℓ : Spec R ⟶ X`; the centre is the image `x` of the closed point, the
map `𝒪_{X,x} → R` is `Scheme.stalkClosedPointTo ℓ`, and it is compatible with
`𝒪_{X,x} → 𝒪_{X,γ} → ℂ(W)` because `Spec 𝒪_{X,x} ⟶ X` is a monomorphism.

## What is not proved

Nothing is left of (C).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing

namespace AbelianPetri.Rigidity

/-- **(C) holds for a proper `X`**: the valuative criterion, in the form used by
`exists_countable_genPt`. -/
theorem hasCentres (X : Over (Spec (.of ℂ))) [IsIntegral X.left] [IsProper X.hom] :
    HasCentres X := by
  intro W _ p R hR
  let cK : CommRingCat.of ℂ ⟶ W.functionField :=
    (Scheme.ΓSpecIso (.of ℂ)).inv ≫ (p ≫ X.hom).appTop ≫ W.germToFunctionField ⊤
  let cR : ℂ →+* R := cK.hom.codRestrict R.toSubring hR
  have hex : ValuativeCriterion.Existence X.hom :=
    ((UniversallyClosed.eq_valuativeCriterion ▸ (inferInstance : UniversallyClosed X.hom) :
      (ValuativeCriterion.Existence ⊓ @QuasiCompact) X.hom)).1
  let ιR : CommRingCat.of R ⟶ CommRingCat.of W.functionField :=
    CommRingCat.ofHom (algebraMap R W.functionField)
  have hc : (W.fromSpecStalk (genericPoint W) ≫ p) ≫ X.hom =
      Spec.map ιR ≫ Spec.map (CommRingCat.ofHom cR) := by
    rw [← Spec.map_comp]
    have h1 : CommRingCat.ofHom cR ≫ ιR = cK := rfl
    rw [h1]
    refine ext_to_Spec ?_
    change (Scheme.ΓSpecIso (.of ℂ)).inv ≫
        ((W.fromSpecStalk (genericPoint W) ≫ p) ≫ X.hom).appTop =
      (Scheme.ΓSpecIso (.of ℂ)).inv ≫ (Spec.map cK).appTop
    rw [← Scheme.ΓSpecIso_inv_naturality, Category.assoc, Scheme.Hom.comp_appTop,
      Scheme.fromSpecStalk_appTop]
    simp only [Scheme.Hom.comp_app, Opens.map_top, homOfLE_refl, op_id,
      CategoryTheory.Functor.map_id, Category.comp_id, Scheme.ΓSpecIso_inv_naturality,
      Scheme.ΓSpecIso_inv_naturality_assoc, Category.assoc, cK]
  let S : ValuativeCommSq X.hom :=
    { R := R
      K := W.functionField
      i₁ := W.fromSpecStalk (genericPoint W) ≫ p
      i₂ := Spec.map (CommRingCat.ofHom cR)
      commSq := ⟨hc⟩ }
  obtain ⟨⟨ℓ, h1, -⟩⟩ := (hex S).exists_lift
  have hfac : W.fromSpecStalk (genericPoint W) ≫ p =
      Spec.map (Scheme.stalkClosedPointTo ℓ ≫ ιR) ≫ X.left.fromSpecStalk (ℓ (closedPoint R)) := by
    rw [Spec.map_comp, Category.assoc, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
    exact h1.symm
  obtain ⟨q, hq⟩ : genericPoint W ∈ Set.range (W.fromSpecStalk (genericPoint W)) := by
    rw [Scheme.range_fromSpecStalk]
    exact specializes_rfl
  have hx : p (genericPoint W) ⤳ ℓ (closedPoint R) := by
    have hmem : p (genericPoint W) ∈ Set.range (X.left.fromSpecStalk (ℓ (closedPoint R))) :=
      ⟨Spec.map (Scheme.stalkClosedPointTo ℓ ≫ ιR) q, by
        rw [← Scheme.Hom.comp_apply, ← hfac, Scheme.Hom.comp_apply, hq]⟩
    rw [Scheme.range_fromSpecStalk] at hmem
    exact hmem
  have key : X.left.presheaf.stalkSpecializes hx ≫ p.stalkMap (genericPoint W) =
      Scheme.stalkClosedPointTo ℓ ≫ ιR := by
    apply Spec.map_injective
    rw [← cancel_mono (X.left.fromSpecStalk (ℓ (closedPoint R))), ← hfac, Spec.map_comp,
      Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
      Scheme.SpecMap_stalkMap_fromSpecStalk]
  refine ⟨ℓ (closedPoint R), hx, fun s ↦ ?_⟩
  have := congrArg (fun k ↦ k.hom s) key
  exact this ▸ ((Scheme.stalkClosedPointTo ℓ).hom s).2

end AbelianPetri.Rigidity
