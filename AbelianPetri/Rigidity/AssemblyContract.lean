/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Rigidity.AssemblyRigidity

/-!
# A curve with two different `X`-coordinates is not contracted

## What is proved

* `eq_of_specializes_of_forall_exists`: a point `y` of `X` whose residue field is `ℂ` (every
  function of `𝒪_{X,y}` is congruent to a constant) has no proper specialization: then
  `𝒪_{X,x} → 𝒪_{X,y}` is a local homomorphism, and `Spec 𝒪_{X,y} ⟶ Spec 𝒪_{X,x} ⟶ X` sends the
  closed point to `x`.
* `notContracted`: hypothesis (N) `NotContracted X` of `AssemblyRigidity.lean`. If every function
  of `𝒪_{X,γ}` were constant on `Z₀`, every `ℂ`-point `(a, l)` of `Z₀` would have `a = γ`.

## What is not proved

Nothing is left of (N).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory TopologicalSpace

namespace AbelianPetri.Rigidity

open PencilFamily PencilIncidence DegreeGMinusOne IncidenceScheme IncidenceAction

section Point

variable (X : Over (Spec (.of ℂ)))

/-- `𝒪_{X,x} → 𝒪_{X,y}` is the identity on constants. -/
theorem stalkSpecializes_algebraMap {x y : X.left} (h : y ⤳ x) (c : ℂ) :
    (X.left.presheaf.stalkSpecializes h).hom ((stalkAlgebra X x).algebraMap c) =
      (stalkAlgebra X y).algebraMap c :=
  congrArg (fun k ↦ ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ X.hom.appTop ≫ k).hom c)
    (TopCat.Presheaf.germ_stalkSpecializes X.left.presheaf
      (show x ∈ (⊤ : X.left.Opens) from trivial) h)

/-- **A point with residue field `ℂ` has no proper specialization.** If every function of
`𝒪_{X,y}` is congruent to a constant modulo the maximal ideal and `x` is a specialization of `y`,
then `y = x`. -/
theorem eq_of_specializes_of_forall_exists {x y : X.left} (h : y ⤳ x)
    (hy : ∀ s : X.left.presheaf.stalk y, ∃ c : ℂ, ¬ IsUnit (s - (stalkAlgebra X y).algebraMap c)) :
    y = x := by
  have hloc : IsLocalHom (X.left.presheaf.stalkSpecializes h).hom := by
    refine ⟨fun s hs ↦ ?_⟩
    by_contra hns
    obtain ⟨c, hc⟩ := hy ((X.left.presheaf.stalkSpecializes h).hom s)
    by_cases hc0 : c = 0
    · rw [hc0, map_zero, sub_zero] at hc
      exact hc hs
    · refine hc ?_
      rw [← stalkSpecializes_algebraMap X h c, ← map_sub]
      refine IsUnit.map _ ?_
      by_contra hu
      have hcu : IsUnit ((stalkAlgebra X x).algebraMap c) :=
        (Ne.isUnit hc0).map (stalkAlgebra X x).algebraMap
      have h1 := (IsLocalRing.nonunits_add (a := s - (stalkAlgebra X x).algebraMap c)
        (b := -s) hu (by simpa using hns))
      rw [sub_add_eq_add_sub, add_neg_cancel, zero_sub] at h1
      exact h1 hcu.neg
  have h1 := Scheme.SpecMap_stalkSpecializes_fromSpecStalk (X := X.left) h
  have e2 : Spec.map (X.left.presheaf.stalkSpecializes h)
      (IsLocalRing.closedPoint (X.left.presheaf.stalk y)) =
      IsLocalRing.closedPoint (X.left.presheaf.stalk x) := Spec_closedPoint
  calc y = X.left.fromSpecStalk y (IsLocalRing.closedPoint (X.left.presheaf.stalk y)) :=
        Scheme.fromSpecStalk_closedPoint.symm
    _ = (Spec.map (X.left.presheaf.stalkSpecializes h) ≫ X.left.fromSpecStalk x)
          (IsLocalRing.closedPoint (X.left.presheaf.stalk y)) :=
        congrArg (fun k : Spec (X.left.presheaf.stalk y) ⟶ X.left ↦
          k (IsLocalRing.closedPoint (X.left.presheaf.stalk y))) h1.symm
    _ = X.left.fromSpecStalk x (Spec.map (X.left.presheaf.stalkSpecializes h)
          (IsLocalRing.closedPoint (X.left.presheaf.stalk y))) := rfl
    _ = X.left.fromSpecStalk x (IsLocalRing.closedPoint (X.left.presheaf.stalk x)) :=
        congrArg _ e2
    _ = x := Scheme.fromSpecStalk_closedPoint

end Point

section Contract

variable (X : Over (Spec (.of ℂ))) [LocallyOfFiniteType X.hom]

/-- **(N) holds**: a closed integral `Z₀ ⊂ X × 𝔸¹` with two `ℂ`-points of different projections
to `X` carries a nonconstant function of `𝒪_{X,γ}`. -/
theorem notContracted : NotContracted X := by
  intro Z₀ _ ⟨a, a', l, l', ha, ha', hne⟩
  by_contra hcon
  simp only [not_exists, not_forall, not_not] at hcon
  have hy : ∀ s : X.left.presheaf.stalk (genPt X Z₀), ∃ c : ℂ,
      ¬ IsUnit (s - (stalkAlgebra X (genPt X Z₀)).algebraMap c) := by
    intro s
    obtain ⟨c, hc⟩ := hcon s
    refine ⟨c, fun hu ↦ (hu.map (stalkToFF X Z₀)).ne_zero ?_⟩
    rw [map_sub, stalkToFF_algebraMap, hc, sub_self]
  have key : ∀ (b : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (m : ℂ), PtIn X Z₀ b m →
      genPt X Z₀ = b.left.base (IsLocalRing.closedPoint ℂ) := by
    intro b m hb
    obtain ⟨w, -, hw⟩ := exists_isClosed_of_ptIn Z₀ hb
    have h1 : (toX X Z₀).base w = b.left.base (IsLocalRing.closedPoint ℂ) := by
      change (famX X).base ((redι Z₀).base w) = _
      rw [hw]
      exact congrArg (fun k ↦ k.base (IsLocalRing.closedPoint ℂ)) (incPt_famX b m)
    have h2 : genPt X Z₀ ⤳ (toX X Z₀).base w :=
      ((genericPoint_spec (redSub Z₀)).specializes trivial).map (toX X Z₀).continuous
    exact (eq_of_specializes_of_forall_exists X h2 hy).trans h1
  refine hne (Over.OverMorphism.ext ?_)
  exact ext_of_apply_closedPoint_eq X.hom (Over.w a) (Over.w a')
    ((key a l ha).symm.trans (key a' l' ha'))

end Contract

end AbelianPetri.Rigidity
