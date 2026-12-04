/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Pareschi.Linear

/-!
# `LinearLift` reduced to a sheaf on `C` built from `A_ε`

`LiftsFor u` holds as soon as some `P` maps onto `X₃` on global sections and lifts `u · -`
through `N ⊗ X₂` at the sheaf level (`liftsFor_of_cover`). For `u = s'|_C` Pareschi's
computation produces `P` from the first-order extension `A_ε` of `A` along `V(t + ε s')`: the
evaluation sequence of `A_ε` on `Z = V(t + εs')` restricted to `C`, with `h⁰(A_ε) = 2h⁰(A)`
giving the surjectivity on sections. That construction is `LinearCover`, named.

The reduction is honest but not deep: since `H⁰` is left exact, the pullback of
`(N ⊗ costrSeq).g` along `u · -` is a `P` with `H⁰(b)` onto exactly when `LiftsFor u` holds (not
formalised). What `LinearCover` asks for is the geometric source of the cover, `A_ε`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory

noncomputable local instance llModulesMonoidal (X : Scheme.{0}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

namespace AbelianPetri
namespace LinLift

open Stacks.Zeta Costr InfBN Linear

section Curve

variable {X : Over (Spec (.of ℂ))} (L : X.left.Modules) (t : Γ(L, ⊤))
  [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
  (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
  (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
  [AlgebraicGeometry.SheafOfModules.IsInvertible
    (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
    (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property
    (normalBundle L t)]

/-- **A cover of `u · -`**: `b : P ⟶ X₃` onto on `H⁰`, `a : P ⟶ N ⊗ X₂` with `a ≫ g = b ≫ u·`. -/
def CoverFor (u : H0N L t) : Prop :=
  ∃ (P : (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules)
    (a : P ⟶ (twistSeq L t D K s).X₂) (b : P ⟶ (costrSeq L t D K s).X₃),
    a ≫ (twistSeq L t D K s).g = b ≫ (mulU L t D K s u).τ₃ ∧
    Function.Surjective (cohomologyOverFieldMap ℂ (curveOf X L t) b 0).hom

theorem liftsFor_of_cover (u : H0N L t) (h : CoverFor L t D K s u) : LiftsFor L t D K s u := by
  obtain ⟨P, a, b, hab, hb⟩ := h
  intro z
  obtain ⟨p, rfl⟩ := hb z
  refine ⟨(cohomologyOverFieldMap ℂ (curveOf X L t) a 0).hom p, ?_⟩
  rw [← ConcreteCategory.comp_apply, ← cohomologyOverFieldMap_comp, hab,
    cohomologyOverFieldMap_comp, ConcreteCategory.comp_apply]

end Curve

section Split

variable {X : Over (Spec (.of ℂ))} [GrpObj X] {L : X.left.Modules}
  [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L]
  [Flat X.hom] [LocallyOfFinitePresentation X.hom] [IsIntegral X.left]

variable (L) (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)]
  [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
  (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
  (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
  [AlgebraicGeometry.SheafOfModules.IsInvertible
    (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
    (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property
    (normalBundle L t)]

/-- **Named: Pareschi's computation as a cover.** If `A` extends with its sections along
`V(t + ε s')`, the restriction to `C` of `A_ε`'s evaluation data covers `s'|_C · -`. -/
def LinearCover : Prop :=
  ∀ (ht : t ≠ 0) (s' : Γ(L, ⊤)), ExtendsWithSections (linearDeform ht s') D →
    CoverFor L t D K s (normalOfLinear L t s')

omit [GrpObj X] in
theorem linearLift_of_cover (h : LinearCover L t D K s) : LinearLift L t D K s :=
  fun ht s' hext => liftsFor_of_cover L t D K s _ (h ht s' hext)

end Split

section Eps

open Sard

/-- **All sections of `A` lift to `A_ε`**: on the ε-sequence `0 → A → A_ε → A → 0`
(`EpsSequence`), `h⁰(A_ε) = 2 h⁰(A)` makes `H⁰(A_ε) → H⁰(A)` onto. -/
theorem h0_surjective_of_extends (hE : EpsSequence) {X : Over (Spec (.of ℂ))}
    (L : X.left.Modules) (t : Γ(L, ⊤))
    [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (v : EmbeddedFirstOrder X L t)
    (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (Aε : v.Z.Modules) (hA : Stacks.Ample.IsInvertibleModule v.Z Aε)
    (hj : Nonempty ((Scheme.Modules.pullback v.j).obj Aε ≅ lineBundle L t D))
    (h2 : Module.finrank ℂ (cohomologyOverField ℂ (v.ι ≫ pullback.fst X.hom dualStructure ≫ X.hom)
      Aε 0) = 2 * h0 (curveOf X L t) D) :
    ∃ S : ShortComplex v.Z.Modules, S.ShortExact ∧ Nonempty (S.X₂ ≅ Aε) ∧
      Nonempty (S.X₃ ≅ (Scheme.Modules.pushforward v.j).obj
        ((Scheme.Modules.pullback v.j).obj Aε)) ∧
      Function.Surjective (cohomologyOverFieldMap ℂ
        (v.ι ≫ pullback.fst X.hom dualStructure ≫ X.hom) S.g 0).hom := by
  obtain ⟨hj⟩ := hj
  obtain ⟨S, hS, ⟨e2⟩, ⟨e1⟩, ⟨e3⟩⟩ := hE X L t v Aε hA
  refine ⟨S, hS, ⟨e2⟩, ⟨e3⟩, ?_⟩
  set g := v.ι ≫ pullback.fst X.hom dualStructure ≫ X.hom
  have := isClosedImmersion_j v
  have hcurve : v.j ≫ g = curveOf X L t := by
    simp only [g, curveOf]
    rw [← v.compat]
    simp only [Category.assoc]
  have eC : ∀ M : v.Z.Modules,
      (M ≅ (Scheme.Modules.pushforward v.j).obj ((Scheme.Modules.pullback v.j).obj Aε)) →
      Nonempty (cohomologyOverField ℂ g M 0 ≅
        cohomologyOverField ℂ (curveOf X L t) (lineBundle L t D) 0) := by
    intro M eM
    have i1 := cohomologyOverFieldIso ℂ g (eM ≪≫ (Scheme.Modules.pushforward v.j).mapIso hj) 0
    have i2 := cohomologyOverFieldPushforwardIsoOfIsClosedImmersion ℂ v.j g (lineBundle L t D) 0
    rw [hcurve] at i2
    exact ⟨i1 ≪≫ i2.symm⟩
  obtain ⟨c1⟩ := eC _ e1
  obtain ⟨c3⟩ := eC _ e3
  have : Stacks.SheafOfModules.IsInvertible
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property
      (lineBundle L t D) :=
    (Stacks.Picard.picardRepresentative _ (divisorClass (curveOf X L t) D)).property
  have hcoh : (lineBundle L t D).IsCoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible _ _
  have hfin : FiniteDimensional ℂ
      (cohomologyOverField ℂ (curveOf X L t) (lineBundle L t D) 0) :=
    cohomologyFiniteDimensionalOverFieldOn ℂ (curveOf X L t) _ hcoh 0
  have hh0 := lineBundleH0 X L t D
  have : FiniteDimensional ℂ (cohomologyOverField ℂ g S.X₃ 0) :=
    Module.Finite.equiv c3.toLinearEquiv.symm
  have : FiniteDimensional ℂ (cohomologyOverField ℂ g S.X₁ 0) :=
    Module.Finite.equiv c1.toLinearEquiv.symm
  have d1 : Module.finrank ℂ (cohomologyOverField ℂ g S.X₁ 0) = h0 (curveOf X L t) D := by
    rw [c1.toLinearEquiv.finrank_eq, hh0]
  have d3 : Module.finrank ℂ (cohomologyOverField ℂ g S.X₃ 0) = h0 (curveOf X L t) D := by
    rw [c3.toLinearEquiv.finrank_eq, hh0]
  have d2 : Module.finrank ℂ (cohomologyOverField ℂ g S.X₂ 0) = 2 * h0 (curveOf X L t) D := by
    rw [finrank_cohomologyOverField_eq_of_iso ℂ g e2 0]; exact h2
  obtain ⟨-, hinj, hex, -, -⟩ := exists_cohomologyOverField_longExactSequence ℂ g hS
  by_cases hh : h0 (curveOf X L t) D = 0
  · intro y
    have : Subsingleton (cohomologyOverField ℂ g S.X₃ 0) :=
      Module.finrank_zero_iff.1 (d3.trans hh)
    exact ⟨0, Subsingleton.elim _ _⟩
  · have : FiniteDimensional ℂ (cohomologyOverField ℂ g S.X₂ 0) :=
      Module.finite_of_finrank_pos (by rw [d2]; omega)
    have hrn := LinearMap.finrank_range_add_finrank_ker (cohomologyOverFieldMap ℂ g S.g 0).hom
    have hker : LinearMap.ker (cohomologyOverFieldMap ℂ g S.g 0).hom =
        LinearMap.range (cohomologyOverFieldMap ℂ g S.f 0).hom := (hex 0).linearMap_ker_eq
    have hr1 := LinearMap.finrank_range_of_inj hinj
    rw [hker, hr1, d1, d2] at hrn
    have htop : LinearMap.range (cohomologyOverFieldMap ℂ g S.g 0).hom = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [d3]; omega)
    exact LinearMap.range_eq_top.1 htop

end Eps

section Translation

variable {X : Over (Spec (.of ℂ))} [GrpObj X] {L : X.left.Modules}
  [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L]
  [Flat X.hom] [LocallyOfFinitePresentation X.hom] [IsIntegral X.left]
variable (L) (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)]
  [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
  (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
  (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
  [AlgebraicGeometry.SheafOfModules.IsInvertible
    (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
    (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property
    (normalBundle L t)]

/-- **Named: Pareschi's computation, translation case, as a cover** (for `nT = nTrans`). -/
def TranslationCover (nT : TangentVector X → H0N L t) : Prop :=
  ∀ ξ, ExtendsWithSections (translationDeform L t ξ) D → CoverFor L t D K s (nT ξ)

omit [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L] [Flat X.hom]
    [LocallyOfFinitePresentation X.hom] [IsIntegral X.left] in
theorem translationLift_of_cover (nT : TangentVector X → H0N L t)
    (h : TranslationCover L t D K s nT) : TranslationLift L t D K s nT :=
  fun ξ hext => liftsFor_of_cover L t D K s _ (h ξ hext)

end Translation

section LinearFromLift

variable {X : Over (Spec (.of ℂ))} [GrpObj X] {L : X.left.Modules}
  [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L]
  [Flat X.hom] [LocallyOfFinitePresentation X.hom] [IsIntegral X.left]
variable (L) (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)]
  [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
  (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
  (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
  [AlgebraicGeometry.SheafOfModules.IsInvertible
    (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
    (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property
    (normalBundle L t)]

/-- **Named: Pareschi's computation proper.** Given `A_ε` on `Z = V(t + εs')` restricting to
`A`, and its ε-sequence `0 → A → A_ε → A → 0` with every section of `A` lifting, the
restriction to `C` of the evaluation sequence of `A_ε` covers `s'|_C · -`. -/
def LinearCoverFromLift : Prop :=
  ∀ (ht : t ≠ 0) (s' : Γ(L, ⊤)) (Aε : (linearDeform ht s').Z.Modules),
    Stacks.Ample.IsInvertibleModule (linearDeform ht s').Z Aε →
    Nonempty ((Scheme.Modules.pullback (linearDeform ht s').j).obj Aε ≅ lineBundle L t D) →
    ∀ S : ShortComplex (linearDeform ht s').Z.Modules, S.ShortExact → Nonempty (S.X₂ ≅ Aε) →
    Nonempty (S.X₃ ≅ (Scheme.Modules.pushforward (linearDeform ht s').j).obj
        ((Scheme.Modules.pullback (linearDeform ht s').j).obj Aε)) →
    Function.Surjective (cohomologyOverFieldMap ℂ ((linearDeform ht s').ι ≫
        pullback.fst X.hom dualStructure ≫ X.hom) S.g 0).hom →
    CoverFor L t D K s (normalOfLinear L t s')

omit [GrpObj X] in
/-- `LinearCover` from sard's `EpsSequence` and the computation proper. -/
theorem linearCover_of (hE : Sard.EpsSequence) (h : LinearCoverFromLift L t D K s) :
    LinearCover L t D K s := by
  intro ht s' ⟨Aε, hA, hj, h2⟩
  obtain ⟨S, hS, e2, e3, hsurj⟩ :=
    h0_surjective_of_extends hE L t (linearDeform ht s') D Aε hA hj h2
  exact h ht s' Aε hA hj S hS e2 e3 hsurj

end LinearFromLift

end LinLift
end AbelianPetri
