/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.SardFamily
import StacksFrontier.Algebra.Homology.DerivedFunctorOfAnAcyclicComplex
import StacksFrontier.AlgebraicGeometry.AffineCohomologyComparison.Basic
import StacksFrontier.AlgebraicGeometry.LeraySectionsCollapse.OverField

/-!
# `LerayEdgeLinear`: the Leray edge isomorphism, as modules

For `f : Y ⟶ Z` and an `𝒪_Y`-module `F` with `Hᵖ(Z, R^q f_* F) = 0` for `p > 0`, the edge map
`Hⁿ(Y, F) ⟶ Γ(Z, Rⁿ f_* F)` of [Stacks, Tag 01F4] (2) is built here in `ModuleCat Γ(Z, ⊤)`
(`Hⁿ(Y, F)` read along `f^♯`), from the same pieces as the abelian-group version
`Stacks.Cohomology.LerayModules.isIso_cohomologyToSectionsHigherDirectImage_of_vanishing`:
`K = f_*(I^•)`, terms `Γ_Z`-acyclic ([Stacks, Tag 01EX]), cohomology `Γ_Z`-acyclic by hypothesis,
so `Hⁿ(Γ_Z K) ≅ Γ_Z(Hⁿ K)`. Over a field this is a `k`-linear isomorphism.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

namespace AbelianPetri.KL

variable {Y Z : Scheme.{0}} (f : Y ⟶ Z) (F : Y.Modules)

/-- `K = f_*(I^•)`. -/
noncomputable abbrev edgeComplex : CochainComplex Z.Modules ℕ :=
  ((Scheme.Modules.pushforward f).mapHomologicalComplex (ComplexShape.up ℕ)).obj
    (injectiveResolution F).cocomplex

include f F in
theorem edgeComplex_acyclic_X (q : ℕ) :
    Stacks.RightDerivedComp.acyclic (Stacks.Cohomology.AffineBase.moduleGlobalSections Z)
        ((edgeComplex f F).X q) :=
  (Stacks.RightDerivedComp.rightAcyclic_iff_acyclic _ _).1
    (Stacks.Cohomology.AffineComparison.rightAcyclic_moduleGlobalSections_pushforward_obj f _
      inferInstance)

/-- **The module-valued Leray edge isomorphism**
`Hⁿ(Y, F) ≅ Γ(Z, Rⁿ f_* F)` over `Γ(Z, ⊤)`, under base vanishing. -/
noncomputable def edgeModuleIso
    (hvan : ∀ p q : ℕ, 0 < p → IsZero
        (((Stacks.Cohomology.AffineBase.moduleGlobalSections Z).rightDerived p).obj
      (((Scheme.Modules.pushforward f).rightDerived q).obj F))) (n : ℕ) :
    (ModuleCat.restrictScalars f.appTop.hom).obj
        (((Stacks.Cohomology.AffineBase.moduleGlobalSections Y).rightDerived n).obj F) ≅
      (Stacks.Cohomology.AffineBase.moduleGlobalSections Z).obj
          (((Scheme.Modules.pushforward f).rightDerived n).obj F) :=
  have hH : ∀ q, Stacks.RightDerivedComp.acyclic
      (Stacks.Cohomology.AffineBase.moduleGlobalSections Z)
      ((edgeComplex f F).homology q) := fun q =>
    Stacks.Cohomology.RightDerivedCoEdge.acyclic_of_iso _
      ((injectiveResolution F).isoRightDerivedObj (Scheme.Modules.pushforward f) q)
      fun p hp => hvan p q hp
  have hiso := Stacks.Cohomology.RightDerivedCoEdge.isIso_homologyToMapHomology_of_acyclic
    (Stacks.Cohomology.AffineBase.moduleGlobalSections Z) (edgeComplex f F)
        (edgeComplex_acyclic_X f F) hH n
  Stacks.Cohomology.AffineComparison.restrictScalarsRightDerivedIso f F n ≪≫
    (injectiveResolution F).isoRightDerivedObj
      (Scheme.Modules.pushforward f ⋙ moduleGlobalSections Z) n ≪≫
    @asIso _ _ _ _ (Stacks.Cohomology.RightDerivedCoEdge.homologyToMapHomology
      (Stacks.Cohomology.AffineBase.moduleGlobalSections Z) (edgeComplex f F) n) hiso ≪≫
    (Stacks.Cohomology.AffineBase.moduleGlobalSections Z).mapIso
      ((injectiveResolution F).isoRightDerivedObj (Scheme.Modules.pushforward f) n).symm

/-- **The Leray edge isomorphism over a field**: `Hⁿ(Y, F) ≅ H⁰(Z, Rⁿ f_* F)` as `k`-spaces,
when `Hᵖ(Z, R^q f_* F) = 0` for `p > 0`. -/
noncomputable def cohomologyOverFieldEdgeIso (g : Z ⟶ Spec (.of ℂ))
    (hvan : ∀ p q : ℕ, 0 < p → IsZero
        (((Stacks.Cohomology.AffineBase.moduleGlobalSections Z).rightDerived p).obj
      (((Scheme.Modules.pushforward f).rightDerived q).obj F))) (n : ℕ) :
    cohomologyOverField ℂ (f ≫ g) F n ≅
      cohomologyOverField ℂ g (((Scheme.Modules.pushforward f).rightDerived n).obj F) 0 :=
  ModuleCat.restrictScalarsComp'App
      ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ g.appLE ⊤ ⊤ (by simp)).hom
      (f.app (⊤ : Z.Opens)).hom
      ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (f ≫ g).appLE ⊤ ⊤ (by simp)).hom
      (by
        rw [← CommRingCat.hom_comp]
        refine congrArg CommRingCat.Hom.hom ?_
        rw [Category.assoc, Scheme.Hom.appLE_comp_top f g (by simp) (by simp)]
        rfl) _ ≪≫
    (ModuleCat.restrictScalars
      ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ g.appLE ⊤ ⊤ (by simp)).hom).mapIso
      (edgeModuleIso f F hvan n ≪≫
        ((Stacks.Cohomology.AffineBase.moduleGlobalSections Z).rightDerivedZeroIsoSelf.app _).symm)

/-- **`LerayEdgeLinear` is proved.** -/
theorem lerayEdgeLinear : LerayEdgeLinear := by
  intro Y Z f g F hvan n
  have hvan' : ∀ p q : ℕ, 0 < p →
      IsZero (((Stacks.Cohomology.AffineBase.moduleGlobalSections Z).rightDerived p).obj
        (((Scheme.Modules.pushforward f).rightDerived q).obj F)) := fun p q hp => by
    have h2 : IsZero
        (cohomologyOverField ℂ g (((Scheme.Modules.pushforward f).rightDerived q).obj F) p) :=
      (hvan p q hp).of_iso (cohomologyOverFieldIso ℂ g
        ((Stacks.DerivedIndexing.rightDerivedIso (Scheme.Modules.pushforward f) q).app F) p)
    rw [ModuleCat.isZero_iff_subsingleton] at h2 ⊢
    exact h2
  refine ((cohomologyOverFieldEdgeIso f F g hvan' n).toLinearEquiv.finrank_eq).trans ?_
  exact finrank_cohomologyOverField_eq_of_iso ℂ g
    ((Stacks.DerivedIndexing.rightDerivedIso (Scheme.Modules.pushforward f) n).app F) 0

end AbelianPetri.KL
