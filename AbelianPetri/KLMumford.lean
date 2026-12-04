/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.KLEdge

/-!
# `MumfordVanish` from global vanishing and zero-dimensional support

Mumford's argument (*Abelian Varieties*, §13): if every `Rᵠ pr₁_* M` has zero-dimensional support,
each is acyclic (Stacks 0AYT (3)), so the Leray edge map is an isomorphism
`Hⁿ(X × X, M) ≅ H⁰(X, Rⁿ pr₁_* M)` (`KL.cohomologyOverFieldEdgeIso`). For `n ≠ 2` the left side
vanishes, and a coherent module with zero-dimensional support and no global sections is zero.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

namespace AbelianPetri.KL

/-- A module with empty support is zero. -/
theorem isZero_of_supp_eq_empty {Y : Scheme.{0}} (G : Y.Modules)
    (h : _root_.SheafOfModules.supp G = ∅) : IsZero G := by
  rw [IsZero.iff_id_eq_zero]
  ext U x
  exact (eq_zero_of_inter_supp_eq_empty G U (by simp [h]) _).trans
    (eq_zero_of_inter_supp_eq_empty G U (by simp [h]) _).symm

/-- **A coherent module with zero-dimensional support and `H⁰ = 0` is zero** (on a proper scheme
over `ℂ`): its global sections are the product of its stalks along the support (Stacks 0AYT (2)). -/
theorem isZero_of_supp_le_zero_of_isZero_h0 {Y : Scheme.{0}} (g : Y ⟶ Spec (.of ℂ)) [IsProper g]
    (G : Y.Modules) [G.IsCoherent] (hG : topologicalKrullDim (_root_.SheafOfModules.supp G) ≤ 0)
    (h0 : IsZero (cohomologyOverField ℂ g G 0)) : IsZero G := by
  have h0' : IsZero (((SheafOfModules.evaluation Y.ringCatSheaf (Opposite.op ⊤)).rightDerived 0).obj
      G) := by
    have hsub := (ModuleCat.isZero_iff_subsingleton).1 h0
    exact (ModuleCat.isZero_iff_subsingleton).2 hsub
  have hz : IsZero ((SheafOfModules.evaluation Y.ringCatSheaf (Opposite.op ⊤)).obj G) :=
    h0'.of_iso
      ((SheafOfModules.evaluation Y.ringCatSheaf (Opposite.op ⊤)).rightDerivedZeroIsoSelf.app
          G).symm
  have hs : Subsingleton Γ(G, ⊤) := ModuleCat.isZero_iff_subsingleton.1 hz
  refine isZero_of_supp_eq_empty G (Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_)
  classical
  obtain ⟨a, ha⟩ := hx
  obtain ⟨s, hs'⟩ := (bijective_suppGermHom_of_supp_le_zero ℂ g G hG).2
    (Pi.single (⟨x, ⟨a, ha⟩⟩ : ↥(_root_.SheafOfModules.supp G)) a)
  have h1 : s = 0 := Subsingleton.elim _ _
  rw [h1, map_zero] at hs'
  have := congrFun hs' ⟨x, ⟨a, ha⟩⟩
  erw [Pi.single_eq_same] at this
  exact ha this.symm

variable (X : Over (Spec (.of ℂ))) [GrpObj X] (L : X.left.Modules)
variable [IsAbelianVariety ℂ X] [Stacks.Ample.IsInvertibleModule X.left L]

/-- **`Hⁿ(X × X, M) = 0` for `n ≠ 2`** (Mumford §13, via the shear and `productSndPush`).
Proved: `KLVanish.globalVanishM`. -/
def GlobalVanishM : Prop := ∀ n : ℕ, n ≠ 2 → hi (X ⊗ X) (mumfordBundle X L) n = 0

/-- **Every `Rᵠ pr₁_* M` has zero-dimensional support** (support in the finite `K(L)`). For a
coherent module on a proper `ℂ`-scheme this is equivalent to finite support
(`finite_supp_of_supp_le_zero`). Its `q = 2` case is `MumfordRTwoSuppDim`. Open here. -/
def RqSuppFinite : Prop := ∀ q : ℕ,
  topologicalKrullDim (_root_.SheafOfModules.supp (RPush (fst X X).left q (mumfordBundle X L))) ≤ 0

omit [IsAbelianVariety ℂ X] [Stacks.Ample.IsInvertibleModule X.left L] in
theorem mumfordRTwoSuppDim_of_rqSuppFinite (h : RqSuppFinite X L) : MumfordRTwoSuppDim X L := h 2

/-- **`MumfordVanish` from `GlobalVanishM` and `RqSuppFinite`.** -/
theorem mumfordVanish_of_global (hg : GlobalVanishM X L) (hs : RqSuppFinite X L) :
    MumfordVanish X L := by
  intro n hn
  have hcoh : ∀ q, (RPush (fst X X).left q (mumfordBundle X L)).IsCoherent :=
    isCoherent_RPush_mumford X L
  have hM : (mumfordBundle X L).IsCoherent := mumfordBundle_isCoherent X L
  have hvan' : ∀ p q : ℕ, 0 < p →
      IsZero (((Stacks.Cohomology.AffineBase.moduleGlobalSections X.left).rightDerived p).obj
        (((Scheme.Modules.pushforward (fst X X).left).rightDerived q).obj (mumfordBundle X L))) :=
    fun p q hp => by
      have := hcoh q
      have h2 : IsZero (cohomologyOverField ℂ X.hom
          (((Scheme.Modules.pushforward (fst X X).left).rightDerived q).obj (mumfordBundle X L))
          p) :=
        (isZero_cohomologyOverField_of_topologicalKrullDim_supp_le_zero ℂ X.hom _ (hs q) p
            hp).of_iso
          (cohomologyOverFieldIso ℂ X.hom
            ((Stacks.DerivedIndexing.rightDerivedIso (Scheme.Modules.pushforward (fst X X).left)
                q).app
              _) p)
      rw [ModuleCat.isZero_iff_subsingleton] at h2 ⊢
      exact h2
  have hfd := finiteDimensional_cohomologyOverField_of_isProper ℂ ((fst X X).left ≫ X.hom)
    (mumfordBundle X L) n
  have hl : IsZero (cohomologyOverField ℂ ((fst X X).left ≫ X.hom) (mumfordBundle X L) n) := by
    have h := hg n hn
    unfold hi at h
    rw [← fst_left_comp] at h
    rw [ModuleCat.isZero_iff_subsingleton]
    exact Module.finrank_zero_iff.1 h
  have hr : IsZero (cohomologyOverField ℂ X.hom (RPush (fst X X).left n (mumfordBundle X L)) 0) :=
    (hl.of_iso (cohomologyOverFieldEdgeIso (fst X X).left (mumfordBundle X L) X.hom hvan'
        n).symm).of_iso
      (cohomologyOverFieldIso ℂ X.hom
        ((Stacks.DerivedIndexing.rightDerivedIso (Scheme.Modules.pushforward (fst X X).left) n).app
          _) 0).symm
  have := hcoh n
  exact isZero_of_supp_le_zero_of_isZero_h0 X.hom _ (hs n) hr

end AbelianPetri.KL
