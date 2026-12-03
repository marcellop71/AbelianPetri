/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.LengthBound
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.ComponentsVanishing
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.PositivityZeroDim
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.ChowDegree
import StacksFrontier.AlgebraicGeometry.BirationalCurveFinite.Basic
import StacksFrontier.AlgebraicGeometry.Curves.LargeDegreeVanishing
import StacksFrontier.AlgebraicGeometry.Curves.GlueingSquishing.BadPointsMeasure
import StacksFrontier.AlgebraicGeometry.Chow.CoherentCycle.ClosedSubscheme

/-!
# `ZeroDimLength`

`χ(𝒪_Z) = Σ_W mult_W(𝒪_Z) · (· W)` over the zero-dimensional integral components `W`
(`intersectionNumber_eq_sum_dimComponents` at `d = 0`); each `(· W) > 0`; each closed point `x`
of `Z` is such a component `W_x` (reduced point), with `mult = len Z x ≥ 1`.
-/

open AlgebraicGeometry CategoryTheory Opposite Topology

namespace AbelianPetri.ZeroDim

open LengthBoundProof BasePointsClosedProof

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]

omit [GrpObj X] [IsAbelianVariety ℂ X] in
/-- A closed subscheme whose points are closed in `X` is `T1`. -/
theorem t1Space_subscheme (Z : X.left.IdealSheafData)
    (hcl : ∀ x ∈ (Z.support : Set X.left), IsClosed ({x} : Set X.left)) :
    T1Space Z.subscheme := by
  refine ⟨fun z => ?_⟩
  have hinj := Z.subschemeι.isClosedEmbedding.injective
  have h : ({z} : Set Z.subscheme) = Z.subschemeι.base ⁻¹' {Z.subschemeι.base z} := by
    ext w; simp only [Set.mem_singleton_iff, Set.mem_preimage]
    exact ⟨fun h => h ▸ rfl, fun h => hinj h⟩
  rw [h]
  have hz : Z.subschemeι.base z ∈ (Z.support : Set X.left) := by
    rw [← Z.range_subschemeι]; exact ⟨z, rfl⟩
  exact (hcl _ hz).preimage Z.subschemeι.base.hom.continuous

omit [GrpObj X] [IsAbelianVariety ℂ X] in
theorem dim_le_zero (Z : X.left.IdealSheafData)
    (hcl : ∀ x ∈ (Z.support : Set X.left), IsClosed ({x} : Set X.left)) :
    topologicalKrullDim Z.subscheme ≤ ((0 : ℕ) : WithBot ℕ∞) := by
  haveI := t1Space_subscheme Z hcl
  simpa using Stacks.Topology.Dimension.topologicalKrullDim_le_zero_of_quasiSober_of_t1Space
    (S := Z.subscheme)

omit [GrpObj X] [IsAbelianVariety ℂ X] in
theorem dim_eq_zero (Z : X.left.IdealSheafData) [Nonempty Z.subscheme]
    (hcl : ∀ x ∈ (Z.support : Set X.left), IsClosed ({x} : Set X.left)) :
    topologicalKrullDim Z.subscheme = ((0 : ℕ) : WithBot ℕ∞) := by
  have h1 := dim_le_zero Z hcl
  have h2 : topologicalKrullDim Z.subscheme ≠ ⊥ := fun h =>
    (not_isEmpty_of_nonempty Z.subscheme) ((topologicalKrullDim_eq_bot_iff_isEmpty _).1 h)
  obtain ⟨n, hn⟩ := WithBot.ne_bot_iff_exists.1 h2
  rw [← hn] at h1 ⊢
  have : n ≤ 0 := by exact_mod_cast h1
  rw [nonpos_iff_eq_zero.1 this]; rfl

omit [GrpObj X] [IsAbelianVariety ℂ X] in
/-- `χ(X, 𝒪_Z)` is the empty intersection number on `Z`. -/
theorem chi_eq_intersectionNumber_zero [IsProper X.hom] (Z : X.left.IdealSheafData)
    (hd : topologicalKrullDim Z.subscheme ≤ ((0 : ℕ) : WithBot ℕ∞))
    (L0 : Fin 0 → X.left.Modules)
    [∀ j, SheafOfModules.IsInvertible X.left.presheaf X.left.ringCatSheaf.2 (L0 j)] :
    chi X (structSheaf Z) = intersectionNumber ℂ X.hom Z.subschemeι 0 hd L0 := by
  haveI : ∀ j : Fin 0, SheafOfModules.IsInvertible Z.subscheme.presheaf Z.subscheme.ringCatSheaf.2
    ((Scheme.Modules.pullback Z.subschemeι).obj (L0 j)) := fun j => j.elim0
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hZcoh : (Stacks.Ample.unitModule Z.subscheme).IsCoherent :=
    Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit ℂ (Z.subschemeι ≫ X.hom)
  have hFcoh : (structSheaf Z).IsCoherent :=
    isCoherent_pushforward_of_isClosedImmersion Z.subschemeι (Stacks.Ample.unitModule Z.subscheme)
  rw [intersectionNumber_zero]
  exact eulerCharacteristic_twistedSheaf_pushforward_of_isClosedImmersion ℂ Z.subschemeι X.hom
    (r := 0) L0 (Stacks.Ample.unitModule Z.subscheme) Fin.elim0 hFcoh hZcoh

/-- **`ZeroDimLength` proved.** -/
theorem zeroDimLength_of : ZeroDimLength X := by
  intro Z hcl
  classical
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hZcoh : (Stacks.Ample.unitModule Z.subscheme).IsCoherent :=
    Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit ℂ (Z.subschemeι ≫ X.hom)
  haveI hFcoh : (structSheaf Z).IsCoherent :=
    isCoherent_pushforward_of_isClosedImmersion Z.subschemeι (Stacks.Ample.unitModule Z.subscheme)
  have hsupp : SheafOfModules.supp (structSheaf Z) = (Z.support : Set X.left) := by
    rw [Stacks.Chow.supp_pushforwardStructureSheaf, Z.range_subschemeι]
  -- lengths are positive
  have hpos : ∀ x ∈ (Z.support : Set X.left), 1 ≤ len Z x := by
    intro x hx
    have hx' : x ∈ SheafOfModules.supp (structSheaf Z) := hsupp ▸ hx
    have hfl := Stacks.GlueSquishFactor.isFiniteLength_stalk_of_isClosed_of_forall_specializes_eq
      (structSheaf Z) hx' (hcl x hx) (fun η hη hηs => by
        have hc := hcl η (hsupp ▸ hηs)
        exact ((hc.closure_eq ▸ hη.mem_closure : x ∈ ({η} : Set X.left))).symm)
    have := Stacks.Chow.sheafMultiplicity_pos_of_mem_supp (structSheaf Z) hfl hx'
    unfold len; omega
  refine ⟨hpos, fun s hs => ?_⟩
  have hd0 := dim_le_zero Z hcl
  haveI hL0 : ∀ j : Fin 0, SheafOfModules.IsInvertible X.left.presheaf X.left.ringCatSheaf.2
    ((Fin.elim0 : Fin 0 → X.left.Modules) j) := fun j => j.elim0
  rw [chi_eq_intersectionNumber_zero Z hd0 Fin.elim0,
    intersectionNumber_eq_sum_dimComponents ℂ X.hom Z.subschemeι 0 hd0 Fin.elim0]
  haveI := finite_dimIntegralSubscheme ℂ X.hom Z.subschemeι 0 hd0
  letI := Fintype.ofFinite (DimIntegralSubscheme (structSheaf Z) 0)
  rw [finsum_eq_sum_of_fintype]
  -- the reduced point at `x`
  let W : ∀ x, x ∈ (Z.support : Set X.left) → DimIntegralSubscheme (structSheaf Z) 0 :=
    fun x hx =>
      haveI := isIntegral_subscheme_vanishingIdeal (hcl x hx)
      ⟨Scheme.IdealSheafData.vanishingIdeal ⟨{x}, hcl x hx⟩,
        isIntegral_subscheme_vanishingIdeal (hcl x hx),
        by rw [hsupp, Scheme.IdealSheafData.coe_support_vanishingIdeal]
           exact Set.singleton_subset_iff.2 hx,
        dim_eq_zero _ (fun y hy => by
          rw [Scheme.IdealSheafData.coe_support_vanishingIdeal] at hy
          exact (Set.mem_singleton_iff.1 hy) ▸ hcl x hx)⟩
  have hgen : ∀ x hx, (W x hx).genericPt = x := by
    intro x hx
    have hmem : (W x hx).genericPt ∈ ((W x hx).1.support : Set X.left) := by
      rw [← (W x hx).1.range_subschemeι]; exact ⟨_, rfl⟩
    have : ((W x hx).1.support : Set X.left) = {x} :=
      Scheme.IdealSheafData.coe_support_vanishingIdeal _
    rw [this] at hmem
    exact hmem
  have hterm : ∀ V : DimIntegralSubscheme (structSheaf Z) 0,
      (Stacks.Chow.sheafMultiplicity (structSheaf Z) V.genericPt : ℤ) ≤
        Stacks.Chow.sheafMultiplicity (structSheaf Z) V.genericPt *
          intersectionNumber ℂ X.hom V.1.subschemeι 0 V.topologicalKrullDim_le Fin.elim0 := by
    intro V
    have hp := intersectionNumber_pos_of_topologicalKrullDim_eq_zero ℂ X.hom V.1.subschemeι
      V.2.2.2 Fin.elim0
    have h0 : (0 : ℤ) ≤ Stacks.Chow.sheafMultiplicity (structSheaf Z) V.genericPt :=
      Int.natCast_nonneg _
    nlinarith
  have hnn : ∀ V : DimIntegralSubscheme (structSheaf Z) 0, (0 : ℤ) ≤
      Stacks.Chow.sheafMultiplicity (structSheaf Z) V.genericPt *
          intersectionNumber ℂ X.hom V.1.subschemeι 0 V.topologicalKrullDim_le Fin.elim0 :=
    fun V => (Int.natCast_nonneg _).trans (hterm V)
  let t : Finset (DimIntegralSubscheme (structSheaf Z) 0) :=
    s.attach.image (fun x => W x.1 (hs (Finset.mem_coe.2 x.2)))
  calc ∑ x ∈ s, len Z x
      = ∑ x ∈ s.attach, len Z x.1 := (Finset.sum_attach s _).symm
    _ = ∑ x ∈ s.attach, (Stacks.Chow.sheafMultiplicity (structSheaf Z)
          (W x.1 (hs (Finset.mem_coe.2 x.2))).genericPt : ℤ) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hgen x.1 (hs (Finset.mem_coe.2 x.2))]; rfl
    _ = ∑ V ∈ t, (Stacks.Chow.sheafMultiplicity (structSheaf Z) V.genericPt : ℤ) := by
        rw [Finset.sum_image]
        intro a _ b _ hab
        have := congrArg DimIntegralSubscheme.genericPt hab
        rw [hgen a.1 (hs (Finset.mem_coe.2 a.2)), hgen b.1 (hs (Finset.mem_coe.2 b.2))] at this
        exact Subtype.ext this
    _ ≤ ∑ V ∈ t, (Stacks.Chow.sheafMultiplicity (structSheaf Z) V.genericPt *
          intersectionNumber ℂ X.hom V.1.subschemeι 0 V.topologicalKrullDim_le Fin.elim0) :=
        Finset.sum_le_sum fun V _ => hterm V
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ t)
        (fun V _ _ => hnn V)

end AbelianPetri.ZeroDim
