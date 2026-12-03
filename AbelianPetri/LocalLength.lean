/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.LengthBound
import StacksFrontier.AlgebraicGeometry.Intersection.TorFormula.DivisorFibreCycle
import StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.IdealSheafStalk

/-!
# `LocalLengthOne`
-/

open AlgebraicGeometry CategoryTheory Opposite Stacks.Bertini Topology

namespace AbelianPetri.LocalLength

/-- Per-element to uniform: if every `p ∈ P` has some `s ∉ P` with `s p ∈ J`, one `s` works for
all `p` (`P` finitely generated). -/
theorem exists_uniform {A : Type*} [CommRing A] [IsNoetherianRing A] (P J : Ideal A) [P.IsPrime]
    (h : ∀ p ∈ P, ∃ s ∉ P, s * p ∈ J) : ∃ s ∉ P, ∀ p ∈ P, s * p ∈ J := by
  classical
  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian P : P.FG)
  choose! t ht using h
  refine ⟨∏ g ∈ G, t g, ?_, fun p hp => ?_⟩
  · intro hmem
    obtain ⟨g, hg, hgP⟩ := (Ideal.IsPrime.prod_mem_iff (p := P)).1 hmem
    exact (ht g (hG ▸ Ideal.subset_span hg)).1 hgP
  · rw [← hG] at hp
    induction hp using Submodule.span_induction with
    | mem g hg =>
      rw [← Finset.mul_prod_erase G t hg, mul_comm (t g), mul_assoc]
      exact J.mul_mem_left _ (ht g (hG ▸ Ideal.subset_span hg)).2
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact J.add_mem ha hb
    | smul r a _ ha => rw [smul_eq_mul, mul_left_comm]; exact J.mul_mem_left _ ha

/-- Stalk of a sup of ideal sheaves. -/
theorem stalk_sup {Y : Scheme.{0}} (I J : Y.IdealSheafData) (x : Y) :
    IdealSheafData.stalk (I ⊔ J) x = IdealSheafData.stalk I x ⊔ IdealSheafData.stalk J x := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, _⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  simp only [IdealSheafData.stalk_eq_map_germ _ _ ⟨U, hU⟩ hxU,
    Scheme.IdealSheafData.ideal_sup, Pi.sup_apply, Ideal.map_sup]

/-- Length one of `R ⧸ I` makes `I` maximal. -/
theorem isMaximal_of_length {R : Type*} [CommRing R] (I : Ideal R)
    (h : (Module.length R (R ⧸ I)).toNat = 1) : I.IsMaximal := by
  have h1 : Module.length R (R ⧸ I) = 1 := by
    rw [ENat.toNat_eq_iff (by norm_num)] at h
    exact_mod_cast h
  rw [Module.length_eq_one_iff, isSimpleModule_iff_isCoatom] at h1
  exact Ideal.isMaximal_def.2 h1

open LengthBoundProof BasePointsClosedProof in
/-- **`LocalLengthOne` proved.** `𝒪_{Z,x} = 𝒪_{X,x}/(I₁ + I₂)_x`; on a chart `(I₁ + I₂)` is
`(f₁, f₂)`; length one makes `(f₁, f₂)𝒪_{X,x}` the maximal ideal of `A_P`, which clears to
`s P ⊆ (f₁, f₂)`. -/
theorem localLengthOne_of {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] : LocalLengthOne L := by
  intro _ w₁ w₂ c x' hw₁ hw₂ hcl hx hlen
  classical
  letI : Algebra ℂ Γ(c.U.toScheme, ⊤) := (FamilyDivisors.chartRingHom c.U).toAlgebra
  haveI : Smooth (GenericAlg.sectionsFamily X L).toBase := smooth_hom X
  haveI : Algebra.Smooth ℂ Γ(c.U.toScheme, ⊤) :=
    RingHom.smooth_algebraMap.1 (CharZeroBertini.smooth_chartRingHom _ c.U)
  haveI : IsNoetherianRing Γ(c.U.toScheme, ⊤) := Algebra.FiniteType.isNoetherianRing ℂ _
  apply exists_uniform
  -- the stalk ideal of the meet is maximal
  have hmax : (IdealSheafData.stalk (meet L w₁ w₂) (c.U.ι x')).IsMaximal := by
    have h := TorFormula.sheafMultiplicity_subschemeStructureSheaf (meet L w₁ w₂) (c.U.ι x') hx
    have h' : len (meet L w₁ w₂) (c.U.ι x') = _ := h
    rw [h'] at hlen
    exact isMaximal_of_length _ (by exact_mod_cast hlen)
  have hmax' : (IdealSheafData.stalk ((meet L w₁ w₂).comap c.U.ι) x').IsMaximal := by
    rw [IdealSheafData.stalk_comap]
    exact Ideal.map_isMaximal_of_equiv (asIso (c.U.ι.stalkMap x')).commRingCatIsoToRingEquiv
  have h1 : ((zeroScheme X.left L w₁).comap c.U.ι).ideal ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.span {FamilyDivisors.chartFunction c.triv w₁} :=
    FamilyDivisors.ideal_divisor_comap_ι c.triv w₁
  have h2 : ((zeroScheme X.left L w₂).comap c.U.ι).ideal ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.span {FamilyDivisors.chartFunction c.triv w₂} :=
    FamilyDivisors.ideal_divisor_comap_ι c.triv w₂
  have hstalk : IdealSheafData.stalk ((meet L w₁ w₂).comap c.U.ι) x' =
      Ideal.map (c.U.toScheme.presheaf.germ ⊤ x' trivial).hom
        (Ideal.span {FamilyDivisors.chartFunction c.triv w₁,
          FamilyDivisors.chartFunction c.triv w₂}) := by
    have hm : (meet L w₁ w₂).comap c.U.ι = (zeroScheme X.left L w₁ ⊔ zeroScheme X.left L w₂).comap
        c.U.ι := rfl
    rw [hm, Scheme.IdealSheafData.comap_sup, stalk_sup,
      IdealSheafData.stalk_eq_map_germ _ x' ⟨⊤, isAffineOpen_top _⟩ trivial,
      IdealSheafData.stalk_eq_map_germ _ x' ⟨⊤, isAffineOpen_top _⟩ trivial, h1, h2,
      ← Ideal.map_sup, ← Ideal.span_insert]
  rw [hstalk] at hmax'
  have hJ := IsLocalRing.eq_maximalIdeal hmax'
  -- the localization
  letI := TopCat.Presheaf.algebra_section_stalk c.U.toScheme.presheaf
    (⟨x', trivial⟩ : (⊤ : c.U.toScheme.Opens))
  haveI hloc := (isAffineOpen_top c.U.toScheme).isLocalization_stalk ⟨x', trivial⟩
  have hPI : ((isAffineOpen_top c.U.toScheme).primeIdealOf ⟨x', trivial⟩).asIdeal =
      (c.U.toScheme.toSpecΓ x').asIdeal := by
    rw [IsAffineOpen.primeIdealOf, IsAffineOpen.isoSpec_hom, Scheme.Opens.toSpecΓ_top]
    rfl
  intro p hp
  rw [← hPI] at hp ⊢
  have hpm := (IsLocalization.AtPrime.to_map_mem_maximal_iff (c.U.toScheme.presheaf.stalk x')
    _ p).2 hp
  rw [← hJ] at hpm
  obtain ⟨⟨⟨a, ha⟩, ⟨t, ht⟩⟩, hat⟩ := (IsLocalization.mem_map_algebraMap_iff
    ((isAffineOpen_top c.U.toScheme).primeIdealOf ⟨x', trivial⟩).asIdeal.primeCompl
    (c.U.toScheme.presheaf.stalk x')).1 hpm
  rw [← map_mul] at hat
  obtain ⟨⟨u, hu⟩, hu'⟩ := (IsLocalization.eq_iff_exists
    ((isAffineOpen_top c.U.toScheme).primeIdealOf ⟨x', trivial⟩).asIdeal.primeCompl
    (c.U.toScheme.presheaf.stalk x')).1 hat
  refine ⟨u * t, fun h => ?_, ?_⟩
  · rcases (Ideal.IsPrime.mem_or_mem inferInstance h) with h | h
    · exact hu h
    · exact ht h
  · have : u * t * p = u * a := by rw [← hu']; ring
    rw [this]
    exact Ideal.mul_mem_left _ _ ha

end AbelianPetri.LocalLength
