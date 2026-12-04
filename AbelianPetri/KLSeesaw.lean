/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.KLFinite

/-!
# The seesaw, local half (`KL.SeesawOpen`)

An invertible `Q` on `Y × Y` trivial on every fibre `Y × {y}` of `p₂` is trivial over `p₂⁻¹ U` for
an open neighbourhood `U` of every point. At a closed point `z`, on an affine chart `Spec A ∋ z`,
Stacks' degree-`0` kernel model (`exists_away_kernelModel`) gives `g ∉ z` and `D` with
`Γ(fibre, Q) ≃ ker (D ⊗ B)` for every `A_g`-algebra `B`; at every `ℂ`-point the fibre module is
`𝒪_Y`, so all kernels have the same dimension as at `z`, where `D` vanishes; hence `D` vanishes at
every `ℂ`-point of `A_g`, hence on `A_g` (reduced, finite type). The section of `Q` over
`p₂⁻¹ D(g)` attached to `(1, …, 1)` restricts to a nonzero constant on every closed fibre, so its
vanishing locus (closed, with closed image under the proper `p₂`) is empty, and it trivializes `Q`.
A general point specializes to a closed one.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open Stacks.SheafOfModules (pullbackPicardClass pullbackPicardHom)

namespace AbelianPetri
namespace KLSeesaw

/-- The statement of `KL.SeesawOpen`, restated here (definitionally equal). -/
def SeesawOpen : Prop :=
  ∀ (Y : Over (Spec (.of ℂ))) [GrpObj Y] [IsAbelianVariety ℂ Y] (Q : (Y ⊗ Y).left.Modules)
    (hQ : Stacks.SheafOfModules.IsInvertible (Y ⊗ Y).left.presheaf (Y ⊗ Y).left.ringCatIsSheaf Q),
    (∀ y : 𝟙_ (Over (Spec (.of ℂ))) ⟶ Y,
      pullbackPicardClass (lift (𝟙 Y) (toUnit Y ≫ y)).left Q hQ = 0) →
    ∀ z : Y.left, ∃ U : Y.left.Opens, z ∈ U ∧
      Nonempty ((Scheme.Modules.pullback ((snd Y Y).left ⁻¹ᵁ U).ι).obj Q ≅ SheafOfModules.unit _)

/-- Nullstellensatz: a maximal ideal of a finite type `ℂ`-algebra is in the kernel of a `ℂ`-point.
-/
theorem exists_algHom_of_isMaximal {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    (J : Ideal A) [J.IsMaximal] : ∃ φ : A →ₐ[ℂ] ℂ, ∀ x ∈ J, φ x = 0 := by
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := ℂ)
  let := Ideal.Quotient.field J
  have : Module.Finite ℂ (A ⧸ J) := finite_of_finite_type_of_isJacobsonRing ℂ (A ⧸ J)
  have bij := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := A ⧸ J)
  let e : ℂ ≃ₐ[ℂ] A ⧸ J := AlgEquiv.ofBijective (Algebra.ofId ℂ _) bij
  refine ⟨(e.symm : A ⧸ J →ₐ[ℂ] ℂ).comp (Ideal.Quotient.mkₐ ℂ J), fun x hx => ?_⟩
  simp [Ideal.Quotient.eq_zero_iff_mem.2 hx]

/-- Pulling back twice along a factorization. -/
noncomputable def pbIso {W X Z : Scheme.{0}} (k : W ⟶ X) (a : X ⟶ Z) (c : W ⟶ Z) (h : k ≫ a = c)
    (M : Z.Modules) :
    (Scheme.Modules.pullback k).obj ((Scheme.Modules.pullback a).obj M) ≅
      (Scheme.Modules.pullback c).obj M :=
  (Scheme.Modules.pullbackComp k a).app M ≪≫ eqToIso (by rw [h])

/-- An isomorphism of modules is `B`-linear on global sections, for Stacks' `sectionsModule`. -/
noncomputable def sectionsEquivOfIso {X : Scheme.{0}} {B : Type} [CommRing B]
    (f : X ⟶ Spec (.of B)) {M N : X.Modules} (e : M ≅ N) :
    letI := Stacks.Cech.sectionsModule f M ⊤
    letI := Stacks.Cech.sectionsModule f N ⊤
    Γ(M, ⊤) ≃ₗ[B] Γ(N, ⊤) :=
  letI := Stacks.Cech.sectionsModule f M ⊤
  letI := Stacks.Cech.sectionsModule f N ⊤
  { toFun := fun m => e.hom.val.app (op ⊤) m
    invFun := fun n => e.inv.val.app (op ⊤) n
    map_add' := fun a b => map_add _ a b
    map_smul' := fun b m =>
      (e.hom.val.app (op ⊤)).hom.map_smul ((Stacks.Cech.baseRingHom f ⊤).hom b) m
    left_inv := fun m => by
      change (e.hom ≫ e.inv).val.app (op ⊤) m = m
      rw [e.hom_inv_id]
      rfl
    right_inv := fun n => by
      change (e.inv ≫ e.hom).val.app (op ⊤) n = n
      rw [e.inv_hom_id]
      rfl }

/-- A nonzero global function on a scheme whose global functions form a field vanishes nowhere. -/
theorem nonvanishingLocus_unit_eq_univ {X : Scheme.{0}} (hX : IsField Γ(X, ⊤))
    (t : Γ(SheafOfModules.unit X.ringCatSheaf, ⊤)) (ht : t ≠ 0) :
    Stacks.Ample.nonvanishingLocus (SheafOfModules.unit X.ringCatSheaf) t = Set.univ := by
  obtain ⟨b, hb⟩ := hX.mul_inv_cancel (show (show Γ(X, ⊤) from t) ≠ 0 from ht)
  have hs : IsUnit (show Γ(X, ⊤) from t) := (Units.mkOfMulEqOne _ b hb).isUnit
  refine Set.eq_univ_of_forall fun y => ?_
  intro hm
  have hmem := Stacks.Ample.mem_maximalIdeal_of_mem_maximalSmul _ y hm
  have hg := Stacks.Ample.unitStalkFun_Γgerm X y t
  exact IsLocalRing.notMem_maximalIdeal.mpr (hs.map (X.presheaf.Γgerm y).hom) (hg ▸ hmem)

section Square

variable (Y : Over (Spec (.of ℂ)))

/-- The section `x ↦ (x, y)` of `p₂` over the `ℂ`-point `y`. -/
noncomputable abbrev sec (y : 𝟙_ (Over (Spec (.of ℂ))) ⟶ Y) : Y.left ⟶ (Y ⊗ Y).left :=
  (lift (𝟙 Y) (toUnit Y ≫ y)).left

/-- **The fibre of `p₂` over a `ℂ`-point `y` is `Y`**, through `x ↦ (x, y)`. -/
theorem isPullback_sec (y : 𝟙_ (Over (Spec (.of ℂ))) ⟶ Y) :
    IsPullback (sec Y y) Y.hom (snd Y Y).left y.left := by
  have hr : IsPullback (fst Y Y).left (snd Y Y).left Y.hom Y.hom :=
    IsPullback.of_hasPullback Y.hom Y.hom
  have h1 : sec Y y ≫ (snd Y Y).left = Y.hom ≫ y.left := by
    rw [← Over.comp_left, lift_snd, Over.comp_left, KLBaseChange.toUnit_left]
  refine IsPullback.of_right ?_ h1 hr
  have h2 : sec Y y ≫ (fst Y Y).left = 𝟙 Y.left := by
    rw [← Over.comp_left, lift_fst, Over.id_left]
  have h3 : y.left ≫ Y.hom = 𝟙 _ := Over.w y
  rw [h2, h3]
  have : IsIso (𝟙 (𝟙_ (Over (Spec (.of ℂ)))).left) := IsIso.id _
  have : IsIso (𝟙 Y.left) := IsIso.id _
  exact IsPullback.of_horiz_isIso ⟨by simp⟩

/-- A `ℂ`-point of a chart `j : Spec R → Y` gives a cartesian square over `pullback p₂ j`. -/
theorem isPullback_chart {R : Type} [CommRing R] (j : Spec (.of R) ⟶ Y.left) (ψ : R →+* ℂ)
    (hψ : Spec.map (CommRingCat.ofHom ψ) ≫ j ≫ Y.hom = 𝟙 _) :
    ∃ (y : 𝟙_ (Over (Spec (.of ℂ))) ⟶ Y) (gs : Y.left ⟶ pullback (snd Y Y).left j),
      gs ≫ pullback.fst _ _ = sec Y y ∧
        IsPullback gs Y.hom (pullback.snd (snd Y Y).left j) (Spec.map (CommRingCat.ofHom ψ)) := by
  let y : 𝟙_ (Over (Spec (.of ℂ))) ⟶ Y :=
    Over.homMk (Spec.map (CommRingCat.ofHom ψ) ≫ j) (by rw [Category.assoc, hψ]; rfl)
  have hy := isPullback_sec Y y
  refine ⟨y, pullback.lift (sec Y y) (Y.hom ≫ Spec.map (CommRingCat.ofHom ψ))
    (by rw [hy.w, Category.assoc]; rfl), pullback.lift_fst _ _ _, ?_⟩
  refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
  rw [pullback.lift_fst]
  exact hy

theorem chart_cond {R : Type} [CommRing R] [Algebra ℂ R] (j : Spec (.of R) ⟶ Y.left)
    (hj : j ≫ Y.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ R))) (ψ : R →ₐ[ℂ] ℂ) :
    Spec.map (CommRingCat.ofHom (ψ : R →+* ℂ)) ≫ j ≫ Y.hom = 𝟙 _ := by
  rw [hj, ← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.comp_algebraMap,
    Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]

end Square

section Main

variable {Y : Over (Spec (.of ℂ))} [GrpObj Y] [IsAbelianVariety ℂ Y]

set_option maxHeartbeats 800000 in
-- the elaboration of this proof is long
theorem exists_open_of_isClosed (Q : (Y ⊗ Y).left.Modules)
    (hQ : Stacks.SheafOfModules.IsInvertible (Y ⊗ Y).left.presheaf (Y ⊗ Y).left.ringCatIsSheaf Q)
    (hfib : ∀ y : 𝟙_ (Over (Spec (.of ℂ))) ⟶ Y,
      pullbackPicardClass (lift (𝟙 Y) (toUnit Y ≫ y)).left Q hQ = 0)
    (z : Y.left) (hz : IsClosed {z}) : ∃ U : Y.left.Opens, z ∈ U ∧
      Nonempty ((Scheme.Modules.pullback ((snd Y Y).left ⁻¹ᵁ U).ι).obj Q ≅
        SheafOfModules.unit _) := by
  classical
  have hQ' : AlgebraicGeometry.SheafOfModules.IsInvertible (Y ⊗ Y).left.presheaf
      (Y ⊗ Y).left.ringCatSheaf.property Q :=
    Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _ hQ
  have : Stacks.Ample.IsInvertibleModule (Y ⊗ Y).left Q := hQ'
  have triv : ∀ y : 𝟙_ (Over (Spec (.of ℂ))) ⟶ Y,
      Nonempty ((Scheme.Modules.pullback (sec Y y)).obj Q ≅ SheafOfModules.unit _) := fun y =>
    ⟨(Stacks.ProjectiveBundleQuotients.pullbackIso _).app Q ≪≫
      ((Stacks.SheafOfModules.pullbackPicardClass_eq_zero_iff _ Q hQ).1 (hfib y)).some⟩
  have hfield : IsField Γ(Y.left, ⊤) := isField_of_universallyClosed ℂ Y.hom
  have : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  -- the chart `Spec A ∋ z`
  obtain ⟨V, hV, hzV, -⟩ :=
    exists_isAffineOpen_mem_and_subset (show z ∈ (⊤ : Y.left.Opens) from trivial)
  have : IsNoetherianRing Γ(Y.left, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  let Uv : Spec (.of Γ(Y.left, V)) ⟶ Y.left := hV.fromSpec
  let ι : ℂ →+* Γ(Y.left, V) := (Spec.preimage (Uv ≫ Y.hom)).hom
  let : Algebra ℂ Γ(Y.left, V) := ι.toAlgebra
  have hUι : Uv ≫ Y.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(Y.left, V))) :=
    (Spec.map_preimage _).symm
  have hft : Algebra.FiniteType ℂ Γ(Y.left, V) := by
    have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(Y.left, V)))) := by
      rw [← hUι]; infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 this
  -- the family over the chart
  set p₂ := (snd Y Y).left with hp₂
  have : IsProper p₂ := by
    change IsProper (pullback.snd Y.hom Y.hom); infer_instance
  have : Flat p₂ := by
    change Flat (pullback.snd Y.hom Y.hom); infer_instance
  let f0 : pullback p₂ Uv ⟶ Spec (.of Γ(Y.left, V)) := pullback.snd p₂ Uv
  let F0 := (Scheme.Modules.pullback (pullback.fst p₂ Uv)).obj Q
  have : IsLocallyNoetherian (pullback p₂ Uv) := LocallyOfFiniteType.isLocallyNoetherian f0
  have := isFiniteLocallyFreeOfRank_pullback (pullback.fst p₂ Uv) Q 1
  have : F0.IsCoherent := isCoherent_of_isFiniteLocallyFreeOfRank F0 1
  have : F0.IsQuasicoherent :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent F0).1
  have : SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} F0 :=
    SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree F0 1
  have hflat := VectorBundleCodimensionOne.isFlatOver_of_isFiniteLocallyFree f0 F0
  -- the point `y₀` over `z` is maximal
  obtain ⟨y0, hy0⟩ : z ∈ Set.range Uv.base := by
    rw [show Uv.base = hV.fromSpec.base from rfl, hV.range_fromSpec]; exact hzV
  have hy0max : y0.asIdeal.IsMaximal := by
    refine (PrimeSpectrum.isClosed_singleton_iff_isMaximal y0).1 ?_
    have hpre : ({y0} : Set (Spec (.of Γ(Y.left, V)))) = Uv.base ⁻¹' {z} := by
      ext w
      simp only [Set.mem_singleton_iff, Set.mem_preimage]
      constructor
      · rintro rfl; exact hy0
      · intro h; exact Uv.isOpenEmbedding.injective (h.trans hy0.symm)
    have : IsClosed ({y0} : Set (Spec (.of Γ(Y.left, V)))) := by
      rw [hpre]; exact hz.preimage Uv.continuous
    exact this
  -- the kernel model at `y₀`
  obtain ⟨g, hg, r, β, D, hDp, Φ, hnat⟩ :=
    Stacks.AlgebraicGeometry.ProperFlatGlobalSections.exists_away_kernelModel f0 F0 hflat
      y0.asIdeal
  obtain ⟨φ0, hφ0⟩ := exists_algHom_of_isMaximal y0.asIdeal
  have hker0 : RingHom.ker (φ0 : Γ(Y.left, V) →+* ℂ) = y0.asIdeal :=
    (hy0max.eq_of_le (RingHom.ker_ne_top _) (fun x hx => hφ0 x hx)).symm
  have hφ0g : φ0 g ≠ 0 := fun h => hg (hker0 ▸ RingHom.mem_ker.2 h)
  let := Stacks.Cech.sectionsModule Y.hom (SheafOfModules.unit Y.left.ringCatSheaf) ⊤
  -- at every `ℂ`-point of `D(g)` the kernel is `Γ(Y, 𝒪_Y)`
  have hE : ∀ φ : Γ(Y.left, V) →ₐ[ℂ] ℂ, φ g ≠ 0 →
      Nonempty (LinearMap.ker (Matrix.mulVecLin (D.map (φ : Γ(Y.left, V) →+* ℂ))) ≃ₗ[ℂ]
        Γ(SheafOfModules.unit Y.left.ringCatSheaf, ⊤)) := by
    intro φ hφ
    obtain ⟨y, gs, hgs, hsq⟩ := isPullback_chart Y Uv (φ : Γ(Y.left, V) →+* ℂ)
      (chart_cond Y Uv hUι φ)
    exact ⟨(Φ (φ : Γ(Y.left, V) →+* ℂ) (isUnit_iff_ne_zero.2 hφ) hsq).trans
      (sectionsEquivOfIso Y.hom (pbIso gs (pullback.fst p₂ Uv) (sec Y y) hgs Q ≪≫
        (triv y).some))⟩
  have hD0 : D.map (φ0 : Γ(Y.left, V) →+* ℂ) = 0 := by
    ext i j
    exact hφ0 _ (hDp i j)
  obtain ⟨E0⟩ := hE φ0 hφ0g
  have hrk : ∀ φ : Γ(Y.left, V) →ₐ[ℂ] ℂ, φ g ≠ 0 → ∀ i j, φ (D i j) = 0 := by
    intro φ hφ i j
    obtain ⟨E⟩ := hE φ hφ
    have h1 : Module.finrank ℂ (LinearMap.ker (D.map (φ : Γ(Y.left, V) →+* ℂ)).mulVecLin) = r := by
      rw [(E.trans E0.symm).finrank_eq, hD0,
        show Matrix.mulVecLin (0 : Matrix (Fin β) (Fin r) ℂ) = 0 from
          LinearMap.ext fun w => by simp, LinearMap.ker_zero, finrank_top,
        Module.finrank_fin_fun]
    have htop := Submodule.eq_top_of_finrank_eq (h1.trans (Module.finrank_fin_fun ℂ).symm)
    have hv : Pi.single j (1 : ℂ) ∈
        LinearMap.ker (D.map (φ : Γ(Y.left, V) →+* ℂ)).mulVecLin := htop ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_single_one] at hv
    have := congrFun hv i
    simpa using this
  have hr : r ≠ 0 := by
    rintro rfl
    have : Nontrivial Γ(SheafOfModules.unit Y.left.ringCatSheaf, ⊤) := hfield.nontrivial
    obtain ⟨a, b, hab⟩ := exists_pair_ne Γ(SheafOfModules.unit Y.left.ringCatSheaf, ⊤)
    apply hab
    apply E0.symm.injective
    exact Subtype.ext (Subsingleton.elim _ _)
  -- over `A_g`, `D` vanishes
  let Ag := Localization.Away g
  let α := algebraMap Γ(Y.left, V) Ag
  have hftg : Algebra.FiniteType ℂ Ag := by
    have : Algebra.FiniteType Γ(Y.left, V) Ag :=
      IsLocalization.finiteType_of_monoid_fg (Submonoid.powers g) Ag
    exact Algebra.FiniteType.trans hft this
  have hαg : IsUnit (α g) := IsLocalization.Away.algebraMap_isUnit g
  have hEntries : ∀ i j, α (D i j) = 0 := fun i j =>
    Sard.KerDim.eq_zero_of_forall_algHom _ fun ψ => by
      let φ := ψ.comp (IsScalarTower.toAlgHom ℂ Γ(Y.left, V) Ag)
      have hφ : φ g ≠ 0 := (hαg.map ψ).ne_zero
      exact hrk φ hφ i j
  -- the family over `Spec A_g` and its section `(1, …, 1)`
  let j := Spec.map (CommRingCat.ofHom α) ≫ Uv
  have hj : j ≫ Y.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ Ag)) := by
    rw [Category.assoc, hUι, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← IsScalarTower.algebraMap_eq]
  let f1 : pullback p₂ j ⟶ Spec (.of Ag) := pullback.snd p₂ j
  let g1 : pullback p₂ j ⟶ pullback p₂ Uv :=
    pullback.lift (pullback.fst p₂ j) (f1 ≫ Spec.map (CommRingCat.ofHom α))
      (by rw [pullback.condition, Category.assoc])
  have h1 : g1 ≫ pullback.fst p₂ Uv = pullback.fst p₂ j := pullback.lift_fst _ _ _
  have hsq1 : IsPullback g1 f1 (pullback.snd p₂ Uv) (Spec.map (CommRingCat.ofHom α)) :=
    IsPullback.of_right (by rw [h1]; exact IsPullback.of_hasPullback _ _)
      (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback p₂ Uv)
  let v : LinearMap.ker (Matrix.mulVecLin (D.map α)) := ⟨fun _ => 1, by
    rw [LinearMap.mem_ker]
    ext i
    simp [Matrix.mulVec, dotProduct, hEntries]⟩
  let N := (Scheme.Modules.pullback g1).obj F0
  let s : Γ(N, ⊤) := Φ α hαg hsq1 v
  have hF0inv := Cube.isInvertible_pullback (pullback.fst p₂ Uv) Q
  have hNinv := Cube.isInvertible_pullback g1 F0
  have : Stacks.Ample.IsInvertibleModule (pullback p₂ j) N := hNinv
  have hall : ∀ x, x ∈ Stacks.Ample.nonvanishingLocus N s := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x0, hx0⟩ := hcon
    have hC : IsClosed (f1.base '' (Stacks.Ample.nonvanishingLocus N s)ᶜ) :=
      f1.isClosedMap _ (Stacks.NonvanishingOpen.isOpen_nonvanishingLocus _ N s).isClosed_compl
    obtain ⟨_, ⟨x, hxC, rfl⟩, hmcl⟩ := hC.exists_closed_singleton ⟨_, x0, hx0, rfl⟩
    have hmmax : (f1.base x).asIdeal.IsMaximal :=
      (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).1 hmcl
    obtain ⟨ψ, hψ⟩ := exists_algHom_of_isMaximal (f1.base x).asIdeal
    have hkerψ : RingHom.ker (ψ : Ag →+* ℂ) = (f1.base x).asIdeal :=
      (hmmax.eq_of_le (RingHom.ker_ne_top _) (fun x hx => hψ x hx)).symm
    obtain ⟨y, gs, hgs, hsq⟩ := isPullback_chart Y j (ψ : Ag →+* ℂ) (chart_cond Y j hj ψ)
    -- `x` lies on the fibre `gs : Y → pullback p₂ j`
    have hpt : f1.base x = (Spec.map (CommRingCat.ofHom (ψ : Ag →+* ℂ))).base
        (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℂ) := by
      apply PrimeSpectrum.ext
      change (f1.base x).asIdeal = Ideal.comap (ψ : Ag →+* ℂ) ⊥
      rw [← RingHom.ker_eq_comap_bot, hkerψ]
    obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback x _ hpt
    have hxw : gs.base (hsq.isoPullback.inv.base w) = x := by
      rw [← Scheme.Hom.comp_apply, hsq.isoPullback_inv_fst, hw]
    obtain ⟨y', hxw'⟩ : ∃ y', gs.base y' = x := ⟨_, hxw⟩
    apply hxC
    rw [← hxw']
    -- the pulled-back section is a nonzero constant
    have hle : (⊤ : Y.left.Opens) ≤ gs ⁻¹ᵁ ⊤ := le_top
    have hpull := Cube.nonvanishingLocus_pullbackSectionHom_top gs N hle s
    suffices hy' : y' ∈ Stacks.Ample.nonvanishingLocus ((Scheme.Modules.pullback gs).obj N)
        (pullbackSectionHom gs N ⊤ ⊤ hle s) by
      rw [hpull] at hy'; exact hy'
    have hcomp : (gs ≫ g1) ≫ pullback.fst p₂ Uv = sec Y y := by
      rw [Category.assoc, h1, hgs]
    let e2 := pbIso (gs ≫ g1) (pullback.fst p₂ Uv) (sec Y y) hcomp Q ≪≫ (triv y).some
    let w2 : LinearMap.ker (Matrix.mulVecLin (D.map ((ψ : Ag →+* ℂ).comp α))) :=
      ⟨(ψ : Ag →+* ℂ) ∘ (v : Fin r → Ag), by
        have hv := v.2
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
        funext i
        have h := RingHom.map_mulVec (ψ : Ag →+* ℂ) (D.map α) (v : Fin r → Ag) i
        rw [hv, Pi.zero_apply, map_zero, Matrix.map_map] at h
        exact h.symm⟩
    have hw2 : w2 ≠ 0 := by
      intro h
      have := congrFun (congrArg Subtype.val h) ⟨0, Nat.pos_of_ne_zero hr⟩
      simp [w2, v] at this
    have key := hnat α (ψ : Ag →+* ℂ) hαg hsq1 hsq v
    let s2 := Φ ((ψ : Ag →+* ℂ).comp α) (hαg.map (ψ : Ag →+* ℂ))
      (Stacks.Cech.isPullback_comp_specMap α (ψ : Ag →+* ℂ) f0 f1 Y.hom g1 gs hsq1 hsq) w2
    have hs2ne : s2 ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 hw2
    have he2 : (sectionsEquivOfIso Y.hom e2) s2 ≠ 0 :=
      (LinearEquiv.map_ne_zero_iff _).2 hs2ne
    have hU2 := nonvanishingLocus_unit_eq_univ hfield _ he2
    have hU2' : Stacks.Ample.nonvanishingLocus
        ((Scheme.Modules.pullback (gs ≫ g1)).obj F0) s2 = Set.univ :=
      (Cube.nonvanishingLocus_hom_app_top_of_iso e2 s2).symm.trans hU2
    have hU1 := Cube.nonvanishingLocus_hom_app_top_of_iso
      ((Scheme.Modules.pullbackComp gs g1).app F0) (pullbackSectionHom gs N ⊤ ⊤ hle s)
    have hU1' : Stacks.Ample.nonvanishingLocus ((Scheme.Modules.pullback gs).obj N)
        (pullbackSectionHom gs N ⊤ ⊤ hle s) = Set.univ := by
      refine hU1.symm.trans (Eq.trans ?_ hU2')
      congr 1
    rw [hU1']
    trivial
  -- the open `W = j(Spec A_g) ∋ z` and the trivialization over `p₂⁻¹ W`
  let W := j.opensRange
  have hzW : z ∈ W := by
    have hy : y0 ∈ Set.range (PrimeSpectrum.comap α) := by
      rw [PrimeSpectrum.localization_away_comap_range (Localization.Away g) g]
      exact hg
    obtain ⟨z', hz'⟩ := hy
    refine ⟨z', ?_⟩
    change Uv.base ((Spec.map (CommRingCat.ofHom α)).base z') = z
    rw [← hy0]
    exact congrArg Uv.base hz'
  have hrange : Set.range ((p₂ ⁻¹ᵁ W).ι ≫ p₂).base ⊆ Set.range j.base := by
    rintro _ ⟨x, rfl⟩
    exact x.2
  let m : (p₂ ⁻¹ᵁ W).toScheme ⟶ pullback p₂ j :=
    pullback.lift (p₂ ⁻¹ᵁ W).ι (IsOpenImmersion.lift j ((p₂ ⁻¹ᵁ W).ι ≫ p₂) hrange)
      (by rw [IsOpenImmersion.lift_fac])
  have hm : m ≫ pullback.fst p₂ j = (p₂ ⁻¹ᵁ W).ι := pullback.lift_fst _ _ _
  have hlm : (⊤ : (p₂ ⁻¹ᵁ W).toScheme.Opens) ≤ m ⁻¹ᵁ ⊤ := le_top
  let t := pullbackSectionHom m N ⊤ ⊤ hlm s
  have ht : Stacks.Ample.nonvanishingLocus ((Scheme.Modules.pullback m).obj N) t = Set.univ :=
    (Cube.nonvanishingLocus_pullbackSectionHom_top m N hlm s).trans
      (Set.eq_univ_of_forall fun x => hall _)
  let E : (Scheme.Modules.pullback m).obj N ≅ (Scheme.Modules.pullback (p₂ ⁻¹ᵁ W).ι).obj Q :=
    (Scheme.Modules.pullback m).mapIso (pbIso g1 (pullback.fst p₂ Uv) (pullback.fst p₂ j) h1 Q) ≪≫
      pbIso m (pullback.fst p₂ j) (p₂ ⁻¹ᵁ W).ι hm Q
  let L' := (Scheme.Modules.pullback (p₂ ⁻¹ᵁ W).ι).obj Q
  have : AlgebraicGeometry.SheafOfModules.IsInvertible (p₂ ⁻¹ᵁ W).toScheme.presheaf
      (p₂ ⁻¹ᵁ W).toScheme.ringCatSheaf.property L' := Cube.isInvertible_pullback _ Q
  let t' := E.hom.val.app (op ⊤) t
  have ht' : Stacks.Ample.nonvanishingLocus L' t' = Set.univ :=
    (Cube.nonvanishingLocus_hom_app_top_of_iso E t).trans ht
  have hiso := isIso_unitHomEquiv_symm_of_nonvanishingLocus_eq_univ L'
    ((Stacks.NonvanishingSpelling.sectionsEquiv _ L').symm t')
    ((Stacks.NonvanishingSpelling.stalkNonvanishingLocus_symm_eq _ L' t').trans ht')
  exact ⟨W, hzW, ⟨(asIso (L'.unitHomEquiv.symm
    ((Stacks.NonvanishingSpelling.sectionsEquiv _ L').symm t'))).symm⟩⟩

end Main

/-- **`KL.SeesawOpen` holds.** A point specializes to a closed point, whose open neighbourhood
from `exists_open_of_isClosed` contains it. -/
theorem seesawOpen : SeesawOpen := by
  intro Y _ _ Q hQ hfib z
  obtain ⟨z', hz'mem, hz'cl⟩ :=
    (isClosed_closure : IsClosed (closure ({z} : Set Y.left))).exists_closed_singleton
    ⟨z, subset_closure rfl⟩
  obtain ⟨U, hU, he⟩ := exists_open_of_isClosed Q hQ hfib z' hz'cl
  exact ⟨U, (specializes_iff_mem_closure.2 hz'mem).mem_open U.isOpen hU, he⟩

end KLSeesaw
end AbelianPetri
