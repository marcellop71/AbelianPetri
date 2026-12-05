/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.KLSeesaw

/-!
# The seesaw over a reduced base

Let `π : P ⟶ Spec ℂ` be proper and geometrically integral (an abelian variety, for instance) and
`h : T ⟶ Spec ℂ` locally of finite type with `T` **reduced**; `T` may be singular, reducible and
disconnected, and need not be separated or quasi-compact. Write `p₂ : P ×_ℂ T ⟶ T`.

* `exists_open_trivial`: an invertible module `Q` on `P ×_ℂ T` that is trivial on the fibre
  `P × {t}` of every `ℂ`-point `t` of `T` is trivial over `p₂⁻¹ U` for an open neighbourhood `U`
  of every point of `T` (the local half; this is `KLSeesaw.seesawOpen` with the second factor
  `Y` replaced by `T`).
* `nonempty_iso_unit_of_fibres`: if moreover `Q` is trivial along one section `δ` of `p₂`, then
  `Q` is trivial (gluing: Stacks' `Cube.nonempty_iso_unit_of_locally`).
* `nonempty_iso_unit`, `seesaw_point`: the same for a module on, resp. a class in the Picard
  group of, `X ⊗ T` with `X` and `T` objects of `Over (Spec ℂ)`, the section being `t ↦ (o, t)`
  for a `ℂ`-point `o` of `X`; `seesaw_point_eq`, `nonempty_iso`: two classes, resp. two
  invertible modules, with the same restrictions are equal, resp. isomorphic.
* `seesaw`, `seesaw_nonempty_iso_unit`, `seesaw_eq`, `seesaw_nonempty_iso`: the four statements
  for an abelian variety `X` over `ℂ`, the section being `t ↦ (0, t)`.

The proof of the local half follows `KLSeesaw.exists_open_of_isClosed`: on an affine chart
`Spec A` of `T` and at a maximal ideal `𝔪` of `A` containing the given point, Stacks' kernel
model gives `g ∉ 𝔪` and a matrix `D` with entries in `𝔪` computing `Γ` of every base change over
`A_g`; the kernel has the same dimension at every `ℂ`-point, so `D` vanishes at every `ℂ`-point
of `A_g`, hence on `A_g`, which is reduced of finite type; the section attached to `(1, …, 1)`
vanishes nowhere. Since a prime contained in `𝔪` lies in `D(g)`, no closed point of `T` is needed.

## Not proved here

* Nothing is said when `T` is not reduced (the statement is then false: a nontrivial first order
  deformation of `𝒪_X` is trivial on the only fibre and on `{0} × T`).
* The descent form (`Q ≅ p₂^* M` for an invertible `M` on `T`, without a hypothesis on a
  section) is not stated; it follows from `seesaw_eq` applied to `Q` and `p₂^* δ^* Q`.
* The hypothesis is on `ℂ`-points only, which is all the fibres at closed points since `ℂ` is
  algebraically closed; over another field the statement would need the fibres at all closed
  points, and is not treated.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open Stacks.SheafOfModules (pullbackPicardClass pullbackPicardHom)
open scoped CategoryTheory.MonObj

namespace AbelianPetri
namespace Spectral
namespace SeesawReduced

open KLSeesaw (exists_algHom_of_isMaximal pbIso sectionsEquivOfIso nonvanishingLocus_unit_eq_univ)

section Fibre

variable {P T : Scheme.{0}} (π : P ⟶ Spec (.of ℂ)) (h : T ⟶ Spec (.of ℂ))

/-- The inclusion `x ↦ (x, t)` of the fibre of `p₂ : P ×_ℂ T ⟶ T` over a `ℂ`-point `t`. -/
noncomputable def fibre (t : Spec (.of ℂ) ⟶ T) (ht : t ≫ h = 𝟙 _) : P ⟶ pullback π h :=
  pullback.lift (𝟙 P) (π ≫ t) (by rw [Category.id_comp, Category.assoc, ht, Category.comp_id])

@[reassoc (attr := simp)]
theorem fibre_fst (t : Spec (.of ℂ) ⟶ T) (ht : t ≫ h = 𝟙 _) :
    fibre π h t ht ≫ pullback.fst π h = 𝟙 P :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem fibre_snd (t : Spec (.of ℂ) ⟶ T) (ht : t ≫ h = 𝟙 _) :
    fibre π h t ht ≫ pullback.snd π h = π ≫ t :=
  pullback.lift_snd _ _ _

/-- **The fibre of `p₂` over a `ℂ`-point `t` is `P`**, through `x ↦ (x, t)`. -/
theorem isPullback_fibre (t : Spec (.of ℂ) ⟶ T) (ht : t ≫ h = 𝟙 _) :
    IsPullback (fibre π h t ht) π (pullback.snd π h) t := by
  refine IsPullback.of_right ?_ (fibre_snd π h t ht) (IsPullback.of_hasPullback π h)
  rw [fibre_fst, ht]
  have : IsIso (𝟙 (Spec (.of ℂ))) := IsIso.id _
  have : IsIso (𝟙 P) := IsIso.id _
  exact IsPullback.of_horiz_isIso ⟨by simp⟩

/-- A `ℂ`-point of a chart `j : Spec R ⟶ T` gives a cartesian square over `pullback p₂ j`. -/
theorem isPullback_chart {R : Type} [CommRing R] (j : Spec (.of R) ⟶ T) (ψ : R →+* ℂ)
    (hψ : Spec.map (CommRingCat.ofHom ψ) ≫ j ≫ h = 𝟙 _) :
    ∃ (t : Spec (.of ℂ) ⟶ T) (ht : t ≫ h = 𝟙 _) (gs : P ⟶ pullback (pullback.snd π h) j),
      gs ≫ pullback.fst _ _ = fibre π h t ht ∧
        IsPullback gs π (pullback.snd (pullback.snd π h) j)
          (Spec.map (CommRingCat.ofHom ψ)) := by
  have ht : (Spec.map (CommRingCat.ofHom ψ) ≫ j) ≫ h = 𝟙 _ := by rw [Category.assoc, hψ]
  have hy := isPullback_fibre π h _ ht
  refine ⟨_, ht, pullback.lift (fibre π h _ ht) (π ≫ Spec.map (CommRingCat.ofHom ψ))
    (by rw [hy.w, Category.assoc]), pullback.lift_fst _ _ _, ?_⟩
  refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
  rw [pullback.lift_fst]
  exact hy

theorem chart_cond {R : Type} [CommRing R] [Algebra ℂ R] (j : Spec (.of R) ⟶ T)
    (hj : j ≫ h = Spec.map (CommRingCat.ofHom (algebraMap ℂ R))) (ψ : R →ₐ[ℂ] ℂ) :
    Spec.map (CommRingCat.ofHom (ψ : R →+* ℂ)) ≫ j ≫ h = 𝟙 _ := by
  rw [hj, ← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.comp_algebraMap,
    Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]

end Fibre

section Local

variable {P T : Scheme.{0}} (π : P ⟶ Spec (.of ℂ)) (h : T ⟶ Spec (.of ℂ))

/-- **The seesaw over a reduced base, local half.** `P` proper and integral over `ℂ`, `T` reduced
and locally of finite type over `ℂ`: an invertible module on `P ×_ℂ T` trivial on the fibre over
every `ℂ`-point of `T` is trivial over `p₂⁻¹ U` for an open neighbourhood `U` of every point. -/
theorem exists_open_trivial [IsProper π] [IsIntegral P] [IsReduced T] [LocallyOfFiniteType h]
    (Q : (pullback π h).Modules) [Stacks.Ample.IsInvertibleModule (pullback π h) Q]
    (triv : ∀ (t : Spec (.of ℂ) ⟶ T) (ht : t ≫ h = 𝟙 _),
      Nonempty ((Scheme.Modules.pullback (fibre π h t ht)).obj Q ≅ SheafOfModules.unit _))
    (z : T) : ∃ U : T.Opens, z ∈ U ∧
      Nonempty ((Scheme.Modules.pullback ((pullback.snd π h) ⁻¹ᵁ U).ι).obj Q ≅
        SheafOfModules.unit _) := by
  classical
  have hfield : IsField Γ(P, ⊤) := isField_of_universallyClosed ℂ π
  have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian h
  -- the chart `Spec A ∋ z`
  obtain ⟨V, hV, hzV, -⟩ :=
    exists_isAffineOpen_mem_and_subset (show z ∈ (⊤ : T.Opens) from trivial)
  have : IsNoetherianRing Γ(T, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  let Uv : Spec (.of Γ(T, V)) ⟶ T := hV.fromSpec
  let ι₀ : ℂ →+* Γ(T, V) := (Spec.preimage (Uv ≫ h)).hom
  let : Algebra ℂ Γ(T, V) := ι₀.toAlgebra
  have hU₀ : Uv ≫ h = Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(T, V))) :=
    (Spec.map_preimage _).symm
  have hft : Algebra.FiniteType ℂ Γ(T, V) := by
    have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(T, V)))) := by
      rw [← hU₀]; infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 this
  -- the family over the chart
  set p₂ := pullback.snd π h with hp₂
  have : Flat π := inferInstance
  let f0 : pullback p₂ Uv ⟶ Spec (.of Γ(T, V)) := pullback.snd p₂ Uv
  let F0 := (Scheme.Modules.pullback (pullback.fst p₂ Uv)).obj Q
  have : IsLocallyNoetherian (pullback p₂ Uv) := LocallyOfFiniteType.isLocallyNoetherian f0
  have := isFiniteLocallyFreeOfRank_pullback (pullback.fst p₂ Uv) Q 1
  have : F0.IsCoherent := isCoherent_of_isFiniteLocallyFreeOfRank F0 1
  have : F0.IsQuasicoherent :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent F0).1
  have : SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} F0 :=
    SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree F0 1
  have hflat := VectorBundleCodimensionOne.isFlatOver_of_isFiniteLocallyFree f0 F0
  -- a maximal ideal `𝔪` of `A` containing the point `y₀` over `z`
  obtain ⟨y0, hy0⟩ : z ∈ Set.range Uv.base := by
    rw [show Uv.base = hV.fromSpec.base from rfl, hV.range_fromSpec]; exact hzV
  obtain ⟨𝔪, h𝔪, hy0𝔪⟩ := Ideal.exists_le_maximal y0.asIdeal y0.2.ne_top
  -- the kernel model at `𝔪`
  obtain ⟨g, hg, r, β, D, hDp, Φ, hnat⟩ :=
    Stacks.AlgebraicGeometry.ProperFlatGlobalSections.exists_away_kernelModel f0 F0 hflat 𝔪
  obtain ⟨φ0, hφ0⟩ := exists_algHom_of_isMaximal 𝔪
  have hker0 : RingHom.ker (φ0 : Γ(T, V) →+* ℂ) = 𝔪 :=
    (h𝔪.eq_of_le (RingHom.ker_ne_top _) (fun x hx => hφ0 x hx)).symm
  have hφ0g : φ0 g ≠ 0 := fun h' => hg (hker0 ▸ RingHom.mem_ker.2 h')
  let := Stacks.Cech.sectionsModule π (SheafOfModules.unit P.ringCatSheaf) ⊤
  -- at every `ℂ`-point of `D(g)` the kernel is `Γ(P, 𝒪_P)`
  have hE : ∀ φ : Γ(T, V) →ₐ[ℂ] ℂ, φ g ≠ 0 →
      Nonempty (LinearMap.ker (Matrix.mulVecLin (D.map (φ : Γ(T, V) →+* ℂ))) ≃ₗ[ℂ]
        Γ(SheafOfModules.unit P.ringCatSheaf, ⊤)) := by
    intro φ hφ
    obtain ⟨t, ht, gs, hgs, hsq⟩ := isPullback_chart π h Uv (φ : Γ(T, V) →+* ℂ)
      (chart_cond h Uv hU₀ φ)
    exact ⟨(Φ (φ : Γ(T, V) →+* ℂ) (isUnit_iff_ne_zero.2 hφ) hsq).trans
      (sectionsEquivOfIso π (pbIso gs (pullback.fst p₂ Uv) (fibre π h t ht) hgs Q ≪≫
        (triv t ht).some))⟩
  have hD0 : D.map (φ0 : Γ(T, V) →+* ℂ) = 0 := by
    ext i j
    exact hφ0 _ (hDp i j)
  obtain ⟨E0⟩ := hE φ0 hφ0g
  have hrk : ∀ φ : Γ(T, V) →ₐ[ℂ] ℂ, φ g ≠ 0 → ∀ i j, φ (D i j) = 0 := by
    intro φ hφ i j
    obtain ⟨E⟩ := hE φ hφ
    have h1 : Module.finrank ℂ (LinearMap.ker (D.map (φ : Γ(T, V) →+* ℂ)).mulVecLin) = r := by
      rw [(E.trans E0.symm).finrank_eq, hD0,
        show Matrix.mulVecLin (0 : Matrix (Fin β) (Fin r) ℂ) = 0 from
          LinearMap.ext fun w => by simp, LinearMap.ker_zero, finrank_top,
        Module.finrank_fin_fun]
    have htop := Submodule.eq_top_of_finrank_eq (h1.trans (Module.finrank_fin_fun ℂ).symm)
    have hv : Pi.single j (1 : ℂ) ∈
        LinearMap.ker (D.map (φ : Γ(T, V) →+* ℂ)).mulVecLin := htop ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_single_one] at hv
    have := congrFun hv i
    simpa using this
  have hr : r ≠ 0 := by
    rintro rfl
    have : Nontrivial Γ(SheafOfModules.unit P.ringCatSheaf, ⊤) := hfield.nontrivial
    obtain ⟨a, b, hab⟩ := exists_pair_ne Γ(SheafOfModules.unit P.ringCatSheaf, ⊤)
    apply hab
    apply E0.symm.injective
    exact Subtype.ext (Subsingleton.elim _ _)
  -- over `A_g`, reduced of finite type, `D` vanishes
  let Ag := Localization.Away g
  let α := algebraMap Γ(T, V) Ag
  have hftg : Algebra.FiniteType ℂ Ag := by
    have : Algebra.FiniteType Γ(T, V) Ag :=
      IsLocalization.finiteType_of_monoid_fg (Submonoid.powers g) Ag
    exact Algebra.FiniteType.trans hft this
  have hred : IsReduced Ag := inferInstance
  have hαg : IsUnit (α g) := IsLocalization.Away.algebraMap_isUnit g
  have hEntries : ∀ i j, α (D i j) = 0 := fun i j =>
    Sard.KerDim.eq_zero_of_forall_algHom _ fun ψ => by
      let φ := ψ.comp (IsScalarTower.toAlgHom ℂ Γ(T, V) Ag)
      have hφ : φ g ≠ 0 := (hαg.map ψ).ne_zero
      exact hrk φ hφ i j
  -- the family over `Spec A_g` and its section `(1, …, 1)`
  let j := Spec.map (CommRingCat.ofHom α) ≫ Uv
  have hj : j ≫ h = Spec.map (CommRingCat.ofHom (algebraMap ℂ Ag)) := by
    rw [Category.assoc, hU₀, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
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
    obtain ⟨t, ht, gs, hgs, hsq⟩ := isPullback_chart π h j (ψ : Ag →+* ℂ) (chart_cond h j hj ψ)
    -- `x` lies on the fibre `gs : P → pullback p₂ j`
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
    have hle : (⊤ : P.Opens) ≤ gs ⁻¹ᵁ ⊤ := le_top
    have hpull := Cube.nonvanishingLocus_pullbackSectionHom_top gs N hle s
    suffices hy' : y' ∈ Stacks.Ample.nonvanishingLocus ((Scheme.Modules.pullback gs).obj N)
        (pullbackSectionHom gs N ⊤ ⊤ hle s) by
      rw [hpull] at hy'; exact hy'
    have hcomp : (gs ≫ g1) ≫ pullback.fst p₂ Uv = fibre π h t ht := by
      rw [Category.assoc, h1, hgs]
    let e2 := pbIso (gs ≫ g1) (pullback.fst p₂ Uv) (fibre π h t ht) hcomp Q ≪≫ (triv t ht).some
    let w2 : LinearMap.ker (Matrix.mulVecLin (D.map ((ψ : Ag →+* ℂ).comp α))) :=
      ⟨(ψ : Ag →+* ℂ) ∘ (v : Fin r → Ag), by
        have hv := v.2
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
        funext i
        have h' := RingHom.map_mulVec (ψ : Ag →+* ℂ) (D.map α) (v : Fin r → Ag) i
        rw [hv, Pi.zero_apply, map_zero, Matrix.map_map] at h'
        exact h'.symm⟩
    have hw2 : w2 ≠ 0 := by
      intro h'
      have := congrFun (congrArg Subtype.val h') ⟨0, Nat.pos_of_ne_zero hr⟩
      simp [w2, v] at this
    have key := hnat α (ψ : Ag →+* ℂ) hαg hsq1 hsq v
    let s2 := Φ ((ψ : Ag →+* ℂ).comp α) (hαg.map (ψ : Ag →+* ℂ))
      (Stacks.Cech.isPullback_comp_specMap α (ψ : Ag →+* ℂ) f0 f1 π g1 gs hsq1 hsq) w2
    have hs2ne : s2 ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 hw2
    have he2 : (sectionsEquivOfIso π e2) s2 ≠ 0 :=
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
      exact fun hc => hg (hy0𝔪 hc)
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

/-- **The seesaw over a reduced base.** `P` proper and geometrically integral over `ℂ`, `T`
reduced and locally of finite type over `ℂ`: an invertible module on `P ×_ℂ T` trivial on the
fibre over every `ℂ`-point of `T` and along one section `δ` of `p₂` is trivial. -/
theorem nonempty_iso_unit_of_fibres [IsProper π] [GeometricallyIntegral π] [IsReduced T]
    [LocallyOfFiniteType h] (Q : (pullback π h).Modules)
    [Stacks.Ample.IsInvertibleModule (pullback π h) Q]
    (triv : ∀ (t : Spec (.of ℂ) ⟶ T) (ht : t ≫ h = 𝟙 _),
      Nonempty ((Scheme.Modules.pullback (fibre π h t ht)).obj Q ≅ SheafOfModules.unit _))
    (δ : T ⟶ pullback π h) (hδ : δ ≫ pullback.snd π h = 𝟙 T)
    (hδQ : Nonempty ((Scheme.Modules.pullback δ).obj Q ≅ SheafOfModules.unit _)) :
    Nonempty (Q ≅ SheafOfModules.unit _) := by
  have : IsIntegral P := GeometricallyIntegral.isIntegral_of_subsingleton π
  exact Cube.nonempty_iso_unit_of_locally π h Q δ hδ hδQ (exists_open_trivial π h Q triv)

end Local

section Over

variable (X T : Over (Spec (.of ℂ)))

/-- The fibre inclusion of the monoidal product `X ⊗ T` is `fibre`. -/
theorem lift_left_eq_fibre (t : 𝟙_ (Over (Spec (.of ℂ))) ⟶ T) :
    (lift (𝟙 X) (toUnit X ≫ t)).left = fibre X.hom T.hom t.left (Over.w t) := by
  refine pullback.hom_ext ?_ ?_
  · rw [fibre_fst]
    change (lift (𝟙 X) (toUnit X ≫ t)).left ≫ (fst X T).left = _
    rw [← Over.comp_left, lift_fst, Over.id_left]
  · rw [fibre_snd]
    change (lift (𝟙 X) (toUnit X ≫ t)).left ≫ (snd X T).left = _
    rw [← Over.comp_left, lift_snd, Over.comp_left, KLBaseChange.toUnit_left]

variable [IsProper X.hom] [GeometricallyIntegral X.hom] [IsReduced T.left]
  [LocallyOfFiniteType T.hom]

/-- **The seesaw over a reduced base, for modules.** `X` proper and geometrically integral over
`ℂ` with a `ℂ`-point `o`, `T` reduced and locally of finite type over `ℂ`: an invertible module
on `X × T` trivial on `X × {t}` for every `ℂ`-point `t` of `T` and on `{o} × T` is trivial. -/
theorem nonempty_iso_unit (o : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (Q : (X ⊗ T).left.Modules)
    [Stacks.Ample.IsInvertibleModule (X ⊗ T).left Q]
    (hfib : ∀ t : 𝟙_ (Over (Spec (.of ℂ))) ⟶ T,
      Nonempty ((Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ t)).left).obj Q ≅
        SheafOfModules.unit _))
    (hzero : Nonempty ((Scheme.Modules.pullback (lift (toUnit T ≫ o) (𝟙 T)).left).obj Q ≅
      SheafOfModules.unit _)) :
    Nonempty (Q ≅ SheafOfModules.unit _) := by
  have : Stacks.Ample.IsInvertibleModule (pullback X.hom T.hom) Q := ‹_›
  refine nonempty_iso_unit_of_fibres X.hom T.hom Q (fun t ht => ?_)
    (lift (toUnit T ≫ o) (𝟙 T)).left ?_ hzero
  · have := hfib (Over.homMk t ht)
    rw [lift_left_eq_fibre] at this
    exact this
  · change (lift (toUnit T ≫ o) (𝟙 T)).left ≫ (snd X T).left = 𝟙 T.left
    rw [← Over.comp_left, lift_snd, Over.id_left]

/-- **The seesaw over a reduced base, in the Picard group.** A class in `Pic (X × T)` that
vanishes on `X × {t}` for every `ℂ`-point `t` of `T` and on `{o} × T` is zero. -/
theorem seesaw_point (o : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (c : (X ⊗ T).left.picardGroup)
    (hfib : ∀ t : 𝟙_ (Over (Spec (.of ℂ))) ⟶ T,
      pullbackPicardHom (lift (𝟙 X) (toUnit X ≫ t)).left c = 0)
    (hzero : pullbackPicardHom (lift (toUnit T ≫ o) (𝟙 T)).left c = 0) : c = 0 := by
  obtain ⟨Q, hQ, rfl⟩ :=
    Stacks.SheafOfModules.exists_picardClass_eq (X ⊗ T).left.presheaf (X ⊗ T).left.ringCatIsSheaf c
  have hQ' : AlgebraicGeometry.SheafOfModules.IsInvertible (X ⊗ T).left.presheaf
      (X ⊗ T).left.ringCatSheaf.property Q :=
    Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _ hQ
  have : Stacks.Ample.IsInvertibleModule (X ⊗ T).left Q := hQ'
  have key : ∀ {A : Scheme.{0}} (φ : A ⟶ (X ⊗ T).left),
      pullbackPicardHom φ (Stacks.SheafOfModules.picardClass (X ⊗ T).left.presheaf
        (X ⊗ T).left.ringCatIsSheaf Q hQ) = 0 →
      Nonempty ((Scheme.Modules.pullback φ).obj Q ≅ SheafOfModules.unit _) := fun φ hφ =>
    ⟨(Stacks.ProjectiveBundleQuotients.pullbackIso φ).app Q ≪≫
      ((Stacks.SheafOfModules.pullbackPicardClass_eq_zero_iff φ Q hQ).1
        ((KL.pullbackPicardHom_picardClass φ Q hQ).symm.trans hφ)).some⟩
  obtain ⟨e⟩ := nonempty_iso_unit X T o Q (fun t => key _ (hfib t)) (key _ hzero)
  exact (Stacks.SheafOfModules.picardClass_eq_zero_iff _ _ _ _).2 ⟨e⟩

/-- **Corollary.** Two classes in `Pic (X × T)` with the same restriction to `X × {t}` for every
`ℂ`-point `t` of `T` and to `{o} × T` are equal. -/
theorem seesaw_point_eq (o : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (c₁ c₂ : (X ⊗ T).left.picardGroup)
    (hfib : ∀ t : 𝟙_ (Over (Spec (.of ℂ))) ⟶ T,
      pullbackPicardHom (lift (𝟙 X) (toUnit X ≫ t)).left c₁ =
        pullbackPicardHom (lift (𝟙 X) (toUnit X ≫ t)).left c₂)
    (hzero : pullbackPicardHom (lift (toUnit T ≫ o) (𝟙 T)).left c₁ =
      pullbackPicardHom (lift (toUnit T ≫ o) (𝟙 T)).left c₂) : c₁ = c₂ :=
  sub_eq_zero.1 (seesaw_point X T o (c₁ - c₂)
    (fun t => by rw [map_sub, hfib t, sub_self]) (by rw [map_sub, hzero, sub_self]))

/-- The class of a pullback depends only on the isomorphism class of the pulled-back module. -/
theorem pullbackPicardHom_eq_of_iso {A C : Scheme.{0}} (φ : A ⟶ C) (N₁ N₂ : C.Modules)
    (hN₁ : Stacks.SheafOfModules.IsInvertible C.presheaf C.ringCatIsSheaf N₁)
    (hN₂ : Stacks.SheafOfModules.IsInvertible C.presheaf C.ringCatIsSheaf N₂)
    (e : Nonempty ((Scheme.Modules.pullback φ).obj N₁ ≅ (Scheme.Modules.pullback φ).obj N₂)) :
    pullbackPicardHom φ (Stacks.SheafOfModules.picardClass C.presheaf C.ringCatIsSheaf N₁ hN₁) =
      pullbackPicardHom φ
        (Stacks.SheafOfModules.picardClass C.presheaf C.ringCatIsSheaf N₂ hN₂) := by
  rw [KL.pullbackPicardHom_picardClass, KL.pullbackPicardHom_picardClass]
  exact (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).2
    ⟨((Stacks.ProjectiveBundleQuotients.pullbackIso φ).app N₁).symm ≪≫ e.some ≪≫
      (Stacks.ProjectiveBundleQuotients.pullbackIso φ).app N₂⟩

/-- **Corollary, for modules.** Two invertible modules on `X × T` that are isomorphic on
`X × {t}` for every `ℂ`-point `t` of `T` and on `{o} × T` are isomorphic. -/
theorem nonempty_iso (o : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (N₁ N₂ : (X ⊗ T).left.Modules)
    (hN₁ : Stacks.SheafOfModules.IsInvertible (X ⊗ T).left.presheaf
      (X ⊗ T).left.ringCatIsSheaf N₁)
    (hN₂ : Stacks.SheafOfModules.IsInvertible (X ⊗ T).left.presheaf
      (X ⊗ T).left.ringCatIsSheaf N₂)
    (hfib : ∀ t : 𝟙_ (Over (Spec (.of ℂ))) ⟶ T,
      Nonempty ((Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ t)).left).obj N₁ ≅
        (Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ t)).left).obj N₂))
    (hzero : Nonempty ((Scheme.Modules.pullback (lift (toUnit T ≫ o) (𝟙 T)).left).obj N₁ ≅
      (Scheme.Modules.pullback (lift (toUnit T ≫ o) (𝟙 T)).left).obj N₂)) :
    Nonempty (N₁ ≅ N₂) :=
  (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ hN₁ hN₂).1
    (seesaw_point_eq X T o _ _
      (fun t => pullbackPicardHom_eq_of_iso _ N₁ N₂ hN₁ hN₂ (hfib t))
      (pullbackPicardHom_eq_of_iso _ N₁ N₂ hN₁ hN₂ hzero))

end Over

section Abelian

variable (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X] (T : Over (Spec (.of ℂ)))
  [IsReduced T.left] [LocallyOfFiniteType T.hom]

/-- **The seesaw theorem for `X × T`**, `X` an abelian variety over `ℂ` and `T` reduced and
locally of finite type over `ℂ` (possibly singular, reducible, disconnected): a class in
`Pic (X × T)` that vanishes on `X × {t}` (`x ↦ (x, t)`) for every `ℂ`-point `t` of `T` and on
`{0} × T` (`t ↦ (0, t)`) is zero. -/
theorem seesaw (c : (X ⊗ T).left.picardGroup)
    (hfib : ∀ t : 𝟙_ (Over (Spec (.of ℂ))) ⟶ T,
      pullbackPicardHom (lift (𝟙 X) (toUnit X ≫ t)).left c = 0)
    (hzero : pullbackPicardHom (lift (toUnit T ≫ η[X]) (𝟙 T)).left c = 0) : c = 0 :=
  seesaw_point X T η[X] c hfib hzero

/-- **Corollary.** Two classes in `Pic (X × T)` with the same restriction to every `X × {t}` and
to `{0} × T` are equal. -/
theorem seesaw_eq (c₁ c₂ : (X ⊗ T).left.picardGroup)
    (hfib : ∀ t : 𝟙_ (Over (Spec (.of ℂ))) ⟶ T,
      pullbackPicardHom (lift (𝟙 X) (toUnit X ≫ t)).left c₁ =
        pullbackPicardHom (lift (𝟙 X) (toUnit X ≫ t)).left c₂)
    (hzero : pullbackPicardHom (lift (toUnit T ≫ η[X]) (𝟙 T)).left c₁ =
      pullbackPicardHom (lift (toUnit T ≫ η[X]) (𝟙 T)).left c₂) : c₁ = c₂ :=
  seesaw_point_eq X T η[X] c₁ c₂ hfib hzero

/-- **Corollary, for modules.** Two invertible modules on `X × T` that are isomorphic on every
`X × {t}` and on `{0} × T` are isomorphic. -/
theorem seesaw_nonempty_iso (N₁ N₂ : (X ⊗ T).left.Modules)
    (hN₁ : Stacks.SheafOfModules.IsInvertible (X ⊗ T).left.presheaf
      (X ⊗ T).left.ringCatIsSheaf N₁)
    (hN₂ : Stacks.SheafOfModules.IsInvertible (X ⊗ T).left.presheaf
      (X ⊗ T).left.ringCatIsSheaf N₂)
    (hfib : ∀ t : 𝟙_ (Over (Spec (.of ℂ))) ⟶ T,
      Nonempty ((Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ t)).left).obj N₁ ≅
        (Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ t)).left).obj N₂))
    (hzero : Nonempty ((Scheme.Modules.pullback (lift (toUnit T ≫ η[X]) (𝟙 T)).left).obj N₁ ≅
      (Scheme.Modules.pullback (lift (toUnit T ≫ η[X]) (𝟙 T)).left).obj N₂)) :
    Nonempty (N₁ ≅ N₂) :=
  nonempty_iso X T η[X] N₁ N₂ hN₁ hN₂ hfib hzero

/-- The module form of `seesaw`: an invertible module on `X × T` trivial on every `X × {t}` and
on `{0} × T` is trivial. -/
theorem seesaw_nonempty_iso_unit (Q : (X ⊗ T).left.Modules)
    [Stacks.Ample.IsInvertibleModule (X ⊗ T).left Q]
    (hfib : ∀ t : 𝟙_ (Over (Spec (.of ℂ))) ⟶ T,
      Nonempty ((Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ t)).left).obj Q ≅
        SheafOfModules.unit _))
    (hzero : Nonempty ((Scheme.Modules.pullback (lift (toUnit T ≫ η[X]) (𝟙 T)).left).obj Q ≅
      SheafOfModules.unit _)) :
    Nonempty (Q ≅ SheafOfModules.unit _) :=
  nonempty_iso_unit X T η[X] Q hfib hzero

end Abelian

end SeesawReduced
end Spectral
end AbelianPetri
