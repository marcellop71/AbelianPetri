/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.KLGroup
import StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.FlatTower
import StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.GoodLocus
import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionCorrespondence
import StacksFrontier.AlgebraicGeometry.Descent.EffectiveEpi.QuasicoherentSectionsEqualizer.GlobalSections
import StacksFrontier.AlgebraicGeometry.Chow.ProjectiveBundleFormula.FreeTower.Hyperplane
import StacksFrontier.AlgebraicGeometry.CohomologyZeroLinear.Basic

/-!
# Proposizione 1.8 on two explicit families: linear deformations and translations

* `linearDeform ht s`: `V(t + ε s) ⊂ X[ε]`; flat (`linearZero_flat`, Stacks 062Y (3) along the
  closed
  fibre `σ : X → X[ε]`) and with closed fibre `C_t` (`linearDeformFibre`);
  `isLinearDeformation_linearDeform` by construction.
* `translationDeform L t ξ`: `C × Spec ℂ[ε] → X[ε]`, `(c, ε) ↦ c + ε ξ`, for a tangent vector `ξ`
  of `X` at the origin; `isTrivialDeformation_translationDeform` by construction. `isIso_shear`:
  `x ↦ x + ε ξ` is an automorphism of `X[ε]` over `ℂ[ε]`.
* `EmbeddedFirstOrder.translate`: any embedded deformation translated by `ξ`.
* `normalOfLinear`: `H⁰(X, L) → H⁰(C, N_C)`, `s ↦ s|_C` (`N_C = L|_C`).
* `deformPW`, `deformSpans_deformPW`: the piecewise `deform`, and `Sard.DeformSpans` for it from
  the spanning statement `NormalSpanning`.
* `Pareschi18Explicit`: Prop. 1.8 on these two families, with a normal map `nT` of the
  translations; `pareschi18For_of_explicit`, `corollary19_of_explicit`. `normalSpanning_of`:
  spanning from `RestrictionCodim` (the restrictions have codimension ≤ 2 in `H⁰(N_C)`) and
  `TranslationsIndependent`. `mainTheorem_of_64`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AbelianPetri
namespace InfBN

/-- The ideals of `k[ε]`. -/
theorem ideal_dualNumber_cases {k : Type*} [Field k] (I : Ideal (DualNumber k)) :
    I = ⊥ ∨ I = ⊤ ∨ I = Ideal.span {(DualNumber.eps : DualNumber k)} := by
  by_cases hu : ∃ a ∈ I, TrivSqZeroExt.fst a ≠ 0
  · obtain ⟨a, ha, h0⟩ := hu
    refine Or.inr (Or.inl (Ideal.eq_top_of_isUnit_mem I ha ?_))
    exact TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (isUnit_iff_ne_zero.2 h0)
  push Not at hu
  have hform : ∀ a : DualNumber k, TrivSqZeroExt.fst a = 0 →
      a = TrivSqZeroExt.inl (TrivSqZeroExt.snd a) * DualNumber.eps := by
    intro a ha
    ext <;> simp [ha]
  by_cases hz : I = ⊥
  · exact Or.inl hz
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hz
  have hs : TrivSqZeroExt.snd a ≠ 0 := by
    intro h; apply ha0; rw [hform a (hu a ha), h]; simp
  refine Or.inr (Or.inr (le_antisymm ?_ ?_))
  · intro x hx
    rw [hform x (hu x hx)]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    have : (DualNumber.eps : DualNumber k) = TrivSqZeroExt.inl (TrivSqZeroExt.snd a)⁻¹ * a := by
      ext <;> simp [hu a ha, hs]
    rw [this]
    exact Ideal.mul_mem_left _ _ ha

variable (X : Over (Spec (.of ℂ))) (L : X.left.Modules)

/-- `X[ε] = X ×_ℂ Spec ℂ[ε]`. -/
noncomputable abbrev Xeps : Scheme := pullback X.hom dualStructure

/-- `ε ∈ Γ(X[ε], 𝒪)`. -/
noncomputable def epsX : Γ(Xeps X, ⊤) :=
  (pullback.snd X.hom dualStructure).appTop
    ((Scheme.ΓSpecIso (.of (DualNumber ℂ))).inv.hom DualNumber.eps)

/-- `pr^* s ∈ Γ(X[ε], L[ε])`. -/
noncomputable def pullSec (s : Γ(L, ⊤)) : Γ(Sard.epsBundle X L, ⊤) :=
  pullbackGlobalSections (pullback.fst X.hom dualStructure) L s

/-- `t + ε s`. -/
noncomputable def epsSection (t s : Γ(L, ⊤)) : Γ(Sard.epsBundle X L, ⊤) :=
  pullSec X L t + epsX X • pullSec X L s

/-- `V(t + ε s) ⊂ X[ε]`. -/
noncomputable abbrev linearZero (t s : Γ(L, ⊤)) : (Xeps X).IdealSheafData :=
  Stacks.RegularSectionSequence.zeroScheme (Xeps X) (Sard.epsBundle X L) (epsSection X L t s)

theorem dualClosedPoint_comp_dualStructure : dualClosedPoint ≫ dualStructure = 𝟙 _ := by
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1

/-- The closed fibre `σ : X → X[ε]`. -/
noncomputable def sigma : X.left ⟶ Xeps X :=
  pullback.lift (𝟙 _) (X.hom ≫ dualClosedPoint)
    (by rw [Category.id_comp, Category.assoc, dualClosedPoint_comp_dualStructure, Category.comp_id])

@[reassoc (attr := simp)] theorem sigma_fst : sigma X ≫ pullback.fst _ _ = 𝟙 _ := pullback.lift_fst
    _ _ _
@[reassoc (attr := simp)] theorem sigma_snd : sigma X ≫ pullback.snd _ _ = X.hom ≫
    dualClosedPoint :=
  pullback.lift_snd _ _ _

/-- `X` is the closed fibre of `X[ε]`. -/
theorem isPullback_sigma :
    IsPullback (sigma X) X.hom (pullback.snd X.hom dualStructure) dualClosedPoint := by
  refine IsPullback.of_right ?_ (sigma_snd X) (IsPullback.of_hasPullback X.hom dualStructure)
  rw [sigma_fst, dualClosedPoint_comp_dualStructure]
  exact IsPullback.of_horiz_isIso ⟨by simp⟩

theorem sigma_appTop_epsX : (sigma X).appTop (epsX X) = 0 := by
  have h1 : (sigma X).appTop (epsX X) = (X.hom ≫ dualClosedPoint).appTop
      ((Scheme.ΓSpecIso (.of (DualNumber ℂ))).inv.hom DualNumber.eps) := by
    rw [← sigma_snd]; rfl
  rw [h1, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  have h2 := congrArg (fun φ => φ.hom DualNumber.eps)
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
  have h3 : dualClosedPoint.appTop ((Scheme.ΓSpecIso (.of (DualNumber ℂ))).inv.hom DualNumber.eps) =
      0 := by
    refine (h2.symm.trans ?_)
    change (Scheme.ΓSpecIso _).inv.hom (TrivSqZeroExt.fst DualNumber.eps) = 0
    simp
  rw [h3, map_zero]

variable [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L]

omit [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L] in
theorem sigma_epsSection (t s : Γ(L, ⊤)) :
    pullbackGlobalSections (sigma X) (Sard.epsBundle X L) (epsSection X L t s) =
      pullbackGlobalSections (sigma X) (Sard.epsBundle X L) (pullSec X L t) := by
  rw [epsSection, map_add, SectionsEqualizer.pullbackGlobalSections_smul, sigma_appTop_epsX,
    zero_smul, add_zero]

/-- `σ^*(t + ε s) = t`, through `σ^* pr^* L ≅ L`: the zero scheme of the closed fibre. -/
theorem comap_sigma_linearZero (t s : Γ(L, ⊤)) :
    (linearZero X L t s).comap (sigma X) = Stacks.RegularSectionSequence.zeroScheme X.left L t := by
  have e1 := GoodNeighbourhood.zeroScheme_pullback_eq_comap (sigma X) (Sard.epsBundle X L)
      (epsSection X L t s)
  have hsec : pullbackGlobalSections (sigma X) (Sard.epsBundle X L) (epsSection X L t s) =
      pullbackGlobalSections (sigma X) (Sard.epsBundle X L) (pullSec X L t) := by
    rw [epsSection, map_add, SectionsEqualizer.pullbackGlobalSections_smul, sigma_appTop_epsX,
        zero_smul, add_zero]
  rw [hsec] at e1
  have : SheafOfModules.IsInvertible X.left.presheaf X.left.ringCatSheaf.2
      ((Scheme.Modules.pullback (pullback.fst X.hom dualStructure) ⋙
        Scheme.Modules.pullback (sigma X)).obj L) :=
    isInvertible_pullbackObj (sigma X) (Sard.epsBundle X L)
  have e2 := zeroScheme_eq_of_iso
    ((Scheme.Modules.pullbackComp (sigma X) (pullback.fst X.hom dualStructure)).app L)
    (SectionsEqualizer.pullbackGlobalSections_comp (sigma X) (pullback.fst X.hom dualStructure) L t)
  have e3 := GoodNeighbourhood.zeroScheme_pullback_eq_comap
      (sigma X ≫ pullback.fst X.hom dualStructure) L t
  have e4 : (Stacks.RegularSectionSequence.zeroScheme X.left L t).comap
      (sigma X ≫ pullback.fst X.hom dualStructure) =
      Stacks.RegularSectionSequence.zeroScheme X.left L t := by
    rw [sigma_fst, Scheme.IdealSheafData.comap_id]
  exact e1.symm.trans (e2.trans (e3.trans e4))


/-! ### Flatness of `V(t + ε s)` over `ℂ[ε]` -/

/-- Every prime of `ℂ[ε]` is `(ε)`. -/
theorem dualNumber_prime_eq (p : PrimeSpectrum (DualNumber ℂ)) :
    p.asIdeal = Ideal.span {(DualNumber.eps : DualNumber ℂ)} := by
  have hε : (DualNumber.eps : DualNumber ℂ) ≠ 0 := by
    intro h; have := congrArg TrivSqZeroExt.snd h; simp at this
  rcases ideal_dualNumber_cases p.asIdeal with h | h | h
  · exfalso
    have : (DualNumber.eps : DualNumber ℂ) * DualNumber.eps ∈ p.asIdeal := by
      rw [DualNumber.eps_mul_eps]; exact zero_mem _
    rcases p.isPrime.mem_or_mem this with h' | h' <;> (rw [h] at h'; exact hε h')
  · exact absurd h p.isPrime.ne_top
  · exact h

instance : Subsingleton (Spec (.of (DualNumber ℂ))) :=
  ⟨fun p q => PrimeSpectrum.ext ((dualNumber_prime_eq p).trans (dualNumber_prime_eq q).symm)⟩

theorem isClosed_singleton_dual (x : Spec (.of (DualNumber ℂ))) : IsClosed ({x} : Set _) := by
  rw [show ({x} : Set _) = Set.univ from Set.eq_univ_of_forall fun y => Subsingleton.elim y x]
  exact isClosed_univ

instance : LocallyOfFiniteType dualStructure := by
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  change (algebraMap ℂ (DualNumber ℂ)).FiniteType
  rw [RingHom.finiteType_algebraMap]
  have : Module.Finite ℂ (DualNumber ℂ) := inferInstanceAs (Module.Finite ℂ (ℂ × ℂ))
  exact Module.Finite.finiteType _

/-- The point `Spec κ(x) → Spec ℂ[ε]` is the closed point `Spec ℂ → Spec ℂ[ε]` up to iso. -/
theorem exists_iso_fromSpecResidueField (x : Spec (.of (DualNumber ℂ))) :
    ∃ e : Spec ((Spec (.of (DualNumber ℂ))).residueField x) ≅ Spec (.of ℂ),
      (Spec (.of (DualNumber ℂ))).fromSpecResidueField x = e.hom ≫ dualClosedPoint := by
  let r := residueFieldIsoBase dualStructure x (isClosed_singleton_dual x)
  refine ⟨Scheme.Spec.mapIso r.symm.op, ?_⟩
  change _ = Spec.map r.inv ≫ dualClosedPoint
  rw [SpecMap_residueFieldIsoBase_inv]
  obtain ⟨φ, hφ⟩ : ∃ φ, Spec.map φ = (Spec (.of (DualNumber ℂ))).fromSpecResidueField x :=
    ⟨_, Spec.map_preimage _⟩
  rw [← hφ, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun y => ?_)
  have he : φ.hom DualNumber.eps = 0 := by
    have h2 : φ.hom DualNumber.eps ^ 2 = 0 := by
      rw [← map_pow, sq, DualNumber.eps_mul_eps, map_zero]
    exact pow_eq_zero_iff (two_ne_zero) |>.mp h2
  have hy : y = algebraMap ℂ (DualNumber ℂ) (TrivSqZeroExt.fst y) +
      algebraMap ℂ (DualNumber ℂ) (TrivSqZeroExt.snd y) * DualNumber.eps := by
    ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]
  conv_lhs => rw [hy]
  rw [map_add, map_mul, he, mul_zero, add_zero]
  rfl


omit [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L] in
/-- `σ^*(t + ε s) ≠ 0` when `t ≠ 0`. -/
theorem sigma_epsSection_ne_zero (t s : Γ(L, ⊤)) (ht : t ≠ 0) :
    pullbackGlobalSections (sigma X) (Sard.epsBundle X L) (epsSection X L t s) ≠ 0 := by
  intro h0
  apply ht
  have h2 := SectionsEqualizer.pullbackGlobalSections_comp (sigma X)
    (pullback.fst X.hom dualStructure) L t
  have h3 := SectionsEqualizer.pullbackGlobalSections_congr (sigma_fst X) L t
  have h4 := Stacks.Chow.FreeTower.pullbackGlobalSections_id L t
  have h1 : pullbackGlobalSections (sigma X) (Sard.epsBundle X L) (pullSec X L t) = 0 :=
    (sigma_epsSection X L t s).symm.trans h0
  unfold pullSec at h1
  rw [← h4, ← h3, ← h2, h1, map_zero, map_zero, map_zero]

/-- **Local flatness of `V(t + ε s)`** at each of its points ([Stacks, Tag 062Y] (3)). -/
theorem linearZero_flat_local [Flat X.hom] [LocallyOfFinitePresentation X.hom] [IsIntegral X.left]
    (t s : Γ(L, ⊤)) (ht : t ≠ 0) (z : Xeps X) (hz : z ∈ (linearZero X L t s).support) :
    ∃ V : (Xeps X).Opens, z ∈ V ∧
      Flat (((linearZero X L t s).comap V.ι).subschemeι ≫ V.ι ≫ pullback.snd X.hom
          dualStructure) := by
  obtain ⟨e, he⟩ := exists_iso_fromSpecResidueField (pullback.snd X.hom dualStructure z)
  have hF : IsPullback (sigma X) (X.hom ≫ e.inv) (pullback.snd X.hom dualStructure)
      ((Spec (.of (DualNumber ℂ))).fromSpecResidueField (pullback.snd X.hom dualStructure z)) := by
    rw [he]
    exact (isPullback_sigma X).of_iso (Iso.refl _) (Iso.refl _) e.symm (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp)
  obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := pullback.snd X.hom dualStructure)
    (g := dualClosedPoint) z (IsLocalRing.closedPoint ℂ) (Subsingleton.elim _ _)
  let y₀ : X.left := (isPullback_sigma X).isoPullback.inv w
  have hy₀ : sigma X (𝟙 X.left y₀) = z := by
    rw [← hw]
    change ((isPullback_sigma X).isoPullback.inv ≫ sigma X) w = _
    rw [IsPullback.isoPullback_inv_fst]
  have hg : pullbackGlobalSections (𝟙 X.left ≫ sigma X) (Sard.epsBundle X L) (epsSection X L t s) ≠
      0 := by
    rw [Category.id_comp]; exact sigma_epsSection_ne_zero X L t s ht
  exact GoodNeighbourhood.exists_flat_zeroScheme_of_isPullback (pullback.snd X.hom dualStructure)
    (Sard.epsBundle X L) (epsSection X L t s) z hz _ rfl (sigma X) (X.hom ≫ e.inv) hF (𝟙 X.left) y₀
    hy₀ hg

/-- Flatness of a closed subscheme over a base is local on the ambient scheme. -/
theorem flat_subschemeι_of_local {P S : Scheme.{0}} (f : P ⟶ S) (Z : P.IdealSheafData)
    (h : ∀ z ∈ Z.support, ∃ V : P.Opens, z ∈ V ∧ Flat ((Z.comap V.ι).subschemeι ≫ V.ι ≫ f)) :
    Flat (Z.subschemeι ≫ f) := by
  let _ : IsZariskiLocalAtSource @Flat.{0} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Flat.{0})
  have key : ∀ x : Z.subscheme, ∃ V : P.Opens, Z.subschemeι x ∈ V ∧
      Flat ((Z.comap V.ι).subschemeι ≫ V.ι ≫ f) := fun x => h _ (by
    change Z.subschemeι x ∈ (Z.support : Set P)
    rw [← Scheme.IdealSheafData.range_subschemeι]; exact ⟨x, rfl⟩)
  choose V hV hflat using key
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @Flat.{0})
    (fun x => Z.subschemeι ⁻¹ᵁ V x) ?_ fun x => ?_
  · exact top_unique fun y _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨y, hV y⟩
  · have h1 := isPullback_morphismRestrict Z.subschemeι (V x)
    have h2 := GoodNeighbourhood.isPullback_comap_subschemeι Z (V x).ι
    let e := h1.isoIsPullback _ _ h2
    have heq : (Z.subschemeι ⁻¹ᵁ V x).ι ≫ Z.subschemeι ≫ f =
        e.hom ≫ (Z.comap (V x).ι).subschemeι ≫ (V x).ι ≫ f := by
      rw [← Category.assoc (Z.subschemeι ⁻¹ᵁ V x).ι, ← morphismRestrict_ι,
        IsPullback.isoIsPullback_hom_fst_assoc, Category.assoc]
    rw [heq]
    exact (MorphismProperty.cancel_left_of_respectsIso @Flat e.hom _).mpr (hflat x)

/-- **Flatness of `V(t + ε s)` over `ℂ[ε]`** (`LinearDeformFlat`). -/
theorem linearZero_flat [Flat X.hom] [LocallyOfFinitePresentation X.hom] [IsIntegral X.left]
    (t s : Γ(L, ⊤)) (ht : t ≠ 0) :
    Flat ((linearZero X L t s).subschemeι ≫ pullback.snd X.hom dualStructure) :=
  flat_subschemeι_of_local _ _ (linearZero_flat_local X L t s ht)

/-- A closed subscheme `Z ⊂ X[ε]` whose pullback along `σ` is `J` has closed fibre `J`. -/
theorem fibre_of_comap_sigma (Z : (Xeps X).IdealSheafData) (J : X.left.IdealSheafData)
    (hJ : Z.comap (sigma X) = J) :
    ∃ j : J.subscheme ⟶ Z.subscheme,
      IsPullback j (J.subschemeι ≫ X.hom) (Z.subschemeι ≫ pullback.snd X.hom dualStructure)
        dualClosedPoint ∧
      j ≫ Z.subschemeι ≫ pullback.fst X.hom dualStructure = J.subschemeι := by
  subst hJ
  have h := GoodNeighbourhood.isPullback_comap_subschemeι Z (sigma X)
  refine ⟨_, h.flip.paste_vert (isPullback_sigma X), ?_⟩
  rw [← Category.assoc, ← h.w, Category.assoc, sigma_fst, Category.comp_id]

/-- **Closed fibre of `V(t + ε s)`** (`LinearDeformFibre`). -/
theorem linearDeformFibre (t s : Γ(L, ⊤)) :
    ∃ j : (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme ⟶
        (linearZero X L t s).subscheme,
      IsPullback j (curveOf X L t)
        ((linearZero X L t s).subschemeι ≫ pullback.snd X.hom dualStructure) dualClosedPoint ∧
      j ≫ (linearZero X L t s).subschemeι ≫ pullback.fst X.hom dualStructure =
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subschemeι :=
  fibre_of_comap_sigma X _ _ (comap_sigma_linearZero X L t s)

/-! ### The linear deformation `V(t + ε s)` -/

variable {X L} in
/-- **The linear deformation `V(t + ε s)`** of `C_t ⊂ X`, for `t ≠ 0` on an integral `X` flat and
locally of finite presentation over `ℂ`. -/
noncomputable def linearDeform [Flat X.hom] [LocallyOfFinitePresentation X.hom] [IsIntegral X.left]
    {t : Γ(L, ⊤)} (ht : t ≠ 0) (s : Γ(L, ⊤)) : EmbeddedFirstOrder X L t where
  Z := (linearZero X L t s).subscheme
  ι := (linearZero X L t s).subschemeι
  isClosedImmersion := inferInstance
  flat := linearZero_flat X L t s ht
  j := (linearDeformFibre X L t s).choose
  isPullback := (linearDeformFibre X L t s).choose_spec.1
  compat := (linearDeformFibre X L t s).choose_spec.2

variable {X L} in
/-- `linearDeform` is linear by construction: `Z = V(t + ε s)` literally. -/
theorem isLinearDeformation_linearDeform [Flat X.hom] [LocallyOfFinitePresentation X.hom]
    [IsIntegral X.left] {t : Γ(L, ⊤)} (ht : t ≠ 0) (s : Γ(L, ⊤)) :
    Sard.IsLinearDeformation (linearDeform ht s) :=
  ⟨epsSection X L t s, Iso.refl _, Category.id_comp _⟩

end InfBN
end AbelianPetri


open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory
    MonoidalCategory
open scoped MonObj

namespace AbelianPetri
namespace InfBN

theorem dualClosedPoint_comp_dualStructure' : dualClosedPoint ≫ dualStructure = 𝟙 _ :=
  dualClosedPoint_comp_dualStructure

/-- The closed fibre of `Y ×_ℂ Spec ℂ[ε]` is `Y`. -/
theorem isPullback_closedFibre {Y : Scheme} (f : Y ⟶ Spec (.of ℂ)) :
    IsPullback (pullback.lift (𝟙 Y) (f ≫ dualClosedPoint) (by
      rw [Category.id_comp, Category.assoc, dualClosedPoint_comp_dualStructure', Category.comp_id]))
      f (pullback.snd f dualStructure) dualClosedPoint := by
  refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback f dualStructure)
  rw [pullback.lift_fst, dualClosedPoint_comp_dualStructure']
  exact IsPullback.of_horiz_isIso ⟨by simp⟩

variable (X : Over (Spec (.of ℂ))) [GrpObj X]

/-- `X[ε]` as a scheme over `ℂ`. -/
noncomputable abbrev XeO : Over (Spec (.of ℂ)) :=
  Over.mk (pullback.fst X.hom dualStructure ≫ X.hom)

/-- The projection `X[ε] → X`, over `ℂ`. -/
noncomputable abbrev prO : XeO X ⟶ X := Over.homMk (pullback.fst X.hom dualStructure) rfl

/-- The shear `x ↦ x * v x` of `X[ε]` along `v : X[ε] → X`, over `ℂ[ε]`. -/
noncomputable def shear (v : XeO X ⟶ X) : pullback X.hom dualStructure ⟶ pullback X.hom
    dualStructure :=
  pullback.lift (prO X * v).left (pullback.snd X.hom dualStructure) (by
    rw [Over.w (prO X * v)]; exact pullback.condition)

@[reassoc (attr := simp)] theorem shear_fst (v : XeO X ⟶ X) :
    shear X v ≫ pullback.fst X.hom dualStructure = (prO X * v).left := pullback.lift_fst _ _ _
@[reassoc (attr := simp)] theorem shear_snd (v : XeO X ⟶ X) :
    shear X v ≫ pullback.snd X.hom dualStructure = pullback.snd X.hom dualStructure :=
  pullback.lift_snd _ _ _

/-- The shear as a morphism over `ℂ`. -/
noncomputable def shearO (v : XeO X ⟶ X) : XeO X ⟶ XeO X :=
  Over.homMk (shear X v) (by simp [shear_fst_assoc, Over.w (prO X * v)])

theorem shearO_pr (v : XeO X ⟶ X) : shearO X v ≫ prO X = prO X * v := by
  ext1; simp [shearO]

/-- A morphism `X[ε] → X` that only depends on `ε`. -/
def FactorsSnd (v : XeO X ⟶ X) : Prop :=
  ∃ φ : Spec (.of (DualNumber ℂ)) ⟶ X.left, v.left = pullback.snd X.hom dualStructure ≫ φ

theorem shearO_comp_of_factorsSnd (w v : XeO X ⟶ X) (hv : FactorsSnd X v) : shearO X w ≫ v = v := by
  obtain ⟨φ, hφ⟩ := hv
  ext1; simp [shearO, hφ]

theorem factorsSnd_inv (v : XeO X ⟶ X) (hv : FactorsSnd X v) : FactorsSnd X v⁻¹ := by
  obtain ⟨φ, hφ⟩ := hv
  exact ⟨φ ≫ ι[X].left, by simp [Hom.inv_def, hφ]⟩

theorem shearO_shearO_inv (v : XeO X ⟶ X) (hv : FactorsSnd X v) :
    shearO X v ≫ shearO X v⁻¹ = 𝟙 _ := by
  ext1
  apply pullback.hom_ext
  · have h := congrArg CommaMorphism.left (congrArg (shearO X v ≫ ·) (shearO_pr X v⁻¹))
    simp only [Over.comp_left] at h
    rw [Over.comp_left, Category.assoc]
    change _ ≫ (shearO X v⁻¹).left ≫ (prO X).left = _
    rw [h, ← Over.comp_left, MonObj.comp_mul, shearO_pr, shearO_comp_of_factorsSnd X v _
      (factorsSnd_inv X v hv), mul_assoc, mul_inv_cancel, mul_one]
    simp
  · simp [shearO]

theorem isIso_shear (v : XeO X ⟶ X) (hv : FactorsSnd X v) : IsIso (shear X v) := by
  refine ⟨⟨shear X v⁻¹, ?_, ?_⟩⟩
  · exact congrArg CommaMorphism.left (shearO_shearO_inv X v hv)
  · have h := congrArg CommaMorphism.left (shearO_shearO_inv X v⁻¹ (factorsSnd_inv X v hv))
    rwa [inv_inv] at h

/-! ### Tangent vectors and translations -/

/-- A **tangent vector of `X` at the origin**: `ξ : Spec ℂ[ε] → X` over `ℂ` with closed point the
origin. -/
structure TangentVector where
  ξ : Spec (.of (DualNumber ℂ)) ⟶ X.left
  overC : ξ ≫ X.hom = dualStructure
  origin : dualClosedPoint ≫ ξ = η[X].left

variable {X}

/-- `X[ε] → X`, `(x, ε) ↦ ξ(ε)`. -/
noncomputable def TangentVector.v (ξ : TangentVector X) : XeO X ⟶ X :=
  Over.homMk (pullback.snd X.hom dualStructure ≫ ξ.ξ) (by
    rw [Category.assoc, ξ.overC]; exact pullback.condition.symm)

theorem TangentVector.factorsSnd (ξ : TangentVector X) : FactorsSnd X ξ.v := ⟨ξ.ξ, rfl⟩

/-- **Translation by `ξ`**, `x ↦ x + ε ξ`, an automorphism of `X[ε]` over `ℂ[ε]`. -/
noncomputable abbrev TangentVector.translate (ξ : TangentVector X) :
    pullback X.hom dualStructure ⟶ pullback X.hom dualStructure := shear X ξ.v

instance (ξ : TangentVector X) : IsIso ξ.translate := isIso_shear X ξ.v ξ.factorsSnd

variable (X) in
/-- The closed fibre `X → X[ε]`, over `ℂ`. -/
noncomputable def sigmaO : X ⟶ XeO X :=
  Over.homMk (pullback.lift (𝟙 X.left) (X.hom ≫ dualClosedPoint) (by
      rw [Category.id_comp, Category.assoc, dualClosedPoint_comp_dualStructure', Category.comp_id]))
    (by simp)

theorem sigmaO_v (ξ : TangentVector X) : sigmaO X ≫ ξ.v = 1 := by
  ext1
  simp [sigmaO, TangentVector.v, ξ.origin, Hom.one_def]

/-- Translation is the identity on the closed fibre. -/
theorem sigma_translate (ξ : TangentVector X) :
    (sigmaO X).left ≫ ξ.translate = (sigmaO X).left := by
  apply pullback.hom_ext
  · have h : sigmaO X ≫ (prO X * ξ.v) = 𝟙 X := by
      rw [MonObj.comp_mul, sigmaO_v, mul_one]
      ext1; simp [sigmaO]
    have h' := congrArg CommaMorphism.left h
    simp only [Over.comp_left, Over.id_left] at h'
    rw [Category.assoc, shear_fst, h']
    simp [sigmaO]
  · simp [sigmaO]

variable (L : X.left.Modules) (t : Γ(L, ⊤))

/-- `C × Spec ℂ[ε] → X[ε]`, `(c, ε) ↦ (c, ε)`. -/
noncomputable def curveEps : pullback (curveOf X L t) dualStructure ⟶ pullback X.hom
    dualStructure :=
  pullback.lift (pullback.fst _ _ ≫ curveι L t) (pullback.snd _ _) (by
    rw [Category.assoc]; exact pullback.condition)

omit [GrpObj X] in
theorem isPullback_curveEps :
    IsPullback (curveEps L t) (pullback.fst (curveOf X L t) dualStructure)
      (pullback.fst X.hom dualStructure) (curveι L t) := by
  refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _)
    (IsPullback.of_hasPullback X.hom dualStructure).flip
  rw [curveEps, pullback.lift_snd]
  exact (IsPullback.of_hasPullback (curveOf X L t) dualStructure).flip

instance : IsClosedImmersion (curveEps L t) :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion) (isPullback_curveEps L t).flip
      inferInstance

/-- **The translation of `C_t` by `ξ`**: `C × Spec ℂ[ε] → X[ε]`, `(c, ε) ↦ c + ε ξ`. -/
noncomputable def translationDeform [Flat (curveOf X L t)] (ξ : TangentVector X) :
    EmbeddedFirstOrder X L t :=
  EmbeddedFirstOrder.mk (pullback (curveOf X L t) dualStructure) (curveEps L t ≫ ξ.translate)
    inferInstance
    (by rw [Category.assoc, shear_snd, curveEps, pullback.lift_snd]; infer_instance)
    (pullback.lift (𝟙 _) (curveOf X L t ≫ dualClosedPoint) (by
      rw [Category.id_comp, Category.assoc, dualClosedPoint_comp_dualStructure', Category.comp_id]))
    (by
      have h : (curveEps L t ≫ ξ.translate) ≫ pullback.snd X.hom dualStructure =
          pullback.snd _ _ := by
        rw [Category.assoc, shear_snd, curveEps, pullback.lift_snd]
      rw [h]
      exact isPullback_closedFibre (curveOf X L t))
    (by
      have h1 : pullback.lift (𝟙 _) (curveOf X L t ≫ dualClosedPoint) (by
          rw [Category.id_comp, Category.assoc, dualClosedPoint_comp_dualStructure',
            Category.comp_id]) ≫ curveEps L t = curveι L t ≫ (sigmaO X).left := by
        apply pullback.hom_ext
        · simp only [Category.assoc, curveEps, pullback.lift_fst, pullback.lift_fst_assoc, sigmaO,
            Over.homMk_left, Category.id_comp, Category.comp_id]
        · simp only [Category.assoc, curveEps, pullback.lift_snd, sigmaO, Over.homMk_left]
          rfl
      simp only [Category.assoc]
      rw [reassoc_of% h1, reassoc_of% sigma_translate]
      simp [sigmaO])

/-- `translationDeform ξ` is trivial by construction (`Z = C × Spec ℂ[ε]`). -/
theorem isTrivialDeformation_translationDeform [Flat (curveOf X L t)] (ξ : TangentVector X) :
    Sard.IsTrivialDeformation (translationDeform L t ξ) := by
  refine ⟨Iso.refl _, ?_, ?_⟩
  · simp [translationDeform, curveEps]
  · simp [translationDeform]

end InfBN
end AbelianPetri


namespace AbelianPetri
namespace InfBN

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/-! ### Translating an embedded deformation -/

section Translate

variable {X : Over (Spec (.of ℂ))} [GrpObj X] {L : X.left.Modules} {t : Γ(L, ⊤)}

omit [GrpObj X] in
theorem EmbeddedFirstOrder.j_ι (v : EmbeddedFirstOrder X L t) :
    v.j ≫ v.ι = curveι L t ≫ (sigmaO X).left := by
  apply pullback.hom_ext
  · rw [Category.assoc, v.compat]; simp [sigmaO]
  · rw [Category.assoc, v.isPullback.w]; simp [sigmaO, curveOf]

/-- **`v` translated by `ξ`**: `Z ⊂ X[ε]` moved by `x ↦ x + ε ξ`. -/
noncomputable def EmbeddedFirstOrder.translate (v : EmbeddedFirstOrder X L t)
    (ξ : TangentVector X) : EmbeddedFirstOrder X L t :=
  have h : (v.ι ≫ ξ.translate) ≫ pullback.snd X.hom dualStructure =
      v.ι ≫ pullback.snd X.hom dualStructure := by rw [Category.assoc, shear_snd]
  EmbeddedFirstOrder.mk v.Z (v.ι ≫ ξ.translate)
    (haveI := v.isClosedImmersion; inferInstance)
    (h ▸ v.flat) v.j (h ▸ v.isPullback)
    (by simp only [Category.assoc]; rw [reassoc_of% v.j_ι, reassoc_of% sigma_translate]; simp
        [sigmaO])

end Translate

/-! ### Normal sections of the linear deformations -/

section Normal

variable {X : Over (Spec (.of ℂ))} (L : X.left.Modules) (t : Γ(L, ⊤))

/-- `H⁰(C, N_C)` (`N_C = L|_C`). -/
noncomputable abbrev H0N : Type :=
  cohomologyOverField ℂ (curveOf X L t) (normalBundle L t) 0

/-- **The normal section of `V(t + ε s)`**: `s|_C ∈ H⁰(C, L|_C)`. -/
noncomputable def normalOfLinear (s : Γ(L, ⊤)) : H0N L t :=
  (cohomologyOverFieldZeroLinearIso ℂ (curveOf X L t) (normalBundle L t)).inv.hom
    (pullbackGlobalSections (curveι L t) L s)

end Normal

/-! ### The piecewise `deform` -/

section Piecewise

open Classical in
/-- **Piecewise definition**: `lin s` on `nL s`, `tr ξ` on `nT ξ`, `junk u` elsewhere. -/
noncomputable def piecewise {H S T E : Type*} (nL : S → H) (nT : T → H) (lin : S → E) (tr : T → E)
    (junk : H → E) (u : H) : E :=
  if h : ∃ s, nL s = u then lin h.choose else if h' : ∃ ξ, nT ξ = u then tr h'.choose else junk u

/-- On the spanning families, `piecewise` is honest: `u = nL s` and the value is `lin s`, or
`u = nT ξ` and the value is `tr ξ`. -/
theorem piecewise_honest {H S T E : Type*} (nL : S → H) (nT : T → H) (lin : S → E) (tr : T → E)
    (junk : H → E) (u : H) (hu : u ∈ Set.range nL ∪ Set.range nT) :
    (∃ s, nL s = u ∧ piecewise nL nT lin tr junk u = lin s) ∨
      (∃ ξ, nT ξ = u ∧ piecewise nL nT lin tr junk u = tr ξ) := by
  unfold piecewise
  by_cases h : ∃ s, nL s = u
  · exact Or.inl ⟨h.choose, h.choose_spec, by rw [dite_eq_left h]⟩
  · have h' : ∃ ξ, nT ξ = u := hu.resolve_left h
    exact Or.inr ⟨h'.choose, h'.choose_spec, by rw [dite_eq_right h, dite_eq_left h']⟩

theorem span_piecewise {H S T E : Type*} [AddCommGroup H] [Module ℂ H] (nL : S → H) (nT : T → H)
    (lin : S → E) (tr : T → E) (junk : H → E) (P : E → Prop) (hl : ∀ s, P (lin s))
    (ht : ∀ ξ, P (tr ξ)) (hspan : Submodule.span ℂ (Set.range nL ∪ Set.range nT) = ⊤) :
    Submodule.span ℂ {u | P (piecewise nL nT lin tr junk u)} = ⊤ := by
  refine top_unique (hspan ▸ Submodule.span_mono fun u hu => ?_)
  rcases piecewise_honest nL nT lin tr junk u hu with ⟨s, -, h⟩ | ⟨ξ, -, h⟩
  · exact (show P _ from h ▸ hl s)
  · exact (show P _ from h ▸ ht ξ)

variable (X : Over (Spec (.of ℂ))) [GrpObj X] (L : X.left.Modules) (t : Γ(L, ⊤))

/-- **The spanning statement** for a normal map `nT` of the translations: the restrictions `s|_C`
and the `nT ξ` span `H⁰(C, N_C)`. True for `nT ξ` = the normal section of `translationDeform ξ`
(`coker(H⁰(L) → H⁰(N_C)) = H¹(𝒪_X)`, and `T₀X → H¹(𝒪_X)`, `ξ ↦ ξ ⌟ c₁(L)`, is `dφ_L`, an
isomorphism for `L` ample on an abelian surface). -/
def NormalSpanning (nT : TangentVector X → H0N L t) : Prop :=
  Submodule.span ℂ (Set.range (normalOfLinear L t) ∪ Set.range nT) = ⊤

variable [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L]
  [Flat X.hom] [LocallyOfFinitePresentation X.hom] [IsIntegral X.left]

variable {X L t} in
/-- **The piecewise `deform`**: `V(t + ε s)` on `s|_C`, the translation by `ξ` on `nT ξ`, and
`junk u` elsewhere. -/
noncomputable def deformPW [Flat (curveOf X L t)] (ht : t ≠ 0) (nT : TangentVector X → H0N L t)
    (junk : H0N L t → EmbeddedFirstOrder X L t) (u : H0N L t) : EmbeddedFirstOrder X L t :=
  piecewise (normalOfLinear L t) nT (linearDeform ht) (translationDeform L t) junk u

variable {X L t} in
/-- **`DeformSpans` for the piecewise `deform`**, from the spanning statement. -/
theorem deformSpans_deformPW [IsProper (curveOf X L t)] [Smooth (curveOf X L t)]
    [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    [Flat (curveOf X L t)] (ht : t ≠ 0) (nT : TangentVector X → H0N L t)
    (junk : H0N L t → EmbeddedFirstOrder X L t) (hspan : NormalSpanning X L t nT) :
    Sard.DeformSpans X L t (deformPW ht nT junk) :=
  span_piecewise _ _ _ _ junk _ (fun s => Or.inl (isLinearDeformation_linearDeform ht s))
    (fun ξ => Or.inr (isTrivialDeformation_translationDeform L t ξ)) hspan

end Piecewise

end InfBN
end AbelianPetri


/-! ## `Pareschi18Explicit` and its composition -/

namespace AbelianPetri
namespace InfBN

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Zeta

section Explicit

variable (X : Over (Spec (.of ℂ))) [GrpObj X] (L : X.left.Modules)
  [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L]
  [Flat X.hom] [LocallyOfFinitePresentation X.hom] [IsIntegral X.left]

/-- **Proposizione 1.8 on the two explicit families**: for `C_t` and failing `(D, K, s)`, a
`Costruzione` with `δ`, an `α : N_C ≅ ω_C` and a normal map `nT` of the translations such that the
restrictions `s'|_C` and the `nT ξ` span `H⁰(N_C)`, and `ν(u)(δ w) = 0` whenever the deformation
with normal section `u` (the linear `V(t + ε s')`, resp. the translation by `ξ`) carries `𝒪(D)`
with its sections. -/
def Pareschi18Explicit (n : ℕ) : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ),
    IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
    2 ≤ h0 (curveOf X L t) D → divDeg D < n →
    ∀ s, IsLMData L t D s →
    ∃ (ht : t ≠ 0) (c : Costruzione L t D K s) (d : cohomologyOverField ℂ (curveOf X L t) c.S.X₃ 0 ⟶
        cohomologyOverField ℂ (curveOf X L t) c.S.X₁ 1)
      (α : normalBundle L t ≅ omegaC L t) (nT : TangentVector X → H0N L t),
      Function.Exact (cohomologyOverFieldMap ℂ (curveOf X L t) c.S.g 0) d ∧
      NormalSpanning X L t nT ∧
      (∀ s', ExtendsWithSections (linearDeform ht s') D →
        ∀ w, nu L t α (normalOfLinear L t s') (c.delta d w) = 0) ∧
      (∀ ξ, ExtendsWithSections (translationDeform L t ξ) D →
        ∀ w, nu L t α (nT ξ) (c.delta d w) = 0)

variable {X L} {n : ℕ}

/-- **`Pareschi18For (linear ∨ trivial)` from the explicit statement** (span `= ⊤`, `ν` an iso). -/
theorem pareschi18For_of_explicit (h : Pareschi18Explicit X L n) :
    Sard.Pareschi18For X L n (Sard.linOrTriv X L) := by
  intro t _ _ _ _ D K hK hD h2 hdeg s hs
  obtain ⟨ht, c, d, α, nT, hex, hspan, hlin, htr⟩ := h t D K hK hD h2 hdeg s hs
  refine ⟨c, d, hex, fun w hw => ?_⟩
  by_contra hcon
  push Not at hcon
  have hzero : ∀ u, nu L t α u (c.delta d w) = 0 := by
    refine Sard.eq_zero_of_span_top hspan
      ((LinearMap.applyₗ (c.delta d w)).comp (nu L t α).toLinearMap) (fun u hu => ?_)
    rcases hu with ⟨s', rfl⟩ | ⟨ξ, rfl⟩
    · exact hlin s' (hcon _ (Or.inl (isLinearDeformation_linearDeform ht s'))) w
    · exact htr ξ (hcon _ (Or.inr (isTrivialDeformation_translationDeform L t ξ))) w
  obtain ⟨u, hu⟩ := nu_separates L t α _ hw
  exact hu (hzero u)

/-- **Corollario 1.9 with `Pareschi18Explicit`** (mirrors `Sard.corollary19_of_round2`). -/
theorem corollary19_of_explicit [IsProper X.hom]
    (hsm : SmoothGenerically X L n) (hdeg : Sard.DegreeBound) (hP : Sard.ExistsBNPieces X L n)
    (hL : Sard.LineBundleH0 X L) (hT : Sard.TrivialH0) (hp : Pareschi18Explicit X L n) :
    Corollary19 X L n :=
  Sard.corollary19_of_for (Sard.linOrTriv X L) hsm
    (Sard.sardStepFor_sup
      (Sard.sardLinear_of_pieces hdeg hP (Sard.sardLift_of Sard.existsSmoothPiece
        Sard.liftAtSmoothPoint))
      (Sard.trivialExtends_of hL hT))
    (pareschi18For_of_explicit hp)

end Explicit

/-! ### `NormalSpanning` from a codimension count -/

/-- Linear algebra: if `W` has codimension `≤ r` and the images of `S` modulo `W` span a space
of dimension `≥ r`, then `W ∪ S` spans. -/
theorem span_union_eq_top_of_codim {H : Type*} [AddCommGroup H] [Module ℂ H]
    (W : Submodule ℂ H) (S : Set H) {r : ℕ} [FiniteDimensional ℂ (H ⧸ W)]
    (hW : Module.finrank ℂ (H ⧸ W) ≤ r)
    (hS : r ≤ Module.finrank ℂ (Submodule.span ℂ (W.mkQ '' S))) :
    Submodule.span ℂ ((W : Set H) ∪ S) = ⊤ := by
  have htop : Submodule.span ℂ (W.mkQ '' S) = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((Submodule.finrank_le _).antisymm (hW.trans hS))
  rw [eq_top_iff]
  intro x _
  have hx : W.mkQ x ∈ Submodule.span ℂ (W.mkQ '' S) := htop ▸ Submodule.mem_top
  rw [← Submodule.map_span] at hx
  obtain ⟨y, hy, hxy⟩ := hx
  have hdiff : x - y ∈ W := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
    exact hxy.symm
  have h1 : x - y ∈ Submodule.span ℂ ((W : Set H) ∪ S) :=
    Submodule.subset_span (Or.inl hdiff)
  have h2 : y ∈ Submodule.span ℂ ((W : Set H) ∪ S) :=
    Submodule.span_mono Set.subset_union_right hy
  simpa using add_mem h1 h2

section Spanning

variable {X : Over (Spec (.of ℂ))} [GrpObj X] (L : X.left.Modules) (t : Γ(L, ⊤))

/-- **Named (true): the restriction `H⁰(X, L) → H⁰(C, L|_C)` has cokernel of dimension `≤ 2`.**
From `0 → 𝒪_X → L → i_*(L|_C) → 0` and `H¹(X, L) = 0` (`L` ample on an abelian surface), the
cokernel is `H¹(X, 𝒪_X)`, of dimension `2`. -/
def RestrictionCodim : Prop :=
  ∃ _ : FiniteDimensional ℂ (H0N L t ⧸ Submodule.span ℂ (Set.range (normalOfLinear L t))),
    Module.finrank ℂ (H0N L t ⧸ Submodule.span ℂ (Set.range (normalOfLinear L t))) ≤ 2

/-- **Named (true for the honest `nT`): the normal sections of the translations reach a
`2`-dimensional space modulo the restrictions.** The composite `T₀X → H⁰(N_C) → H¹(𝒪_X)` is
`ξ ↦ ξ ⌟ c₁(L) = dφ_L(ξ)`, an isomorphism for `L` ample. -/
def TranslationsIndependent (nT : TangentVector X → H0N L t) : Prop :=
  2 ≤ Module.finrank ℂ (Submodule.span ℂ
    ((Submodule.span ℂ (Set.range (normalOfLinear L t))).mkQ '' Set.range nT))

/-- `NormalSpanning` from the two counts. -/
theorem normalSpanning_of (nT : TangentVector X → H0N L t) (h1 : RestrictionCodim L t)
    (h2 : TranslationsIndependent L t nT) : NormalSpanning X L t nT := by
  obtain ⟨_, hW⟩ := h1
  have := span_union_eq_top_of_codim _ (Set.range nT) hW h2
  unfold NormalSpanning
  rw [eq_top_iff, ← this, Submodule.span_le]
  rintro x (hx | hx)
  · exact (Submodule.span_le.mpr fun y hy => Submodule.subset_span (Or.inl hy)) hx
  · exact Submodule.subset_span (Or.inr hx)

end Spanning

end InfBN
end AbelianPetri

open AlgebraicGeometry CategoryTheory

namespace AbelianPetri

/-- **The thesis's theorem from 8 named statements**, Prop. 1.8 on the explicit families. -/
theorem mainTheorem_of_64 (hT : Sard.TrivialH0)
    (hX : ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
      topologicalKrullDim X.left = 2 →
      ∀ (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L],
      Scheme.Modules.IsAmple X.left L →
      ∀ n : ℕ, 2 ≤ n → Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n →
      (∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) →
      CanSeq.TwistFamily X L ∧ BasePointsClosed X L ∧ BaseLengthBound X L n ∧
        KLTranslations X L n ∧ Sard.LinearIsDirection X L n ∧
        Sard.ExistsPiecesWithTangents X L n ∧ InfBN.Pareschi18Explicit X L n) :
    MainTheorem :=
  mainTheorem_of_50 fun X _ _ hdim L _ hamp n hn hh0 hNS => by
    obtain ⟨hc, hcl, hlen, hK, hA, hP, hp⟩ := hX X hdim L hamp n hn hh0 hNS
    exact ⟨chiEndFormula X hdim L hamp n hn hh0 hNS,
      CanSeq.cokernelOnCurve_of_class X hdim L (CanSeq.cokernelClass_of_inv X hdim L
        (CanSeq.cokernelClassInv_of_twistMap X hdim L hamp n hh0
          (CanSeq.twistMap_of_family X L hc))),
      infinitesimalCriterion_of_corollary19 (InfBN.corollary19_of_explicit
        (smoothGenerically_of_bertiniInput X hdim L hamp n hn hh0
          (bertiniInput_of X hdim L hamp n hh0 (baseLocus_of X L n hcl hlen hK).1
            (baseLocus_of X L n hcl hlen hK).2)) Sard.Deg.degreeBound
        (Sard.existsBNPieces_of hA hP) (Sard.lineBundleH0 X L) hT hp)⟩

end AbelianPetri
