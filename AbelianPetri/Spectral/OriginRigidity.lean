/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.SeesawReduced
import AbelianPetri.Pareschi.TwistGen
import StacksFrontier.AlgebraicGeometry.Modules.GlobalSmulPullback

/-!
# Rigidity along the origin section

Plan J v3, H4 steps 4 and 6. `X` proper and integral over `ℂ` (an abelian variety, for
instance), `T` ANY scheme over `ℂ` (no finiteness, reducedness or affineness hypothesis), `o` a
`ℂ`-point of `X` and `o_T = (lift (toUnit T ≫ o) (𝟙 T)).left : T ⟶ X × T` the section
`t ↦ (o, t)` used by the seesaw theorem (`SeesawReduced`).

## Proved

* Scalars. On any scheme `Y`: every endomorphism of an invertible module `N` is multiplication by
  a unique global function (`exists_eq_globalSmulCenter`, `globalSmulCenter_app_injective`,
  `bijective_globalSmulCenter_app`: `Γ(Y, 𝒪_Y) → End N` is bijective).
* (i) Global functions. `isIso_snd_app`: for `P` proper and integral over `ℂ` and `U` an affine
  open of `T`, `Γ(U, 𝒪) → Γ(p₂⁻¹ U, 𝒪)` is an isomorphism (flat base change of `Γ(P, 𝒪) = ℂ`,
  Mathlib's `isIso_pushoutSection_of_isQuasiSeparated_of_flat_right`); `isIso_snd_appTop`,
  `bijective_snd_appTop`: hence `p₂^♯ : Γ(T, 𝒪) → Γ(P ×_ℂ T, 𝒪)` is bijective for every `T`
  (a morphism of sheaves that is an isomorphism on a basis); `bijective_snd_left_appTop` for
  `X ⊗ T`.
* (ii) For `p : Y ⟶ T` surjective on global functions with a section `σ`, and `N` invertible on
  `Y`: two morphisms `N ⟶ N'` into a module isomorphic to `N` with the same pull-back along `σ`
  are equal (`hom_ext_of_pullback`); an endomorphism whose pull-back is the identity is the
  identity (`eq_id_of_pullback_map_eq_id`); two isomorphisms with the same pull-back are equal
  (`iso_ext_of_pullback`); every isomorphism `σ^*N ≅ σ^*N'` is the pull-back of an isomorphism
  `N ≅ N'` as soon as `N ≅ N'` (`exists_iso_pullback_map_eq`: a given one rescaled by the unit
  `p^♯ s`; this needs only the section, not the hypothesis on functions); so
  `Iso(N, N') → Iso(σ^*N, σ^*N')` is bijective when the source is nonempty
  (`bijective_mapIso_pullback`).
* The same statements for `X ⊗ T` and the section `o_T` (`section Over`:
  `eq_id_of_pullback_origin`, `hom_ext_of_pullback_origin`, `iso_ext_of_pullback_origin`,
  `exists_iso_pullback_origin_eq`, `bijective_mapIso_pullback_origin`), and for an abelian variety
  with `o = η[X]` (`section Abelian`).

## Not proved

* Nothing about modules that are not invertible (for `N` locally free of higher rank the
  statement is false: `End N` is bigger than the functions).
* The invertibility hypothesis is the instance `Stacks.Ample.IsInvertibleModule`; the form
  `Stacks.SheafOfModules.IsInvertible` returned by `EigenQuotient.chartQuot_lmE` is converted by
  `Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry` (as in `SeesawReduced.seesaw_point`).
  That conversion is not restated here.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open Stacks.RegularSequence (globalSmulCenter pullback_map_globalSmulCenter)
open scoped CategoryTheory.MonObj

namespace AbelianPetri.Spectral.OriginRigidity

/-- The tensor product of `𝒪`-modules (Stacks' `sheafTensor`), as in `Pareschi/TwistGen.lean`;
its unit is `SheafOfModules.unit` by `rfl`. -/
noncomputable local instance orModulesMonoidal (X : Scheme.{0}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-! ### Endomorphisms of an invertible module are the global functions -/

section Scalars

variable {Y : Scheme.{0}}

/-- Multiplication by a global function commutes with isomorphisms. -/
theorem conj_globalSmulCenter {A B : Y.Modules} (e : A ≅ B) (r : Γ(Y, ⊤)) :
    e.inv ≫ (globalSmulCenter Y r).app A ≫ e.hom = (globalSmulCenter Y r).app B := by
  have h : e.hom ≫ (globalSmulCenter Y r).app B = (globalSmulCenter Y r).app A ≫ e.hom :=
    (globalSmulCenter Y r).naturality e.hom
  rw [← h, Iso.inv_hom_id_assoc]

theorem globalSmulCenter_comp (r r' : Γ(Y, ⊤)) (M : Y.Modules) :
    (globalSmulCenter Y r).app M ≫ (globalSmulCenter Y r').app M =
      (globalSmulCenter Y (r' * r)).app M := by
  apply Scheme.Modules.hom_ext
  intro U
  ext m
  rw [Stacks.RegularSequence.globalSmulCenter_app_app, map_mul, mul_smul]
  rfl

theorem globalSmulCenter_one (M : Y.Modules) : (globalSmulCenter Y 1).app M = 𝟙 M := by
  apply Scheme.Modules.hom_ext
  intro U
  ext m
  rw [Stacks.RegularSequence.globalSmulCenter_app_app, map_one, one_smul]
  rfl

/-- Multiplication by a global function on `E ⊗ F` is multiplication on `E`, tensored with
`F`. -/
theorem globalSmulCenter_app_whiskerRight (E F : Y.Modules) (r : Γ(Y, ⊤)) :
    (globalSmulCenter Y r).app E ▷ F = (globalSmulCenter Y r).app (E ⊗ F) := by
  rw [EpsRel.globalSmulCenter_app, TwistProof.whiskerRight_globalSmul,
    ← EpsRel.globalSmulCenter_app]

/-- On `𝒪_Y`, multiplication by `r` sends `1` to `r`. -/
theorem globalSmulCenter_unit_one (r : Γ(Y, ⊤)) :
    (((globalSmulCenter Y r).app (SheafOfModules.unit Y.ringCatSheaf)).val.app (op ⊤)).hom
      (1 : Y.ringCatSheaf.obj.obj (op ⊤)) = r := by
  have h1 : (⊤ : Y.Opens).leTop = 𝟙 _ := Subsingleton.elim _ _
  change Y.presheaf.map (⊤ : Y.Opens).leTop.op r * (1 : Γ(Y, ⊤)) = r
  rw [mul_one, h1]
  simp

/-- Two morphisms out of `𝒪_Y` agree once they agree on `1`. -/
theorem unit_hom_ext {M : Y.Modules} (φ ψ : SheafOfModules.unit Y.ringCatSheaf ⟶ M)
    (h : (φ.val.app (op ⊤)).hom (1 : Y.ringCatSheaf.obj.obj (op ⊤)) =
      (ψ.val.app (op ⊤)).hom (1 : Y.ringCatSheaf.obj.obj (op ⊤))) : φ = ψ := by
  apply (SheafOfModules.unitHomEquiv _).injective
  apply Subtype.ext
  funext U
  have g : op (⊤ : Y.Opens) ⟶ U := (homOfLE (le_top : U.unop ≤ ⊤)).op
  rw [← ((SheafOfModules.unitHomEquiv _) φ).2 g, ← ((SheafOfModules.unitHomEquiv _) ψ).2 g]
  congr 1

/-- An endomorphism of `𝒪_Y` is multiplication by a global function. -/
theorem exists_eq_globalSmulCenter_unit
    (χ : SheafOfModules.unit Y.ringCatSheaf ⟶ SheafOfModules.unit Y.ringCatSheaf) :
    ∃ r : Γ(Y, ⊤), χ = (globalSmulCenter Y r).app _ :=
  ⟨(χ.val.app (op ⊤)).hom (1 : Y.ringCatSheaf.obj.obj (op ⊤)),
    unit_hom_ext _ _ (globalSmulCenter_unit_one _).symm⟩

variable (N : Y.Modules) [Stacks.Ample.IsInvertibleModule Y N]

/-- **An endomorphism of an invertible module is multiplication by a global function.** -/
theorem exists_eq_globalSmulCenter (φ : N ⟶ N) :
    ∃ r : Γ(Y, ⊤), φ = (globalSmulCenter Y r).app N := by
  have hN : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 N :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ ‹_›
  have : (tensorRight N).IsEquivalence :=
    Stacks.SheafOfModules.Invertible.tensorRightFunctor_isEquivalence Y.presheaf
      Y.ringCatSheaf.property N
  obtain ⟨χ, hχ⟩ := (tensorRight N).map_surjective ((λ_ N).hom ≫ φ ≫ (λ_ N).inv)
  have hχ' : χ ▷ N = (λ_ N).hom ≫ φ ≫ (λ_ N).inv := hχ
  obtain ⟨r, hr⟩ := exists_eq_globalSmulCenter_unit χ
  refine ⟨r, ?_⟩
  have hχr : χ = (globalSmulCenter Y r).app (𝟙_ Y.Modules) := hr
  have hφ : φ = (λ_ N).inv ≫ (χ ▷ N) ≫ (λ_ N).hom := by
    rw [hχ']
    simp
  rw [hφ, hχr, globalSmulCenter_app_whiskerRight,
    conj_globalSmulCenter (λ_ N) r]

/-- **Multiplication by a global function on an invertible module determines the function.** -/
theorem globalSmulCenter_app_injective :
    Function.Injective fun r : Γ(Y, ⊤) => (globalSmulCenter Y r).app N := by
  intro r r' h
  have h0 : (globalSmulCenter Y r).app N = (globalSmulCenter Y r').app N := h
  have hN : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 N :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ ‹_›
  have : (tensorRight N).IsEquivalence :=
    Stacks.SheafOfModules.Invertible.tensorRightFunctor_isEquivalence Y.presheaf
      Y.ringCatSheaf.property N
  have h1 : (globalSmulCenter Y r).app (𝟙_ Y.Modules) ▷ N =
      (globalSmulCenter Y r').app (𝟙_ Y.Modules) ▷ N := by
    rw [globalSmulCenter_app_whiskerRight,
      globalSmulCenter_app_whiskerRight,
      ← conj_globalSmulCenter (λ_ N).symm r, ← conj_globalSmulCenter (λ_ N).symm r', h0]
  have h2 : (globalSmulCenter Y r).app (𝟙_ Y.Modules) =
      (globalSmulCenter Y r').app (𝟙_ Y.Modules) := (tensorRight N).map_injective h1
  have h3 : (globalSmulCenter Y r).app (SheafOfModules.unit Y.ringCatSheaf) =
      (globalSmulCenter Y r').app (SheafOfModules.unit Y.ringCatSheaf) := h2
  have h4 := congrArg (fun χ : SheafOfModules.unit Y.ringCatSheaf ⟶
    SheafOfModules.unit Y.ringCatSheaf =>
      (χ.val.app (op ⊤)).hom (1 : Y.ringCatSheaf.obj.obj (op ⊤))) h3
  exact (globalSmulCenter_unit_one r).symm.trans (h4.trans (globalSmulCenter_unit_one r'))

/-- **`End N = Γ(Y, 𝒪_Y)`** for an invertible module `N`. -/
theorem bijective_globalSmulCenter_app :
    Function.Bijective fun r : Γ(Y, ⊤) => (globalSmulCenter Y r).app N :=
  ⟨globalSmulCenter_app_injective N, fun φ => (exists_eq_globalSmulCenter N φ).imp
    fun _ h => h.symm⟩

end Scalars

/-! ### Global functions on `P ×_ℂ T` -/

section Functions

variable {P T : Scheme.{0}} (π : P ⟶ Spec (.of ℂ)) (h : T ⟶ Spec (.of ℂ))

/-- `Γ(P, 𝒪_P) = ℂ` for `P` proper and integral over `ℂ`. -/
theorem isIso_appTop_of_isProper [IsProper π] [IsIntegral P] : IsIso π.appTop := by
  have := isIso_globalSections_of_isAlgClosed ℂ π
  exact IsIso.of_isIso_comp_left (Scheme.ΓSpecIso (.of ℂ)).inv π.appTop

/-- Over an affine open `U` of `T`, the functions on `p₂⁻¹ U ⊆ P ×_ℂ T` are those of `U`: flat
base change of `Γ(P, 𝒪_P) = ℂ`. -/
theorem isIso_snd_app [IsProper π] [IsIntegral P] (U : T.Opens) (hU : IsAffineOpen U) :
    IsIso ((pullback.snd π h).app U) := by
  have H : IsPullback (pullback.fst π h) (pullback.snd π h) π h := IsPullback.of_hasPullback π h
  have : CompactSpace P := (quasiCompact_iff_compactSpace π).1 inferInstance
  have : QuasiSeparatedSpace P := (quasiSeparated_iff_quasiSeparatedSpace π).1 inferInstance
  have hUY : pullback.snd π h ⁻¹ᵁ U = pullback.fst π h ⁻¹ᵁ ⊤ ⊓ pullback.snd π h ⁻¹ᵁ U :=
    (inf_eq_right.2 (fun _ _ => trivial)).symm
  have hiso := isIso_pushoutSection_of_isQuasiSeparated_of_flat_right H (US := ⊤) (UT := U)
    (UX := ⊤) (UY := pullback.snd π h ⁻¹ᵁ U) le_top le_top hUY (isAffineOpen_top _) hU
    isCompact_univ isQuasiSeparated_univ
  have hpo := (isIso_pushoutSection_iff H (US := ⊤) (UT := U)
    (UX := ⊤) (UY := pullback.snd π h ⁻¹ᵁ U) le_top le_top hUY).1 hiso
  have h1 : IsIso (π.appLE ⊤ ⊤ le_top) := by
    have h2 := isIso_appTop_of_isProper π
    rw [Scheme.Hom.appTop, ← Scheme.Hom.appLE_eq_app] at h2
    exact h2
  have h3 := hpo.flip.isIso_inl_of_isIso
  rw [← Scheme.Hom.appLE_eq_app]
  exact h3

/-- **Global functions on `P ×_ℂ T` are those of `T`**, for `P` proper and integral over `ℂ` and
any scheme `T` over `ℂ`: `𝒪_T ⟶ p₂_* 𝒪` is an isomorphism on the affine opens, hence an
isomorphism of sheaves. -/
theorem isIso_snd_appTop [IsProper π] [IsIntegral P] :
    IsIso (pullback.snd π h).appTop := by
  let φ : T.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat (pullback.snd π h).base).obj
      (pullback π h).sheaf := ⟨(pullback.snd π h).c⟩
  have hφ : IsIso φ := TopCat.Sheaf.isIso_iff_isIso_basis (B := fun U : T.affineOpens => U.1)
    (by simpa using T.isBasis_affineOpens) (fun U => isIso_snd_app π h U.1 U.2)
  have h4 : IsIso φ.hom := (TopCat.Sheaf.forget _ _).map_isIso φ
  exact NatIso.isIso_app_of_isIso φ.hom (op ⊤)

theorem bijective_snd_appTop [IsProper π] [IsIntegral P] :
    Function.Bijective (pullback.snd π h).appTop.hom := by
  have := isIso_snd_appTop π h
  exact ConcreteCategory.bijective_of_isIso (pullback.snd π h).appTop

end Functions

/-! ### Rigidity along a section -/

section Section

variable {Y T : Scheme.{0}} (p : Y ⟶ T) (σ : T ⟶ Y)

theorem appTop_section (hσ : σ ≫ p = 𝟙 T) (s : Γ(T, ⊤)) :
    σ.appTop.hom (p.appTop.hom s) = s := by
  have h1 : (σ ≫ p).appTop.hom s = (Scheme.Hom.appTop (𝟙 T)).hom s := by rw [hσ]
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop] at h1
  exact h1

/-- If `p^♯` is onto on global functions and `σ` is a section of `p`, then `σ^♯` is injective. -/
theorem appTop_injective_of_section (hσ : σ ≫ p = 𝟙 T)
    (hp : Function.Surjective p.appTop.hom) : Function.Injective σ.appTop.hom := by
  intro r r' hrr
  obtain ⟨s, rfl⟩ := hp r
  obtain ⟨s', rfl⟩ := hp r'
  rw [appTop_section p σ hσ, appTop_section p σ hσ] at hrr
  rw [hrr]

variable {p σ} (hσ : σ ≫ p = 𝟙 T) (hp : Function.Surjective p.appTop.hom) {N N' : Y.Modules}
  [Stacks.Ample.IsInvertibleModule Y N]

include hσ hp

/-- **Morphisms between isomorphic invertible modules are determined along a section.** -/
theorem hom_ext_of_pullback (e : N ≅ N') (u u' : N ⟶ N')
    (h : (Scheme.Modules.pullback σ).map u = (Scheme.Modules.pullback σ).map u') : u = u' := by
  have : Stacks.Ample.IsInvertibleModule T ((Scheme.Modules.pullback σ).obj N) :=
    Stacks.Cube.isInvertible_pullback_ag σ N
  obtain ⟨r, hr⟩ := exists_eq_globalSmulCenter N (u ≫ e.inv)
  obtain ⟨r', hr'⟩ := exists_eq_globalSmulCenter N (u' ≫ e.inv)
  have h1 : (Scheme.Modules.pullback σ).map (u ≫ e.inv) =
      (Scheme.Modules.pullback σ).map (u' ≫ e.inv) := by
    rw [Functor.map_comp, h, ← Functor.map_comp]
  rw [hr, hr', pullback_map_globalSmulCenter, pullback_map_globalSmulCenter] at h1
  have h2 : r = r' := appTop_injective_of_section p σ hσ hp
    (globalSmulCenter_app_injective ((Scheme.Modules.pullback σ).obj N) h1)
  calc u = (u ≫ e.inv) ≫ e.hom := by simp
    _ = (u' ≫ e.inv) ≫ e.hom := by rw [hr, hr', h2]
    _ = u' := by simp

/-- **An endomorphism of an invertible module that is the identity along a section is the
identity** (H4 step 6). -/
theorem eq_id_of_pullback_map_eq_id (a : N ⟶ N)
    (h : (Scheme.Modules.pullback σ).map a = 𝟙 _) : a = 𝟙 N :=
  hom_ext_of_pullback hσ hp (Iso.refl N) a (𝟙 N) (by rw [h, CategoryTheory.Functor.map_id])

/-- **Two isomorphisms of invertible modules with the same pull-back along a section are
equal.** -/
theorem iso_ext_of_pullback (k k' : N ≅ N')
    (h : (Scheme.Modules.pullback σ).map k.hom = (Scheme.Modules.pullback σ).map k'.hom) :
    k = k' :=
  Iso.ext (hom_ext_of_pullback hσ hp k k.hom k'.hom h)

omit hp in
/-- **Rescaling** (H4 step 4). If `N ≅ N'`, every isomorphism `σ^*N ≅ σ^*N'` is the pull-back of
an isomorphism `N ≅ N'`: a given one rescaled by a unit `p^♯ s`. -/
theorem exists_iso_pullback_map_eq (k : N ≅ N')
    (ν : (Scheme.Modules.pullback σ).obj N ≅ (Scheme.Modules.pullback σ).obj N') :
    ∃ k' : N ≅ N', (Scheme.Modules.pullback σ).map k'.hom = ν.hom := by
  have : Stacks.Ample.IsInvertibleModule T ((Scheme.Modules.pullback σ).obj N) :=
    Stacks.Cube.isInvertible_pullback_ag σ N
  obtain ⟨s, hs⟩ := exists_eq_globalSmulCenter ((Scheme.Modules.pullback σ).obj N)
    (ν.hom ≫ (Scheme.Modules.pullback σ).map k.inv)
  obtain ⟨s', hs'⟩ := exists_eq_globalSmulCenter ((Scheme.Modules.pullback σ).obj N)
    ((Scheme.Modules.pullback σ).map k.hom ≫ ν.inv)
  have hmap : (Scheme.Modules.pullback σ).map k.hom ≫ (Scheme.Modules.pullback σ).map k.inv =
      𝟙 _ := by rw [← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  have hmap' : (Scheme.Modules.pullback σ).map k.inv ≫ (Scheme.Modules.pullback σ).map k.hom =
      𝟙 _ := by rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  have hss : s' * s = 1 := by
    apply globalSmulCenter_app_injective ((Scheme.Modules.pullback σ).obj N)
    change (globalSmulCenter T (s' * s)).app _ = (globalSmulCenter T 1).app _
    rw [← globalSmulCenter_comp, ← hs, ← hs', globalSmulCenter_one, Category.assoc,
      reassoc_of% hmap', Iso.hom_inv_id]
  have hrr : p.appTop.hom s' * p.appTop.hom s = 1 := by rw [← map_mul, hss, map_one]
  have hrr' : p.appTop.hom s * p.appTop.hom s' = 1 := by rw [mul_comm, hrr]
  refine ⟨⟨(globalSmulCenter Y (p.appTop.hom s)).app N ≫ k.hom,
    k.inv ≫ (globalSmulCenter Y (p.appTop.hom s')).app N, ?_, ?_⟩, ?_⟩
  · rw [Category.assoc, Iso.hom_inv_id_assoc, globalSmulCenter_comp, hrr, globalSmulCenter_one]
  · rw [Category.assoc, ← Category.assoc _ _ k.hom, globalSmulCenter_comp, hrr',
      globalSmulCenter_one, Category.id_comp, Iso.inv_hom_id]
  · change (Scheme.Modules.pullback σ).map ((globalSmulCenter Y (p.appTop.hom s)).app N ≫ k.hom) =
      ν.hom
    rw [Functor.map_comp, pullback_map_globalSmulCenter]
    have h5 : σ.appTop (p.appTop.hom s) = s := appTop_section p σ hσ s
    rw [h5, ← hs, Category.assoc, hmap', Category.comp_id]

/-- **`Iso(N, N') → Iso(σ^*N, σ^*N')` is bijective** when `N ≅ N'`. -/
theorem bijective_mapIso_pullback (k : Nonempty (N ≅ N')) :
    Function.Bijective fun k : N ≅ N' => (Scheme.Modules.pullback σ).mapIso k := by
  refine ⟨fun k₁ k₂ h => iso_ext_of_pullback hσ hp k₁ k₂ (congrArg Iso.hom h), fun ν => ?_⟩
  obtain ⟨k', hk'⟩ := exists_iso_pullback_map_eq hσ k.some ν
  exact ⟨k', Iso.ext hk'⟩

end Section

/-! ### `X ⊗ T` and the origin section -/

section Over

variable (X T : Over (Spec (.of ℂ))) [IsProper X.hom] [IsIntegral X.left]

/-- **(i)** For `X` proper and integral over `ℂ` and any `T` over `ℂ`, the global functions on
`X × T` are those of `T`. -/
theorem bijective_snd_left_appTop : Function.Bijective (snd X T).left.appTop.hom :=
  bijective_snd_appTop X.hom T.hom

variable {X T}

omit [IsProper X.hom] [IsIntegral X.left] in
theorem lift_left_snd_left (o : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    (lift (toUnit T ≫ o) (𝟙 T)).left ≫ (snd X T).left = 𝟙 T.left := by
  rw [← Over.comp_left, lift_snd, Over.id_left]

variable (o : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) {N N' : (X ⊗ T).left.Modules}
  [Stacks.Ample.IsInvertibleModule (X ⊗ T).left N]

/-- **H4 step 6.** An endomorphism of an invertible module on `X × T` that is the identity on
`{o} × T` is the identity. -/
theorem eq_id_of_pullback_origin (a : N ⟶ N)
    (h : (Scheme.Modules.pullback (lift (toUnit T ≫ o) (𝟙 T)).left).map a = 𝟙 _) : a = 𝟙 N :=
  eq_id_of_pullback_map_eq_id (lift_left_snd_left o) (bijective_snd_left_appTop X T).2 a h

/-- Two morphisms `N ⟶ N'`, `N ≅ N'` invertible on `X × T`, that agree on `{o} × T` are equal. -/
theorem hom_ext_of_pullback_origin (e : N ≅ N') (u u' : N ⟶ N')
    (h : (Scheme.Modules.pullback (lift (toUnit T ≫ o) (𝟙 T)).left).map u =
      (Scheme.Modules.pullback (lift (toUnit T ≫ o) (𝟙 T)).left).map u') : u = u' :=
  hom_ext_of_pullback (lift_left_snd_left o) (bijective_snd_left_appTop X T).2 e u u' h

/-- Two isomorphisms of invertible modules on `X × T` that agree on `{o} × T` are equal. -/
theorem iso_ext_of_pullback_origin (k k' : N ≅ N')
    (h : (Scheme.Modules.pullback (lift (toUnit T ≫ o) (𝟙 T)).left).map k.hom =
      (Scheme.Modules.pullback (lift (toUnit T ≫ o) (𝟙 T)).left).map k'.hom) : k = k' :=
  iso_ext_of_pullback (lift_left_snd_left o) (bijective_snd_left_appTop X T).2 k k' h

omit [IsProper X.hom] [IsIntegral X.left] in
/-- **H4 step 4.** An isomorphism of invertible modules on `X × T` can be rescaled, by a unit of
`Γ(T, 𝒪_T)`, to restrict to a prescribed isomorphism on `{o} × T`. -/
theorem exists_iso_pullback_origin_eq (k : N ≅ N')
    (ν : (Scheme.Modules.pullback (lift (toUnit T ≫ o) (𝟙 T)).left).obj N ≅
      (Scheme.Modules.pullback (lift (toUnit T ≫ o) (𝟙 T)).left).obj N') :
    ∃ k' : N ≅ N', (Scheme.Modules.pullback (lift (toUnit T ≫ o) (𝟙 T)).left).map k'.hom =
      ν.hom :=
  exists_iso_pullback_map_eq (lift_left_snd_left o) k ν

/-- The isomorphisms `N ≅ N'` of invertible modules on `X × T`, if there is one, are exactly the
isomorphisms of their restrictions to `{o} × T`. -/
theorem bijective_mapIso_pullback_origin (k : Nonempty (N ≅ N')) :
    Function.Bijective fun k : N ≅ N' =>
      (Scheme.Modules.pullback (lift (toUnit T ≫ o) (𝟙 T)).left).mapIso k :=
  bijective_mapIso_pullback (lift_left_snd_left o) (bijective_snd_left_appTop X T).2 k

end Over

section Abelian

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] {T : Over (Spec (.of ℂ))}
  {N N' : (X ⊗ T).left.Modules}
  [Stacks.Ample.IsInvertibleModule (X ⊗ T).left N]

/-- **H4 step 6, abelian variety.** An automorphism (or endomorphism) of an invertible module on
`X × T` that is the identity on `{0} × T` is the identity. -/
theorem eq_id_of_pullback_zero (a : N ⟶ N)
    (h : (Scheme.Modules.pullback (lift (toUnit T ≫ η[X]) (𝟙 T)).left).map a = 𝟙 _) : a = 𝟙 N :=
  have : IsIntegral X.left := inferInstance
  eq_id_of_pullback_origin η[X] a h

/-- Two isomorphisms of invertible modules on `X × T` that agree on `{0} × T` are equal. -/
theorem iso_ext_of_pullback_zero (k k' : N ≅ N')
    (h : (Scheme.Modules.pullback (lift (toUnit T ≫ η[X]) (𝟙 T)).left).map k.hom =
      (Scheme.Modules.pullback (lift (toUnit T ≫ η[X]) (𝟙 T)).left).map k'.hom) : k = k' :=
  have : IsIntegral X.left := inferInstance
  iso_ext_of_pullback_origin η[X] k k' h

omit [IsAbelianVariety ℂ X] in
/-- **H4 step 4, abelian variety.** Rescaling to a prescribed isomorphism on `{0} × T` (this one
uses neither properness nor integrality: it holds for any group object `X`). -/
theorem exists_iso_pullback_zero_eq (k : N ≅ N')
    (ν : (Scheme.Modules.pullback (lift (toUnit T ≫ η[X]) (𝟙 T)).left).obj N ≅
      (Scheme.Modules.pullback (lift (toUnit T ≫ η[X]) (𝟙 T)).left).obj N') :
    ∃ k' : N ≅ N', (Scheme.Modules.pullback (lift (toUnit T ≫ η[X]) (𝟙 T)).left).map k'.hom =
      ν.hom :=
  exists_iso_pullback_origin_eq η[X] k ν

end Abelian

end AbelianPetri.Spectral.OriginRigidity
