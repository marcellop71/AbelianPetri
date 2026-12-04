/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.SardH0BaseChange

/-!
# `H0BaseChangeComplex` directly from Stacks' degree-`0` kernel model

`Stacks.AlgebraicGeometry.ProperFlatGlobalSections.exists_away_kernelModel` gives, near a prime of
a Noetherian `A`, a matrix `D` with `Γ(X', F_{X'}) ≃ ker (D ⊗ B)` for every `A`-algebra `B` in which
`g` is a unit and every cartesian square over `Spec A`. Here it is read on an affine open of `S`
and transported to `Sard.sectionsAlong`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace AbelianPetri
namespace CechH0

/-- Global sections of `M` on `X'`, as a `B`-module through `f' : X' ⟶ Spec B`
(the shape of `Sard.sectionsAlong`). -/
noncomputable abbrev along {X' : Scheme.{0}} {B : Type} [CommRing B] (f' : X' ⟶ Spec (.of B))
    (M : X'.Modules) : ModuleCat.{0} B :=
  (ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of B)).inv ≫ f'.appTop).hom).obj
    ((SheafOfModules.evaluation X'.ringCatSheaf (op (⊤ : X'.Opens))).obj M)

noncomputable def alongMapIso {X' : Scheme.{0}} {B : Type} [CommRing B] (f' : X' ⟶ Spec (.of B))
    {M N : X'.Modules} (e : M ≅ N) : along f' M ≅ along f' N :=
  (ModuleCat.restrictScalars _).mapIso ((SheafOfModules.evaluation _ _).mapIso e)

/-- A `B`-linear equivalence for Stacks' `sectionsModule` is one for `along`. -/
theorem nonempty_iso_along {X' : Scheme.{0}} {B : Type} [CommRing B] (f' : X' ⟶ Spec (.of B))
    (M : X'.Modules) (K : Type) [AddCommGroup K] [Module B K]
    (E : letI := Stacks.Cech.sectionsModule f' M ⊤; K ≃ₗ[B] Γ(M, ⊤)) :
    Nonempty (along f' M ≅ ModuleCat.of B K) := by
  let := Stacks.Cech.sectionsModule f' M ⊤
  have hmap : X'.presheaf.map (homOfLE (le_top : (⊤ : X'.Opens) ≤ ⊤)).op = 𝟙 _ := by
    rw [show (homOfLE (le_top : (⊤ : X'.Opens) ≤ ⊤)).op = 𝟙 _ from Subsingleton.elim _ _]
    exact X'.presheaf.map_id _
  have hring : Stacks.Cech.baseRingHom f' ⊤ = (Scheme.ΓSpecIso (.of B)).inv ≫ f'.appTop := by
    rw [Stacks.Cech.baseRingHom, Stacks.Cech.globalRingHom, hmap, Category.comp_id]
    rfl
  let E' : K ≃ₗ[B] along f' M :=
    { toFun := E
      invFun := E.symm
      map_add' := E.map_add
      left_inv := E.left_inv
      right_inv := E.right_inv
      map_smul' := fun b k => by
        rw [E.map_smul]
        change (Stacks.Cech.baseRingHom f' ⊤).hom b • E k =
          ((Scheme.ΓSpecIso (.of B)).inv ≫ f'.appTop).hom b • E k
        rw [hring] }
  exact ⟨E'.symm.toModuleIso⟩

/-- **Transport along an affine base**: `Sard.sectionsAlong` along `Spec B → Spec A → S` is any
model of the sections of the pullback of `F|_{P ×_S Spec A}` along a cartesian square. -/
theorem nonempty_sectionsAlong_iso {S P : Scheme.{0}} (q : P ⟶ S) (F : P.Modules) {A : Type}
    [CommRing A] (U : Spec (.of A) ⟶ S) {B : Type} [CommRing B] (φ : A →+* B)
    (t : Spec (.of B) ⟶ S) (ht : t = Spec.map (CommRingCat.ofHom φ) ≫ U) (K : Type)
    [AddCommGroup K] [Module B K]
    (Φ : ∀ {X' : Scheme.{0}} {f' : X' ⟶ Spec (.of B)} {g' : X' ⟶ pullback q U}
      (_ : IsPullback g' f' (pullback.snd q U) (Spec.map (CommRingCat.ofHom φ))),
      letI := Stacks.Cech.sectionsModule f'
        ((Scheme.Modules.pullback g').obj ((Scheme.Modules.pullback (pullback.fst q U)).obj F)) ⊤
      K ≃ₗ[B] Γ((Scheme.Modules.pullback g').obj
        ((Scheme.Modules.pullback (pullback.fst q U)).obj F), ⊤)) :
    Nonempty (Sard.sectionsAlong q F t ≅ ModuleCat.of B K) := by
  subst ht
  let g' : pullback q (Spec.map (CommRingCat.ofHom φ) ≫ U) ⟶ pullback q U :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom φ))
      (by rw [pullback.condition, Category.assoc])
  have h1 : g' ≫ pullback.fst q U = pullback.fst _ _ := pullback.lift_fst _ _ _
  have h2 : g' ≫ pullback.snd q U = pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom φ) :=
    pullback.lift_snd _ _ _
  have hsq : IsPullback g' (pullback.snd _ _) (pullback.snd q U)
      (Spec.map (CommRingCat.ofHom φ)) :=
    IsPullback.of_right (by rw [h1]; exact IsPullback.of_hasPullback _ _) h2
      (IsPullback.of_hasPullback q U)
  obtain ⟨e⟩ := nonempty_iso_along (pullback.snd q (Spec.map (CommRingCat.ofHom φ) ≫ U)) _ K
    (Φ hsq)
  let e1 : (Scheme.Modules.pullback (pullback.fst q (Spec.map (CommRingCat.ofHom φ) ≫ U))).obj F ≅
      (Scheme.Modules.pullback g').obj ((Scheme.Modules.pullback (pullback.fst q U)).obj F) :=
    eqToIso (by rw [← h1]) ≪≫ ((Scheme.Modules.pullbackComp g' (pullback.fst q U)).app F).symm
  exact ⟨alongMapIso _ e1 ≪≫ e⟩

end CechH0

open CechH0 in
/-- **`H0BaseChangeComplex`, proved** (EGA III 7.7.5): from Stacks'
`exists_away_kernelModel` on an affine open neighbourhood. -/
theorem Sard.h0BaseChangeComplex : Sard.H0BaseChangeComplex := by
  intro S _ P q _ _ F _ x
  obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : S.Opens) from trivial)
  have : IsNoetherianRing Γ(S, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  let U : Spec (.of Γ(S, V)) ⟶ S := hV.fromSpec
  let f : pullback q U ⟶ Spec (.of Γ(S, V)) := pullback.snd q U
  let F0 := (Scheme.Modules.pullback (pullback.fst q U)).obj F
  have : IsLocallyNoetherian (pullback q U) := LocallyOfFiniteType.isLocallyNoetherian f
  have := isFiniteLocallyFreeOfRank_pullback (pullback.fst q U) F 1
  have : F0.IsCoherent := isCoherent_of_isFiniteLocallyFreeOfRank F0 1
  have : F0.IsQuasicoherent :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent F0).1
  have : SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} F0 :=
    SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree F0 1
  have hflat := VectorBundleCodimensionOne.isFlatOver_of_isFiniteLocallyFree f F0
  obtain ⟨y, hy⟩ : x ∈ Set.range U.base := by
    rw [show U.base = hV.fromSpec.base from rfl, hV.range_fromSpec]; exact hxV
  obtain ⟨g, hg, r, β, D, -, Φ, -⟩ :=
    Stacks.AlgebraicGeometry.ProperFlatGlobalSections.exists_away_kernelModel f F0 hflat
      y.asIdeal
  let α := algebraMap Γ(S, V) (Localization.Away g)
  refine ⟨Localization.Away g, inferInstance, Spec.map (CommRingCat.ofHom α) ≫ U, inferInstance,
    ?_, r, β, D.map α, fun B γ => ?_⟩
  · have hy' : y ∈ Set.range (PrimeSpectrum.comap α) := by
      rw [PrimeSpectrum.localization_away_comap_range (Localization.Away g) g]
      exact hg
    obtain ⟨z, hz⟩ := hy'
    refine ⟨z, ?_⟩
    change U.base ((Spec.map (CommRingCat.ofHom α)).base z) = x
    rw [← hy]
    exact congrArg U.base hz
  · let φ : Γ(S, V) →+* B := γ.hom.comp α
    have hφ : IsUnit (φ g) := (IsLocalization.Away.algebraMap_isUnit g).map γ.hom
    rw [Matrix.map_map]
    obtain ⟨e⟩ :=
      nonempty_sectionsAlong_iso q F U φ (Spec.map γ ≫ Spec.map (CommRingCat.ofHom α) ≫ U)
      (by rw [← Category.assoc, ← Spec.map_comp]; rfl)
      (LinearMap.ker (D.map φ).mulVecLin) (fun hsq => Φ φ hφ hsq)
    exact ⟨e⟩

end AbelianPetri
