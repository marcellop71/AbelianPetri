/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.SardH0Proof
import StacksFrontier.AlgebraicGeometry.InternalHomCoherent.TopSectionsLinear
import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionFullyFaithful.PullbackSheafHom
import StacksFrontier.AlgebraicGeometry.PullbackSections.Qcqs
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.TwistByInvertible
import StacksFrontier.AlgebraicGeometry.Modules.DualFiniteLocallyFree

/-!
# A kernel model for the endomorphisms of a vector bundle in a proper flat family

Let `A` be a Noetherian ring, `f : P ⟶ Spec A` proper and flat, `F` a finite locally free
`𝒪_P`-module and `p` a prime of `A`. Nothing here is about pencils.

## What is proved

* `exists_endModel`: there are `g ∉ p` and a `β × r` matrix `D` over `A` with entries in `p`
  such that `End(F)_g ≃ₗ[A] ker (D ⊗ A_g)` (the left side is `LocalizedModule (powers g) (F ⟶ F)`
  for the `A`-linear structure `Scheme.Modules.linearOverBase f`), and for every field `κ`, every
  `χ : A →+* κ` with `χ g ≠ 0` and every cartesian square `X' = P ×_A κ`,
  `dim_κ End(F_{X'}) = dim_κ ker (D ⊗ κ)`.
* `exists_endModel_of_isDomain`: at `p = ⊥` (`A` a domain) the matrix is zero, so
  `End(F)_g ≃ₗ[A] (A_g)^r` and every fibre over `χ g ≠ 0` has `dim_κ End = r`.
* The pieces: `isFiniteLocallyFree_endSheaf` (`𝓗om(G, G)` is finite locally free),
  `nonempty_end_pullback_linearEquiv` (over any ring `B`, a model of `Γ(X', g'^* 𝓗om(F, F))` is a
  model of `End(g'^* F)`, `B`-linearly), `nonempty_localizedModule_end_linearEquiv` (over
  `B = A_g`, a model of `Γ(P ×_A A_g, 𝓗om(F, F))` is a model of `End(F)_g`, for `f`
  quasi-compact and quasi-separated), and the algebra `exists_isLocalizedModule_of_baseChange`.

## How

The coherent sheaf fed to Stacks' degree-zero kernel model
(`Stacks.AlgebraicGeometry.ProperFlatGlobalSections.exists_away_kernelModel`) is the internal hom
`𝓗om(F, F)` (`endSheaf`), not `F ⊗ F^∨`: Stacks has `(G ⟶ M) ≃ₗ[B] Γ(𝓗om(G, M))` over any base
ring (`internalHomSectionsTopLinearEquivGlobalSections`) and
`g'^* 𝓗om(G, F) ≅ 𝓗om(g'^* G, g'^* F)` for `G` finite locally free (`pullbackSheafHomIso`). The
localisation clause uses degree-zero flat base change along `A → A_g`
(`exists_linearEquiv_sections_baseChange`, [Stacks, Tag 02KH]) on `X' = P ×_A A_g`, instead of
restriction to the open `f⁻¹ D(g)`.

## What is NOT proved

* Only the existence of the equivalences: no naturality in `κ`, no compatibility of the two
  clauses with each other, no description of the equivalence in terms of `D` (Stacks' model is
  natural in the base ring; that naturality is discarded here).
* The first clause is `A`-linear only; no `A_g`-linear structure is put on
  `LocalizedModule (powers g) (F ⟶ F)` and no ring structure is transported (`ker D_g` is not
  identified with `End(F)_g` as an algebra).
* `r` is not identified with a rank or with `dim End` of a particular fibre beyond the stated
  equality; nothing is said at points where `g` vanishes.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

open scoped TensorProduct

namespace AbelianPetri.Spectral.PencilEndSections

/-! ### Algebra: a base change along ring isomorphisms is a localisation -/

/-- A localisation `A → A_S` read through ring isomorphisms `A ≃ R₀`, `A_S ≃ T₀` commuting with
the structure maps is a localisation `R₀ → T₀`. -/
theorem isLocalization_of_ringEquivs {A Ag R0 T0 : Type*} [CommRing A] [CommRing Ag]
    [Algebra A Ag] (S : Submonoid A) [IsLocalization S Ag] [CommRing R0] [CommRing T0]
    [Algebra R0 T0] (ρ : A ≃+* R0) (τ : Ag ≃+* T0)
    (hρτ : ∀ a, τ (algebraMap A Ag a) = algebraMap R0 T0 (ρ a)) :
    IsLocalization (S.map ((ρ : A →+* R0) : A →* R0)) T0 := by
  rw [isLocalization_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, s, hs, rfl⟩
    change IsUnit (algebraMap R0 T0 (ρ s))
    rw [← hρτ]
    exact (IsLocalization.map_units Ag ⟨s, hs⟩).map τ
  · intro z
    obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj S (τ.symm z)
    refine ⟨⟨ρ a, ⟨ρ s, s, s.2, rfl⟩⟩, ?_⟩
    change z * algebraMap R0 T0 (ρ s) = algebraMap R0 T0 (ρ a)
    rw [← hρτ, ← hρτ, ← h, map_mul, RingEquiv.apply_symm_apply]
  · intro x y hxy
    obtain ⟨a, rfl⟩ := ρ.surjective x
    obtain ⟨b, rfl⟩ := ρ.surjective y
    rw [← hρτ, ← hρτ] at hxy
    obtain ⟨c, hc⟩ := IsLocalization.exists_of_eq (M := S) (S := Ag) (τ.injective hxy)
    exact ⟨⟨ρ c, c, c.2, rfl⟩, by change ρ c * ρ a = ρ c * ρ b; rw [← map_mul, hc, map_mul]⟩

/-- A localisation of modules over `R₀` at the image of `S ⊆ A` is one over `A`, for module
structures on which `a : A` acts as `ρ a`. -/
theorem isLocalizedModule_of_map {A R0 N N' : Type*} [CommRing A] [CommRing R0]
    (ρ : A →+* R0) (S : Submonoid A) [AddCommGroup N] [AddCommGroup N'] [Module R0 N]
    [Module R0 N'] [Module A N] [Module A N'] (hN : ∀ (a : A) (x : N), a • x = ρ a • x)
    (hN' : ∀ (a : A) (y : N'), a • y = ρ a • y) (φ : N →ₗ[R0] N')
    [IsLocalizedModule (S.map (ρ : A →* R0)) φ] (ψ : N →ₗ[A] N') (hψ : ∀ x, ψ x = φ x) :
    IsLocalizedModule S ψ where
  map_units s := by
    have h := IsLocalizedModule.map_units φ (⟨ρ s, s, s.2, rfl⟩ : S.map (ρ : A →* R0))
    rw [Module.End.isUnit_iff] at h ⊢
    convert h using 1
    funext y
    exact hN' s y
  surj y := by
    obtain ⟨⟨x, ⟨_, s, hs, rfl⟩⟩, h⟩ := IsLocalizedModule.surj (S.map (ρ : A →* R0)) φ y
    refine ⟨⟨x, ⟨s, hs⟩⟩, ?_⟩
    change s • y = ψ x
    rw [hψ, hN']
    exact h
  exists_of_eq {x₁ x₂} h := by
    rw [hψ, hψ] at h
    obtain ⟨⟨_, s, hs, rfl⟩, hc⟩ :=
      IsLocalizedModule.exists_of_eq (S := S.map (ρ : A →* R0)) (f := φ) h
    refine ⟨⟨s, hs⟩, ?_⟩
    change s • x₁ = s • x₂
    rw [hN, hN]
    exact hc

/-- **From a base change to a localisation.** If `N'` is the base change `T₀ ⊗[R₀] N` and
`R₀ → T₀` is, through ring isomorphisms `ρ`, `τ`, the localisation `A → A_S`, then for the
`A`-module structures read through `ρ` and `τ` there is an `A`-linear `N → N'` exhibiting `N'` as
the localisation of `N` at `S`. -/
theorem exists_isLocalizedModule_of_baseChange {A Ag R0 T0 N N' : Type*} [CommRing A]
    [CommRing Ag] [Algebra A Ag] (S : Submonoid A) [IsLocalization S Ag] [CommRing R0]
    [CommRing T0] [Algebra R0 T0] (ρ : A ≃+* R0) (τ : Ag ≃+* T0)
    (hρτ : ∀ a, τ (algebraMap A Ag a) = algebraMap R0 T0 (ρ a))
    [AddCommGroup N] [AddCommGroup N'] [Module R0 N] [Module T0 N'] [Module R0 N']
    [IsScalarTower R0 T0 N'] (e : T0 ⊗[R0] N ≃ₗ[T0] N') [Module A N] [Module A N']
    (hN : ∀ (a : A) (x : N), a • x = ρ a • x)
    (hN' : ∀ (a : A) (y : N'), a • y = τ (algebraMap A Ag a) • y) :
    ∃ ψ : N →ₗ[A] N', IsLocalizedModule S ψ := by
  have hloc : IsLocalization (S.map ((ρ : A →+* R0) : A →* R0)) T0 :=
    isLocalization_of_ringEquivs S ρ τ hρτ
  have h1 : IsLocalizedModule (S.map ((ρ : A →+* R0) : A →* R0)) (TensorProduct.mk R0 T0 N 1) :=
    (isLocalizedModule_iff_isBaseChange (S.map ((ρ : A →+* R0) : A →* R0)) T0 _).2
      (TensorProduct.isBaseChange R0 N T0)
  let φ : N →ₗ[R0] N' := (e.restrictScalars R0 : (T0 ⊗[R0] N) →ₗ[R0] N') ∘ₗ
    TensorProduct.mk R0 T0 N 1
  have h2 : IsLocalizedModule (S.map ((ρ : A →+* R0) : A →* R0)) φ :=
    IsLocalizedModule.of_linearEquiv _ (TensorProduct.mk R0 T0 N 1) (e.restrictScalars R0)
  have hN'' : ∀ (a : A) (y : N'), a • y = ρ a • y := fun a y => by
    rw [hN', hρτ, algebraMap_smul]
  let ψ : N →ₗ[A] N' :=
    { toFun := φ
      map_add' := φ.map_add
      map_smul' := fun a x => by
        rw [RingHom.id_apply, hN, hN'', φ.map_smul] }
  exact ⟨ψ, isLocalizedModule_of_map (ρ : A →+* R0) S hN hN'' φ ψ fun _ => rfl⟩

/-! ### The sheaf of endomorphisms -/

/-- The sheaf of endomorphisms `𝓗om(G, G)`. -/
noncomputable abbrev endSheaf {W : Scheme.{0}} (G : W.Modules) : W.Modules :=
  (Stacks.Algebraization.sheafHomFunctor W G).obj G

/-- `𝓗om(G, G)` is finite locally free when `G` is. -/
theorem isFiniteLocallyFree_endSheaf {W : Scheme.{0}} (G : W.Modules)
    (hG : SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} G) :
    SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} (endSheaf G) :=
  @SheafOfModules.IsFiniteLocallyFree.of_iso W _ _
    (Stacks.Algebraization.tensorDualSheafHomIso G G hG)
    (Stacks.Chow.isFiniteLocallyFree_tensor hG
      (Stacks.AlgebraicGeometry.ReflexiveModules.isFiniteLocallyFree_dualSheaf G hG))

/-- **Endomorphisms of a pullback from a model of the sections of `g'^* 𝓗om(F, F)`.** For `F`
finite locally free on `P`, `g' : X' ⟶ P` and `f' : X' ⟶ Spec B`, a `B`-module `K` with
`K ≃ₗ[B] Γ(X', g'^* 𝓗om(F, F))` (Stacks' `sectionsModule` structure) is `B`-linearly equivalent
to `End(g'^* F)`. -/
theorem nonempty_end_pullback_linearEquiv {P X' : Scheme.{0}} {B : Type} [CommRing B]
    (f' : X' ⟶ Spec (.of B)) (g' : X' ⟶ P) (F : P.Modules)
    (hF : SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} F) (K : Type) [AddCommGroup K]
    [Module B K]
    (E : letI := Stacks.Cech.sectionsModule f' ((Scheme.Modules.pullback g').obj (endSheaf F)) ⊤
      K ≃ₗ[B] Γ((Scheme.Modules.pullback g').obj (endSheaf F), ⊤)) :
    letI := Scheme.Modules.linearOverBase f'
    Nonempty (((Scheme.Modules.pullback g').obj F ⟶ (Scheme.Modules.pullback g').obj F) ≃ₗ[B]
      K) := by
  let := Scheme.Modules.linearOverBase f'
  obtain ⟨e3⟩ := CechH0.nonempty_iso_along f' _ K E
  let e1 := internalHomSectionsTopLinearEquivGlobalSections f'
    ((Scheme.Modules.pullback g').obj F) ((Scheme.Modules.pullback g').obj F)
  let e2 := ((globalSectionsOver f').mapIso
    (Stacks.Algebraization.pullbackSheafHomIso g' F F hF).symm).toLinearEquiv
  exact ⟨e1.trans (e2.trans e3.toLinearEquiv)⟩


/-- **The localisation of `End(F)` from a model of the sections of `𝓗om(F, F)` over `A_g`.**
For `f : P ⟶ Spec A` quasi-compact and quasi-separated and a cartesian square `X' = P ×_A A_g`,
an `A_g`-module `K` with `K ≃ₗ[A_g] Γ(X', g'^* 𝓗om(F, F))` is `A`-linearly equivalent to the
localisation of `End(F)` at the powers of `g`: degree-zero flat base change
([Stacks, Tag 02KH]) along `A → A_g`. -/
theorem nonempty_localizedModule_end_linearEquiv {A : Type} [CommRing A] {P X' : Scheme.{0}}
    (f : P ⟶ Spec (.of A)) [QuasiCompact f] [QuasiSeparated f] (F : P.Modules)
    [(endSheaf F).IsQuasicoherent] (g : A) {f' : X' ⟶ Spec (.of (Localization.Away g))}
    {g' : X' ⟶ P}
    (hsq : IsPullback g' f' f
      (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away g)))))
    (K : Type) [AddCommGroup K] [Module (Localization.Away g) K] [Module A K]
    [IsScalarTower A (Localization.Away g) K]
    (E : letI := Stacks.Cech.sectionsModule f' ((Scheme.Modules.pullback g').obj (endSheaf F)) ⊤
      K ≃ₗ[Localization.Away g] Γ((Scheme.Modules.pullback g').obj (endSheaf F), ⊤)) :
    letI := Scheme.Modules.linearOverBase f
    Nonempty (LocalizedModule (Submonoid.powers g) (F ⟶ F) ≃ₗ[A] K) := by
  let := Scheme.Modules.linearOverBase f
  let Ag := Localization.Away g
  let α : A →+* Ag := algebraMap A Ag
  let q : Spec (.of Ag) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom α)
  let H := endSheaf F
  let H' := (Scheme.Modules.pullback g').obj H
  have : Flat q := Flat.SpecMap_iff.mpr
    (RingHom.flat_algebraMap_iff.2 (IsLocalization.flat Ag (Submonoid.powers g)))
  have : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace P := quasiSeparatedSpace_of_quasiSeparated f
  let algRT := Stacks.AlgebraicGeometry.SectionsBaseChange.baseAlgebra q
  let mN := Stacks.AlgebraicGeometry.SectionsBaseChange.baseModule f H ⊤
  let mN'R := Stacks.AlgebraicGeometry.SectionsBaseChange.baseModule (g' ≫ f) H' ⊤
  let mN'T := Stacks.AlgebraicGeometry.SectionsBaseChange.baseModule f' H' ⊤
  have tower := Stacks.AlgebraicGeometry.SectionsBaseChange.baseTower hsq H' ⊤
  obtain ⟨e, -⟩ :=
    Stacks.AlgebraicGeometry.SectionsBaseChange.exists_linearEquiv_sections_baseChange hsq H
  let ρ : A ≃+* Γ(Spec (.of A), ⊤) :=
    (Scheme.ΓSpecIso (.of A)).symm.commRingCatIsoToRingEquiv
  let τ : Ag ≃+* Γ(Spec (.of Ag), ⊤) :=
    (Scheme.ΓSpecIso (.of Ag)).symm.commRingCatIsoToRingEquiv
  have hρτ : ∀ a, τ (algebraMap A Ag a) =
      algebraMap Γ(Spec (.of A), ⊤) Γ(Spec (.of Ag), ⊤) (ρ a) := by
    intro a
    refine (congrArg (fun m : CommRingCat.of A ⟶ Γ(Spec (.of Ag), ⊤) => m.hom a)
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom α))).trans ?_
    change q.appTop.hom (ρ a) = (q.appLE ⊤ ⊤ _).hom (ρ a)
    rw [Stacks.Descent.appLE_top_top]
  let mA : Module A Γ(H, ⊤) := ((globalSectionsOver f).obj H).isModule
  let mAg' : Module Ag Γ(H', ⊤) := Stacks.Cech.sectionsModule f' H' ⊤
  let mA' : Module A Γ(H', ⊤) := Module.compHom _ α
  have hN : ∀ (a : A) (x : Γ(H, ⊤)), a • x = ρ a • x := by
    intro a x
    change ((Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop).hom a • x =
      (f.appLE ⊤ ⊤ _).hom ((Scheme.ΓSpecIso (.of A)).inv.hom a) • x
    rw [Stacks.Descent.appLE_top_top]
    rfl
  have hN' : ∀ (a : A) (y : Γ(H', ⊤)), a • y = τ (algebraMap A Ag a) • y := by
    intro a y
    have hmap : X'.presheaf.map (homOfLE (le_top : (⊤ : X'.Opens) ≤ ⊤)).op = 𝟙 _ := by
      rw [show (homOfLE (le_top : (⊤ : X'.Opens) ≤ ⊤)).op = 𝟙 _ from Subsingleton.elim _ _]
      exact X'.presheaf.map_id _
    have hring : Stacks.Cech.baseRingHom f' ⊤ =
        (Scheme.ΓSpecIso (.of Ag)).inv ≫ f'.appTop := by
      rw [Stacks.Cech.baseRingHom, Stacks.Cech.globalRingHom, hmap, Category.comp_id]
      rfl
    change (Stacks.Cech.baseRingHom f' ⊤).hom (α a) • y =
      (f'.appLE ⊤ ⊤ _).hom ((Scheme.ΓSpecIso (.of Ag)).inv.hom (α a)) • y
    rw [hring, Stacks.Descent.appLE_top_top]
    rfl
  obtain ⟨ψ, hψ⟩ := exists_isLocalizedModule_of_baseChange (Submonoid.powers g) ρ τ hρτ e hN hN'
  let e0 : (F ⟶ F) ≃ₗ[A] Γ(H, ⊤) := internalHomSectionsTopLinearEquivGlobalSections f F F
  have hloc : IsLocalizedModule (Submonoid.powers g) (ψ ∘ₗ (e0 : (F ⟶ F) →ₗ[A] Γ(H, ⊤))) :=
    IsLocalizedModule.of_linearEquiv_right _ ψ e0
  have : IsScalarTower A Ag Γ(H', ⊤) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact ⟨(IsLocalizedModule.iso (Submonoid.powers g) (ψ ∘ₗ (e0 : (F ⟶ F) →ₗ[A] Γ(H, ⊤)))).trans
    (E.restrictScalars A).symm⟩

/-! ### The kernel model -/

/-- **A kernel model for `End(F)` near a prime, compatible with base change to fields.** For
`f : P ⟶ Spec A` proper and flat over a Noetherian ring, `F` finite locally free and `p` a prime
of `A`, there are `g ∉ p` and a matrix `D` with entries in `p` such that
`End(F)_g ≃ₗ[A] ker (D ⊗ A_g)` and `dim_κ End(F_{X'}) = dim_κ ker (D ⊗ κ)` on every fibre
`X' = P ×_A κ` over a point where `g` does not vanish. -/
theorem exists_endModel {A : Type} [CommRing A] [IsNoetherianRing A] {P : Scheme.{0}}
    (f : P ⟶ Spec (.of A)) [IsProper f] [Flat f] (F : P.Modules)
    (hF : SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} F) (p : Ideal A) [p.IsPrime] :
    ∃ (g : A) (_ : g ∉ p) (r β : ℕ) (D : Matrix (Fin β) (Fin r) A) (_ : ∀ i j, D i j ∈ p),
      (letI := Scheme.Modules.linearOverBase f
       Nonempty (LocalizedModule (Submonoid.powers g) (F ⟶ F) ≃ₗ[A]
         LinearMap.ker (Matrix.mulVecLin (D.map (algebraMap A (Localization.Away g)))))) ∧
      ∀ (κ : Type) [Field κ] (χ : A →+* κ), χ g ≠ 0 →
        ∀ {X' : Scheme.{0}} {f' : X' ⟶ Spec (.of κ)} {g' : X' ⟶ P},
          IsPullback g' f' f (Spec.map (CommRingCat.ofHom χ)) →
          (letI := Scheme.Modules.linearOverBase f'
           Module.finrank κ
               ((Scheme.Modules.pullback g').obj F ⟶ (Scheme.Modules.pullback g').obj F) =
             Module.finrank κ (LinearMap.ker (Matrix.mulVecLin (D.map χ)))) := by
  have : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian f
  have hH := isFiniteLocallyFree_endSheaf F hF
  have : (endSheaf F).IsCoherent :=
    @Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFiniteLocallyFree P _ _ hH
  have : (endSheaf F).IsQuasicoherent :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent
      (endSheaf F)).1
  have hflat := @VectorBundleCodimensionOne.isFlatOver_of_isFiniteLocallyFree _ _ f _
    (endSheaf F) _ hH
  obtain ⟨g, hg, r, β, D, hD, Φ, -⟩ :=
    Stacks.AlgebraicGeometry.ProperFlatGlobalSections.exists_away_kernelModel f (endSheaf F)
      hflat p
  refine ⟨g, hg, r, β, D, hD, ?_, ?_⟩
  · exact nonempty_localizedModule_end_linearEquiv f F g (IsPullback.of_hasPullback _ _) _
      (Φ (algebraMap A (Localization.Away g)) (IsLocalization.Away.algebraMap_isUnit g)
        (IsPullback.of_hasPullback _ _))
  · intro κ _ χ hχ X' f' g' hsq
    let := Scheme.Modules.linearOverBase f'
    obtain ⟨e⟩ := nonempty_end_pullback_linearEquiv f' g' F hF _
      (Φ χ (isUnit_iff_ne_zero.2 hχ) hsq)
    exact e.finrank_eq

/-- **Over a domain, `End(F)` is generically free and its fibre dimension is generically
constant.** `exists_endModel` at `p = ⊥`: the matrix vanishes, so `End(F)_g ≃ₗ[A] (A_g)^r` for
some `g ≠ 0`, and `dim_κ End(F_{X'}) = r` on every fibre over a point where `g` does not vanish. -/
theorem exists_endModel_of_isDomain {A : Type} [CommRing A] [IsNoetherianRing A] [IsDomain A]
    {P : Scheme.{0}} (f : P ⟶ Spec (.of A)) [IsProper f] [Flat f] (F : P.Modules)
    (hF : SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} F) :
    ∃ (g : A) (_ : g ≠ 0) (r : ℕ),
      (letI := Scheme.Modules.linearOverBase f
       Nonempty (LocalizedModule (Submonoid.powers g) (F ⟶ F) ≃ₗ[A]
         (Fin r → Localization.Away g))) ∧
      ∀ (κ : Type) [Field κ] (χ : A →+* κ), χ g ≠ 0 →
        ∀ {X' : Scheme.{0}} {f' : X' ⟶ Spec (.of κ)} {g' : X' ⟶ P},
          IsPullback g' f' f (Spec.map (CommRingCat.ofHom χ)) →
          (letI := Scheme.Modules.linearOverBase f'
           Module.finrank κ
               ((Scheme.Modules.pullback g').obj F ⟶ (Scheme.Modules.pullback g').obj F) =
             r) := by
  let := Scheme.Modules.linearOverBase f
  obtain ⟨g, hg, r, β, D, hD, ⟨e⟩, h⟩ := exists_endModel f F hF (⊥ : Ideal A)
  have hD0 : D = 0 := by
    ext i j
    exact (Ideal.mem_bot).1 (hD i j)
  subst hD0
  refine ⟨g, fun h0 => hg (by rw [h0]; exact Ideal.zero_mem _), r, ⟨?_⟩, ?_⟩
  · have hker : LinearMap.ker (Matrix.mulVecLin
        ((0 : Matrix (Fin β) (Fin r) A).map (algebraMap A (Localization.Away g)))) = ⊤ := by
      rw [Matrix.map_zero _ (map_zero _), Matrix.mulVecLin_zero, LinearMap.ker_zero]
    exact e.trans (((LinearEquiv.ofEq _ _ hker).trans Submodule.topEquiv).restrictScalars A)
  · intro κ _ χ hχ X' f' g' hsq
    have h' := h κ χ hχ hsq
    rw [Matrix.map_zero _ (map_zero _), Matrix.mulVecLin_zero, LinearMap.ker_zero,
      finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h'
    exact h'

end AbelianPetri.Spectral.PencilEndSections
