/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.Normalise

/-!
# G3 without hypotheses: the sign loci are closed, `hfib` on both charts, the overlap

Plan J v3, G3, continuing `Spectral/Normalise.lean`. Notation: `X` an abelian surface over `ℂ`,
a reference configuration `(φ, q)` with normal form `Y = b₀ 1`, `Y² = f`, and a second
configuration (the pencil) `(φ', q')`, `Y'² = f`, with `Z_{φ'} ⊆ Z_φ`. The chart at `0` is
`Spec B₀`, `B₀ = ℂ[l][y]/(y² - f)` (`chartBase f`); `N' = chartQuot` of `Y'` and
`N_± = chartQuot` of `±Y` on `X × Spec B₀`.

## Proved

* `signLociClosed`: `Normalise.SignLociClosed` holds for invertible `N'`, `N₊`, `N₋` on
  `X × Spec R` (`X` proper and geometrically integral over `ℂ`, `R` Noetherian of finite type
  over `ℂ`) as soon as over every `ℂ`-point the fibre of `N'` is that of `N₊` or `N₋`. The loci
  are the primes over whose residue field `N' ⊗ N_±⁻¹` is trivial, closed by Stacks'
  `Cube.isClosed_setOf_isTrivial_fiber`. The bridge to `ℂ`-points: a closed point is the kernel of
  some `ψ : R → ℂ` over `ℂ` (`exists_ringHom_of_isClosed`, Zariski's lemma), every `ℂ`-point is
  `Spec ψ` (`exists_ringHom_of_point`), and for `𝔭 = ker ψ` the fibre over `κ(𝔭)` is the fibre
  over `Spec ψ` through an isomorphism (`exists_isIso_comp_resFibre`); classes are compared by
  `fibre_iso_iff`.
* `hfib_chartQuot`: on the chart at `0`, `f` not a square, either every fibre of `N'` is the
  fibre of `N₊` or every one is that of `N₋`. Each disjunct is the hypothesis `hfib` of
  `Reconstruct.existsUnique_pairIso_chart` for `(G', Y')` against `(G, ±Y)`.
* `inZ_swap_of_subset`, `hfib_chartQuot_swap`: the same on the chart at `∞`, read as the chart at
  `0` of the swapped pencils `(q, φ)`, `(q', φ')` (normal forms with a common `f₁`).
* `isEmpty_cokernel_iso_of_not_mem_branchSet`: off `branchSet L Z_φ` the two candidate fibres
  `coker(Y(l) ∓ y₀)` are not isomorphic; `exists_good_value`: such an `l` with `l ≠ 0`,
  `f(l) ≠ 0` exists; `sign_eq_of_overlap_point`: two signs read at such a point agree.

## NOT proved

* The invertibility of the three eigen-quotients is a hypothesis of `hfib_chartQuot`
  (`EigenQuotient.isInvertible_chartQuot` needs coherence and cyclicity, as in
  `Reconstruct.existsUnique_pairIso_chart`).
* The overlap identification: that over a `ℂ`-point of `X × Spec B₀₁` the fibres of the chart-`0`
  and chart-`∞` eigen-quotients (of the pencil and of the reference) are the cokernels above and
  correspond through `EigenQuotient.chartOverlapIso`. `sign_eq_of_overlap_point` takes them as
  the hypotheses `hA₀`, `hA₁`. The chart at `∞` of `(φ, q)` (`pencilFamilyInfty`, `glueIso`) is
  not identified here with the chart at `0` of `(q, φ)`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Stacks.Zeta
open CartesianMonoidalCategory
open Stacks.SheafOfModules (pullbackPicardHom)

namespace AbelianPetri.Spectral.NormaliseSign

/-! ### Classes and fibres -/

section Pic

/-- A pulled-back invertible module is trivial exactly when the pulled-back class vanishes. -/
theorem nonempty_pullback_iso_unit_iff {A C : Scheme.{0}} (φ : A ⟶ C) (Q : C.Modules)
    (hQ : Stacks.SheafOfModules.IsInvertible C.presheaf C.ringCatIsSheaf Q) :
    Nonempty ((Scheme.Modules.pullback φ).obj Q ≅ SheafOfModules.unit _) ↔
      pullbackPicardHom φ (Stacks.SheafOfModules.picardClass C.presheaf C.ringCatIsSheaf Q hQ) =
        0 := by
  rw [KL.pullbackPicardHom_picardClass]
  constructor
  · rintro ⟨e⟩
    exact (Stacks.SheafOfModules.pullbackPicardClass_eq_zero_iff φ Q hQ).2
      ⟨((Stacks.ProjectiveBundleQuotients.pullbackIso φ).app Q).symm ≪≫ e⟩
  · intro h
    exact ⟨(Stacks.ProjectiveBundleQuotients.pullbackIso φ).app Q ≪≫
      ((Stacks.SheafOfModules.pullbackPicardClass_eq_zero_iff φ Q hQ).1 h).some⟩

/-- Two pulled-back invertible modules are isomorphic exactly when the pulled-back classes
agree. -/
theorem nonempty_pullback_iso_iff {A C : Scheme.{0}} (φ : A ⟶ C) (N₁ N₂ : C.Modules)
    (hN₁ : Stacks.SheafOfModules.IsInvertible C.presheaf C.ringCatIsSheaf N₁)
    (hN₂ : Stacks.SheafOfModules.IsInvertible C.presheaf C.ringCatIsSheaf N₂) :
    Nonempty ((Scheme.Modules.pullback φ).obj N₁ ≅ (Scheme.Modules.pullback φ).obj N₂) ↔
      pullbackPicardHom φ (Stacks.SheafOfModules.picardClass C.presheaf C.ringCatIsSheaf N₁ hN₁) =
        pullbackPicardHom φ
          (Stacks.SheafOfModules.picardClass C.presheaf C.ringCatIsSheaf N₂ hN₂) := by
  refine ⟨SeesawReduced.pullbackPicardHom_eq_of_iso φ N₁ N₂ hN₁ hN₂, fun h => ?_⟩
  rw [KL.pullbackPicardHom_picardClass, KL.pullbackPicardHom_picardClass] at h
  obtain ⟨e⟩ := (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).1 h
  exact ⟨(Stacks.ProjectiveBundleQuotients.pullbackIso φ).app N₁ ≪≫ e ≪≫
    ((Stacks.ProjectiveBundleQuotients.pullbackIso φ).app N₂).symm⟩

/-- Pulling back along an isomorphism is injective on classes. -/
theorem pullbackPicardHom_injective {A C : Scheme.{0}} (φ : A ⟶ C) [IsIso φ] :
    Function.Injective (pullbackPicardHom φ) := fun a b h => by
  have := congrArg (pullbackPicardHom (inv φ)) h
  rwa [KL.pullbackPicardHom_comp_apply, KL.pullbackPicardHom_comp_apply, IsIso.inv_hom_id,
    KL.pullbackPicardHom_id_apply, KL.pullbackPicardHom_id_apply] at this

/-- `φ^*(a - b) = 0 ↔ φ^* a = φ^* b`. -/
theorem pullbackPicardHom_sub_eq_zero_iff {A C : Scheme.{0}} (φ : A ⟶ C) (a b : C.picardGroup) :
    pullbackPicardHom φ (a - b) = 0 ↔ pullbackPicardHom φ a = pullbackPicardHom φ b := by
  rw [map_sub, sub_eq_zero]

end Pic

/-! ### The fibre over a residue field and over a `ℂ`-point -/

section Residue

variable (X : Over (Spec (.of ℂ))) (R : Type) [CommRing R] [Algebra ℂ R]

/-- The base `Spec R` as a scheme over `ℂ`. -/
noncomputable abbrev baseOf : Over (Spec (.of ℂ)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))

variable {R}

/-- The inclusion of the fibre of `X × Spec R ⟶ Spec R` over the residue field of `𝔭`. -/
noncomputable def resFibre (𝔭 : PrimeSpectrum R) :
    pullback (pullback.snd X.hom (Spec.map (CommRingCat.ofHom (algebraMap ℂ R))))
        (Spec.map (CommRingCat.ofHom (algebraMap R 𝔭.asIdeal.ResidueField))) ⟶
      (X ⊗ baseOf R).left :=
  pullback.fst _ _

/-- **The fibre over a `ℂ`-point is the fibre over the residue field.** For `ψ : R → ℂ` over
`ℂ`, a prime `𝔭 = ker ψ` and the `ℂ`-point `τ` with `τ = Spec ψ`, the inclusion `X → X × Spec R`
of `X × {τ}` factors through the fibre over `κ(𝔭)` by an isomorphism. -/
theorem exists_isIso_comp_resFibre (𝔭 : PrimeSpectrum R) (ψ : R →+* ℂ)
    (hψ : ∀ a : ℂ, ψ (algebraMap ℂ R a) = a) (h𝔭 : 𝔭.asIdeal = RingHom.ker ψ)
    (τ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ baseOf R)
    (hτ : τ.left = Spec.map (CommRingCat.ofHom ψ)) :
    ∃ m : X.left ⟶ pullback (pullback.snd X.hom (Spec.map (CommRingCat.ofHom (algebraMap ℂ R))))
        (Spec.map (CommRingCat.ofHom (algebraMap R 𝔭.asIdeal.ResidueField))),
      IsIso m ∧ m ≫ resFibre X 𝔭 = (lift (𝟙 X) (toUnit X ≫ τ)).left := by
  set κ := 𝔭.asIdeal.ResidueField
  set g := Spec.map (CommRingCat.ofHom (algebraMap ℂ R))
  set r := Spec.map (CommRingCat.ofHom (algebraMap R κ))
  let ψκ : κ →+* ℂ := Ideal.ResidueField.lift 𝔭.asIdeal ψ (h𝔭.le) (fun x hx =>
    (isUnit_iff_ne_zero.2 fun h => hx (h𝔭 ▸ RingHom.mem_ker.2 h) : IsUnit (ψ x)))
  have hres : ∀ x : R, algebraMap R κ x = algebraMap R κ (algebraMap ℂ R (ψ x)) := fun x => by
    rw [← sub_eq_zero, ← map_sub, Ideal.algebraMap_residueField_eq_zero, h𝔭, RingHom.mem_ker,
      map_sub, hψ, sub_self]
  have hlift : ∀ x : R, ψκ (algebraMap R κ x) = ψ x := fun x =>
    Ideal.ResidueField.lift_algebraMap _ _ _ _ x
  set sψ := Spec.map (CommRingCat.ofHom ψκ)
  have hι := SeesawReduced.lift_left_eq_fibre X (baseOf R) τ
  have hsr : sψ ≫ r = τ.left := by
    rw [hτ, ← Spec.map_comp]
    congr 1
    ext x
    exact hlift x
  have hrg : r ≫ g ≫ τ.left = r := by
    rw [hτ, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext x
    exact (hres x).symm
  have hrgs : r ≫ g ≫ sψ = 𝟙 _ := by
    rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext x
    change algebraMap R κ (algebraMap ℂ R (ψκ (algebraMap R κ x))) = algebraMap R κ x
    rw [hlift]
    exact (hres x).symm
  let ι := (lift (𝟙 X) (toUnit X ≫ τ)).left
  have hιs : ι ≫ pullback.snd X.hom g = X.hom ≫ τ.left := by
    change ι ≫ pullback.snd X.hom (baseOf R).hom = _
    rw [show ι = _ from hι, SeesawReduced.fibre_snd]
  have hιf : ι ≫ pullback.fst X.hom g = 𝟙 _ := by
    change ι ≫ pullback.fst X.hom (baseOf R).hom = _
    rw [show ι = _ from hι, SeesawReduced.fibre_fst]
  let m : X.left ⟶ pullback (pullback.snd X.hom g) r :=
    pullback.lift ι (X.hom ≫ sψ) (by rw [hιs, Category.assoc, hsr])
  let n : pullback (pullback.snd X.hom g) r ⟶ X.left :=
    pullback.fst _ _ ≫ pullback.fst X.hom g
  have hmn : m ≫ n = 𝟙 _ := by
    simp only [m, n, pullback.lift_fst_assoc, hιf]
  have hnm : n ≫ m = 𝟙 _ := by
    have c₁ := pullback.condition (f := X.hom) (g := g)
    have c₂ := pullback.condition (f := pullback.snd X.hom g) (g := r)
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp only [m, n, Category.assoc, pullback.lift_fst, hιf, Category.comp_id, Category.id_comp]
      · simp only [m, n, Category.assoc, pullback.lift_fst, hιs, Category.id_comp]
        rw [reassoc_of% c₁, reassoc_of% c₂, hrg]
        exact c₂.symm
    · simp only [m, n, Category.assoc, pullback.lift_snd, Category.id_comp]
      rw [reassoc_of% c₁, reassoc_of% c₂, hrgs, Category.comp_id]
  exact ⟨m, ⟨n, hmn, hnm⟩, by rw [resFibre]; exact pullback.lift_fst _ _ _⟩

end Residue

/-! ### `ℂ`-points and closed points of `Spec R` -/

section Points

variable {R : Type} [CommRing R] [Algebra ℂ R]

/-- A `ℂ`-point of `Spec R` over `ℂ` is `Spec ψ` for a ring map `ψ : R → ℂ` over `ℂ`. -/
theorem exists_ringHom_of_point (τ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ baseOf R) :
    ∃ ψ : R →+* ℂ, (∀ a : ℂ, ψ (algebraMap ℂ R a) = a) ∧
      τ.left = Spec.map (CommRingCat.ofHom ψ) := by
  refine ⟨(Spec.preimage τ.left).hom, fun a => ?_, (Spec.map_preimage τ.left).symm⟩
  have hw : τ.left ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) = 𝟙 (Spec (.of ℂ)) :=
    Over.w τ
  rw [← Spec.map_preimage τ.left, ← Spec.map_comp] at hw
  have := congrArg (fun φ => φ.hom a) (Spec.map_injective (hw.trans (Spec.map_id _).symm))
  simpa using this

/-- The `ℂ`-point `Spec ψ` of `Spec R`, for `ψ : R → ℂ` over `ℂ`. -/
noncomputable def pointOfRingHom (ψ : R →+* ℂ) (hψ : ∀ a : ℂ, ψ (algebraMap ℂ R a) = a) :
    𝟙_ (Over (Spec (.of ℂ))) ⟶ baseOf R :=
  Over.homMk (Spec.map (CommRingCat.ofHom ψ)) (by
    change Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) =
      𝟙 (Spec (.of ℂ))
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext a
    exact hψ a)

/-- **Nullstellensatz.** A closed point of `Spec R`, `R` of finite type over `ℂ`, is the kernel
of a ring map `R → ℂ` over `ℂ`. -/
theorem exists_ringHom_of_isClosed [Algebra.FiniteType ℂ R] (x : PrimeSpectrum R)
    (hx : IsClosed ({x} : Set (PrimeSpectrum R))) :
    ∃ ψ : R →+* ℂ, (∀ a : ℂ, ψ (algebraMap ℂ R a) = a) ∧ x.asIdeal = RingHom.ker ψ := by
  have hm : x.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).1 hx
  let := Ideal.Quotient.field x.asIdeal
  have : Algebra.FiniteType ℂ (R ⧸ x.asIdeal) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ x.asIdeal)
      (Ideal.Quotient.mkₐ_surjective ℂ x.asIdeal)
  have : Module.Finite ℂ (R ⧸ x.asIdeal) := finite_of_finite_type_of_isJacobsonRing ℂ _
  have hb := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := R ⧸ x.asIdeal)
  let e := RingEquiv.ofBijective (algebraMap ℂ (R ⧸ x.asIdeal)) hb
  refine ⟨e.symm.toRingHom.comp (Ideal.Quotient.mk x.asIdeal), fun a => ?_, ?_⟩
  · rw [RingHom.comp_apply, Ideal.Quotient.mk_algebraMap]
    exact e.symm_apply_apply a
  · ext r
    rw [RingHom.mem_ker, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      map_eq_zero_iff _ e.symm.injective, Ideal.Quotient.eq_zero_iff_mem]

end Points

/-! ### The sign loci are closed -/

section Closed

variable (X : Over (Spec (.of ℂ))) {R : Type} [CommRing R] [Algebra ℂ R]

/-- Isomorphism on the fibre over a `ℂ`-point ↔ equality of classes on the fibre over the
residue field. -/
theorem fibre_iso_iff (τ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ baseOf R) (𝔭 : PrimeSpectrum R)
    (m : X.left ⟶ pullback (pullback.snd X.hom (Spec.map (CommRingCat.ofHom (algebraMap ℂ R))))
        (Spec.map (CommRingCat.ofHom (algebraMap R 𝔭.asIdeal.ResidueField)))) [IsIso m]
    (hm : m ≫ resFibre X 𝔭 = (lift (𝟙 X) (toUnit X ≫ τ)).left) (N₁ N₂ : (X ⊗ baseOf R).left.Modules)
    (hN₁ : Stacks.SheafOfModules.IsInvertible (X ⊗ baseOf R).left.presheaf
      (X ⊗ baseOf R).left.ringCatIsSheaf N₁)
    (hN₂ : Stacks.SheafOfModules.IsInvertible (X ⊗ baseOf R).left.presheaf
      (X ⊗ baseOf R).left.ringCatIsSheaf N₂) :
    Nonempty ((Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj N₁ ≅
        (Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj N₂) ↔
      pullbackPicardHom (resFibre X 𝔭) (Stacks.SheafOfModules.picardClass
          (X ⊗ baseOf R).left.presheaf (X ⊗ baseOf R).left.ringCatIsSheaf N₁ hN₁) =
        pullbackPicardHom (resFibre X 𝔭) (Stacks.SheafOfModules.picardClass
          (X ⊗ baseOf R).left.presheaf (X ⊗ baseOf R).left.ringCatIsSheaf N₂ hN₂) := by
  refine (nonempty_pullback_iso_iff (C := (X ⊗ baseOf R).left) (lift (𝟙 X) (toUnit X ≫ τ)).left
    N₁ N₂ hN₁ hN₂).trans ?_
  have e : ∀ c, pullbackPicardHom (lift (𝟙 X) (toUnit X ≫ τ)).left c =
      pullbackPicardHom m (pullbackPicardHom (resFibre X 𝔭) c) := fun c => by
    rw [KL.pullbackPicardHom_comp_apply, hm]
  constructor
  · intro h
    exact pullbackPicardHom_injective m ((e _).symm.trans (h.trans (e _)))
  · intro h
    exact (e _).trans ((congrArg _ h).trans (e _).symm)

variable [IsProper X.hom] [GeometricallyIntegral X.hom] [IsNoetherianRing R]
  [Algebra.FiniteType ℂ R]

omit [Algebra.FiniteType ℂ R] in
/-- The locus of primes over whose residue field `Q` is trivial is closed (Stacks'
`Cube.isClosed_setOf_isTrivial_fiber`). -/
theorem isClosed_resFibre_trivial (Q : (X ⊗ baseOf R).left.Modules)
    (hQ : Stacks.SheafOfModules.IsInvertible (X ⊗ baseOf R).left.presheaf
      (X ⊗ baseOf R).left.ringCatIsSheaf Q) :
    IsClosed {𝔭 : PrimeSpectrum R |
      Nonempty ((Scheme.Modules.pullback (resFibre X 𝔭)).obj Q ≅ SheafOfModules.unit _)} :=
  AlgebraicGeometry.Cube.isClosed_setOf_isTrivial_fiber (k := ℂ) (R := R) X.hom Q hQ

omit [Algebra.FiniteType ℂ R] in
/-- The same locus, as a closed subset of the scheme `Spec R`. -/
theorem isClosed_resFibre_trivial' (Q : (X ⊗ baseOf R).left.Modules)
    (hQ : Stacks.SheafOfModules.IsInvertible (X ⊗ baseOf R).left.presheaf
      (X ⊗ baseOf R).left.ringCatIsSheaf Q) :
    IsClosed (X := (baseOf R).left) {x | Nonempty ((Scheme.Modules.pullback
      (resFibre X (show PrimeSpectrum R from x))).obj Q ≅ SheafOfModules.unit _)} :=
  isClosed_resFibre_trivial X Q hQ

/-- **`SignLociClosed`, proved.** `X` proper and geometrically integral over `ℂ`, `R` a
Noetherian `ℂ`-algebra of finite type; invertible `N'`, `N₊`, `N₋` on `X × Spec R` such that over
every `ℂ`-point the fibre of `N'` is that of `N₊` or that of `N₋`. The two loci are the primes
`𝔭` over whose residue field `N' ⊗ N_±⁻¹` is trivial (closed: Stacks'
`Cube.isClosed_setOf_isTrivial_fiber`); at a closed point `κ(𝔭) = ℂ` (Nullstellensatz,
`exists_ringHom_of_isClosed`) and the residue fibre is the `ℂ`-fibre (`exists_isIso_comp_resFibre`).
-/
theorem signLociClosed (N' Np Nm : (X ⊗ baseOf R).left.Modules)
    (hN' : Stacks.SheafOfModules.IsInvertible (X ⊗ baseOf R).left.presheaf
      (X ⊗ baseOf R).left.ringCatIsSheaf N')
    (hNp : Stacks.SheafOfModules.IsInvertible (X ⊗ baseOf R).left.presheaf
      (X ⊗ baseOf R).left.ringCatIsSheaf Np)
    (hNm : Stacks.SheafOfModules.IsInvertible (X ⊗ baseOf R).left.presheaf
      (X ⊗ baseOf R).left.ringCatIsSheaf Nm)
    (hpt : ∀ τ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ baseOf R,
      Nonempty ((Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj N' ≅
          (Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj Np) ∨
        Nonempty ((Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj N' ≅
          (Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj Nm)) :
    Normalise.SignLociClosed X (baseOf R) N' Np Nm := by
  let c : ∀ (N : (X ⊗ baseOf R).left.Modules) (_ : Stacks.SheafOfModules.IsInvertible
      (X ⊗ baseOf R).left.presheaf (X ⊗ baseOf R).left.ringCatIsSheaf N),
      (X ⊗ baseOf R).left.picardGroup := fun N hN =>
        Stacks.SheafOfModules.picardClass (X ⊗ baseOf R).left.presheaf
          (X ⊗ baseOf R).left.ringCatIsSheaf N hN
  obtain ⟨Qp, hQp, hcp⟩ := Stacks.SheafOfModules.exists_picardClass_eq
    (X ⊗ baseOf R).left.presheaf (X ⊗ baseOf R).left.ringCatIsSheaf (c N' hN' - c Np hNp)
  obtain ⟨Qm, hQm, hcm⟩ := Stacks.SheafOfModules.exists_picardClass_eq
    (X ⊗ baseOf R).left.presheaf (X ⊗ baseOf R).left.ringCatIsSheaf (c N' hN' - c Nm hNm)
  have key : ∀ (N Q : (X ⊗ baseOf R).left.Modules) (hN : Stacks.SheafOfModules.IsInvertible
      (X ⊗ baseOf R).left.presheaf (X ⊗ baseOf R).left.ringCatIsSheaf N)
      (hQ : Stacks.SheafOfModules.IsInvertible
      (X ⊗ baseOf R).left.presheaf (X ⊗ baseOf R).left.ringCatIsSheaf Q),
      c Q hQ = c N' hN' - c N hN → ∀ 𝔭 : PrimeSpectrum R,
      Nonempty ((Scheme.Modules.pullback (resFibre X 𝔭)).obj Q ≅ SheafOfModules.unit _) ↔
        pullbackPicardHom (resFibre X 𝔭) (c N' hN') =
          pullbackPicardHom (resFibre X 𝔭) (c N hN) := by
    intro N Q hN hQ hc 𝔭
    refine (nonempty_pullback_iso_unit_iff (C := (X ⊗ baseOf R).left) (resFibre X 𝔭) Q
      hQ).trans ?_
    change pullbackPicardHom (resFibre X 𝔭) (c Q hQ) = 0 ↔ _
    rw [hc]
    exact pullbackPicardHom_sub_eq_zero_iff _ _ _
  refine ⟨{x | Nonempty ((Scheme.Modules.pullback
      (resFibre X (show PrimeSpectrum R from x))).obj Qp ≅ SheafOfModules.unit _)},
    {x | Nonempty ((Scheme.Modules.pullback
      (resFibre X (show PrimeSpectrum R from x))).obj Qm ≅ SheafOfModules.unit _)},
    isClosed_resFibre_trivial' X Qp hQp, isClosed_resFibre_trivial' X Qm hQm, ?_, ?_, ?_⟩
  · intro x hx
    let p : PrimeSpectrum R := x
    have hp : IsClosed ({p} : Set (PrimeSpectrum R)) := hx
    obtain ⟨ψ, hψ, hx'⟩ := exists_ringHom_of_isClosed p hp
    obtain ⟨m, hm, hmf⟩ := exists_isIso_comp_resFibre X p ψ hψ hx' (pointOfRingHom ψ hψ) rfl
    rcases hpt (pointOfRingHom ψ hψ) with h | h
    · exact Or.inl ((key Np Qp hNp hQp hcp p).2 ((fibre_iso_iff X _ p m hmf N' Np hN' hNp).1 h))
    · exact Or.inr ((key Nm Qm hNm hQm hcm p).2 ((fibre_iso_iff X _ p m hmf N' Nm hN' hNm).1 h))
  · intro hA τ
    obtain ⟨ψ, hψ, hτ⟩ := exists_ringHom_of_point τ
    let 𝔭 : PrimeSpectrum R := ⟨RingHom.ker ψ, RingHom.ker_isPrime ψ⟩
    obtain ⟨m, hm, hmf⟩ := exists_isIso_comp_resFibre X 𝔭 ψ hψ rfl τ hτ
    have h𝔭 : Nonempty ((Scheme.Modules.pullback (resFibre X 𝔭)).obj Qp ≅
        SheafOfModules.unit _) := by
      have := hA ▸ Set.mem_univ (show (baseOf R).left from 𝔭)
      exact this
    exact (fibre_iso_iff X τ 𝔭 m hmf N' Np hN' hNp).2 ((key Np Qp hNp hQp hcp 𝔭).1 h𝔭)
  · intro hB τ
    obtain ⟨ψ, hψ, hτ⟩ := exists_ringHom_of_point τ
    let 𝔭 : PrimeSpectrum R := ⟨RingHom.ker ψ, RingHom.ker_isPrime ψ⟩
    obtain ⟨m, hm, hmf⟩ := exists_isIso_comp_resFibre X 𝔭 ψ hψ rfl τ hτ
    have h𝔭 : Nonempty ((Scheme.Modules.pullback (resFibre X 𝔭)).obj Qm ≅
        SheafOfModules.unit _) := by
      have := hB ▸ Set.mem_univ (show (baseOf R).left from 𝔭)
      exact this
    exact (fibre_iso_iff X τ 𝔭 m hmf N' Nm hN' hNm).2 ((key Nm Qm hNm hQm hcm 𝔭).1 h𝔭)

end Closed

/-! ### `hfib` on the chart at `0`, and at `∞` for the swapped pencils -/

section Hfib

open Stacks.AlgebraicGeometry.ReflexiveModules KLVanish DegDiv ExceptionalCurveContraction
open PencilIncidenceFibres AbelianPetri.PencilFamily
open PencilEndRestrict PencilEndFibre PencilEnd PencilChart SpectralLine EigenQuotient
open EigenFibreClass Normalise

attribute [local instance] AlgebraicGeometry.modulesLinear PencilEnd.famLinear

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

/-- **G3 on the chart at `0`, unconditional.** Two configurations with the same `f`, `f` not a
square, `Z_{φ'} ⊆ Z_φ`, and invertible eigen-quotients: one sign serves every `ℂ`-point of
`Spec B₀`. Each disjunct is the hypothesis `hfib` of `Reconstruct.existsUnique_pairIso_chart`
for the pencil `(G', Y')` against the reference `(G, ±Y)`
(`fibre_chartQuot_sign_dichotomy`, `signLociClosed`, `Normalise.hfib_of_signLociClosed`). -/
theorem hfib_chartQuot
    (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    (h2 : h0 (curveOf X L t) D = 2)
    (q φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hq : q ≠ 0) (hφ : ∀ c : ℂ, φ ≠ c • q)
    [(lmE _ s).IsQuasicoherent] [(pushedLineBundle L t (K - D)).IsQuasicoherent]
    (hQ : (pushedLineBundle L t (K - D)).IsFiniteType) (h : ∀ l : ℂ, Epi (φ - l • q))
    (b₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily φ q))))
    (f : Polynomial ℂ) (h₀ : b₀ 0 = 1) (hf : b₀ 1 * b₀ 1 = f • (1 : End _))
    (t' : Γ(L, ⊤)) [IsProper (curveOf X L t')] [Smooth (curveOf X L t')]
    [IsCurve ℂ (curveOf X L t')]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t').subscheme]
    (D' K' : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t').subscheme →₀ ℤ)
    (hKc' : IsCanonicalDivisor (curveOf X L t') K')
    (s' : Fin (h0 (curveOf X L t') D') → (pushedLineBundle L t' D').sections)
    (hD' : IsBasePointFree (curveOf X L t') D') (hs' : IsLMData L t' D' s')
    (h2' : h0 (curveOf X L t') D' = 2)
    (q' φ' : lmE _ s' ⟶ pushedLineBundle L t' (K' - D')) (hq' : q' ≠ 0)
    (hφ' : ∀ c : ℂ, φ' ≠ c • q')
    [(lmE _ s').IsQuasicoherent] [(pushedLineBundle L t' (K' - D')).IsQuasicoherent]
    (hQ' : (pushedLineBundle L t' (K' - D')).IsFiniteType) (h' : ∀ l : ℂ, Epi (φ' - l • q'))
    (b₀' : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily φ' q'))))
    (h₀' : b₀' 0 = 1) (hf' : b₀' 1 * b₀' 1 = f • (1 : End _))
    (hZ : ∀ a l, InZ L φ' q' a l → InZ L φ q a l) (hsq : ¬ IsSquare f)
    (hN' : Stacks.SheafOfModules.IsInvertible (X ⊗ chartBase f).left.presheaf
      (X ⊗ chartBase f).left.ringCatIsSheaf
        (chartQuot X f (kernel (pencilFamily φ' q')) (endLin (R := Polynomial ℂ) _ (b₀' 1))))
    (hNp : Stacks.SheafOfModules.IsInvertible (X ⊗ chartBase f).left.presheaf
      (X ⊗ chartBase f).left.ringCatIsSheaf
        (chartQuot X f (kernel (pencilFamily φ q)) (endLin (R := Polynomial ℂ) _ (b₀ 1))))
    (hNm : Stacks.SheafOfModules.IsInvertible (X ⊗ chartBase f).left.presheaf
      (X ⊗ chartBase f).left.ringCatIsSheaf
        (chartQuot X f (kernel (pencilFamily φ q)) (-endLin (R := Polynomial ℂ) _ (b₀ 1)))) :
    (∀ τ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ chartBase f,
      Nonempty ((Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj
          (chartQuot X f (kernel (pencilFamily φ' q')) (endLin (R := Polynomial ℂ) _ (b₀' 1))) ≅
        (Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj
          (chartQuot X f (kernel (pencilFamily φ q)) (endLin (R := Polynomial ℂ) _ (b₀ 1))))) ∨
    (∀ τ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ chartBase f,
      Nonempty ((Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj
          (chartQuot X f (kernel (pencilFamily φ' q')) (endLin (R := Polynomial ℂ) _ (b₀' 1))) ≅
        (Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj
          (chartQuot X f (kernel (pencilFamily φ q)) (-endLin (R := Polynomial ℂ) _ (b₀ 1))))) := by
  have hf0 : f ≠ 0 := fun h0 => hsq ⟨0, by simp [h0]⟩
  have := isReduced_chartBase f hf0
  have : Algebra.FiniteType ℂ (DoubleCover.Chart₀ f) := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
      (inferInstance : LocallyOfFiniteType
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ (DoubleCover.Chart₀ f))))))
  have := Algebra.FiniteType.isNoetherianRing ℂ (DoubleCover.Chart₀ f)
  exact hfib_of_signLociClosed hsq _ _ _ (signLociClosed X (R := DoubleCover.Chart₀ f) _ _ _
    hN' hNp hNm fun τ => fibre_chartQuot_sign_dichotomy hdim hamp n hn hh0 hNS t D K hKc s hD hs
      h2 q φ hq hφ hQ h b₀ f h₀ hf t' D' K' hKc' s' hD' hs' h2' q' φ' hq' hφ' hQ' h' b₀' h₀' hf'
      hZ τ)

/-- **`Z ⊆` survives the swap of the pencil** (the chart at `∞`): `Z_{(q', φ')} ⊆ Z_{(q, φ)}`
from `Z_{φ'} ⊆ Z_φ`, by `l ↦ l⁻¹` (`inZ_swap_iff`) and, over `l = 0`, D4
(`inZ_swap_zero_iff`: both sides are `φ_L(a) = 0`). -/
theorem inZ_swap_of_subset (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    (h2 : h0 (curveOf X L t) D = 2)
    {r : ℕ} (j : trivialSheaf X.left r ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact) (hq : q ≠ 0)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hφ : ∀ c : ℂ, φ ≠ c • q)
    (hdeg : divDeg D = n) (hg : IsSmoothCurveOfGenus X L t (n + 1))
    (t' : Γ(L, ⊤)) [IsProper (curveOf X L t')] [Smooth (curveOf X L t')]
    [IsCurve ℂ (curveOf X L t')]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t').subscheme]
    (D' K' : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t').subscheme →₀ ℤ)
    (hKc' : IsCanonicalDivisor (curveOf X L t') K')
    (s' : Fin (h0 (curveOf X L t') D') → (pushedLineBundle L t' D').sections)
    (hD' : IsBasePointFree (curveOf X L t') D') (hs' : IsLMData L t' D' s')
    (h2' : h0 (curveOf X L t') D' = 2)
    {r' : ℕ} (j' : trivialSheaf X.left r' ⟶ lmE _ s')
    (q' : lmE _ s' ⟶ pushedLineBundle L t' (K' - D')) (w' : j' ≫ q' = 0)
    (hS' : (ShortComplex.mk j' q' w').ShortExact) (hq' : q' ≠ 0)
    (φ' : lmE _ s' ⟶ pushedLineBundle L t' (K' - D')) (hφ' : ∀ c : ℂ, φ' ≠ c • q')
    (hdeg' : divDeg D' = n) (hg' : IsSmoothCurveOfGenus X L t' (n + 1))
    (hZ : ∀ a l, InZ L φ' q' a l → InZ L φ q a l) :
    ∀ a l, InZ L q' φ' a l → InZ L q φ a l := by
  intro a l hz
  by_cases hl : l = 0
  · subst hl
    exact (inZ_swap_zero_iff hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 j q w hS hq φ hφ hdeg hg
      a).2 ((inZ_swap_zero_iff hdim hamp n hn hh0 hNS t' D' K' hKc' s' hD' hs' h2' j' q' w' hS'
        hq' φ' hφ' hdeg' hg' a).1 hz)
  · exact (inZ_swap_iff φ q a hl).2 (hZ a _ ((inZ_swap_iff φ' q' a hl).1 hz))

/-- **G3 on the chart at `∞`, unconditional**, as the chart at `0` of the swapped pencils
`(q, φ)` and `(q', φ')`, with normal forms `c₀ 1 ^ 2 = f₁` for both (`hfib_chartQuot` with
`inZ_swap_of_subset`). -/
theorem hfib_chartQuot_swap
    (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    (h2 : h0 (curveOf X L t) D = 2)
    {r : ℕ} (j : trivialSheaf X.left r ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact) (hq : q ≠ 0)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hφ : ∀ c : ℂ, φ ≠ c • q)
    (hdeg : divDeg D = n) (hg : IsSmoothCurveOfGenus X L t (n + 1))
    [(lmE _ s).IsQuasicoherent] [(pushedLineBundle L t (K - D)).IsQuasicoherent]
    (hQ : (pushedLineBundle L t (K - D)).IsFiniteType) (h₁ : ∀ l : ℂ, Epi (q - l • φ))
    (c₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily q φ))))
    (f₁ : Polynomial ℂ) (hc₀ : c₀ 0 = 1) (hf₁ : c₀ 1 * c₀ 1 = f₁ • (1 : End _))
    (t' : Γ(L, ⊤)) [IsProper (curveOf X L t')] [Smooth (curveOf X L t')]
    [IsCurve ℂ (curveOf X L t')]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t').subscheme]
    (D' K' : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t').subscheme →₀ ℤ)
    (hKc' : IsCanonicalDivisor (curveOf X L t') K')
    (s' : Fin (h0 (curveOf X L t') D') → (pushedLineBundle L t' D').sections)
    (hD' : IsBasePointFree (curveOf X L t') D') (hs' : IsLMData L t' D' s')
    (h2' : h0 (curveOf X L t') D' = 2)
    {r' : ℕ} (j' : trivialSheaf X.left r' ⟶ lmE _ s')
    (q' : lmE _ s' ⟶ pushedLineBundle L t' (K' - D')) (w' : j' ≫ q' = 0)
    (hS' : (ShortComplex.mk j' q' w').ShortExact) (hq' : q' ≠ 0)
    (φ' : lmE _ s' ⟶ pushedLineBundle L t' (K' - D')) (hφ' : ∀ c : ℂ, φ' ≠ c • q')
    (hdeg' : divDeg D' = n) (hg' : IsSmoothCurveOfGenus X L t' (n + 1))
    [(lmE _ s').IsQuasicoherent] [(pushedLineBundle L t' (K' - D')).IsQuasicoherent]
    (hQ' : (pushedLineBundle L t' (K' - D')).IsFiniteType) (h₁' : ∀ l : ℂ, Epi (q' - l • φ'))
    (c₀' : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily q' φ'))))
    (hc₀' : c₀' 0 = 1) (hf₁' : c₀' 1 * c₀' 1 = f₁ • (1 : End _))
    (hZ : ∀ a l, InZ L φ' q' a l → InZ L φ q a l) (hsq : ¬ IsSquare f₁)
    (hN' : Stacks.SheafOfModules.IsInvertible (X ⊗ chartBase f₁).left.presheaf
      (X ⊗ chartBase f₁).left.ringCatIsSheaf
        (chartQuot X f₁ (kernel (pencilFamily q' φ')) (endLin (R := Polynomial ℂ) _ (c₀' 1))))
    (hNp : Stacks.SheafOfModules.IsInvertible (X ⊗ chartBase f₁).left.presheaf
      (X ⊗ chartBase f₁).left.ringCatIsSheaf
        (chartQuot X f₁ (kernel (pencilFamily q φ)) (endLin (R := Polynomial ℂ) _ (c₀ 1))))
    (hNm : Stacks.SheafOfModules.IsInvertible (X ⊗ chartBase f₁).left.presheaf
      (X ⊗ chartBase f₁).left.ringCatIsSheaf
        (chartQuot X f₁ (kernel (pencilFamily q φ)) (-endLin (R := Polynomial ℂ) _ (c₀ 1)))) :
    (∀ τ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ chartBase f₁,
      Nonempty ((Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj
          (chartQuot X f₁ (kernel (pencilFamily q' φ')) (endLin (R := Polynomial ℂ) _ (c₀' 1))) ≅
        (Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj
          (chartQuot X f₁ (kernel (pencilFamily q φ)) (endLin (R := Polynomial ℂ) _ (c₀ 1))))) ∨
    (∀ τ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ chartBase f₁,
      Nonempty ((Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj
          (chartQuot X f₁ (kernel (pencilFamily q' φ')) (endLin (R := Polynomial ℂ) _ (c₀' 1))) ≅
        (Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj
          (chartQuot X f₁ (kernel (pencilFamily q φ))
            (-endLin (R := Polynomial ℂ) _ (c₀ 1))))) := by
  have swap : ∀ {E Q : X.left.Modules} (q φ : E ⟶ Q), q ≠ 0 → (∀ c : ℂ, φ ≠ c • q) →
      φ ≠ 0 ∧ ∀ c : ℂ, q ≠ c • φ := fun q φ hq hφ => by
    refine ⟨fun h0 => hφ 0 (by rw [h0, zero_smul]), fun c hc => ?_⟩
    by_cases c0 : c = 0
    · exact hq (by rw [hc, c0, zero_smul])
    · exact hφ c⁻¹ (by rw [hc, smul_smul, inv_mul_cancel₀ c0, one_smul])
  obtain ⟨hφ0, hqφ⟩ := swap q φ hq hφ
  obtain ⟨hφ0', hqφ'⟩ := swap q' φ' hq' hφ'
  exact hfib_chartQuot hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 φ q hφ0 hqφ hQ h₁ c₀ f₁ hc₀ hf₁
    t' D' K' hKc' s' hD' hs' h2' φ' q' hφ0' hqφ' hQ' h₁' c₀' hc₀' hf₁'
    (inZ_swap_of_subset hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 j q w hS hq φ hφ hdeg hg
      t' D' K' hKc' s' hD' hs' h2' j' q' w' hS' hq' φ' hφ' hdeg' hg' hZ) hsq hN' hNp hNm

end Hfib

/-! ### The overlap: where the two signs can be told apart -/

section Overlap

open Stacks.AlgebraicGeometry.ReflexiveModules KLVanish DegDiv ExceptionalCurveContraction
open PencilIncidenceFibres AbelianPetri.PencilFamily
open PencilEndRestrict PencilEndFibre PencilEnd PencilChart SpectralLine EigenQuotient
open EigenFibreClass Normalise

attribute [local instance] AlgebraicGeometry.modulesLinear PencilEnd.famLinear

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

/-- **Off the branch values the two eigen-classes differ.** For `y₀² = f(l)` and `l` not in
`branchSet L Z_φ`, `coker(Y(l) - y₀)` and `coker(Y(l) + y₀)` are not isomorphic: they are `P` and
`P⁻¹` (`exists_inv_killed`), `[P] = φ_L(a)` with `(a, l) ∈ Z_φ`, `φ_L(a) ≠ 0` (D4), so an
isomorphism would give `2 φ_L(a) = 0`, i.e. `l ∈ branchSet`. -/
theorem isEmpty_cokernel_iso_of_not_mem_branchSet (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    (h2 : h0 (curveOf X L t) D = 2)
    {r : ℕ} (j : trivialSheaf X.left r ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact) (hq : q ≠ 0)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hφ : ∀ c : ℂ, φ ≠ c • q)
    (hdeg : divDeg D = n) (hg : IsSmoothCurveOfGenus X L t (n + 1))
    [(lmE _ s).IsQuasicoherent] [(pushedLineBundle L t (K - D)).IsQuasicoherent]
    (hQ : (pushedLineBundle L t (K - D)).IsFiniteType) (h : ∀ l : ℂ, Epi (φ - l • q))
    (b₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily φ q))))
    (f : Polynomial ℂ) (h₀ : b₀ 0 = 1) (hf : b₀ 1 * b₀ 1 = f • (1 : End _))
    (l y₀ : ℂ) (hy : y₀ ^ 2 = f.eval l) (hl : l ∉ branchSet L (zSet L φ q)) :
    IsEmpty (cokernel (fibreEnd hQ φ q h (endLin (R := Polynomial ℂ) _ (b₀ 1)) l -
        y₀ • 𝟙 (kernel (φ - l • q))) ≅
      cokernel (fibreEnd hQ φ q h (endLin (R := Polynomial ℂ) _ (b₀ 1)) l -
        (-y₀) • 𝟙 (kernel (φ - l • q)))) := by
  refine ⟨fun k => hl ?_⟩
  obtain ⟨P, hP, u, hp, hu, huW, ⟨e⟩⟩ := exists_picZero_cokernel_fibreEnd hdim hamp n hn hh0 hNS
    t D K hKc s hD hs h2 q φ hq hφ hQ h b₀ f h₀ hf l y₀ hy
  have hF := SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree _ _
    (hM := (pencilChart_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs q φ hq hφ).1)
  have hW := sub_ne_zero.2 (fibreEnd_ne_smul hQ φ q h hF b₀ h₀ l y₀)
  have hY : fibreEnd hQ φ q h (endLin (R := Polynomial ℂ) _ (b₀ 1)) l ≫
      fibreEnd hQ φ q h (endLin (R := Polynomial ℂ) _ (b₀ 1)) l =
        y₀ ^ 2 • 𝟙 (kernel (φ - l • q)) := by
    rw [fibreEnd_comp_self hQ φ q h (b₀ 1) f hf l, hy]
  obtain ⟨v, hv, hvW⟩ := exists_inv_killed hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 q φ hφ l
    P hp u hu _ y₀ hY hW huW
  have := isInvertibleModule_invL P
  have hpi : cls (invL X P) ∈ Faltings.picZero ℂ X := by rw [cls_invL]; exact neg_mem hp
  obtain ⟨e₄⟩ := nonempty_cokernel_fibreEnd_iso hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 q φ
    hq hφ hQ h b₀ h₀ l (-y₀) (invL X P) hpi v hv hvW
  have hcls : cls P = -cls P := (KernelsDet.cls_congr (e.symm ≪≫ k ≪≫ e₄)).trans (cls_invL P)
  obtain ⟨a, ha⟩ := PicZeroFamily.exists_phi_eq hdim L hamp hNS P hp
  have := isInvertibleModule_fibreBundle L a
  have hcP : cls P = cls (fibreBundle L a) := by rw [cls_fibreBundle, ha]
  obtain ⟨e₂⟩ : Nonempty (P ≅ fibreBundle L a) := KernelsDet.nonempty_iso_of_cls_eq hcP
  have hz : InZ L φ q a l := exists_ne_zero_of_iso e₂ ⟨u, hu⟩
  refine ⟨a, phi_ne_zero_of_inZ hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 j q w hS hq φ hφ hdeg
    hg hz, ?_, hz⟩
  rw [ha, two_nsmul]
  nth_rewrite 2 [hcls]
  exact add_neg_cancel _

/-- **A value of the parameter where the signs can be told apart.** There is `l ≠ 0` with
`f(l) ≠ 0` and `l ∉ branchSet L Z_φ` (`branchSet_zSet_finite`, `f ≠ 0`, `ℂ` infinite); over it
both charts are defined and the two candidate fibres differ
(`isEmpty_cokernel_iso_of_not_mem_branchSet`). -/
theorem exists_good_value (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    {r : ℕ} (j : trivialSheaf X.left r ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact) (φ : lmE _ s ⟶ pushedLineBundle L t (K - D))
    {f : Polynomial ℂ} (hf : f ≠ 0) :
    ∃ l : ℂ, l ≠ 0 ∧ f.eval l ≠ 0 ∧ l ∉ branchSet L (zSet L φ q) := by
  have hB := branchSet_zSet_finite hdim hamp n hn hh0 hNS j q w hS
    (KernelsEigen.isCoherent_lmE hdim hamp n hn hh0 hNS t D s hD hs) φ
  have ht : (branchSet L (zSet L φ q) ∪ (f.roots.toFinset : Set ℂ) ∪ {0}).Finite :=
    (hB.union (Finset.finite_toSet _)).union (Set.finite_singleton 0)
  obtain ⟨l, -, hl⟩ := (Set.infinite_univ.sdiff ht).nonempty
  simp only [Set.mem_union, Finset.mem_coe, Multiset.mem_toFinset, Set.mem_singleton_iff,
    not_or] at hl
  obtain ⟨⟨hlB, hlr⟩, hl0⟩ := hl
  exact ⟨l, hl0, fun h0 => hlr ((Polynomial.mem_roots hf).2 h0), hlB⟩

/-- **Overlap compatibility, given the overlap fibres.** Let the chart at `0` read sign `ε₀` and
the chart at `∞` read sign `ε₁` at a point of the overlap; if there the two candidate fibres are
`coker(Y(l) ∓ y₀)` with `l ∉ branchSet` (`exists_good_value`), the signs agree
(`isEmpty_cokernel_iso_of_not_mem_branchSet`, `Normalise.sign_eq_of_overlap`). NOT proved here:
that the fibres over a point of `X × Spec B₀₁` of the two charts' eigen-quotients are these
cokernels and are identified through `EigenQuotient.chartOverlapIso` (the hypotheses `hA₀`,
`hA₁`). -/
theorem sign_eq_of_overlap_point (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    (h2 : h0 (curveOf X L t) D = 2)
    {r : ℕ} (j : trivialSheaf X.left r ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact) (hq : q ≠ 0)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hφ : ∀ c : ℂ, φ ≠ c • q)
    (hdeg : divDeg D = n) (hg : IsSmoothCurveOfGenus X L t (n + 1))
    [(lmE _ s).IsQuasicoherent] [(pushedLineBundle L t (K - D)).IsQuasicoherent]
    (hQ : (pushedLineBundle L t (K - D)).IsFiniteType) (h : ∀ l : ℂ, Epi (φ - l • q))
    (b₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily φ q))))
    (f : Polynomial ℂ) (h₀ : b₀ 0 = 1) (hf : b₀ 1 * b₀ 1 = f • (1 : End _))
    (l y₀ : ℂ) (hy : y₀ ^ 2 = f.eval l) (hl : l ∉ branchSet L (zSet L φ q))
    {A : X.left.Modules} (ε₀ ε₁ : Bool)
    (hA₀ : Nonempty (A ≅ cond ε₀
      (cokernel (fibreEnd hQ φ q h (endLin (R := Polynomial ℂ) _ (b₀ 1)) l -
        y₀ • 𝟙 (kernel (φ - l • q))))
      (cokernel (fibreEnd hQ φ q h (endLin (R := Polynomial ℂ) _ (b₀ 1)) l -
        (-y₀) • 𝟙 (kernel (φ - l • q))))))
    (hA₁ : Nonempty (A ≅ cond ε₁
      (cokernel (fibreEnd hQ φ q h (endLin (R := Polynomial ℂ) _ (b₀ 1)) l -
        y₀ • 𝟙 (kernel (φ - l • q))))
      (cokernel (fibreEnd hQ φ q h (endLin (R := Polynomial ℂ) _ (b₀ 1)) l -
        (-y₀) • 𝟙 (kernel (φ - l • q)))))) :
    ε₀ = ε₁ :=
  sign_eq_of_overlap (isEmpty_cokernel_iso_of_not_mem_branchSet hdim hamp n hn hh0 hNS t D K hKc
    s hD hs h2 j q w hS hq φ hφ hdeg hg hQ h b₀ f h₀ hf l y₀ hy hl) ε₀ ε₁ hA₀ hA₁

end Overlap

end AbelianPetri.Spectral.NormaliseSign
