/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.CurveCut
import AbelianPetri.KLFinite
import AbelianPetri.Spectral.ChiPowers
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Zero

/-!
# The length of a finite subscheme stable under a finite group of translations

`X` an abelian surface over `ℂ`. Used in Part E (E5) of the spectral argument, in the pointwise
form of the referee (Lemma T3′): no quotient curve, no Euler characteristic of an étale cover.

## Proved here

* `card_dvd_sum_of_free`, `card_dvd_finrank_of_free`, `card_dvd_finrank_of_free_algHom`
  (Mathlib only): a finite group `G` acting on a finite-dimensional commutative `k`-algebra `A`
  by `k`-algebra automorphisms, with no `g ≠ 1` fixing a maximal ideal, has
  `|G| ∣ dim_k A`. (`A = ∏ A ⧸ 𝔪^N` by the Chinese remainder theorem, `g` carries
  `A ⧸ 𝔪^N` onto `A ⧸ (g 𝔪)^N`, and the orbits have `|G|` elements: local lengths are constant
  on orbits.)
* `card_dvd_finrank_globalSections`: the same for an affine scheme over `ℂ` and a family of
  endomorphisms `σ g` over `ℂ` with `σ 1 = 𝟙`, `σ (g h) = σ g ≫ σ h`, free on points.
* `chi_structSheaf_eq_finrank`: `χ(𝒪_Z) = dim_ℂ Γ(Z, 𝒪_Z)` for `Z ⊂ X` closed with only closed
  points.
* `card_dvd_chi_of_translations`: **for a finite subgroup `S' ⊂ X(ℂ)` and a closed subscheme
  `Z ⊂ X` with only closed points such that `t_s⁻¹ Z ⊂ Z` as schemes for `s ∈ S'`,
  `|S'| ∣ χ(𝒪_Z)`**, the length of `Z`. Freeness of the action on the points of `Z` is not a
  hypothesis: it is `KL.translate_injective_of_isClosed`.
* `chi_meet_eq_intersectionNumber`: `χ(𝒪_{Z(s₁) ∩ Z(s₂)}) = (M₁ · M₂)` for nonzero sections
  `s₁`, `s₂` of two invertible sheaves `M₁`, `M₂` whose zero schemes meet in closed points only
  (the project had `M₁ = M₂`: `Koszul.koszulIdentity_of`, `CurveCutProof.curveCut_of`), and
  `chi_meet_eq_of_cls`: `= 2 χ(L) k₁ k₂` when `[Mᵢ] ≡ kᵢ [L]` modulo `Pic⁰` (`hNS`). For
  `D ∈ |L|` and a translate `D'` of it (`k₁ = k₂ = 1`): length `2 χ(L) = 2n`.
* `comap_sup_le`: a morphism that preserves or exchanges two closed subschemes preserves their
  intersection.
* `card_dvd_of_translations_meet`: **`|S'| ∣ 2 χ(L) k₁ k₂`** for a finite `S' ⊂ X(ℂ)` each of
  whose translations preserves or exchanges `Z(s₁)` and `Z(s₂)`.

## Not proved here

* That two distinct integral curves meet in closed points only: it is the hypothesis `hcl`
  (as in `LengthBound.KoszulIdentity`).
* That the class of a translate `t_a^* L` is `[L]` modulo `Pic⁰`
  (`KLAmple.TranslateSubPicZero`), and that the zero scheme of the translated section is the
  translate of the zero scheme: the hypotheses `h₁`, `h₂`, `hinv` are stated on ideal sheaves
  (`Z.comap (translate X s).left ≤ Z'`).
* Lemma T3′ itself (the stabiliser of an integral `D ∈ |L|` has order dividing `n`): it needs
  a point `a` with `2a ∈ S`, `a ∉ S` and the group `S ∪ (a + S)`; only the count is here.
* Direction: `translate X s` is `x ↦ x * s`; `Z.comap t` is the scheme-theoretic preimage.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped CategoryTheory.MonObj

namespace AbelianPetri.Spectral

/-- A finite group acting freely on a finite set divides every sum of an invariant weight. -/
theorem card_dvd_sum_of_free {G X : Type*} [Group G] [Finite G] [MulAction G X] [Fintype X]
    (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) (w : X → ℕ)
    (hw : ∀ (g : G) (x : X), w (g • x) = w x) : Nat.card G ∣ ∑ x, w x := by
  classical
  let := Fintype.ofFinite G
  let π : X → MulAction.orbitRel.Quotient G X := Quotient.mk''
  let w' : MulAction.orbitRel.Quotient G X → ℕ := Quotient.lift w (by
    rintro a b ⟨g, rfl⟩
    exact hw g b)
  have h1 : ∑ x, w x = ∑ x, w' (π x) := rfl
  rw [h1, Finset.sum_comp w' π]
  refine Finset.dvd_sum fun b hb => ?_
  obtain ⟨x₀, -, rfl⟩ := Finset.mem_image.1 hb
  have hfib : (Finset.univ.filter fun a => π a = π x₀) = Finset.univ.image fun g : G => g • x₀ := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      have : a ∈ MulAction.orbit G x₀ := (MulAction.orbitRel_apply).1 (Quotient.exact h)
      exact this
    · rintro ⟨g, rfl⟩
      exact Quotient.sound ⟨g, rfl⟩
  have hinj : Function.Injective fun g : G => g • x₀ := by
    intro g h hgh
    have : (h⁻¹ * g) • x₀ = x₀ := by
      rw [mul_smul]
      change g • x₀ = h • x₀ at hgh
      rw [hgh, inv_smul_smul]
    have := hfree _ _ this
    exact (inv_mul_eq_one.1 this).symm
  rw [hfib, Finset.card_image_of_injective _ hinj, Finset.card_univ, Nat.card_eq_fintype_card]
  exact Dvd.intro _ rfl

/-- **A finite group acting freely on the points of a finite `k`-algebra divides its dimension.**
`G` acts on `A` by `k`-algebra automorphisms, and no `g ≠ 1` fixes a maximal ideal. -/
theorem card_dvd_finrank_of_free {k A G : Type*} [Field k] [CommRing A] [Algebra k A]
    [Module.Finite k A] [Group G] [Finite G] (φ : G →* (A ≃ₐ[k] A))
    (hfree : ∀ (g : G) (m : Ideal A), m.IsMaximal →
      m.map ((φ g : A ≃ₐ[k] A) : A →+* A) = m → g = 1) :
    Nat.card G ∣ Module.finrank k A := by
  classical
  have : IsArtinianRing A := IsArtinianRing.of_finite k A
  let := Fintype.ofFinite (MaximalSpectrum A)
  have hmax : ∀ (g : G) (m : MaximalSpectrum A),
      (m.asIdeal.map ((φ g : A ≃ₐ[k] A) : A →+* A)).IsMaximal := fun g m =>
    (Ideal.isMaximal_map_iff_of_bijective _ (φ g).bijective).2 m.isMaximal
  let inst : MulAction G (MaximalSpectrum A) :=
    { smul := fun g m => ⟨m.asIdeal.map ((φ g : A ≃ₐ[k] A) : A →+* A), hmax g m⟩
      one_smul := fun m => MaximalSpectrum.ext (by
        change m.asIdeal.map ((φ 1 : A ≃ₐ[k] A) : A →+* A) = m.asIdeal
        rw [map_one]
        exact Ideal.map_id _)
      mul_smul := fun g h m => MaximalSpectrum.ext (by
        change m.asIdeal.map ((φ (g * h) : A ≃ₐ[k] A) : A →+* A) =
          (m.asIdeal.map ((φ h : A ≃ₐ[k] A) : A →+* A)).map ((φ g : A ≃ₐ[k] A) : A →+* A)
        rw [Ideal.map_map, map_mul]
        rfl) }
  have hsmul : ∀ (g : G) (m : MaximalSpectrum A),
      (g • m).asIdeal = m.asIdeal.map ((φ g : A ≃ₐ[k] A) : A →+* A) := fun _ _ => rfl
  obtain ⟨N, hN⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := A)
  let I : MaximalSpectrum A → Ideal A := fun m => m.asIdeal ^ N
  have hcop : Pairwise (Function.onFun IsCoprime I) := by
    intro m m' hne
    have h : IsCoprime m.asIdeal m'.asIdeal :=
      Ideal.isCoprime_iff_sup_eq.2 (Ideal.IsMaximal.coprime_of_ne m.isMaximal m'.isMaximal
        (fun h => hne (MaximalSpectrum.ext h)))
    exact h.pow
  have hbot : ⨅ m, I m = ⊥ := by
    have h1 : ∏ m, I m = ⨅ m ∈ (Finset.univ : Finset (MaximalSpectrum A)), I m :=
      Ideal.prod_eq_iInf_of_pairwise_isCoprime fun m _ m' _ h => hcop h
    have h2 : ⨅ m, I m = ∏ m, I m := by rw [h1]; simp
    have h3 : ∏ m : MaximalSpectrum A, m.asIdeal ≤ Ideal.jacobson ⊥ := by
      refine le_sInf fun J hJ => ?_
      exact (Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ
        (⟨J, hJ.2⟩ : MaximalSpectrum A))))
    rw [h2, Finset.prod_pow, eq_bot_iff, ← Ideal.zero_eq_bot, ← hN]
    exact Ideal.pow_right_mono h3 N
  let f : A →ₗ[k] ∀ m, A ⧸ I m :=
    LinearMap.pi fun m => (Ideal.Quotient.mkₐ k (I m)).toLinearMap
  have hf : ∀ a m, f a m = Ideal.Quotient.mk (I m) a := fun _ _ => rfl
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have : a ∈ ⨅ m, I m := by
      rw [Ideal.mem_iInf]
      intro m
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← hf a m, ha]
      rfl
    rwa [hbot] at this
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective
      ((Ideal.quotientInfRingEquivPiQuotient I hcop).symm y)
    refine ⟨a, ?_⟩
    have := Ideal.quotientInfRingEquivPiQuotient_mk_eq hcop a
    rw [ha, RingEquiv.apply_symm_apply] at this
    rw [this]
    rfl
  have hdim : Module.finrank k A = ∑ m, Module.finrank k (A ⧸ I m) := by
    rw [(LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_pi_fintype]
  rw [hdim]
  refine card_dvd_sum_of_free (fun g m h => hfree g m.asIdeal m.isMaximal ?_) _ fun g m => ?_
  · rw [← hsmul, h]
  · have h : I (g • m) = (I m).map ((φ g : A ≃ₐ[k] A) : A →+* A) := by
      change (g • m).asIdeal ^ N = _
      rw [hsmul, Ideal.map_pow]
    exact (Ideal.quotientEquivAlg (I m) (I (g • m)) (φ g) h).toLinearEquiv.finrank_eq.symm


/-- The same for a family of `k`-algebra endomorphisms `ψ g` with `ψ 1 = id` and
`ψ (g h) = ψ g ∘ ψ h`, freeness being read on preimages of maximal ideals. -/
theorem card_dvd_finrank_of_free_algHom {k A G : Type*} [Field k] [CommRing A] [Algebra k A]
    [Module.Finite k A] [Group G] [Finite G] (ψ : G → (A →ₐ[k] A)) (h1 : ψ 1 = AlgHom.id k A)
    (hmul : ∀ g h, ψ (g * h) = (ψ g).comp (ψ h))
    (hfree : ∀ (g : G) (m : Ideal A), m.IsMaximal →
      m.comap ((ψ g : A →ₐ[k] A) : A →+* A) = m → g = 1) :
    Nat.card G ∣ Module.finrank k A := by
  have hinv : ∀ g, (ψ g).comp (ψ g⁻¹) = AlgHom.id k A := fun g => by
    rw [← hmul, mul_inv_cancel, h1]
  have hinv' : ∀ g, (ψ g⁻¹).comp (ψ g) = AlgHom.id k A := fun g => by
    rw [← hmul, inv_mul_cancel, h1]
  let φ : G →* (A ≃ₐ[k] A) :=
    { toFun := fun g => AlgEquiv.ofAlgHom (ψ g) (ψ g⁻¹) (hinv g) (hinv' g)
      map_one' := by
        ext a
        change ψ 1 a = a
        rw [h1]
        rfl
      map_mul' := fun g h => by
        ext a
        change ψ (g * h) a = ψ g (ψ h a)
        rw [hmul]
        rfl }
  refine card_dvd_finrank_of_free φ fun g m hm h => hfree g m hm ?_
  have hb : Function.Bijective ((φ g : A ≃ₐ[k] A) : A →+* A) := (φ g).bijective
  have := Ideal.comap_map_of_bijective ((φ g : A ≃ₐ[k] A) : A →+* A) hb (I := m)
  rw [h] at this
  exact this

/-- **A finite group acting freely on the points of an affine scheme over `ℂ` divides the
dimension of its ring of functions.** If that ring is not finite over `ℂ` the dimension is `0`
by convention and the statement is empty. -/
theorem card_dvd_finrank_globalSections {Z : Scheme.{0}} (p : Z ⟶ Spec (.of ℂ)) [IsAffine Z]
    {G : Type*} [Group G] [Finite G] (σ : G → (Z ⟶ Z)) (hσ : ∀ g, σ g ≫ p = p)
    (h1 : σ 1 = 𝟙 Z) (hmul : ∀ g h, σ (g * h) = σ g ≫ σ h)
    (hfree : ∀ (g : G) (z : Z), (σ g).base z = z → g = 1) :
    letI : Algebra ℂ Γ(Z, ⊤) := ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ p.appTop).hom.toAlgebra
    Nat.card G ∣ Module.finrank ℂ Γ(Z, ⊤) := by
  let : Algebra ℂ Γ(Z, ⊤) := ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ p.appTop).hom.toAlgebra
  by_cases hfin : Module.Finite ℂ Γ(Z, ⊤)
  swap
  · rw [Module.finrank_of_not_finite hfin]
    exact dvd_zero _
  let ψ : G → (Γ(Z, ⊤) →ₐ[ℂ] Γ(Z, ⊤)) := fun g =>
    { (σ g).appTop.hom with
      commutes' := fun c => by
        change ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ p.appTop ≫ (σ g).appTop).hom c =
          ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ p.appTop).hom c
        rw [← Scheme.Hom.comp_appTop, hσ g] }
  have hψ : ∀ g a, ψ g a = (σ g).appTop.hom a := fun _ _ => rfl
  refine card_dvd_finrank_of_free_algHom ψ ?_ ?_ ?_
  · ext a
    rw [hψ, h1, Scheme.Hom.id_appTop]
    rfl
  · intro g h
    ext a
    rw [hψ, hmul, Scheme.Hom.comp_appTop]
    rfl
  · intro g m hm h
    have hiso : IsIso Z.toSpecΓ := inferInstance
    let q : PrimeSpectrum Γ(Z, ⊤) := ⟨m, hm.isPrime⟩
    obtain ⟨z, hz⟩ : ∃ z : Z, Z.toSpecΓ.base z = q :=
      (ConcreteCategory.bijective_of_isIso Z.toSpecΓ.base).2 q
    refine hfree g z ((ConcreteCategory.bijective_of_isIso Z.toSpecΓ.base).1 ?_)
    have hnat := Scheme.toSpecΓ_naturality (σ g)
    have h2 : Z.toSpecΓ.base ((σ g).base z) = (Spec.map (σ g).appTop).base (Z.toSpecΓ.base z) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hnat]
    rw [h2, hz]
    exact PrimeSpectrum.ext h

section Translations

open LengthBoundProof BasePointsClosedProof

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]

/-- `χ(𝒪_Z) = dim_ℂ Γ(Z, 𝒪_Z)` for a closed subscheme all of whose points are closed. -/
theorem chi_structSheaf_eq_finrank (Z : X.left.IdealSheafData)
    (hcl : ∀ x ∈ (Z.support : Set X.left), IsClosed ({x} : Set X.left)) :
    chi X (structSheaf Z) =
      letI : Algebra ℂ Γ(Z.subscheme, ⊤) :=
        ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (Z.subschemeι ≫ X.hom).appTop).hom.toAlgebra
      (Module.finrank ℂ Γ(Z.subscheme, ⊤) : ℤ) := by
  have hL0 : ∀ j : Fin 0, SheafOfModules.IsInvertible X.left.presheaf X.left.ringCatSheaf.2
    ((Fin.elim0 : Fin 0 → X.left.Modules) j) := fun j => j.elim0
  rw [ZeroDim.chi_eq_intersectionNumber_zero Z (ZeroDim.dim_le_zero Z hcl) Fin.elim0,
    intersectionNumber_zero_eq_finrank_globalSections]

/-- **Lengths and finite groups of translations.** A finite subgroup `S'` of `X(ℂ)` whose
translations preserve a closed subscheme `Z ⊂ X` with only closed points (a finite subscheme):
`|S'|` divides `χ(𝒪_Z) = dim_ℂ Γ(Z, 𝒪_Z)`, the length of `Z`. The action on the points of `Z`
is free because a translation other than the identity has no fixed closed point. -/
theorem card_dvd_chi_of_translations (S' : Subgroup (𝟙_ (Over (Spec (.of ℂ))) ⟶ X)) [Finite S']
    (Z : X.left.IdealSheafData)
    (hcl : ∀ x ∈ (Z.support : Set X.left), IsClosed ({x} : Set X.left))
    (hinv : ∀ s ∈ S', Z.comap (translate X s).left ≤ Z) :
    (Nat.card S' : ℤ) ∣ chi X (structSheaf Z) := by
  rw [chi_structSheaf_eq_finrank Z hcl]
  have hH : ∀ s : S', Z.subschemeι.ker ≤ (Z.subschemeι ≫ (translate X s.1).left).ker := by
    intro s
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact Scheme.IdealSheafData.le_map_iff_comap_le.2 (hinv s.1 s.2)
  let σ : S' → (Z.subscheme ⟶ Z.subscheme) := fun s =>
    IsClosedImmersion.lift Z.subschemeι (Z.subschemeι ≫ (translate X s.1).left) (hH s)
  have hσ : ∀ s, σ s ≫ Z.subschemeι = Z.subschemeι ≫ (translate X s.1).left := fun s =>
    IsClosedImmersion.lift_fac _ _ _
  have : IsAffine Z.subscheme := by
    by_cases hne : Nonempty Z.subscheme
    · exact isAffine_of_finiteType_of_dimension_zero ℂ (Z.subschemeι ≫ X.hom)
        (by simpa using ZeroDim.dim_eq_zero Z hcl)
    · exact @isAffine_of_isEmpty _ (not_nonempty_iff.1 hne)
  have key := card_dvd_finrank_globalSections (Z.subschemeι ≫ X.hom) σ
    (fun s => by rw [← Category.assoc, hσ, Category.assoc, Over.w])
    (by
      rw [← cancel_mono Z.subschemeι, hσ]
      change _ ≫ (translate X 1).left = _
      rw [KL.translate_one]
      simp)
    (fun s t => by
      rw [← cancel_mono Z.subschemeι, Category.assoc, hσ, hσ, ← Category.assoc, hσ,
        Category.assoc]
      change _ ≫ (translate X (s.1 * t.1)).left = _
      rw [← KL.translate_comp_translate]
      rfl)
    (fun s z hz => by
      have h1 : (translate X s.1).left (Z.subschemeι z) = Z.subschemeι z := by
        have := congrArg (fun f : Z.subscheme ⟶ X.left => f.base z) (hσ s)
        simp only [Scheme.Hom.comp_base, TopCat.comp_app] at this
        rw [← this, hz]
      have hz' : Z.subschemeι z ∈ (Z.support : Set X.left) := by
        rw [← Z.range_subschemeι]
        exact ⟨z, rfl⟩
      have h2 : (translate X s.1).left (Z.subschemeι z) =
          (translate X 1).left (Z.subschemeι z) := by
        rw [h1, KL.translate_one]
        rfl
      exact Subtype.ext (KL.translate_injective_of_isClosed X _ (hcl _ hz') h2))
  exact Int.natCast_dvd_natCast.2 key

end Translations

section Meet

open LengthBoundProof BasePointsClosedProof CurveCutProof

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]

/-- **`χ(𝒪_{Z(s₁) ∩ Z(s₂)}) = (M₁ · M₂)`** for nonzero sections `s₁`, `s₂` of two invertible
sheaves on the abelian surface whose zero schemes meet in closed points only. The case
`M₁ = M₂` is `Koszul.koszulIdentity_of` with `CurveCutProof.curveCut_of`. -/
theorem chi_meet_eq_intersectionNumber
    (hdim : topologicalKrullDim X.left = ((2 : ℕ) : WithBot ℕ∞))
    (M₁ M₂ : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left M₁]
    [Stacks.Ample.IsInvertibleModule X.left M₂] (s₁ : Γ(M₁, ⊤)) (s₂ : Γ(M₂, ⊤))
    (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0)
    (hcl : ∀ x ∈ ((zeroScheme X.left M₁ s₁ ⊔ zeroScheme X.left M₂ s₂).support : Set X.left),
      IsClosed ({x} : Set X.left)) :
    chi X (structSheaf (zeroScheme X.left M₁ s₁ ⊔ zeroScheme X.left M₂ s₂)) =
      intersectionNumber ℂ X.hom (𝟙 X.left) 2 hdim.le ![M₁, M₂] := by
  have hd := hdim.le
  have : Smooth X.hom := smooth_hom X
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hC := Koszul.isEffectiveCartierDivisor_zeroScheme M₁ s₁ hs₁
  have hD := Koszul.isEffectiveCartierDivisor_zeroScheme M₂ s₂ hs₂
  have hE : Stacks.Divisors.IsEffectiveCartierDivisor
      ((zeroScheme X.left M₂ s₂).comap (zeroScheme X.left M₁ s₁).subschemeι) :=
    isEffectiveCartierDivisor_comap _ _ hC hD hcl
      (fun x => haveI := isRegularLocalRing_stalk_of_smooth_over_field X.hom x
        IsRegularLocalRing.uniqueFactorizationMonoid _)
      (fun x hx => by
        rw [ringKrullDim_stalk_eq_coheight, coheight_eq_two_of_isClosed hdim hx]; rfl)
      (fun x hx => length_ne_top _ hcl x hx)
  have hLs : Stacks.SheafOfModules.IsInvertible X.left.presheaf
      (structureSheafRing X.left.toRingedSpace).property M₂ :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 (instInv M₂)
  have : AlgebraicGeometry.SheafOfModules.IsInvertible
      (zeroScheme X.left M₁ s₁).subscheme.sheaf.obj
      (zeroScheme X.left M₁ s₁).subscheme.ringCatSheaf.property
      ((Scheme.Modules.pullback (zeroScheme X.left M₁ s₁).subschemeι).obj M₂) :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).1
      (Stacks.Modules.isInvertible_pullback _ M₂)
  have hpb : zeroScheme (zeroScheme X.left M₁ s₁).subscheme
      ((Scheme.Modules.pullback (zeroScheme X.left M₁ s₁).subschemeι).obj M₂)
      (pullbackGlobalSections (zeroScheme X.left M₁ s₁).subschemeι M₂ s₂) =
      (zeroScheme X.left M₂ s₂).comap (zeroScheme X.left M₁ s₁).subschemeι :=
    Stacks.Divisors.zeroScheme_pullback _ M₂ s₂
  have hev := Stacks.SheafOfModules.sectionsOfTop_eval_top
    ((Scheme.Modules.pullback (zeroScheme X.left M₁ s₁).subschemeι).obj M₂)
    (pullbackGlobalSections (zeroScheme X.left M₁ s₁).subschemeι M₂ s₂)
  have hreg := (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection _ _
    (Stacks.SheafOfModules.sectionsOfTop _
      (pullbackGlobalSections (zeroScheme X.left M₁ s₁).subschemeι M₂ s₂))).1
    (by rw [hev, hpb]; exact hE)
  obtain ⟨e, -⟩ := (existsUnique_invertibleSheafIso_zeroScheme _ _ _ hreg).exists
  rw [hev, hpb] at e
  have := hE
  have := hC
  rw [intersectionNumber_eq_of_isEffectiveCartierDivisor' ℂ X.hom (𝟙 X.left) 1 hd ![M₁, M₂]
    (zeroScheme X.left M₁ s₁) (Koszul.nonempty_iso_zeroScheme M₁ s₁ hs₁).some,
    intersectionNumber_congr_immersion ℂ X.hom (Category.comp_id _)]
  refine Eq.symm ((intersectionNumber_eq_of_isEffectiveCartierDivisor' ℂ X.hom _ 0 _ _ _
    e.symm).trans ?_)
  have : ∀ t : Fin 0, SheafOfModules.IsInvertible X.left.presheaf X.left.ringCatSheaf.2
      ((fun t : Fin 0 => (fun t : Fin 1 => ![M₁, M₂] t.succ) t.succ) t) := fun t => t.elim0
  rw [intersectionNumber_comap_eq_sup X.hom _ _ _ (ZeroDim.dim_le_zero _ hcl)]
  exact (ZeroDim.chi_eq_intersectionNumber_zero _ _ _).symm

end Meet

section Count

open LengthBoundProof BasePointsClosedProof KLVanish DegDiv ExceptionalCurveContraction

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]

omit [GrpObj X] [IsAbelianVariety ℂ X] in
/-- A morphism that preserves or exchanges two closed subschemes preserves their intersection
(on ideal sheaves: `⊔` is the intersection of subschemes, `comap` the preimage). -/
theorem comap_sup_le {Y : Scheme.{0}} (Z₁ Z₂ : Y.IdealSheafData) (t : Y ⟶ Y)
    (h : (Z₁.comap t ≤ Z₁ ∧ Z₂.comap t ≤ Z₂) ∨ (Z₁.comap t ≤ Z₂ ∧ Z₂.comap t ≤ Z₁)) :
    (Z₁ ⊔ Z₂).comap t ≤ Z₁ ⊔ Z₂ := by
  rw [(Scheme.IdealSheafData.map_gc t).l_sup]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact sup_le (h1.trans le_sup_left) (h2.trans le_sup_right)
  · exact sup_le (h1.trans le_sup_right) (h2.trans le_sup_left)

variable (hdim : topologicalKrullDim X.left = ((2 : ℕ) : WithBot ℕ∞))
  (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
  (hamp : Scheme.Modules.IsAmple X.left L)
  (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)

include hdim hamp hNS in
/-- **`χ(𝒪_{Z(s₁) ∩ Z(s₂)}) = 2 χ(L) k₁ k₂`** for nonzero sections of `M₁ ≡ k₁ L`, `M₂ ≡ k₂ L`
modulo `Pic⁰` whose zero schemes meet in closed points only. -/
theorem chi_meet_eq_of_cls (M₁ M₂ : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left M₁]
    [Stacks.Ample.IsInvertibleModule X.left M₂] (k₁ k₂ : ℤ)
    (h₁ : cls M₁ - k₁ • cls L ∈ Faltings.picZero ℂ X)
    (h₂ : cls M₂ - k₂ • cls L ∈ Faltings.picZero ℂ X)
    (s₁ : Γ(M₁, ⊤)) (s₂ : Γ(M₂, ⊤)) (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0)
    (hcl : ∀ x ∈ ((zeroScheme X.left M₁ s₁ ⊔ zeroScheme X.left M₂ s₂).support : Set X.left),
      IsClosed ({x} : Set X.left)) :
    chi X (structSheaf (zeroScheme X.left M₁ s₁ ⊔ zeroScheme X.left M₂ s₂)) =
      2 * chi X L * k₁ * k₂ := by
  rw [chi_meet_eq_intersectionNumber hdim M₁ M₂ s₁ s₂ hs₁ hs₂ hcl, ← β_cls hdim.le M₁ M₂,
    β_cls_of_cls hdim L hamp hNS M₁ M₂ k₁ k₂ h₁ h₂]

include hdim hamp hNS in
/-- **The count of Lemma T3′.** A finite subgroup `S'` of `X(ℂ)` each of whose translations
preserves or exchanges `Z(s₁)` and `Z(s₂)`, for nonzero sections of `M₁ ≡ k₁ L`, `M₂ ≡ k₂ L`
meeting in closed points only: `|S'|` divides `2 χ(L) k₁ k₂`. -/
theorem card_dvd_of_translations_meet (M₁ M₂ : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left M₁] [Stacks.Ample.IsInvertibleModule X.left M₂]
    (k₁ k₂ : ℤ) (h₁ : cls M₁ - k₁ • cls L ∈ Faltings.picZero ℂ X)
    (h₂ : cls M₂ - k₂ • cls L ∈ Faltings.picZero ℂ X)
    (s₁ : Γ(M₁, ⊤)) (s₂ : Γ(M₂, ⊤)) (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0)
    (hcl : ∀ x ∈ ((zeroScheme X.left M₁ s₁ ⊔ zeroScheme X.left M₂ s₂).support : Set X.left),
      IsClosed ({x} : Set X.left))
    (S' : Subgroup (𝟙_ (Over (Spec (.of ℂ))) ⟶ X)) [Finite S']
    (hinv : ∀ s ∈ S',
      ((zeroScheme X.left M₁ s₁).comap (translate X s).left ≤ zeroScheme X.left M₁ s₁ ∧
        (zeroScheme X.left M₂ s₂).comap (translate X s).left ≤ zeroScheme X.left M₂ s₂) ∨
      ((zeroScheme X.left M₁ s₁).comap (translate X s).left ≤ zeroScheme X.left M₂ s₂ ∧
        (zeroScheme X.left M₂ s₂).comap (translate X s).left ≤ zeroScheme X.left M₁ s₁)) :
    (Nat.card S' : ℤ) ∣ 2 * chi X L * k₁ * k₂ := by
  rw [← chi_meet_eq_of_cls hdim L hamp hNS M₁ M₂ k₁ k₂ h₁ h₂ s₁ s₂ hs₁ hs₂ hcl]
  exact card_dvd_chi_of_translations S' _ hcl fun s hs => comap_sup_le _ _ _ (hinv s hs)

end Count

end AbelianPetri.Spectral
