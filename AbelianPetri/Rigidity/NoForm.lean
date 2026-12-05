/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Rigidity.Places
import AbelianPetri.Rigidity.LemmaB
import AbelianPetri.Rigidity.Forms

/-!
# No invariant pair of regular 1-forms on a function field of one variable over `k(l)`

`k' ⊆ k` fields of characteristic `0`, `k` algebraically closed, `τ : k` a transcendence basis of
`k/k'`. `M` a field over `k`, `l : M` transcendental over `k`, `M` finite over `k⟮l⟯`. Forms are
elements of `Ω[M⁄k']`, a 2-dimensional `M`-vector space with basis `(d l, d τ)`.

## What is proved

* `twoFormCoeff b α₁ α₂` — the coefficient of `α₁ ∧ α₂` on `b 0 ∧ b 1` (a 2×2 determinant of
  coordinates; no exterior power is used), with `twoFormCoeff_smul_add_smul` (change of frame),
  `twoFormCoeff_ne_zero` (independent forms), `repr_semilinear` and `map_twoFormCoeff_eq`
  (Lemma C: invariance under a semilinear map fixing the basis and acting on `α₁`, `α₂` by a
  common sign).
* `RegularAtPlaces k' k α` — `α` lies in the image of `Ω[R⁄k'] → Ω[M⁄k']` for every place `R`
  (`IsPlace`: discrete valuation ring over `k` with fraction field `M`, residue field `k`,
  `Ω[R⁄k']` finite). `RegularAtPlaces.of_forall_dvr`: it follows from the same statement for
  every discrete valuation ring `R` over `k` with fraction field `M`.
* `tamePoleAt_twoFormCoeff` — Lemma D at the place produced by `exists_place`.
* `no_invariant_regular_pair_of_basis`, `no_invariant_regular_pair` (**Theorem A0**) — there is
  no pair of independent forms, regular at every place, on which every element of a monoid `H`
  of `k`-automorphisms of `M` (fixing `l`, invariants in `k⟮l⟯`) acts by a common sign.
* `exists_pushforward` — the action of a `k'`-algebra endomorphism of `M` on `Ω[M⁄k']` as an
  additive semilinear map commuting with `d`: the shape in which the theorem takes the action.

## What is not proved

Nothing about schemes: that forms coming from a proper variety are regular at every place
(valuative criterion) is the business of the application. The theorem only uses regularity at
the places constructed by `exists_place` (localizations of the integral closures of `k[l - c]`
and of `k[1/l]` in `M` at one maximal ideal each).
-/

open KaehlerDifferential Polynomial IntermediateField

namespace AbelianPetri.Rigidity

universe u

section Coeff

variable {k' : Type*} {M : Type*} [Field k'] [Field M] [Algebra k' M]

/-- The coefficient of `α₁ ∧ α₂` on `b 0 ∧ b 1`: the determinant of the coordinates of `α₁`, `α₂`
in the basis `b` of `Ω[M⁄k']`. -/
noncomputable def twoFormCoeff (b : Module.Basis (Fin 2) M Ω[M⁄k']) (α₁ α₂ : Ω[M⁄k']) : M :=
  b.repr α₁ 0 * b.repr α₂ 1 - b.repr α₁ 1 * b.repr α₂ 0

variable (b : Module.Basis (Fin 2) M Ω[M⁄k'])

theorem twoFormCoeff_eq_coord (α₁ α₂ : Ω[M⁄k']) :
    twoFormCoeff b α₁ α₂ = b.coord 0 α₁ * b.coord 1 α₂ - b.coord 1 α₁ * b.coord 0 α₂ := by
  simp [twoFormCoeff]

/-- Change of frame: the coefficient of `(a₁ x + b₁ y) ∧ (a₂ x + b₂ y)` is the determinant
`a₁ b₂ - a₂ b₁` times the coefficient of `x ∧ y`. -/
theorem twoFormCoeff_smul_add_smul (x y : Ω[M⁄k']) (a₁ b₁ a₂ b₂ : M) :
    twoFormCoeff b (a₁ • x + b₁ • y) (a₂ • x + b₂ • y) =
      (a₁ * b₂ - a₂ * b₁) * twoFormCoeff b x y := by
  simp only [twoFormCoeff, map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

theorem twoFormCoeff_basis : twoFormCoeff b (b 0) (b 1) = 1 := by
  simp [twoFormCoeff]

/-- Linearly independent forms have a nonzero coefficient. -/
theorem twoFormCoeff_ne_zero {α₁ α₂ : Ω[M⁄k']} (h : LinearIndependent M ![α₁, α₂]) :
    twoFormCoeff b α₁ α₂ ≠ 0 := by
  intro h0
  rw [LinearIndependent.pair_iff] at h
  have key : ∀ i : Fin 2, b.repr α₁ i = 0 := by
    intro i
    have hrel : b.repr α₂ i • α₁ + (-b.repr α₁ i) • α₂ = 0 := by
      apply b.repr.injective
      ext j
      simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply]
      rw [twoFormCoeff] at h0
      fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one] <;>
        first | ring1 | linear_combination h0 | linear_combination -h0
    simpa using (h _ _ hrel).2
  have hα₁ : α₁ = 0 := b.repr.injective (by ext i; simp [key i])
  have := (h 1 0 (by simp [hα₁])).1
  exact one_ne_zero this

/-- Coordinates in a basis fixed by a semilinear additive map `T` are transformed by the
underlying ring homomorphism. -/
theorem repr_semilinear (σ : M →+* M) (T : Ω[M⁄k'] →+ Ω[M⁄k'])
    (hT : ∀ (a : M) (ω : Ω[M⁄k']), T (a • ω) = σ a • T ω) (hb : ∀ i, T (b i) = b i)
    (ω : Ω[M⁄k']) (i : Fin 2) : b.repr (T ω) i = σ (b.repr ω i) := by
  have h1 : T ω = ∑ j, σ (b.repr ω j) • b j := by
    conv_lhs => rw [← b.sum_repr ω]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hT, hb]
  rw [h1, b.repr_sum_self]

/-- **Invariance of the coefficient.** If `T` is `σ`-semilinear, fixes the basis, and multiplies
`α₁` and `α₂` by the same sign, then `σ` fixes the coefficient of `α₁ ∧ α₂`. -/
theorem map_twoFormCoeff_eq (σ : M →+* M) (T : Ω[M⁄k'] →+ Ω[M⁄k'])
    (hT : ∀ (a : M) (ω : Ω[M⁄k']), T (a • ω) = σ a • T ω) (hb : ∀ i, T (b i) = b i)
    {α₁ α₂ : Ω[M⁄k']} (h : (T α₁ = α₁ ∧ T α₂ = α₂) ∨ (T α₁ = -α₁ ∧ T α₂ = -α₂)) :
    σ (twoFormCoeff b α₁ α₂) = twoFormCoeff b α₁ α₂ := by
  simp only [twoFormCoeff, map_sub, map_mul, ← repr_semilinear b σ T hT hb]
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp [h₁, h₂]

end Coeff

section Main

variable (k' k : Type*) {M : Type u} [Field k'] [Field k] [Field M] [Algebra k' k]
  [Algebra k' M] [Algebra k M] [IsScalarTower k' k M]

/-- The form `α` of `Ω[M⁄k']` is regular at every place of `M` over `k`: for every place `R`
(`IsPlace`), it lies in the image of `Ω[R⁄k'] → Ω[M⁄k']`. -/
def RegularAtPlaces (α : Ω[M⁄k']) : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDomain R] [Algebra k' R] [Algebra k R] [Algebra R M]
    [IsScalarTower k' k R] [IsScalarTower k' R M] [IsScalarTower k R M],
    IsPlace k' k M R → α ∈ LinearMap.range (KaehlerDifferential.map k' k' R M)

variable {k' k}

omit [IsScalarTower k' k M] in
/-- Regularity at every discrete valuation ring of `M` containing `k` implies regularity at every
place. -/
theorem RegularAtPlaces.of_forall_dvr {α : Ω[M⁄k']}
    (h : ∀ (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra k' R]
      [Algebra k R] [Algebra R M] [IsScalarTower k' k R] [IsScalarTower k' R M]
      [IsScalarTower k R M] [IsFractionRing R M],
      α ∈ LinearMap.range (KaehlerDifferential.map k' k' R M)) :
    RegularAtPlaces k' k α := by
  intro R _ _ _ _ _ _ _ _ hR
  have := hR.isDiscreteValuationRing
  have := hR.isFractionRing
  exact h R

variable [CharZero k] [IsAlgClosed k]

/-- The coefficient of a pair of forms regular at every place has a tame pole (order `> -1` for
the 2-form) at a place over `t = 0`, for every `t` transcendental over `k` with `M` finite over
`k⟮t⟯`: Lemma D applied at the place given by `exists_place`. -/
theorem tamePoleAt_twoFormCoeff (τ : k) (hτ : ∀ c : k, ∃ a : k, D k' k c = a • D k' k τ)
    (b : Module.Basis (Fin 2) M Ω[M⁄k']) (hb1 : b 1 = D k' M (algebraMap k M τ))
    {α₁ α₂ : Ω[M⁄k']} (h₁ : RegularAtPlaces k' k α₁) (h₂ : RegularAtPlaces k' k α₂)
    (t : M) (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ M] :
    TamePoleAt k t (b.coord 0 (D k' M t)) (twoFormCoeff b α₁ α₂) := by
  have : Module.Finite k Ω[k⁄k'] := by
    refine ⟨⟨{D k' k τ}, top_unique ?_⟩⟩
    rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    obtain ⟨a, ha⟩ := hτ c
    rw [ha, Finset.coe_singleton]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  obtain ⟨R, _, _, _, _, _, _, _, _, hR, r, hr, hrn⟩ := exists_place k' t ht
  have := hR.isDiscreteValuationRing
  have := hR.isFractionRing
  have := hR.finite
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [map_zero] at hr
    exact ht (hr ▸ isAlgebraic_zero)
  obtain ⟨e, u, v, g, hru, hg⟩ := exists_ramification_eq k' τ hτ hR.residue (b.coord 0)
    (b.coord 1) (by rw [← hb1]; simp) (by rw [← hb1]; simp) hπ hrn hr0 (h₁ R hR) (h₂ R hR)
  refine ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, IsFractionRing.injective R M, π, r, g, e, u, v, hπ.not_isUnit, hπ.ne_zero, hr,
    hru, ?_⟩
  rw [twoFormCoeff_eq_coord, ← hr]
  exact hg

/-- **Theorem A0** (with a given basis `(d l, d τ)` of `Ω[M⁄k']`). There is no pair of linearly
independent forms `α₁ α₂` of `Ω[M⁄k']`, regular at every place of `M` over `k`, and multiplied by
a common sign by every element of a monoid `H` of automorphisms of `M` over `k` fixing `l` whose
invariants lie in `k⟮l⟯`. The action of `h : H` on forms is any additive map `T` which is
semilinear over `h` and commutes with `d`. -/
theorem no_invariant_regular_pair_of_basis (τ : k)
    (hτ : ∀ c : k, ∃ a : k, D k' k c = a • D k' k τ)
    (l : M) (hl : Transcendental k l) [FiniteDimensional k⟮l⟯ M]
    (b : Module.Basis (Fin 2) M Ω[M⁄k']) (hb0 : b 0 = D k' M l)
    (hb1 : b 1 = D k' M (algebraMap k M τ))
    {H : Type*} [Monoid H] [MulSemiringAction H M] [SMulCommClass H k M]
    (hfix : ∀ x : M, (∀ h : H, h • x = x) → x ∈ k⟮l⟯) (hHl : ∀ h : H, h • l = l)
    (α₁ α₂ : Ω[M⁄k']) (hind : LinearIndependent M ![α₁, α₂])
    (hH : ∀ h : H, ∃ T : Ω[M⁄k'] →+ Ω[M⁄k'],
      (∀ (a : M) (ω : Ω[M⁄k']), T (a • ω) = (h • a) • T ω) ∧
      (∀ x : M, T (D k' M x) = D k' M (h • x)) ∧
      ((T α₁ = α₁ ∧ T α₂ = α₂) ∨ (T α₁ = -α₁ ∧ T α₂ = -α₂)))
    (h₁ : RegularAtPlaces k' k α₁) (h₂ : RegularAtPlaces k' k α₂) : False := by
  refine twoFormCoeff_ne_zero b hind (eq_zero_of_tamePoleAt hl ?_ ?_ ?_)
  · -- Lemma C: the coefficient is invariant, hence in `k⟮l⟯`
    refine hfix _ fun h ↦ ?_
    obtain ⟨T, hT, hTD, hsign⟩ := hH h
    refine map_twoFormCoeff_eq b (MulSemiringAction.toRingHom H M h) T hT (fun i ↦ ?_) hsign
    fin_cases i
    · change T (b 0) = b 0
      rw [hb0, hTD, hHl]
    · change T (b 1) = b 1
      rw [hb1, hTD, smul_algebraMap]
  · -- the finite places
    intro c
    have hadj : k⟮l - algebraMap k M c⟯ = k⟮l⟯ := by
      refine le_antisymm (adjoin_simple_le_iff.mpr
        (sub_mem (mem_adjoin_simple_self k l) (IntermediateField.algebraMap_mem _ c)))
        (adjoin_simple_le_iff.mpr ?_)
      have h := add_mem (mem_adjoin_simple_self k (l - algebraMap k M c))
        (IntermediateField.algebraMap_mem _ c)
      rwa [sub_add_cancel] at h
    have : FiniteDimensional k⟮l - algebraMap k M c⟯ M := by rw [hadj]; infer_instance
    have ht : Transcendental k (l - algebraMap k M c) := fun h ↦ hl (by
      have := h.add (isAlgebraic_algebraMap (R := k) (A := M) c)
      rwa [sub_add_cancel] at this)
    have key := tamePoleAt_twoFormCoeff τ hτ b hb1 h₁ h₂ _ ht
    have hδ : b.coord 0 (D k' M (l - algebraMap k M c)) = 1 := by
      obtain ⟨a, ha⟩ := hτ c
      have hc : D k' M (algebraMap k M c) = algebraMap k M a • b 1 := by
        rw [hb1, ← KaehlerDifferential.map_D k' k' k M, ha, map_smul, map_D, algebraMap_smul]
      rw [map_sub, hc, ← hb0, map_sub, map_smul]
      simp
    rwa [hδ] at key
  · -- the place at infinity
    have hadj : k⟮l⁻¹⟯ = k⟮l⟯ := by
      refine le_antisymm (adjoin_simple_le_iff.mpr (inv_mem (mem_adjoin_simple_self k l)))
        (adjoin_simple_le_iff.mpr ?_)
      have h := inv_mem (mem_adjoin_simple_self k l⁻¹)
      rwa [inv_inv] at h
    have : FiniteDimensional k⟮l⁻¹⟯ M := by rw [hadj]; infer_instance
    have ht : Transcendental k l⁻¹ := fun h ↦ hl (by simpa using h.inv)
    have key := tamePoleAt_twoFormCoeff τ hτ b hb1 h₁ h₂ _ ht
    have hδ : b.coord 0 (D k' M l⁻¹) = -(l⁻¹) ^ 2 := by
      rw [Derivation.leibniz_inv, ← hb0]
      simp
    rwa [hδ] at key

end Main

section Final

variable {k' k : Type*} {M : Type u} [Field k'] [Field k] [Field M] [Algebra k' k]
  [Algebra k' M] [Algebra k M] [IsScalarTower k' k M] [CharZero k'] [IsAlgClosed k]

/-- **Theorem A0.** `k' ⊆ k` fields of characteristic `0`, `k` algebraically closed, `τ : k` a
transcendence basis of `k/k'`; `M` a field, finite over `k⟮l⟯` with `l : M` transcendental over
`k`; `H` a monoid acting on `M` by `k`-automorphisms fixing `l`, with invariants in `k⟮l⟯`.
There is no pair `α₁ α₂` of `M`-linearly independent forms of `Ω[M⁄k']`, regular at every place
of `M` over `k`, such that every `h : H` multiplies both by the same sign. -/
theorem no_invariant_regular_pair {τ : k} (hτ : IsTranscendenceBasis k' ![τ])
    {l : M} (hl : Transcendental k l) [FiniteDimensional k⟮l⟯ M]
    {H : Type*} [Monoid H] [MulSemiringAction H M] [SMulCommClass H k M]
    (hfix : ∀ x : M, (∀ h : H, h • x = x) → x ∈ k⟮l⟯) (hHl : ∀ h : H, h • l = l)
    (α₁ α₂ : Ω[M⁄k']) (hind : LinearIndependent M ![α₁, α₂])
    (hH : ∀ h : H, ∃ T : Ω[M⁄k'] →+ Ω[M⁄k'],
      (∀ (a : M) (ω : Ω[M⁄k']), T (a • ω) = (h • a) • T ω) ∧
      (∀ x : M, T (D k' M x) = D k' M (h • x)) ∧
      ((T α₁ = α₁ ∧ T α₂ = α₂) ∨ (T α₁ = -α₁ ∧ T α₂ = -α₂)))
    (h₁ : RegularAtPlaces k' k α₁) (h₂ : RegularAtPlaces k' k α₂) : False := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap k' k).injective
  obtain ⟨b, hb0, hb1⟩ := exists_basis_D_D hτ hl
  exact no_invariant_regular_pair_of_basis τ (exists_eq_smul_D_of_isTranscendenceBasis hτ) l hl b
    hb0 hb1 hfix hHl α₁ α₂ hind hH h₁ h₂

end Final

section Pushforward

/-- Functoriality of differentials as an additive map, semilinear over `A → B`. -/
theorem exists_addMonoidHom_map {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B] :
    ∃ T : Ω[A⁄R] →+ Ω[B⁄R], (∀ (a : A) (ω : Ω[A⁄R]), T (a • ω) = algebraMap A B a • T ω) ∧
      ∀ x : A, T (D R A x) = D R B (algebraMap A B x) :=
  ⟨(KaehlerDifferential.map R R A B).toAddMonoidHom, fun a ω ↦ by
    simp [algebraMap_smul], fun x ↦ map_D R R A B x⟩

/-- The action of a `k'`-algebra endomorphism `σ` of `M` on `Ω[M⁄k']`: an additive map,
semilinear over `σ`, commuting with `d`. It is the map required in hypothesis `hH` of
`no_invariant_regular_pair`. -/
theorem exists_pushforward {k' M : Type*} [Field k'] [Field M] [Algebra k' M] (σ : M →ₐ[k'] M) :
    ∃ T : Ω[M⁄k'] →+ Ω[M⁄k'], (∀ (a : M) (ω : Ω[M⁄k']), T (a • ω) = σ a • T ω) ∧
      ∀ x : M, T (D k' M x) = D k' M (σ x) := by
  let alg : Algebra M M := σ.toRingHom.toAlgebra
  have ht : @IsScalarTower k' M M _ alg.toSMul _ :=
    @IsScalarTower.of_algebraMap_eq k' M M _ _ _ _ alg _ fun c ↦ (σ.commutes c).symm
  exact @exists_addMonoidHom_map k' M M _ _ _ _ _ alg ht

end Pushforward

end AbelianPetri.Rigidity
