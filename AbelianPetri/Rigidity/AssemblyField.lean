/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Rigidity.NoForm
import AbelianPetri.Rigidity.TranscendenceChoice
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Theorem A, algebraic form: no generic datum

First layer of the assembly of rigidity (R), `CountSplit.Rigidity`: a statement about fields and
their differentials, with no scheme in it.

`k₀ ⊆ k` fields of characteristic `0`, `k` algebraically closed. `K₀` a field of transcendence
degree `2` over `k₀` with two independent forms `ω 0`, `ω 1` of `Ω[K₀⁄k₀]`. `M ⊇ k` a field,
finite over `k⟮l⟯` with `l` transcendental, with a monoid `H` acting over `k`, fixing `l`, with
invariants in `k⟮l⟯`.

## What is proved

* `linearIndependent_map_of_basis`, `map_mem_range_of_subalgebra`, `map_comm_of_semilinear`:
  the map `Ω[K₀⁄k₀] → Ω[M⁄k']` along `K₀ → M` and `k₀ → k'` keeps independence (when it sends a
  basis to a basis), regularity (forms coming from a subalgebra that lands in a subring of `M`)
  and equivariance.
* `no_generic_datum_of_intermediateField`: the theorem for `k` an intermediate field of `M/k₀`
  and `j (y 0) ∉ k`. The field `k'` is the one of `exists_choice_of_adjoin`
  (`k₀ ⊆ k' ⊆ k`, `trdeg k/k' = 1`); the forms `j ω i` of `Ω[M⁄k']` are independent, regular at
  every place and invariant up to sign; `no_invariant_regular_pair` (Theorem A0) concludes.
* `no_generic_datum` (**Theorem A, algebraic form**): the same for a field `k` with
  `k₀ → k → M`, and `j` nonconstant (`j a ∉ k` for some `a`); either element of the transcendence
  basis may be the nonconstant one (`map_mem_of_isTranscendenceBasis`).
* `isAlgClosed_of_ringEquiv`: algebraic closedness along a ring isomorphism, in any universes.

## What is not proved

Nothing about where `K₀`, the forms and the subalgebras `B` of hypothesis `hreg` come from:
that is `DescentForms.lean` (local rings of a variety, centres of valuation rings) and
`AssemblyRigidity.lean` (the abelian surface and the datum).
-/

open KaehlerDifferential IntermediateField

namespace AbelianPetri.Rigidity

universe u

section Transfer

/-- Induction on differentials: a property of the `d a`, stable under sums and multiples. -/
theorem kaehler_ind {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {P : Ω[A⁄R] → Prop}
    (hD : ∀ a, P (D R A a)) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (a : A) x, P x → P (a • x)) (x : Ω[A⁄R]) : P x := by
  have hx : x ∈ Submodule.span A (Set.range (D R A)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨a, rfl⟩ := hy; exact hD a
  | zero => simpa using hsmul 0 _ (hD 0)
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul a x _ hx => exact hsmul a x hx

variable {k₀ k' K₀ M : Type*} [Field k₀] [Field k'] [Field K₀] [Field M] [Algebra k₀ k']
  [Algebra k₀ K₀] [Algebra k₀ M] [Algebra k' M] [Algebra K₀ M] [IsScalarTower k₀ k' M]
  [IsScalarTower k₀ K₀ M]

/-- **Independence is kept.** If `Ω[K₀⁄k₀] → Ω[M⁄k']` sends a basis to a basis (indexed by
`Fin 2`), it sends a linearly independent pair to a linearly independent pair. -/
theorem linearIndependent_map_of_basis (bK : Module.Basis (Fin 2) K₀ Ω[K₀⁄k₀])
    (bM : Module.Basis (Fin 2) M Ω[M⁄k'])
    (hb : ∀ i, KaehlerDifferential.map k₀ k' K₀ M (bK i) = bM i) {ω : Fin 2 → Ω[K₀⁄k₀]}
    (hω : LinearIndependent K₀ ω) :
    LinearIndependent M fun i ↦ KaehlerDifferential.map k₀ k' K₀ M (ω i) := by
  have hK : Fintype.card (Fin 2) = Module.finrank K₀ Ω[K₀⁄k₀] :=
    (Module.finrank_eq_card_basis bK).symm
  have hM : Fintype.card (Fin 2) = Module.finrank M Ω[M⁄k'] :=
    (Module.finrank_eq_card_basis bM).symm
  have : FiniteDimensional K₀ Ω[K₀⁄k₀] := Module.Finite.of_basis bK
  have hspan := hω.span_eq_top_of_card_eq_finrank' hK
  refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ hM
  rw [← bM.span_eq, Submodule.span_le]
  have key : ∀ x ∈ Submodule.span K₀ (Set.range ω), KaehlerDifferential.map k₀ k' K₀ M x ∈
      Submodule.span M (Set.range fun i ↦ KaehlerDifferential.map k₀ k' K₀ M (ω i)) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m, rfl⟩ := hx
      exact Submodule.subset_span ⟨m, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add x z _ _ hx hz => rw [map_add]; exact add_mem hx hz
    | smul a x _ hx =>
      rw [map_smul, ← algebraMap_smul M a]
      exact Submodule.smul_mem _ _ hx
  rintro _ ⟨i, rfl⟩
  rw [← hb i]
  exact key _ (hspan ▸ Submodule.mem_top)

/-- **Regularity is kept.** A form of `Ω[K₀⁄k₀]` coming from a `k₀`-subalgebra `B` of `K₀` whose
image in `M` lies in a subring `R` goes to a form of `Ω[M⁄k']` coming from `Ω[R⁄k']`. -/
theorem map_mem_range_of_subalgebra {R : Type*} [CommRing R] [Algebra k' R] [Algebra R M]
    [IsScalarTower k' R M] (B : Subalgebra k₀ K₀)
    (hB : ∀ b ∈ B, algebraMap K₀ M b ∈ (algebraMap R M).range) {η : Ω[K₀⁄k₀]}
    (hη : η ∈ LinearMap.range (KaehlerDifferential.map k₀ k₀ B K₀)) :
    KaehlerDifferential.map k₀ k' K₀ M η ∈ LinearMap.range (KaehlerDifferential.map k' k' R M) := by
  obtain ⟨ξ, rfl⟩ := hη
  induction ξ using kaehler_ind with
  | hD b =>
    obtain ⟨r, hr⟩ := hB b b.2
    refine ⟨D k' R r, ?_⟩
    rw [KaehlerDifferential.map_D, KaehlerDifferential.map_D, KaehlerDifferential.map_D, hr]
    rfl
  | hadd x z hx hz => rw [map_add, map_add]; exact add_mem hx hz
  | hsmul b x hx =>
    obtain ⟨r, hr⟩ := hB b b.2
    have h1 : KaehlerDifferential.map k₀ k₀ B K₀ (b • x) =
        (b : K₀) • KaehlerDifferential.map k₀ k₀ B K₀ x := by
      rw [map_smul]; rfl
    rw [h1, map_smul, ← algebraMap_smul M (b : K₀), ← hr, algebraMap_smul]
    exact Submodule.smul_mem _ _ hx

/-- **Equivariance is kept.** If `T` on `Ω[K₀⁄k₀]` and `T'` on `Ω[M⁄k']` are the actions on forms
of ring endomorphisms `g` of `K₀` and `σ` of `M` that correspond under `K₀ → M`, then
`Ω[K₀⁄k₀] → Ω[M⁄k']` intertwines `T` and `T'`. -/
theorem map_comm_of_semilinear (g : K₀ →+* K₀) (σ : M →+* M)
    (hgσ : ∀ a, algebraMap K₀ M (g a) = σ (algebraMap K₀ M a))
    (T : Ω[K₀⁄k₀] →+ Ω[K₀⁄k₀]) (hT : ∀ (a : K₀) (η : Ω[K₀⁄k₀]), T (a • η) = g a • T η)
    (hTD : ∀ a, T (D k₀ K₀ a) = D k₀ K₀ (g a))
    (T' : Ω[M⁄k'] →+ Ω[M⁄k']) (hT' : ∀ (a : M) (η : Ω[M⁄k']), T' (a • η) = σ a • T' η)
    (hTD' : ∀ a, T' (D k' M a) = D k' M (σ a)) (η : Ω[K₀⁄k₀]) :
    KaehlerDifferential.map k₀ k' K₀ M (T η) = T' (KaehlerDifferential.map k₀ k' K₀ M η) := by
  induction η using kaehler_ind with
  | hD a => rw [hTD, KaehlerDifferential.map_D, KaehlerDifferential.map_D, hTD', hgσ]
  | hadd x z hx hz => rw [map_add, map_add, map_add, map_add, hx, hz]
  | hsmul a x hx =>
    rw [hT, map_smul, map_smul, ← algebraMap_smul M (g a), ← algebraMap_smul M a, hT', hx, hgσ]

end Transfer

section Intermediate

variable {k₀ : Type*} {M : Type u} {K₀ : Type*} [Field k₀] [Field M] [Field K₀] [Algebra k₀ M]
  [Algebra k₀ K₀] [CharZero k₀]

/-- **Theorem A, algebraic form**, with `k` an intermediate field of `M/k₀` and the first element
of the transcendence basis nonconstant. See `no_generic_datum`. -/
theorem no_generic_datum_of_intermediateField (k : IntermediateField k₀ M) [IsAlgClosed k]
    {l : M} (hl : Transcendental k l) [FiniteDimensional k⟮l⟯ M]
    {H : Type*} [Monoid H] [MulSemiringAction H M] [SMulCommClass H k M]
    (hfix : ∀ x : M, (∀ h : H, h • x = x) → x ∈ k⟮l⟯) (hHl : ∀ h : H, h • l = l)
    (j : K₀ →ₐ[k₀] M) {y : Fin 2 → K₀} (hy : IsTranscendenceBasis k₀ y) (hy0 : j (y 0) ∉ k)
    (ω : Fin 2 → Ω[K₀⁄k₀]) (hω : LinearIndependent K₀ ω)
    (hreg : ∀ (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra k R]
      [Algebra R M] [IsScalarTower k R M] [IsFractionRing R M],
      ∃ B : Subalgebra k₀ K₀, (∀ b ∈ B, j b ∈ (algebraMap R M).range) ∧
        ∀ i, ω i ∈ LinearMap.range (KaehlerDifferential.map k₀ k₀ B K₀))
    (hH : ∀ h : H, ∃ (g : K₀ →+* K₀) (T : Ω[K₀⁄k₀] →+ Ω[K₀⁄k₀]),
      (∀ a, j (g a) = h • j a) ∧ (∀ (a : K₀) (η : Ω[K₀⁄k₀]), T (a • η) = g a • T η) ∧
      (∀ a, T (D k₀ K₀ a) = D k₀ K₀ (g a)) ∧
      ((∀ i, T (ω i) = ω i) ∨ ∀ i, T (ω i) = -ω i)) : False := by
  have halg : Algebra.IsAlgebraic k⟮l⟯ M := Algebra.IsAlgebraic.of_finite _ _
  have hy' : AlgebraicIndependent k₀ (j ∘ y) := hy.1.map' j.injective
  obtain ⟨k', hk'k, hbasis, -, hrest⟩ := exists_choice_of_adjoin k hl halg hy' hy0
  let : Algebra k' k := (IntermediateField.inclusion hk'k).toRingHom.toAlgebra
  have : IsScalarTower k' k M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨-, τ, hτ, hτalg⟩ := @hrest inferInstance inferInstance
  have : CharZero k' := charZero_of_injective_algebraMap (algebraMap k₀ k').injective
  have hτb : IsTranscendenceBasis k' ![τ] := by
    have hind : AlgebraicIndependent k' ![τ] := algebraicIndependent_unique_type_iff.mpr hτ
    rw [hind.isTranscendenceBasis_iff_isAlgebraic]
    have : Set.range ![τ] = {τ} := by simp
    rwa [this]
  let : Algebra K₀ M := j.toRingHom.toAlgebra
  have : IsScalarTower k₀ K₀ M := IsScalarTower.of_algebraMap_eq fun c ↦ (j.commutes c).symm
  have : SMulCommClass H k' M :=
    ⟨fun h c x ↦ smul_comm h (IntermediateField.inclusion hk'k c) x⟩
  obtain ⟨bK, hbK⟩ := exists_kaehlerBasis hy
  obtain ⟨bM, hbM⟩ := exists_kaehlerBasis hbasis
  have hb : ∀ i, KaehlerDifferential.map k₀ k' K₀ M (bK i) = bM i := fun i ↦ by
    rw [hbK, hbM, KaehlerDifferential.map_D]; rfl
  have hind := linearIndependent_map_of_basis bK bM hb hω
  have hpair : (fun i ↦ KaehlerDifferential.map k₀ k' K₀ M (ω i)) =
      ![KaehlerDifferential.map k₀ k' K₀ M (ω 0), KaehlerDifferential.map k₀ k' K₀ M (ω 1)] := by
    ext i; fin_cases i <;> rfl
  rw [hpair] at hind
  refine no_invariant_regular_pair (k' := k') (k := k) hτb hl hfix hHl _ _ hind (fun h ↦ ?_)
    (RegularAtPlaces.of_forall_dvr ?_) (RegularAtPlaces.of_forall_dvr ?_)
  · obtain ⟨g, T, hgj, hT, hTD, hsign⟩ := hH h
    obtain ⟨T', hT', hTD'⟩ := exists_pushforward (MulSemiringAction.toAlgHom k' M h)
    have hgσ : ∀ a, algebraMap K₀ M (g a) =
        (MulSemiringAction.toAlgHom k' M h : M →+* M) (algebraMap K₀ M a) := fun a ↦ hgj a
    have hcomm := map_comm_of_semilinear (k₀ := k₀) (k' := k') g _ hgσ T hT hTD T'
      (fun a η ↦ hT' a η) (fun a ↦ hTD' a)
    refine ⟨T', hT', hTD', ?_⟩
    rcases hsign with hs | hs
    · exact Or.inl ⟨by rw [← hcomm, hs], by rw [← hcomm, hs]⟩
    · exact Or.inr ⟨by rw [← hcomm, hs, map_neg], by rw [← hcomm, hs, map_neg]⟩
  · intro R _ _ _ _ _ _ _ _ _ _
    obtain ⟨B, hB, hBω⟩ := hreg R
    exact map_mem_range_of_subalgebra B hB (hBω 0)
  · intro R _ _ _ _ _ _ _ _ _ _
    obtain ⟨B, hB, hBω⟩ := hreg R
    exact map_mem_range_of_subalgebra B hB (hBω 1)

end Intermediate

section General

variable {k₀ k : Type*} {M : Type u} {K₀ : Type*} [Field k₀] [Field k] [Field M] [Field K₀]
  [Algebra k₀ k] [Algebra k M] [Algebra k₀ M] [IsScalarTower k₀ k M] [Algebra k₀ K₀]

/-- If the images of a transcendence basis of `K₀/k₀` lie in an algebraically closed intermediate
field of `M/k₀`, so does the image of `K₀`. -/
theorem map_mem_of_isTranscendenceBasis (k : IntermediateField k₀ M) [IsAlgClosed k]
    (j : K₀ →ₐ[k₀] M) {ι : Type*} {y : ι → K₀} (hy : IsTranscendenceBasis k₀ y)
    (h : ∀ i, j (y i) ∈ k) (a : K₀) : j a ∈ k := by
  have hle : Algebra.adjoin k₀ (Set.range y) ≤ k.toSubalgebra.comap j :=
    Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact h i)
  let f : Algebra.adjoin k₀ (Set.range y) →+* k :=
    (j.toRingHom.comp (algebraMap _ K₀)).codRestrict k fun x ↦ hle x.2
  have hf : Function.Injective f := fun a b hab ↦
    Subtype.ext (j.injective (congrArg Subtype.val hab))
  obtain ⟨p, hp0, hp⟩ := hy.isAlgebraic.isAlgebraic a
  refine mem_of_isAlgebraic_of_isAlgClosed k
    ⟨p.map f, (Polynomial.map_ne_zero_iff hf).mpr hp0, ?_⟩
  have h1 : (algebraMap k M).comp f = j.toRingHom.comp (algebraMap _ K₀) := rfl
  have h2 := Polynomial.hom_eval₂ p (algebraMap _ K₀) (j : K₀ →+* M) a
  rw [← Polynomial.aeval_def, hp, map_zero] at h2
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, h1]
  exact h2.symm

/-- A field isomorphic to an algebraically closed field is algebraically closed (the two fields
in any universes). -/
theorem isAlgClosed_of_ringEquiv {k k' : Type*} [Field k] [Field k'] [IsAlgClosed k]
    (e : k ≃+* k') : IsAlgClosed k' := by
  refine IsAlgClosed.of_exists_root _ fun p _ hp ↦ ?_
  have hdeg : (p.map (e.symm : k' →+* k)).degree ≠ 0 := by
    rw [Polynomial.degree_map]
    exact (Polynomial.degree_pos_of_irreducible hp).ne'
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hdeg
  refine ⟨e x, ?_⟩
  have h2 := Polynomial.hom_eval₂ p (e.symm : k' →+* k) (e : k →+* k') x
  rw [← Polynomial.eval_map, hx.eq_zero, map_zero] at h2
  rw [Polynomial.eval, h2]
  congr 1
  ext c
  simp

variable [CharZero k₀] [IsAlgClosed k]

/-- **Theorem A, algebraic form: there is no generic datum.**

`k₀ ⊆ k` fields of characteristic `0`, `k` algebraically closed. On one side a field `K₀` of
transcendence degree `2` over `k₀` with two linearly independent forms `ω 0`, `ω 1` of
`Ω[K₀⁄k₀]` (the function field of a surface defined over `k₀`, with its regular `1`-forms). On
the other side a field `M ⊇ k`, finite over `k⟮l⟯` with `l` transcendental over `k`, and a monoid
`H` acting on `M` over `k`, fixing `l`, with invariants in `k⟮l⟯` (a curve over `k` whose
quotient by `H` is rational with coordinate `l`).

There is no `k₀`-embedding `j : K₀ → M`, nonconstant (`j a ∉ k` for some `a`), such that

* (`hreg`, regularity) for every discrete valuation ring `R` of `M` over `k`, the forms `ω i` come
  from `Ω[B⁄k₀]` for a `k₀`-subalgebra `B` of `K₀` that `j` sends into `R` (the local ring of the
  centre of `R` on the surface);
* (`hH`, equivariance) every `h : H` corresponds under `j` to a ring endomorphism `g` of `K₀`
  whose action `T` on `Ω[K₀⁄k₀]` multiplies `ω 0` and `ω 1` by a common sign. -/
theorem no_generic_datum {l : M} (hl : Transcendental k l) [FiniteDimensional k⟮l⟯ M]
    {H : Type*} [Monoid H] [MulSemiringAction H M] [SMulCommClass H k M]
    (hfix : ∀ x : M, (∀ h : H, h • x = x) → x ∈ k⟮l⟯) (hHl : ∀ h : H, h • l = l)
    (j : K₀ →ₐ[k₀] M) (hj : ∃ a, j a ∉ (algebraMap k M).range)
    {y : Fin 2 → K₀} (hy : IsTranscendenceBasis k₀ y)
    (ω : Fin 2 → Ω[K₀⁄k₀]) (hω : LinearIndependent K₀ ω)
    (hreg : ∀ (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra k R]
      [Algebra R M] [IsScalarTower k R M] [IsFractionRing R M],
      ∃ B : Subalgebra k₀ K₀, (∀ b ∈ B, j b ∈ (algebraMap R M).range) ∧
        ∀ i, ω i ∈ LinearMap.range (KaehlerDifferential.map k₀ k₀ B K₀))
    (hH : ∀ h : H, ∃ (g : K₀ →+* K₀) (T : Ω[K₀⁄k₀] →+ Ω[K₀⁄k₀]),
      (∀ a, j (g a) = h • j a) ∧ (∀ (a : K₀) (η : Ω[K₀⁄k₀]), T (a • η) = g a • T η) ∧
      (∀ a, T (D k₀ K₀ a) = D k₀ K₀ (g a)) ∧
      ((∀ i, T (ω i) = ω i) ∨ ∀ i, T (ω i) = -ω i)) : False := by
  -- `k` as an intermediate field of `M/k₀`
  let kI : IntermediateField k₀ M := (IsScalarTower.toAlgHom k₀ k M).fieldRange
  let e : k ≃ₐ[k₀] kI := AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom k₀ k M)
  have he : ∀ c : k, ((e c : kI) : M) = algebraMap k M c := fun _ ↦ rfl
  have hsmul : ∀ (c : k) (x : M), e c • x = c • x := fun c x ↦ by
    rw [Algebra.smul_def, Algebra.smul_def]; rfl
  have : IsAlgClosed kI := isAlgClosed_of_ringEquiv e.toRingEquiv
  have hrange : Set.range (algebraMap kI M) = Set.range (algebraMap k M) := by
    ext x
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨e.symm c, by rw [← he, e.apply_symm_apply]; rfl⟩
    · rintro ⟨c, rfl⟩
      exact ⟨e c, rfl⟩
  have hmem : ∀ x : M, x ∈ kI⟮l⟯ ↔ x ∈ k⟮l⟯ := fun x ↦ by
    change x ∈ (kI⟮l⟯).toSubfield ↔ x ∈ (k⟮l⟯).toSubfield
    rw [adjoin_toSubfield, adjoin_toSubfield, hrange]
  have hl' : Transcendental kI l := fun h ↦ hl
    (IsAlgebraic.of_ringHom_of_comp_eq (e : k →+* kI) (RingHom.id M) h e.surjective
      Function.injective_id rfl)
  have : FiniteDimensional kI⟮l⟯ M := by
    obtain ⟨s, hs⟩ := Module.finite_def.mp (inferInstance : Module.Finite k⟮l⟯ M)
    have key : ∀ x ∈ Submodule.span k⟮l⟯ (s : Set M), x ∈ Submodule.span kI⟮l⟯ (s : Set M) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem y hy => exact Submodule.subset_span hy
      | zero => exact zero_mem _
      | add y z _ _ hy hz => exact add_mem hy hz
      | smul a y _ hy =>
        have : a • y = (⟨a, (hmem a).mpr a.2⟩ : kI⟮l⟯) • y := rfl
        rw [this]
        exact Submodule.smul_mem _ _ hy
    exact ⟨⟨s, top_unique fun x _ ↦ key x (hs ▸ Submodule.mem_top)⟩⟩
  have : SMulCommClass H kI M := ⟨fun h c x ↦ by
    rw [← e.apply_symm_apply c, hsmul, hsmul, smul_comm]⟩
  have hfix' : ∀ x : M, (∀ h : H, h • x = x) → x ∈ kI⟮l⟯ := fun x hx ↦ (hmem x).mpr (hfix x hx)
  have hreg' : ∀ (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
      [Algebra kI R] [Algebra R M] [IsScalarTower kI R M] [IsFractionRing R M],
      ∃ B : Subalgebra k₀ K₀, (∀ b ∈ B, j b ∈ (algebraMap R M).range) ∧
        ∀ i, ω i ∈ LinearMap.range (KaehlerDifferential.map k₀ k₀ B K₀) := by
    intro R _ _ _ _ _ _ _
    let : Algebra k R := ((algebraMap kI R).comp (e : k →+* kI)).toAlgebra
    have : IsScalarTower k R M := IsScalarTower.of_algebraMap_eq fun c ↦ by
      rw [← he c]
      exact IsScalarTower.algebraMap_apply kI R M (e c)
    exact hreg R
  -- one of the two elements of the transcendence basis is not constant
  obtain ⟨i, hi⟩ : ∃ i, j (y i) ∉ kI := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    obtain ⟨a, ha⟩ := hj
    obtain ⟨c, hc⟩ := map_mem_of_isTranscendenceBasis kI j hy hcon a
    exact ha ⟨c, hc⟩
  fin_cases i
  · exact no_generic_datum_of_intermediateField kI hl' hfix' hHl j hy hi ω hω hreg' hH
  · exact no_generic_datum_of_intermediateField kI hl' hfix' hHl j
      (hy.comp_equiv (Equiv.swap 0 1)) (by simpa using hi) ω hω hreg' hH

end General

end AbelianPetri.Rigidity
