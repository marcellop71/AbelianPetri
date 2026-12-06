/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Rigidity.AssemblyMain
import AbelianPetri.Rigidity.FormsInversion

/-!
# A curve with a rational quotient by translations is vertical

`X` is an abelian surface over `ℂ`, `Z₀ ⊂ X × 𝔸¹` an integral closed subset dominating `𝔸¹`
with finite fibres, `K` a subgroup of `X(ℂ)` and `H = actGroup (transFam X K) Z₀` the image in
`Aut Z₀` of the stabiliser of `Z₀` in the translations by `K`. If `ℂ(Z₀)^H = ℂ(l)`
(`IsRationalQuotient`), then `Z₀` is vertical: all its `ℂ`-points have the same projection to
`X` (`isVertical_of_rationalQuotient_translations`). On paper: `X` carries no rational curve,
and the image of `Z₀` in `X / H` is dominated by `Z₀ / H ≅ ℙ¹`.

## What is proved

* `eq_zero_of_invariant_regular` (fields only): `k` algebraically closed of characteristic `0`,
  `M` finite over `k⟮l⟯` with `l` transcendental, `H` acting over `k`, fixing `l`, with
  invariants in `k⟮l⟯`. A form of `Ω[M⁄k]` regular at every discrete valuation ring of `M` over
  `k` (`RegularAtDVR`) and fixed by `H` is zero. This is the one-variable analogue of Theorem A0
  (`no_invariant_regular_pair`): the coordinate of the form on `d l` is invariant, so lies in
  `k⟮l⟯`, and has a tame pole at every place (`tamePoleAt_coord`, Lemma D with `k' = k`), so it
  vanishes by Lemma B (`eq_zero_of_tamePoleAt`): a regular `1`-form on `ℙ¹` is zero.
  `isAlgebraic_of_D_eq_zero`: an element with `d m = 0` is algebraic over `k`.
* `map_mem_range_of_invariant_frame` (fields and subalgebras): the pull-backs to `M` of a regular
  frame of `Ω[K⁄k]` fixed by the group are zero, hence a `k`-algebra map `j : O γ → M` from a
  local ring whose differentials embed in `Ω[K⁄k]` is constant, given centres for the valuation
  rings of `M`. Unlike `IsDescent.exists_ne_zero_map_eq_zero`, nothing is descended to a
  countable field: the forms are pulled back along `j` itself, which needs the injectivity of
  `Ω[O γ⁄k] → Ω[K⁄k]`.
* `injective_map_stalk`: for the abelian surface, `Ω[𝒪_{X,x}⁄ℂ] → Ω[K⁄ℂ]` is injective at every
  point: `Ω[Γ(X, U)⁄ℂ] = Γ(U, Ω_{X/ℂ})` is free on an affine `U ∋ x` (Stacks 01UT, 047I), so is
  its localization `Ω[𝒪_{X,x}⁄ℂ]`, and a free module over a domain embeds in its localization.
  `injective_map_of_algEquiv`, `range_map_le_of_algEquiv`, `span_le_of_range_le`,
  `stalkEquiv`: transport from the stalk to its image `localRing X x` in the function field.
* `isVertical_of_rationalQuotient_translations`: the theorem. The regular frame is fixed by
  translations (`IsRegularFrame.push_transAut`), the group acts through translations of `X`
  (`exists_stalk_of_comm`), the valuation rings of `ℂ(Z₀)` have centres (`hasCentres`); so every
  function of `𝒪_{X,γ}` is constant on `Z₀`, which `notContracted` excludes unless `Z₀` has a
  single `X`-coordinate.

## What is not proved

* Only translations: the group must lie in the image of `transFam X K`, not of
  `pmGroup X K` (`K ⋊ {±1}`). Under `x ↦ x⁻¹` the forms change sign, and the coordinate of the
  pulled-back form is then only invariant up to sign; that case is not treated.
* The hypothesis is `IsRationalQuotient`; only three of its clauses are used (the action over
  `𝔸¹`, `l` transcendental, `ℂ(Z₀)^H = ℂ(l)`).
* Nothing about the l = ∞ fibre, zero-sum or `IsGonal`: that is `ZeroSumTwo.lean` (W2c).
-/

open KaehlerDifferential IntermediateField

namespace AbelianPetri.Rank

open AbelianPetri.Rigidity

universe u

section OneForm

variable {k : Type*} {M : Type u} [Field k] [Field M] [Algebra k M] [CharZero k]

/-- The form `α` of `Ω[M⁄k]` is regular at every discrete valuation ring of `M` containing `k`
with fraction field `M`. -/
def RegularAtDVR (α : Ω[M⁄k]) : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra k R]
    [Algebra R M] [IsScalarTower k R M] [IsFractionRing R M],
    α ∈ LinearMap.range (KaehlerDifferential.map k k R M)

omit [CharZero k] in
/-- `l` transcendental over `k` with `M` algebraic over `k⟮l⟯` is a transcendence basis. -/
theorem isTranscendenceBasis_single {l : M} (hl : Transcendental k l)
    [Algebra.IsAlgebraic k⟮l⟯ M] : IsTranscendenceBasis k ![l] := by
  have hind : AlgebraicIndependent k ![l] := algebraicIndependent_unique_type_iff.mpr hl
  refine hind.isTranscendenceBasis_iff_isAlgebraic.mpr ?_
  have hr : Set.range ![l] = {l} := by simp
  rw [hr]
  open scoped IntermediateField.algebraAdjoinAdjoin in
  exact (IsFractionRing.comap_isAlgebraic_iff (K := k⟮l⟯)).mpr inferInstance

/-- The basis `d l` of `Ω[M⁄k]`. -/
theorem exists_basis_D {l : M} (hl : Transcendental k l) [Algebra.IsAlgebraic k⟮l⟯ M] :
    ∃ b : Module.Basis (Fin 1) M Ω[M⁄k], b 0 = D k M l := by
  obtain ⟨b, hb⟩ := exists_basis_of_isTranscendenceBasis (isTranscendenceBasis_single hl)
  exact ⟨b, hb 0⟩

/-- An element of `M` whose differential over `k` vanishes is algebraic over `k`. -/
theorem isAlgebraic_of_D_eq_zero {l : M} (hl : Transcendental k l) [Algebra.IsAlgebraic k⟮l⟯ M]
    {m : M} (hm : D k M m = 0) : IsAlgebraic k m := by
  by_contra hmt
  have hind : AlgebraicIndependent k ![m] := algebraicIndependent_unique_type_iff.mpr hmt
  have hb : IsTranscendenceBasis k ![m] :=
    hind.isTranscendenceBasis_of_lift_trdeg_le_of_finite
      (isTranscendenceBasis_single hl).lift_cardinalMk_eq_trdeg.symm.le
  obtain ⟨b, hb'⟩ := exists_basis_of_isTranscendenceBasis hb
  exact b.ne_zero 0 ((hb' 0).trans hm)

variable [IsAlgClosed k]

/-- **Lemma D for one form.** At a place `R` (given by `exists_place`) over `t = 0`, the
coordinate of a regular form on the basis `d l` has a tame pole. -/
theorem tamePoleAt_coord (b : Module.Basis (Fin 1) M Ω[M⁄k]) {α : Ω[M⁄k]}
    (hα : RegularAtDVR α) (t : M) (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ M] :
    TamePoleAt k t (b.coord 0 (D k M t)) (b.coord 0 α) := by
  have : Module.Finite k Ω[k⁄k] := by
    refine ⟨⟨∅, top_unique ?_⟩⟩
    rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    have : D k k c = 0 := (D k k).map_algebraMap c
    simp [this]
  obtain ⟨R, _, _, i₁, i₂, _, hsc, _, _, hR, r, hr, hrn⟩ := exists_place k t ht
  obtain rfl : i₁ = i₂ := Algebra.algebra_ext _ _ fun c ↦
    @IsScalarTower.algebraMap_apply k k R _ _ _ (Algebra.id k) i₂ i₁ hsc c
  have := hR.isDiscreteValuationRing
  have := hR.isFractionRing
  have := hR.finite
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hπ' : IsLocalRing.maximalIdeal R = Ideal.span {π} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ
  have hτ : ∀ c : k, ∃ a : k, D k k c = a • D k k (0 : k) := fun c ↦
    ⟨0, by rw [zero_smul]; exact (D k k).map_algebraMap c⟩
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [map_zero] at hr
    exact ht (hr ▸ isAlgebraic_zero)
  obtain ⟨a, a₀, ha⟩ := exists_eq_of_mem_range_map k (0 : k) hτ π hπ' hR.residue α (hα R)
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr0 hπ
  obtain ⟨e, rfl⟩ : ∃ e, n = e + 1 := by
    rcases n with _ | e
    · exact absurd (by rw [hu, pow_zero, mul_one]; exact u.isUnit) hrn
    · exact ⟨e, rfl⟩
  obtain ⟨a', b', hab⟩ := exists_eq_of_mem_range_map k (0 : k) hτ π hπ' hR.residue
    (D k M (algebraMap R M (u : R))) ⟨D k R u, map_D _ _ _ _ _⟩
  have hv : IsUnit (((e + 1 : ℕ) : R) * u + π * a') := by
    by_contra hv
    have h3 : ¬ IsUnit (-(π * a')) := by
      rw [IsUnit.neg_iff]
      exact fun h ↦ hπ.not_isUnit (isUnit_of_mul_isUnit_left h)
    have h4 := IsLocalRing.nonunits_add hv h3
    rw [add_neg_cancel_right] at h4
    refine h4 (IsUnit.mul ?_ u.isUnit)
    have : ((e + 1 : ℕ) : R) = algebraMap k R ((e + 1 : ℕ) : k) := by simp
    rw [this]
    exact (IsUnit.mk0 _ (Nat.cast_ne_zero.mpr e.succ_ne_zero)).map _
  refine ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, IsFractionRing.injective R M, π, r, a, e, u, hv.unit, hπ.not_isUnit,
    hπ.ne_zero, hr, hu, ?_⟩
  have h0 : D k M (algebraMap k M 0) = 0 := by rw [map_zero, map_zero]
  rw [h0, smul_zero, add_zero] at ha hab
  have hDt : D k M (algebraMap R M r) =
      (algebraMap R M π ^ e * algebraMap R M (((e + 1 : ℕ) : R) * u + π * a')) •
        D k M (algebraMap R M π) := by
    rw [hu, map_mul, Derivation.leibniz, hab, map_pow, Derivation.leibniz_pow]
    simp only [add_tsub_cancel_right, map_add, map_mul, map_natCast, smul_smul,
      ← Nat.cast_smul_eq_nsmul M]
    module
  rw [← hr, hDt, ha]
  simp only [map_smul, smul_eq_mul, IsUnit.unit_spec, map_mul, map_pow]
  ring

/-- **A regular `1`-form on a curve, invariant under a group with rational quotient, is
zero.** `M` finite over `k⟮l⟯`, `l` transcendental over `k`; every `h : H` acts on `M` over `k`,
fixes `l`, and the invariants lie in `k⟮l⟯`. A form `α` of `Ω[M⁄k]` regular at every discrete
valuation ring of `M` over `k` and fixed by the action of every `h` on forms is `0`. -/
theorem eq_zero_of_invariant_regular {l : M} (hl : Transcendental k l)
    [FiniteDimensional k⟮l⟯ M] {H : Type*} [Monoid H] [MulSemiringAction H M]
    (hfix : ∀ x : M, (∀ h : H, h • x = x) → x ∈ k⟮l⟯) (hHl : ∀ h : H, h • l = l)
    (α : Ω[M⁄k])
    (hH : ∀ h : H, ∃ T : Ω[M⁄k] →+ Ω[M⁄k],
      (∀ (a : M) (ω : Ω[M⁄k]), T (a • ω) = (h • a) • T ω) ∧
      (∀ x : M, T (D k M x) = D k M (h • x)) ∧ T α = α)
    (hreg : RegularAtDVR α) : α = 0 := by
  have : Algebra.IsAlgebraic k⟮l⟯ M := Algebra.IsAlgebraic.of_finite _ _
  obtain ⟨b, hb0⟩ := exists_basis_D hl
  have hα : α = b.coord 0 α • b 0 := by
    conv_lhs => rw [← b.sum_repr α]
    simp
  have hcoord : ∀ c : M, b.coord 0 (c • b 0) = c := fun c ↦ by simp
  suffices hf : b.coord 0 α = 0 by rw [hα, hf, zero_smul]
  refine eq_zero_of_tamePoleAt hl ?_ ?_ ?_
  · refine hfix _ fun h ↦ ?_
    obtain ⟨T, hT, hTD, hTα⟩ := hH h
    have h1 : T α = (h • b.coord 0 α) • b 0 := by
      rw [hα, hT, hb0, hTD, hHl, ← hb0]
      congr 2
      rw [← hα]
    have h2 := congrArg (b.coord 0) (h1.symm.trans hTα)
    rwa [hcoord, ← hcoord (b.coord 0 α), ← hα] at h2
  · intro c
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
    have key := tamePoleAt_coord b hreg _ ht
    have hδ : b.coord 0 (D k M (l - algebraMap k M c)) = 1 := by
      rw [map_sub, (D k M).map_algebraMap, sub_zero, ← hb0]
      simp
    rwa [hδ] at key
  · have hadj : k⟮l⁻¹⟯ = k⟮l⟯ := by
      refine le_antisymm (adjoin_simple_le_iff.mpr (inv_mem (mem_adjoin_simple_self k l)))
        (adjoin_simple_le_iff.mpr ?_)
      have h := inv_mem (mem_adjoin_simple_self k l⁻¹)
      rwa [inv_inv] at h
    have : FiniteDimensional k⟮l⁻¹⟯ M := by rw [hadj]; infer_instance
    have ht : Transcendental k l⁻¹ := fun h ↦ hl (by simpa using h.inv)
    have key := tamePoleAt_coord b hreg _ ht
    have hδ : b.coord 0 (D k M l⁻¹) = -(l⁻¹) ^ 2 := by
      rw [Derivation.leibniz_inv, ← hb0]
      simp
    rwa [hδ] at key

end OneForm

section Pullback

/-- Functoriality of differentials along a `k'`-algebra map, as an additive map semilinear over
it. -/
theorem exists_map_algHom {k' A B : Type*} [CommRing k'] [CommRing A] [CommRing B] [Algebra k' A]
    [Algebra k' B] (φ : A →ₐ[k'] B) :
    ∃ T : Ω[A⁄k'] →+ Ω[B⁄k'], (∀ (a : A) (ω : Ω[A⁄k']), T (a • ω) = φ a • T ω) ∧
      ∀ x : A, T (D k' A x) = D k' B (φ x) := by
  let alg : Algebra A B := φ.toRingHom.toAlgebra
  have ht : @IsScalarTower k' A B _ alg.toSMul _ :=
    @IsScalarTower.of_algebraMap_eq k' A B _ _ _ _ alg _ fun c ↦ (φ.commutes c).symm
  exact @exists_addMonoidHom_map k' A B _ _ _ _ _ alg ht

variable {k K P : Type*} {M : Type u} [Field k] [Field K] [Field M] [Algebra k K] [Algebra k M]
  [CharZero k] [IsAlgClosed k]

/-- **The pull-back of an invariant regular frame to a curve with a rational quotient.**

`K` is a field over `k` (the function field of a variety), `O x ⊆ K` (`x : P`) its local rings,
`γ : P` a point with a `k`-algebra map `j : O γ → M` to a field `M`, finite over `k⟮l⟯` with
`l` transcendental, on which a monoid `H` acts over `k` fixing `l` with invariants in `k⟮l⟯`.
Suppose a finite family `b` of forms of `Ω[K⁄k]`

* is regular at every point (`hreg`) and generates the differentials of `O γ` (`hgen`);
* is fixed by the action on forms of a ring endomorphism `σ` of `K` corresponding to `h` under
  `j`, for every `h : H` (`hequiv`);

that `Ω[O γ⁄k] → Ω[K⁄k]` is injective (`hinj`) and that every valuation ring of `M` over `k`
has a centre (`hcentre`). Then `j` is constant: its image lies in `k`. The pull-backs of the
forms `b i` to `M` are regular and invariant, hence zero (`eq_zero_of_invariant_regular`), and
`d (j s)` is a combination of them. -/
theorem map_mem_range_of_invariant_frame (O : P → Subalgebra k K) (γ : P) (j : O γ →ₐ[k] M)
    {l : M} (hl : Transcendental k l) [FiniteDimensional k⟮l⟯ M]
    {H : Type*} [Monoid H] [MulSemiringAction H M] [SMulCommClass H k M]
    (hfix : ∀ x : M, (∀ h : H, h • x = x) → x ∈ k⟮l⟯) (hHl : ∀ h : H, h • l = l)
    {n : Type*} [Finite n] (b : n → Ω[K⁄k])
    (hreg : ∀ (x : P) (i : n), b i ∈ LinearMap.range (KaehlerDifferential.map k k (O x) K))
    (hgen : ∀ s : O γ, D k K (s : K) ∈ Submodule.span (O γ) (Set.range b))
    (hinj : Function.Injective (KaehlerDifferential.map k k (O γ) K))
    (hequiv : ∀ h : H, ∃ (σ : K →+* K) (T : Ω[K⁄k] →+ Ω[K⁄k]),
      (∀ c : k, σ (algebraMap k K c) = algebraMap k K c) ∧ IsPush σ T ∧
      (∀ i, T (b i) = b i) ∧ ∀ a : O γ, ∃ a' : O γ, (a' : K) = σ a ∧ j a' = h • j a)
    (hcentre : ∀ R : ValuationSubring M, (∀ c : k, algebraMap k M c ∈ R) →
      ∃ (x : P) (hx : O x ≤ O γ), ∀ (a : K) (ha : a ∈ O x), j ⟨a, hx ha⟩ ∈ R) :
    ∀ a : O γ, j a ∈ (algebraMap k M).range := by
  classical
  have := Fintype.ofFinite n
  have : Algebra.IsAlgebraic k⟮l⟯ M := Algebra.IsAlgebraic.of_finite _ _
  let : Algebra (O γ) M := j.toRingHom.toAlgebra
  have : IsScalarTower k (O γ) M := IsScalarTower.of_algebraMap_eq fun c ↦ (j.commutes c).symm
  have halgj : ∀ a : O γ, algebraMap (O γ) M a = j a := fun _ ↦ rfl
  let ι := KaehlerDifferential.map k k (O γ) K
  let pb := KaehlerDifferential.map k k (O γ) M
  have hpbs : ∀ (a : O γ) (ω : Ω[O γ⁄k]), pb (a • ω) = j a • pb ω := fun a ω ↦ by
    rw [map_smul, ← halgj, algebraMap_smul]
  have hιs : ∀ (a : O γ) (ω : Ω[O γ⁄k]), ι (a • ω) = (a : K) • ι ω := fun a ω ↦ by
    rw [map_smul]; rfl
  choose ξ hξ using fun i ↦ hreg γ i
  -- `d (j s)` is a combination of the pull-backs `pb (ξ i)` of the forms
  have hds : ∀ s : O γ, ∃ a : n → O γ, D k M (j s) = ∑ i, j (a i) • pb (ξ i) := by
    intro s
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun (O γ)).mp (hgen s)
    refine ⟨a, ?_⟩
    have h1 : D k (O γ) s = ∑ i, a i • ξ i := hinj (by
      change ι _ = ι _
      rw [map_sum, KaehlerDifferential.map_D]
      refine ha.symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      change a i • b i = KaehlerDifferential.map k k (O γ) K (a i • ξ i)
      rw [map_smul, hξ i])
    have h2 := congrArg pb h1
    rw [KaehlerDifferential.map_D, map_sum] at h2
    rw [← halgj, h2]
    exact Finset.sum_congr rfl fun i _ ↦ hpbs (a i) (ξ i)
  -- the pull-backs vanish
  have hβ0 : ∀ i, pb (ξ i) = 0 := by
    intro i
    refine eq_zero_of_invariant_regular hl hfix hHl _ (fun h ↦ ?_) ?_
    · -- invariance
      obtain ⟨σ, T, hσk, hT, hTb, hσO⟩ := hequiv h
      have hmem : ∀ a : O γ, σ a ∈ O γ := fun a ↦ by
        obtain ⟨a', h1, -⟩ := hσO a
        exact h1 ▸ a'.2
      let σ' : O γ →ₐ[k] O γ :=
        { toFun := fun a ↦ ⟨σ a, hmem a⟩
          map_one' := Subtype.ext (by simp)
          map_mul' := fun a b ↦ Subtype.ext (by simp)
          map_zero' := Subtype.ext (by simp)
          map_add' := fun a b ↦ Subtype.ext (by simp)
          commutes' := fun c ↦ Subtype.ext (by simpa using hσk c) }
      have hσ' : ∀ a : O γ, ((σ' a : O γ) : K) = σ a := fun _ ↦ rfl
      have hσ'j : ∀ a, j (σ' a) = h • j a := fun a ↦ by
        obtain ⟨a', h1, h2⟩ := hσO a
        have : a' = σ' a := Subtype.ext h1
        rw [← this, h2]
      obtain ⟨S, hS, hSD⟩ := exists_map_algHom σ'
      obtain ⟨T', hT', hTD'⟩ := exists_pushforward (MulSemiringAction.toAlgHom k M h)
      have c1 : ∀ ω, ι (S ω) = T (ι ω) := by
        intro ω
        induction ω using InvariantForms.kaehler_induction with
        | hD a =>
          rw [hSD, KaehlerDifferential.map_D, KaehlerDifferential.map_D, hT.d]
          rfl
        | hadd x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
        | hsmul a x hx => rw [hS, hιs, hιs, hx, hσ', hT.smul]
      have c2 : ∀ ω, pb (S ω) = T' (pb ω) := by
        intro ω
        induction ω using InvariantForms.kaehler_induction with
        | hD a =>
          rw [hSD, KaehlerDifferential.map_D, KaehlerDifferential.map_D, hTD', halgj, halgj, hσ'j]
          rfl
        | hadd x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
        | hsmul a x hx => rw [hS, hpbs, hpbs, hx, hT', hσ'j]; rfl
      have hSξ : S (ξ i) = ξ i := hinj (by
        change ι _ = ι _
        rw [c1]
        rw [hξ, hTb])
      exact ⟨T', fun a ω ↦ hT' a ω, fun x ↦ hTD' x, by rw [← c2, hSξ]⟩
    · -- regularity at the centres
      intro R _ _ _ _ _ _ _
      let V : ValuationSubring M :=
        { (algebraMap R M).range with
          mem_or_inv_mem' := fun x ↦ by
            rcases ValuationRing.isInteger_or_isInteger R x with ⟨r, hr⟩ | ⟨r, hr⟩
            · exact Or.inl ⟨r, hr⟩
            · exact Or.inr ⟨r, hr⟩ }
      obtain ⟨x, hx, hxj⟩ := hcentre V fun c ↦
        ⟨algebraMap k R c, (IsScalarTower.algebraMap_apply k R M c).symm⟩
      obtain ⟨ζ, hζ⟩ := hreg x i
      obtain ⟨E, hE, hED⟩ := exists_map_algHom (Subalgebra.inclusion hx)
      have c3 : ∀ ω, ι (E ω) = KaehlerDifferential.map k k (O x) K ω := by
        intro ω
        induction ω using InvariantForms.kaehler_induction with
        | hD a =>
          rw [hED, KaehlerDifferential.map_D, KaehlerDifferential.map_D]
          rfl
        | hadd x y hx hy => rw [map_add, map_add, map_add, hx, hy]
        | hsmul a ω hω =>
          rw [hE, hιs, hω, map_smul]
          rfl
      have hEζ : E ζ = ξ i := hinj (by
        change ι _ = ι _
        rw [c3, hζ, hξ])
      have c4 : ∀ ω, pb (E ω) ∈ LinearMap.range (KaehlerDifferential.map k k R M) := by
        intro ω
        induction ω using InvariantForms.kaehler_induction with
        | hD a =>
          obtain ⟨r, hr⟩ := hxj a a.2
          refine ⟨D k R r, ?_⟩
          rw [hED, KaehlerDifferential.map_D, KaehlerDifferential.map_D, halgj]
          exact congrArg (D k M) hr
        | hadd x y hx hy => rw [map_add, map_add]; exact add_mem hx hy
        | hsmul a ω hω =>
          obtain ⟨r, hr⟩ := hxj a a.2
          rw [hE, hpbs]
          have : j (Subalgebra.inclusion hx a) = algebraMap R M r := hr.symm
          rw [this, algebraMap_smul]
          exact Submodule.smul_mem _ _ hω
      rw [← hEζ]
      exact c4 ζ
  intro s
  obtain ⟨a, ha⟩ := hds s
  simp only [hβ0, smul_zero, Finset.sum_const_zero] at ha
  have hs := isAlgebraic_of_D_eq_zero hl ha
  exact minpoly.mem_range_of_degree_eq_one _ _
    (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hs.isIntegral))

end Pullback

section Transfer

variable {k A B K : Type*} [CommRing k] [CommRing A] [CommRing B] [CommRing K] [Algebra k A]
  [Algebra k B] [Algebra k K] [Algebra A K] [Algebra B K] [IsScalarTower k A K]
  [IsScalarTower k B K]

/-- Differentials along an isomorphism of algebras over `K`: the map `Ω[A⁄k] → Ω[B⁄k]`
induced by `e : A ≃ B` commutes with the maps to `Ω[K⁄k]` and is onto. -/
theorem exists_map_algEquiv (e : A ≃ₐ[k] B)
    (he : ∀ a, algebraMap B K (e a) = algebraMap A K a) :
    ∃ E : Ω[A⁄k] →+ Ω[B⁄k], Function.Surjective E ∧ ∀ ξ,
      KaehlerDifferential.map k k B K (E ξ) = KaehlerDifferential.map k k A K ξ := by
  obtain ⟨E, hE, hED⟩ := exists_map_algHom e.toAlgHom
  refine ⟨E, fun ω ↦ ?_, fun ξ ↦ ?_⟩
  · induction ω using InvariantForms.kaehler_induction with
    | hD b => exact ⟨D k A (e.symm b), by rw [hED]; simp⟩
    | hadd x y hx hy =>
      obtain ⟨ξ, rfl⟩ := hx
      obtain ⟨η, rfl⟩ := hy
      exact ⟨ξ + η, map_add E ξ η⟩
    | hsmul b x hx =>
      obtain ⟨ξ, rfl⟩ := hx
      exact ⟨e.symm b • ξ, by rw [hE]; simp⟩
  · induction ξ using InvariantForms.kaehler_induction with
    | hD a => rw [hED, KaehlerDifferential.map_D, KaehlerDifferential.map_D]; simp [he]
    | hadd x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | hsmul a x hx =>
      rw [hE, map_smul, map_smul, hx, ← algebraMap_smul K (e.toAlgHom a),
        ← algebraMap_smul K a]
      simp [he]

/-- Injectivity of `Ω[A⁄k] → Ω[K⁄k]` passes along an isomorphism of algebras over `K`. -/
theorem injective_map_of_algEquiv (e : A ≃ₐ[k] B)
    (he : ∀ a, algebraMap B K (e a) = algebraMap A K a)
    (h : Function.Injective (KaehlerDifferential.map k k A K)) :
    Function.Injective (KaehlerDifferential.map k k B K) := by
  obtain ⟨E, hEs, hE⟩ := exists_map_algEquiv e he
  intro ω ω' hω
  obtain ⟨ξ, rfl⟩ := hEs ω
  obtain ⟨ξ', rfl⟩ := hEs ω'
  rw [hE, hE] at hω
  rw [h hω]

/-- The range of `Ω[A⁄k] → Ω[K⁄k]` is contained in that of `Ω[B⁄k] → Ω[K⁄k]` for an
isomorphism of algebras over `K`. -/
theorem range_map_le_of_algEquiv (e : A ≃ₐ[k] B)
    (he : ∀ a, algebraMap B K (e a) = algebraMap A K a) {ω : Ω[K⁄k]}
    (hω : ω ∈ LinearMap.range (KaehlerDifferential.map k k A K)) :
    ω ∈ LinearMap.range (KaehlerDifferential.map k k B K) := by
  obtain ⟨E, -, hE⟩ := exists_map_algEquiv e he
  obtain ⟨ξ, rfl⟩ := hω
  exact ⟨E ξ, hE ξ⟩

end Transfer

section Span

/-- A span over `A` is contained in the span over `B` when the image of `A` in `K` is contained
in that of `B`. -/
theorem span_le_of_range_le {A B K V : Type*} [CommRing A] [CommRing B] [Field K]
    [Algebra A K] [Algebra B K] [AddCommGroup V] [Module K V] [Module A V] [Module B V]
    [IsScalarTower A K V] [IsScalarTower B K V]
    (h : ∀ a : A, ∃ b : B, algebraMap B K b = algebraMap A K a) {T : Set V} {v : V}
    (hv : v ∈ Submodule.span A T) : v ∈ Submodule.span B T := by
  induction hv using Submodule.span_induction with
  | mem v hv => exact Submodule.subset_span hv
  | zero => exact Submodule.zero_mem _
  | add v w _ _ hv hw => exact Submodule.add_mem _ hv hw
  | smul a v _ hv =>
    obtain ⟨b, hb⟩ := h a
    rw [← algebraMap_smul K a v, ← hb, algebraMap_smul]
    exact Submodule.smul_mem _ _ hv

end Span

section StalkDifferentials

open AlgebraicGeometry CategoryTheory TopologicalSpace InvariantForms
open Stacks.AlgebraicGeometry.AffineDifferentials Stacks.AlgebraicGeometry.AffineDifferentialsIso

variable (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]

/-- **The differentials of a local ring of an abelian surface embed in the rational
differentials**: `Ω[𝒪_{X,x}⁄ℂ] → Ω[K⁄ℂ]` is injective. On an affine open `U ∋ x`,
`Ω[Γ(X, U)⁄ℂ] = Γ(U, Ω_{X/ℂ})` is free (Stacks 01UT, 047I), so is its localization
`Ω[𝒪_{X,x}⁄ℂ]`, and a free module over a domain embeds in its localization at the nonzero
elements. -/
theorem injective_map_stalk (hdim : topologicalKrullDim X.left = 2) (x : X.left) :
    letI := functionFieldAlgebra X
    letI := stalkAlgebra X x
    haveI := isScalarTower_stalk X x
    Function.Injective
      (KaehlerDifferential.map ℂ ℂ (X.left.presheaf.stalk x) X.left.functionField) := by
  let := functionFieldAlgebra X
  let := stalkAlgebra X x
  have := isScalarTower_stalk X x
  obtain ⟨I, ⟨e⟩⟩ := @GroupSchemeDifferentials.exists_free_iso_relativeDifferentials_of_field ℂ _
    X.left X.hom ‹GrpObj X›
  obtain ⟨_, hc⟩ := card_differentials_index X hdim I e
  let e' : (str X).relativeDifferentials ≅
      SheafOfModules.free (R := X.left.ringCatSheaf) (ULift.{0} (Fin 2)) :=
    e ≪≫ Stacks.SheafOfModules.freeIsoOfEquiv
      ((Fintype.equivFinOfCardEq hc).trans Equiv.ulift.symm)
  obtain ⟨U, hU, hxU, -⟩ := Opens.isBasis_iff_nbhd.mp X.left.isBasis_affineOpens
    (show x ∈ (⊤ : X.left.Opens) from trivial)
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  let : Algebra Γ(Spec (.of ℂ), ⊤) Γ(X.left, U) :=
    Stacks.Smooth.algebraAppLE (str X) (le_pre (str X) U)
  have := isIso_kaehlerToSections (str X) hU (le_pre (str X) U) (isAffineOpen_top _)
  let κ : Module.Basis (Fin 2) Γ(X.left, U) Ω[Γ(X.left, U)⁄Γ(Spec (.of ℂ), ⊤)] :=
    (secBasis (str X) e' U).map
      (asIso (kaehlerToSections (str X) ⊤ U (le_pre (str X) U))).toLinearEquiv.symm
  let : Algebra Γ(X.left, U) (X.left.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk X.left.presheaf ⟨x, hxU⟩
  have hloc := hU.isLocalization_stalk ⟨x, hxU⟩
  let : Algebra Γ(Spec (.of ℂ), ⊤) (X.left.presheaf.stalk x) :=
    ((str X).appTop ≫ X.left.presheaf.germ ⊤ x trivial).hom.toAlgebra
  have : IsScalarTower Γ(Spec (.of ℂ), ⊤) Γ(X.left, U) (X.left.presheaf.stalk x) := by
    refine IsScalarTower.of_algebraMap_eq' ?_
    change ((str X).appTop ≫ X.left.presheaf.germ ⊤ x trivial).hom =
      ((str X).appLE ⊤ U (le_pre (str X) U) ≫ X.left.presheaf.germ U x hxU).hom
    congr 1
    rw [Scheme.Hom.appLE, Category.assoc]
    congr 1
    exact (TopCat.Presheaf.germ_res _ _ _ _).symm
  let κO : Module.Basis (Fin 2) (X.left.presheaf.stalk x)
      Ω[X.left.presheaf.stalk x⁄Γ(Spec (.of ℂ), ⊤)] :=
    κ.ofIsLocalizedModule (X.left.presheaf.stalk x)
      (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
      (KaehlerDifferential.map Γ(Spec (.of ℂ), ⊤) Γ(Spec (.of ℂ), ⊤) Γ(X.left, U)
        (X.left.presheaf.stalk x))
  let : Algebra Γ(Spec (.of ℂ), ⊤) ℂ := (Scheme.ΓSpecIso (.of ℂ)).hom.hom.toAlgebra
  let : Algebra ℂ Γ(Spec (.of ℂ), ⊤) := (Scheme.ΓSpecIso (.of ℂ)).inv.hom.toAlgebra
  have : IsScalarTower Γ(Spec (.of ℂ), ⊤) ℂ (X.left.presheaf.stalk x) :=
    .of_algebraMap_eq' (by
      change (X.hom.appTop ≫ X.left.presheaf.germ ⊤ x trivial).hom =
        ((Scheme.ΓSpecIso (.of ℂ)).hom ≫ (Scheme.ΓSpecIso (.of ℂ)).inv ≫ X.hom.appTop ≫
          X.left.presheaf.germ ⊤ x trivial).hom
      rw [Iso.hom_inv_id_assoc])
  have : IsScalarTower ℂ Γ(Spec (.of ℂ), ⊤) (X.left.presheaf.stalk x) := .of_algebraMap_eq' rfl
  let eΩ : Ω[X.left.presheaf.stalk x⁄Γ(Spec (.of ℂ), ⊤)] ≃ₗ[X.left.presheaf.stalk x]
      Ω[X.left.presheaf.stalk x⁄ℂ] :=
    LinearEquiv.ofBijective
      (KaehlerDifferential.map Γ(Spec (.of ℂ), ⊤) ℂ (X.left.presheaf.stalk x)
        (X.left.presheaf.stalk x)) map_bijective
  have : Module.IsTorsionFree (X.left.presheaf.stalk x) Ω[X.left.presheaf.stalk x⁄ℂ] :=
    (κO.map eΩ).isTorsionFree
  refine (injective_iff_map_eq_zero _).mpr fun ω hω ↦ ?_
  obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_zero_iff
    (nonZeroDivisors (X.left.presheaf.stalk x))
    (KaehlerDifferential.map ℂ ℂ (X.left.presheaf.stalk x) X.left.functionField)).mp hω
  rw [Submonoid.smul_def, smul_eq_zero] at hc
  exact hc.resolve_left (nonZeroDivisors.coe_ne_zero c)

end StalkDifferentials

section Vertical

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory TopologicalSpace
open PencilFamily DegreeGMinusOne IncidenceScheme IncidenceAction IncidenceRational
open scoped CategoryTheory.MonObj

section LocalRing

variable (X : Over (Spec (.of ℂ))) [IsIntegral X.left]

/-- The stalk of `X` at `x` is isomorphic to its image `localRing X x` in the function field. -/
noncomputable def stalkEquiv (x : X.left) :
    letI := stalkAlgebra X x
    X.left.presheaf.stalk x ≃ₐ[ℂ] localRing X x :=
  letI := functionFieldAlgebra X
  letI := stalkAlgebra X x
  haveI := isScalarTower_stalk X x
  AlgEquiv.ofInjective (IsScalarTower.toAlgHom ℂ (X.left.presheaf.stalk x) X.left.functionField)
    (IsFractionRing.injective (X.left.presheaf.stalk x) X.left.functionField)

/-- `stalkEquiv` is the map to the function field. -/
theorem stalkEquiv_apply (x : X.left) (s : X.left.presheaf.stalk x) :
    letI := functionFieldAlgebra X
    ((stalkEquiv X x s : localRing X x) : X.left.functionField) =
      algebraMap (X.left.presheaf.stalk x) X.left.functionField s := rfl

end LocalRing

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]

/-- **A curve with a rational quotient by translations is vertical.** Let `Z₀ ⊂ X × 𝔸¹` be an
integral closed subset dominating `𝔸¹` with finite fibres, `K` a subgroup of `X(ℂ)`, and suppose
that the image `H` in `Aut Z₀` of the stabiliser of `Z₀` in the translations by `K`
(`actGroup (transFam X K) Z₀`) makes `Z₀` a rational quotient: `ℂ(Z₀)^H = ℂ(l)`. Then all the
`ℂ`-points of `Z₀` have the same projection to `X`: `Z₀ ⊆ {a} × 𝔸¹`.

Proof by forms. The two regular `1`-forms of `X` are fixed by translations
(`IsRegularFrame.push_transAut`); their pull-backs to `ℂ(Z₀)` are fixed by `H` and regular at
every place (centres, `hasCentres`), so they are zero (`eq_zero_of_invariant_regular`: a regular
`1`-form on `ℙ¹` vanishes). As the two forms generate the differentials of `𝒪_{X,γ}` and
`Ω[𝒪_{X,γ}⁄ℂ]` embeds in `Ω[K⁄ℂ]` (`injective_map_stalk`), every function of `𝒪_{X,γ}` is
constant on `Z₀` (`map_mem_range_of_invariant_frame`), against `notContracted`. -/
theorem isVertical_of_rationalQuotient_translations (hdim : topologicalKrullDim X.left = 2)
    (K : Subgroup (𝟙_ (Over (Spec (.of ℂ))) ⟶ X)) (Z₀ : Closeds (fam X))
    [IsIntegral (redSub Z₀)] [IsDominant (redA Z₀)] (hfin : ∀ l : ℂ, {a | PtIn X Z₀ a l}.Finite)
    (hrat : IsRationalQuotient (redA Z₀) (actGroup (transFam X K) Z₀))
    {a a' : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X} {l l' : ℂ} (ha : PtIn X Z₀ a l)
    (ha' : PtIn X Z₀ a' l') : a = a' := by
  by_contra hne
  obtain ⟨s₀, hs₀⟩ := notContracted X Z₀ ⟨a, a', l, l', ha, ha', hne⟩
  obtain ⟨hH, -, htr, hfixeq, -, -⟩ := hrat
  let := functionFieldAlgebra X
  let := ffAlgebra (redA Z₀)
  let := ffAction (actGroup (transFam X K) Z₀).subtype
  have := smulCommClass_ffAction (redA Z₀) _ hH
  have hfd : FiniteDimensional (IntermediateField.adjoin ℂ {coordOf (redA Z₀)})
      (redSub Z₀).functionField :=
    finiteDimensional_adjoin_coordOf (redA Z₀) (finite_functionField Z₀ hfin)
  -- the local rings of `X` as subalgebras of `K`, and the restriction `j` to `Z₀`
  let eX := stalkEquiv X
  have heX := stalkEquiv_apply X
  obtain ⟨b, hb⟩ := exists_regular_basis X hdim
  have hb' : IsRegularFrame X b := hb
  let x₀ := genPt X Z₀
  let := stalkAlgebra X x₀
  have := isScalarTower_stalk X x₀
  let e := eX x₀
  let jst : X.left.presheaf.stalk x₀ →ₐ[ℂ] (redSub Z₀).functionField :=
    { stalkToFF X Z₀ with commutes' := stalkToFF_algebraMap X Z₀ }
  let j : localRing X x₀ →ₐ[ℂ] (redSub Z₀).functionField := jst.comp e.symm.toAlgHom
  have hj : ∀ s, j (e s) = stalkToFF X Z₀ s := fun s ↦
    congrArg (stalkToFF X Z₀) (e.symm_apply_apply s)
  have hj' : ∀ a : localRing X x₀, j a = stalkToFF X Z₀ (e.symm a) := fun _ ↦ rfl
  have key := map_mem_range_of_invariant_frame (localRing X) x₀ j htr
    (H := actGroup (transFam X K) Z₀)
    (fun x hx ↦ by
      have h1 : x ∈ (FixedPoints.intermediateField (actGroup (transFam X K) Z₀) :
          IntermediateField ℂ (redSub Z₀).functionField) := hx
      rwa [hfixeq] at h1)
    (smul_coordOf (redA Z₀) _ hH) b
    (fun x i ↦ by
      let := stalkAlgebra X x
      have := isScalarTower_stalk X x
      refine range_map_le_of_algEquiv (eX x) (heX x) ?_
      rw [InvariantForms.range_map_eq_span, ← hb x]
      exact Submodule.subset_span ⟨i, rfl⟩)
    (fun s ↦ by
      refine span_le_of_range_le (A := X.left.presheaf.stalk x₀)
        (fun t ↦ ⟨e t, heX x₀ t⟩) ?_
      rw [hb x₀]
      refine Submodule.subset_span ⟨e.symm s, ?_⟩
      change D ℂ X.left.functionField
        (algebraMap (X.left.presheaf.stalk x₀) X.left.functionField (e.symm s)) = _
      rw [← heX x₀]
      change D ℂ X.left.functionField ((e (e.symm s) : localRing X x₀) : X.left.functionField) = _
      rw [e.apply_symm_apply])
    (injective_map_of_algEquiv e (heX x₀) (injective_map_stalk X hdim x₀))
    (fun h ↦ by
      obtain ⟨h, g, rfl⟩ := h
      let k : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X := ((g⁻¹ : stab (transFam X K) Z₀) : K)
      have e1 := resAut_ι (transFam X K) Z₀ g⁻¹
      have e2 : (resAut (transFam X K) Z₀ g⁻¹).asIso.hom =
          (resAut (transFam X K) Z₀ g).asIso.inv := by
        rw [map_inv]
        rfl
      have e3 : (transFam X K (g⁻¹ : stab (transFam X K) Z₀)).asIso.hom =
          famMap X (transAut X k).asIso.hom := rfl
      have hcomm : (resAut (transFam X K) Z₀ g).asIso.inv ≫ toX X Z₀ =
          toX X Z₀ ≫ (transAut X k).asIso.hom.left := by
        rw [← e2, ← Category.assoc, e1, e3, Category.assoc, famMap_famX, Category.assoc]
      obtain ⟨T, hT⟩ := IsPush.exists (autFF X (transAut X k)) (autFF_algebraMap X _)
      refine ⟨autFF X (transAut X k), T, autFF_algebraMap X _, hT,
        fun i ↦ hb'.push_transAut k hT i, fun a ↦ ?_⟩
      obtain ⟨s', hs1, hs2⟩ :=
        exists_stalk_of_comm Z₀ _ (transAut X k).asIso.hom.left hcomm (e.symm a)
      refine ⟨e s', ?_, ?_⟩
      · rw [heX x₀, hs1, ← heX x₀, e.apply_symm_apply]
        rfl
      · rw [hj, hs2]
        rfl)
    (fun R hR ↦ by
      have h1 : toX X Z₀ ≫ X.hom = redA Z₀ ≫ aff1Str := by rw [redA_str, Category.assoc]
      obtain ⟨x, hx, hxs⟩ := hasCentres X (redSub Z₀) (toX X Z₀) R fun c ↦ by
        rw [h1]; exact hR c
      refine ⟨x, ?_, ?_⟩
      · rintro _ ⟨s, rfl⟩
        exact ⟨(X.left.presheaf.stalkSpecializes hx).hom s,
          Rigidity.algebraMap_stalkSpecializes hx s⟩
      · rintro _ ⟨s, rfl⟩
        have h2 : ∀ hm, j ⟨algebraMap (X.left.presheaf.stalk x) X.left.functionField s, hm⟩ =
            stalkToFF X Z₀ ((X.left.presheaf.stalkSpecializes hx).hom s) := fun hm ↦ by
          rw [← hj]
          refine congrArg j (Subtype.ext ?_)
          rw [heX x₀]
          exact (Rigidity.algebraMap_stalkSpecializes hx s).symm
        exact Eq.mpr (congrArg (· ∈ R) (h2 _)) (hxs s))
  obtain ⟨c, hc⟩ := key (e s₀)
  exact hs₀ c ((hj s₀).symm.trans hc.symm)

end Vertical

end AbelianPetri.Rank
