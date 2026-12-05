/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Spectrum.Maximal.Basic
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# The degree of a function field is at most the cardinality of a general fibre

Let `k` be an algebraically closed field of characteristic `0`, and `A` a domain of finite type
over `k[X]` (think: the coordinate ring of an affine integral curve with a dominant map `t` to
the affine line, `X ↦ t`). Let `K` be the fraction field of `k[X]` and `L` that of `A`, with
`L` a `K`-algebra compatibly. The fibre over `c : k` is the set of maximal ideals of `A`
containing `t - c`.

## What is proved

* `exists_finset_finrank_le_encard_fibre` — there is a finite set `T ⊆ k` such that for every
  `c ∉ T` the fibre over `c` has at least `[L : K]` points.
* `finrank_le_of_infinite_fibres` — hence, if the fibres over infinitely many `c` have at most
  `N` points, then `[L : K] ≤ N`.
* `exists_finset_finrank_le_encard_fibre_of_aeval`, `finrank_le_of_infinite_fibres_of_aeval` —
  the same for a `k`-algebra `A` of finite type and an element `t : A`, the `k[X]`-structure
  being `X ↦ t`; the fibre is `{m | t - c ∈ m}`.

No finiteness of `L / K` is assumed: `Module.finrank K L` is `0` when `L / K` is infinite and
the statements are then empty. Injectivity of `k[X] → A` (transcendence of `t`) is not a
hypothesis either: it follows from the compatibility of the two maps into `L`.

The ingredients, each stated on its own:

* `exists_bezout_of_separable_map`, `separable_map_of_bezout` — a polynomial over a domain that
  is separable over the fraction field stays separable under every specialisation outside the
  zero set of one nonzero element;
* `exists_forall_maximal_comap_eq` — generic lying over: for an injective algebraic extension
  `B → A` of finite type, with `B` a domain, all maximal ideals of `B` outside the zero set of
  one nonzero `b : B` are contractions of maximal ideals of `A`;
* `exists_ringHom_adjoin` — the points of `R[a]` over a point of `R`, for `a` integral over an
  integrally closed domain `R`, are the roots of the specialised minimal polynomial.

The proof takes a primitive element of `L / K` (characteristic `0`), rescales it into `A` and
to be integral over `k[X]`, and counts the roots of its specialised minimal polynomial; each
root is a point of `k[X][a]`, which lifts to `A` by generic lying over.

## What is not proved

* No scheme-level statement: nothing here identifies `A` with the sections of an affine open of
  an integral curve, `L` with its function field, or maximal ideals with closed points of a
  fibre of a morphism to the affine line.
* Only the inequality `[L : K] ≤` (cardinality of a general fibre); the equality for general
  `c` (generic étaleness and finiteness of `A` over `k[X]`) is not proved.
* Characteristic `0` is used through the primitive element theorem and separability; the
  separable case in positive characteristic is not stated.
-/

open Polynomial IntermediateField

namespace AbelianPetri.DegreeFibre

/-! ### Rescaling a primitive element -/

/-- Rescaling by a nonzero scalar of the base field does not change the simple extension it
generates. -/
theorem adjoin_simple_smul {K L : Type*} [Field K] [Field L] [Algebra K L] {c : K}
    (hc : c ≠ 0) (x : L) : K⟮c • x⟯ = K⟮x⟯ := by
  refine le_antisymm ?_ ?_ <;> rw [adjoin_simple_le_iff]
  · rw [Algebra.smul_def]
    exact mul_mem (IntermediateField.algebraMap_mem _ c) (mem_adjoin_simple_self K x)
  · have hmem : algebraMap K L c⁻¹ * (c • x) ∈ K⟮c • x⟯ :=
      mul_mem (IntermediateField.algebraMap_mem _ c⁻¹) (mem_adjoin_simple_self K (c • x))
    rwa [← Algebra.smul_def, smul_smul, inv_mul_cancel₀ hc, one_smul] at hmem

/-! ### Separability specialises -/

/-- A polynomial over a domain `R` that is separable over the fraction field satisfies a Bézout
identity with its derivative over `R`, up to a nonzero constant of `R`. -/
theorem exists_bezout_of_separable_map {R K : Type*} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] {P : R[X]}
    (hP : (P.map (algebraMap R K)).Separable) :
    ∃ r : R, r ≠ 0 ∧ ∃ u v : R[X], u * P + v * derivative P = C r := by
  obtain ⟨a, b, hab⟩ := hP
  obtain ⟨s, hs, hsa⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) a
  obtain ⟨t, ht, htb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) b
  refine ⟨s * t, mul_ne_zero (nonZeroDivisors.ne_zero hs) (nonZeroDivisors.ne_zero ht),
    C t * IsLocalization.integerNormalization (nonZeroDivisors R) a,
    C s * IsLocalization.integerNormalization (nonZeroDivisors R) b, ?_⟩
  apply Polynomial.map_injective (algebraMap R K) (IsFractionRing.injective R K)
  simp only [Polynomial.map_add, Polynomial.map_mul, map_C, ← derivative_map, hsa, htb,
    Algebra.smul_def, Polynomial.algebraMap_apply, map_mul]
  linear_combination (C (algebraMap R K s) * C (algebraMap R K t)) * hab

/-- A Bézout identity `u P + v P' = r` over `R` makes `P` separable under every ring
homomorphism to a field that does not kill `r`. -/
theorem separable_map_of_bezout {R k : Type*} [CommRing R] [Field k] (φ : R →+* k)
    {P u v : R[X]} {r : R} (h : u * P + v * derivative P = C r) (hr : φ r ≠ 0) :
    (P.map φ).Separable := by
  have h' := congrArg (Polynomial.map φ) h
  simp only [Polynomial.map_add, Polynomial.map_mul, map_C, ← derivative_map] at h'
  refine ⟨C (φ r)⁻¹ * u.map φ, C (φ r)⁻¹ * v.map φ, ?_⟩
  calc C (φ r)⁻¹ * u.map φ * P.map φ + C (φ r)⁻¹ * v.map φ * derivative (P.map φ)
      = C (φ r)⁻¹ * (u.map φ * P.map φ + v.map φ * derivative (P.map φ)) := by ring
    _ = 1 := by rw [h', ← C_mul, inv_mul_cancel₀ hr, C_1]

/-! ### Lifting maximal ideals along a generically integral extension -/

/-- If `A` is generated over `B` by elements `z` with `b • z` integral, every element of `A`
becomes integral after multiplication by a power of `b`. -/
theorem exists_isIntegral_pow_smul {B A : Type*} [CommRing B] [CommRing A] [Algebra B A]
    (s : Set A) (hs : Algebra.adjoin B s = ⊤) (b : B) (hb : ∀ z ∈ s, IsIntegral B (b • z))
    (x : A) : ∃ n : ℕ, IsIntegral B (b ^ n • x) := by
  have hx : x ∈ Algebra.adjoin B s := hs ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem z hz => exact ⟨1, by simpa using hb z hz⟩
  | algebraMap r => exact ⟨0, by simpa using isIntegral_algebraMap⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    refine ⟨n + m, ?_⟩
    have e : b ^ (n + m) • (x + y) = b ^ m • (b ^ n • x) + b ^ n • (b ^ m • y) := by
      rw [smul_add, smul_smul, smul_smul, pow_add, mul_comm]
    rw [e]
    exact (hn.smul _).add (hm.smul _)
  | mul x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    refine ⟨n + m, ?_⟩
    rw [pow_add, ← smul_mul_smul_comm]
    exact hn.mul hm

/-- **Generic lying over.** For an injective, algebraic extension `B → A` of finite type, with
`B` a domain, there is a nonzero `b : B` such that every maximal ideal of `B` not containing `b`
is the contraction of a maximal ideal of `A`. -/
theorem exists_forall_maximal_comap_eq {B A : Type*} [CommRing B] [IsDomain B] [CommRing A]
    [Algebra B A] [Algebra.FiniteType B A] [Algebra.IsAlgebraic B A]
    (hinj : Function.Injective (algebraMap B A)) :
    ∃ b : B, b ≠ 0 ∧ ∀ m : Ideal B, m.IsMaximal → b ∉ m →
      ∃ M : Ideal A, M.IsMaximal ∧ M.comap (algebraMap B A) = m := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := B) (A := A)
  obtain ⟨b, hb0, hb⟩ := Algebra.IsAlgebraic.exists_integral_multiples B s
  refine ⟨b, hb0, fun m hm hbm => ?_⟩
  have hpow := exists_isIntegral_pow_smul (s : Set A) hs b (fun z hz => hb z (by simpa using hz))
  have hker : RingHom.ker (algebraMap B (integralClosure B A)) ≤ m := by
    intro x hx
    have hx0 : algebraMap B A x = 0 := by
      rw [IsScalarTower.algebraMap_apply B (integralClosure B A) A, RingHom.mem_ker.1 hx, map_zero]
    rw [(injective_iff_map_eq_zero _).1 hinj x hx0]
    exact m.zero_mem
  obtain ⟨M₀, hM₀, hM₀m⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral m hker
  have key : ∀ x ∈ Ideal.map (algebraMap (integralClosure B A) A) M₀,
      ∃ n : ℕ, ∃ y ∈ M₀, (y : A) = b ^ n • x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨0, y, hy, by simp⟩
    | zero => exact ⟨0, 0, M₀.zero_mem, by simp⟩
    | add x x' _ _ hx hx' =>
      obtain ⟨n, y, hy, e⟩ := hx
      obtain ⟨n', y', hy', e'⟩ := hx'
      refine ⟨n + n', b ^ n' • y + b ^ n • y', M₀.add_mem (M₀.smul_of_tower_mem _ hy)
        (M₀.smul_of_tower_mem _ hy'), ?_⟩
      push_cast
      rw [e, e', smul_add, smul_smul, smul_smul, pow_add, mul_comm]
    | smul a x _ hx =>
      obtain ⟨n, y, hy, e⟩ := hx
      obtain ⟨j, hj⟩ := hpow a
      refine ⟨j + n, ⟨b ^ j • a, hj⟩ * y, M₀.mul_mem_left _ hy, ?_⟩
      push_cast
      rw [e, pow_add, smul_mul_smul_comm, smul_eq_mul]
  have hne : Ideal.map (algebraMap (integralClosure B A) A) M₀ ≠ ⊤ := by
    intro htop
    obtain ⟨n, y, hy, e⟩ := key 1 (htop ▸ Submodule.mem_top)
    have hy' : y = algebraMap B (integralClosure B A) (b ^ n) := by
      apply Subtype.ext
      rw [e, Algebra.smul_def, mul_one]
      rfl
    have hmem : b ^ n ∈ m := by
      rw [← hM₀m]
      exact Ideal.mem_comap.2 (hy' ▸ hy)
    exact hbm (hm.isPrime.mem_of_pow_mem n hmem)
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
  refine ⟨M, hM, (hm.eq_of_le (Ideal.comap_ne_top _ hM.ne_top) fun x hx => ?_).symm⟩
  have hx' : algebraMap B (integralClosure B A) x ∈ M₀ := by
    rw [← hM₀m] at hx
    exact hx
  exact hle (Ideal.mem_map_of_mem _ hx')

/-! ### Points of `R[a]` -/

/-- For `a` integral over an integrally closed domain `R`, a ring homomorphism `ψ : R → k` and a
root `y` of the image of the minimal polynomial of `a` define a ring homomorphism `R[a] → k`
extending `ψ` and sending `a` to `y`. -/
theorem exists_ringHom_adjoin {R A k : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [CommRing A] [IsDomain A] [Algebra R A] [FaithfulSMul R A] [Field k] {a : A}
    (ha : IsIntegral R a) (ψ : R →+* k) (y : k) (hy : ((minpoly R a).map ψ).IsRoot y) :
    ∃ φ : Algebra.adjoin R {a} →+* k, (∀ r, φ (algebraMap R _ r) = ψ r) ∧
      φ ⟨a, Algebra.self_mem_adjoin_singleton R a⟩ = y := by
  have h : (minpoly R a).eval₂ ψ y = 0 := by rwa [IsRoot.def, eval_map] at hy
  refine ⟨(AdjoinRoot.lift ψ y h).comp (minpoly.equivAdjoin ha).symm.toRingEquiv.toRingHom,
    fun r => ?_, ?_⟩
  · simp [AdjoinRoot.algebraMap_eq]
  · have e : (minpoly.equivAdjoin ha).symm ⟨a, Algebra.self_mem_adjoin_singleton R a⟩ =
        AdjoinRoot.mk (minpoly R a) X := by
      rw [AlgEquiv.symm_apply_eq]
      apply Subtype.ext
      simp
    simp [e]

/-! ### The main statement -/

section Main

variable {k : Type*} [Field k]

/-- The fibre over `c : k` of the maximal spectrum of a `k[X]`-algebra `A`: the maximal ideals
containing the image of `X - c`. -/
def fibre (A : Type*) [CommRing A] [Algebra k[X] A] (c : k) : Set (MaximalSpectrum A) :=
  {m | algebraMap k[X] A (X - C c) ∈ m.asIdeal}

variable [IsAlgClosed k] [CharZero k] {A : Type*} [CommRing A] [IsDomain A] [Algebra k[X] A]
  [Algebra.FiniteType k[X] A] (K L : Type*) [Field K] [Field L] [Algebra k[X] K]
  [IsFractionRing k[X] K] [Algebra A L] [IsFractionRing A L] [Algebra K L] [Algebra k[X] L]
  [IsScalarTower k[X] K L] [IsScalarTower k[X] A L]

/-- **Degree and general fibres.** For `A` a domain of finite type over `k[X]`, with `k`
algebraically closed of characteristic `0`, all fibres of the maximal spectrum of `A` over `k`
but finitely many have at least `[Frac A : k(X)]` points. -/
theorem exists_finset_finrank_le_encard_fibre :
    ∃ T : Finset k, ∀ c ∉ T, (Module.finrank K L : ℕ∞) ≤ (fibre A c).encard := by
  classical
  by_cases hfin : FiniteDimensional K L
  swap
  · exact ⟨∅, fun c _ => by simp [Module.finrank_of_not_finite hfin]⟩
  have hRA : Function.Injective (algebraMap k[X] A) := by
    have h : Function.Injective (algebraMap k[X] L) := by
      rw [IsScalarTower.algebraMap_eq k[X] K L]
      exact (algebraMap K L).injective.comp (IsFractionRing.injective k[X] K)
    rw [IsScalarTower.algebraMap_eq k[X] A L] at h
    exact Function.Injective.of_comp h
  have hAL := IsFractionRing.injective A L
  have : FaithfulSMul k[X] A := (faithfulSMul_iff_algebraMap_injective _ _).2 hRA
  have halg : Algebra.IsAlgebraic k[X] A := ⟨fun x => by
    have h1 : IsAlgebraic K (algebraMap A L x) := Algebra.IsAlgebraic.isAlgebraic _
    have h2 : IsAlgebraic k[X] (algebraMap A L x) :=
      (IsFractionRing.isAlgebraic_iff k[X] K L).2 h1
    exact (isAlgebraic_algebraMap_iff hAL).1 h2⟩
  have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective k[X] K)
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element K L
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := A) θ
  obtain ⟨r, hr0, y', hy'⟩ := (halg.isAlgebraic y).exists_nonzero_dvd hy
  obtain ⟨g, hg0, hg⟩ := (halg.isAlgebraic (y' * x)).exists_integral_multiple
  set a : A := g • (y' * x) with ha
  have hyL : algebraMap A L y ≠ 0 := by
    simpa using nonZeroDivisors.ne_zero hy
  have haL : algebraMap A L a =
      algebraMap k[X] K (g * r) • (algebraMap A L x / algebraMap A L y) := by
    rw [Algebra.smul_def (algebraMap k[X] K (g * r)), ← IsScalarTower.algebraMap_apply k[X] K L,
      map_mul, IsScalarTower.algebraMap_apply k[X] A L r, hy', ha, Algebra.smul_def, map_mul,
      map_mul, map_mul, ← IsScalarTower.algebraMap_apply k[X] A L]
    field_simp
  have hgr : algebraMap k[X] K (g * r) ≠ 0 := by
    simpa using mul_ne_zero hg0 hr0
  have hprim : K⟮algebraMap A L a⟯ = ⊤ := by
    rw [haL, adjoin_simple_smul hgr, hθ]
  have hαint : IsIntegral k[X] (algebraMap A L a) := hg.map (IsScalarTower.toAlgHom k[X] A L)
  have hmin : minpoly K (algebraMap A L a) = (minpoly k[X] a).map (algebraMap k[X] K) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' K hαint, minpoly.algebraMap_eq hAL]
  have hdeg : Module.finrank K L = (minpoly k[X] a).natDegree := by
    rw [← IntermediateField.finrank_top', ← hprim,
      IntermediateField.adjoin.finrank hαint.tower_top, hmin, (minpoly.monic hg).natDegree_map]
  have hsep : ((minpoly k[X] a).map (algebraMap k[X] K)).Separable :=
    hmin ▸ Algebra.IsSeparable.isSeparable K (algebraMap A L a)
  obtain ⟨r₁, hr₁, u, v, huv⟩ := exists_bezout_of_separable_map hsep
  have hBA : Function.Injective (algebraMap (Algebra.adjoin k[X] {a}) A) :=
    Subtype.val_injective
  have : Algebra.FiniteType (Algebra.adjoin k[X] {a}) A :=
    Algebra.FiniteType.of_restrictScalars_finiteType k[X] _ A
  have : Algebra.IsAlgebraic (Algebra.adjoin k[X] {a}) A :=
    Algebra.IsAlgebraic.extendScalars (R := k[X]) fun p q h => hRA (congrArg Subtype.val h)
  obtain ⟨b, hb0, hb⟩ := exists_forall_maximal_comap_eq hBA
  have hbalg : IsAlgebraic k[X] b :=
    (isAlgebraic_algebraMap_iff hBA).1 (halg.isAlgebraic (b : A))
  obtain ⟨r₂, hr₂, hbr⟩ := hbalg.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hb0)
  refine ⟨(r₁ * r₂).roots.toFinset, fun c hc => ?_⟩
  have hc' : (r₁ * r₂).eval c ≠ 0 := fun h =>
    hc (Multiset.mem_toFinset.2 ((mem_roots (mul_ne_zero hr₁ hr₂)).2 h))
  rw [eval_mul] at hc'
  have hc₁ : evalRingHom c r₁ ≠ 0 := left_ne_zero_of_mul hc'
  have hc₂ : r₂.eval c ≠ 0 := right_ne_zero_of_mul hc'
  have hPsep : ((minpoly k[X] a).map (evalRingHom c)).Separable :=
    separable_map_of_bezout (evalRingHom c) huv hc₁
  have hcard : ((minpoly k[X] a).map (evalRingHom c)).roots.toFinset.card =
      Module.finrank K L := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hPsep), hdeg,
      ← (minpoly.monic hg).natDegree_map (evalRingHom c)]
    exact (IsAlgClosed.splits _).natDegree_eq_card_roots.symm
  have hex : ∀ y ∈ ((minpoly k[X] a).map (evalRingHom c)).roots.toFinset,
      ∃ M : MaximalSpectrum A, M ∈ fibre A c ∧ a - algebraMap k[X] A (C y) ∈ M.asIdeal := by
    intro y hy
    have hy' : ((minpoly k[X] a).map (evalRingHom c)).IsRoot y :=
      isRoot_of_mem_roots (Multiset.mem_toFinset.1 hy)
    obtain ⟨φ, hφ, hφa⟩ := exists_ringHom_adjoin hg (evalRingHom c) y hy'
    have hsurj : Function.Surjective φ := fun z => ⟨algebraMap k[X] _ (C z), by simp [hφ]⟩
    have hmax : (RingHom.ker φ).IsMaximal := RingHom.ker_isMaximal_of_surjective φ hsurj
    have hbm : b ∉ RingHom.ker φ := by
      intro hb'
      obtain ⟨w, hw⟩ := hbr
      have h0 : φ (algebraMap k[X] _ r₂) = 0 := by
        rw [hw, map_mul, RingHom.mem_ker.1 hb', zero_mul]
      rw [hφ] at h0
      exact hc₂ h0
    obtain ⟨M, hM, hMm⟩ := hb _ hmax hbm
    refine ⟨⟨M, hM⟩, ?_, ?_⟩
    · have h1 : algebraMap k[X] (Algebra.adjoin k[X] {a}) (X - C c) ∈ RingHom.ker φ := by
        rw [RingHom.mem_ker, hφ]
        simp
      rw [← hMm] at h1
      exact h1
    · have h1 : (⟨a, Algebra.self_mem_adjoin_singleton k[X] a⟩ : Algebra.adjoin k[X] {a}) -
          algebraMap k[X] _ (C y) ∈ RingHom.ker φ := by
        rw [RingHom.mem_ker, map_sub, hφa, hφ]
        simp
      rw [← hMm] at h1
      exact h1
  choose! f hf using hex
  have hinj : Set.InjOn f ((minpoly k[X] a).map (evalRingHom c)).roots.toFinset := by
    intro y hy y' hy' e
    by_contra hne
    have h1 := (hf y hy).2
    have h2 := (hf y' hy').2
    rw [← e] at h2
    have h3 : algebraMap k[X] A (C (y - y')) ∈ (f y).asIdeal := by
      have := (f y).asIdeal.sub_mem h2 h1
      simpa using this
    have hu : IsUnit (algebraMap k[X] A (C (y - y'))) :=
      (isUnit_C.2 (sub_ne_zero.2 hne).isUnit).map _
    exact (f y).isMaximal.ne_top (Ideal.eq_top_of_isUnit_mem _ h3 hu)
  calc (Module.finrank K L : ℕ∞)
      = (((minpoly k[X] a).map (evalRingHom c)).roots.toFinset : Set k).encard := by
        rw [Set.encard_coe_eq_coe_finsetCard, hcard]
    _ = (f '' ((minpoly k[X] a).map (evalRingHom c)).roots.toFinset).encard :=
        hinj.encard_image.symm
    _ ≤ (fibre A c).encard :=
        Set.encard_le_encard (by rintro _ ⟨y, hy, rfl⟩; exact (hf y hy).1)

/-- **Bounded fibres bound the degree.** If the fibres of the maximal spectrum of `A` over
infinitely many `c : k` have at most `N` points, then `[Frac A : k(X)] ≤ N`. -/
theorem finrank_le_of_infinite_fibres (N : ℕ) (S : Set k) (hS : S.Infinite)
    (h : ∀ c ∈ S, (fibre A c).encard ≤ N) : Module.finrank K L ≤ N := by
  obtain ⟨T, hT⟩ := exists_finset_finrank_le_encard_fibre (k := k) (A := A) K L
  obtain ⟨c, hcS, hcT⟩ := hS.exists_notMem_finset T
  exact_mod_cast (hT c hcT).trans (h c hcS)

end Main

/-! ### The same for a `k`-algebra and an element -/

section Aeval

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {A : Type*} [CommRing A] [IsDomain A]
  [Algebra k A] [Algebra.FiniteType k A] (t : A) (K L : Type*) [Field K] [Field L]
  [Algebra k[X] K] [IsFractionRing k[X] K] [Algebra A L] [IsFractionRing A L] [Algebra K L]

/-- **Degree and general fibres**, for a domain `A` of finite type over `k` and `t : A`: if the
fraction field `L` of `A` is an extension of `K = k(X)` through `X ↦ t`, then for all `c : k`
but finitely many, at least `[L : K]` maximal ideals of `A` contain `t - c`. -/
theorem exists_finset_finrank_le_encard_fibre_of_aeval
    (hKL : ∀ p : k[X], algebraMap K L (algebraMap k[X] K p) = algebraMap A L (aeval t p)) :
    ∃ T : Finset k, ∀ c ∉ T, (Module.finrank K L : ℕ∞) ≤
      {m : MaximalSpectrum A | t - algebraMap k A c ∈ m.asIdeal}.encard := by
  let _ : Algebra k[X] A := (aeval t).toRingHom.toAlgebra
  let _ : Algebra k[X] L := ((algebraMap A L).comp (algebraMap k[X] A)).toAlgebra
  have : IsScalarTower k[X] A L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k[X] K L := IsScalarTower.of_algebraMap_eq fun p => (hKL p).symm
  have : IsScalarTower k k[X] A := IsScalarTower.of_algebraMap_eq fun c =>
    (aeval_C t c).symm
  have : Algebra.FiniteType k[X] A := Algebra.FiniteType.of_restrictScalars_finiteType k k[X] A
  obtain ⟨T, hT⟩ := exists_finset_finrank_le_encard_fibre (k := k) (A := A) K L
  refine ⟨T, fun c hc => (hT c hc).trans_eq ?_⟩
  congr 1
  ext m
  change aeval t (X - C c) ∈ m.asIdeal ↔ _
  simp

/-- **Bounded fibres bound the degree**, for a domain `A` of finite type over `k` and `t : A`: if
for infinitely many `c : k` at most `N` maximal ideals of `A` contain `t - c`, then the degree
of the fraction field of `A` over `k(X)`, `X ↦ t`, is at most `N`. -/
theorem finrank_le_of_infinite_fibres_of_aeval
    (hKL : ∀ p : k[X], algebraMap K L (algebraMap k[X] K p) = algebraMap A L (aeval t p))
    (N : ℕ) (S : Set k) (hS : S.Infinite)
    (h : ∀ c ∈ S, {m : MaximalSpectrum A | t - algebraMap k A c ∈ m.asIdeal}.encard ≤ N) :
    Module.finrank K L ≤ N := by
  obtain ⟨T, hT⟩ := exists_finset_finrank_le_encard_fibre_of_aeval t K L hKL
  obtain ⟨c, hcS, hcT⟩ := hS.exists_notMem_finset T
  exact_mod_cast (hT c hcT).trans (h c hcS)

end Aeval

end AbelianPetri.DegreeFibre
