/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.MumfordMatrix
import AbelianPetri.Spectral.GenericOver

/-!
# Mumford's matrix `Y`, `Y² = f`: all strata

`K` algebraically closed of characteristic `0`, `k₁ ⊆ K` an algebraically closed subfield,
`f ∈ k₁[l]` not a square, `Y` a traceless `2 × 2` matrix over `K[l]` with entries of degree
`≤ m` and `Y² = f`.

## What is proved

`exists_conj_coeff_isAlgebraic_of_not_isSquare` (and `exists_conj_coeff_isAlgebraic`, the same
with the two redundant hypotheses `1 ≤ m`, `deg f ≤ 2m` of the brief): there are `g ∈ GL₂(K)` and
`y : Fin (m - 1) → K` such that every coefficient of `g Y g⁻¹` is algebraic over `k₁(y)`.
No hypothesis on the stratum, and `Y` may vanish at points of `ℙ¹`: this is the statement
left open in `MumfordMatrix.lean`, in full.

## The proof

Write a conjugate as `[[V, W], [U, -V]]`, `V² + U W = f`.  For `g` with second row `(r, s)`,
`U = P(r, s) / det g` with `P(r, s) = s² U₀ + 2 r s V₀ - r² W₀` (`Pv`, `conj_entries`), a binary
quadratic form in `(r, s)` with coefficients in `K[l]`; its value at a point `a` is the form
`qf (U₀(a), V₀(a), W₀(a))`, of discriminant `f(a)`.

* *The strata are avoided, not analysed.*  The point `l₀ ∈ k₁` at which `Y` is diagonalised is
  a free choice.  A nonzero form over `K` has at most two zero directions (`qf_zero_dirs`), and
  `P(r, s) ≠ 0` for `(r, s) ≠ 0` (otherwise `f` is a square, `Pv_ne_zero`); so the `l₀` at which
  a zero of the form at `l₀` is also a zero of a given nonzero form are finitely many
  (`badSet_finite`).  Apply this to the form of the coefficients of degree `m` (nonzero if not
  all degrees are `< m`) and to the forms at the roots `a` of `f` (nonzero if `Y(a) ≠ 0`): since
  `k₁` is infinite there is `l₀ ∈ k₁`, `f(l₀) ≠ 0`, such that the conjugate with
  `U(l₀) = W(l₀) = 0` has `U` of degree exactly `m` and coprime to `f` (`main_case`).
* *No interpolation: a fixed-point argument.*  With `U` monic, roots in `E`, coprime to `f`
  (repeated roots allowed), and `σ` an automorphism of `K` fixing `E` (a subfield containing
  `k₁` and the roots of `U`, closed under square roots): `σV` and `V` take the same value
  `±√f(r) ∈ E` at each root `r` of `U`, so `U` is coprime to `σV + V`, and
  `U ∣ (σV + V)(σV - V)`, hence `σV = V + cU`; then `W - σW = c (σV + V)`, and the value at `l₀`
  gives `c = 0`.  So `V`, `W` are fixed by every such `σ` (`core_fixed`); for `E` the algebraic
  closure of `k₁(y)` in `K` this means algebraic over `k₁(y)` (`isAlgebraic_of_finite_orbit`,
  from `GenericOver.lean`, with orbits of one element).
* *The other cases by induction on `m`* (`goodConj_all`): if all entries have degree `< m`, use
  `m - 1`; if the entries have a common root `a` (a root of `f`, so `a ∈ k₁`), divide `Y` by
  `l - a` and `f` by `(l - a)²`; for `m = 0`, `f` would be a constant, a square in `k₁`.
  The parameters `y` are the roots of `U` other than `l₀` (at most `m - 1`).

## What is NOT proved

Nothing of the brief is left open.  Not attempted: that `m - 1` is optimal; a canonical choice
of `g` (it depends on the choice of `l₀` and of the order of the two eigenvectors); positive
characteristic (`2 ≠ 0` and `isAlgebraic_of_finite_orbit` are used).
-/

open Polynomial

namespace AbelianPetri.Spectral

variable {K : Type*} [Field K]

/-- The binary quadratic form `s² u + 2 r s v - r² w`. -/
def qf (u v w r s : K) : K := s ^ 2 * u + 2 * r * s * v - r ^ 2 * w

theorem qf_zero_dirs [IsAlgClosed K] [CharZero K] (u v w : K) (h : ¬(u = 0 ∧ v = 0 ∧ w = 0)) :
    ∃ r₁ s₁ r₂ s₂ : K, ¬(r₁ = 0 ∧ s₁ = 0) ∧ ¬(r₂ = 0 ∧ s₂ = 0) ∧
      ∀ r s, qf u v w r s = 0 →
        (∃ c, r = c * r₁ ∧ s = c * s₁) ∨ (∃ c, r = c * r₂ ∧ s = c * s₂) := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  by_cases hu : u = 0
  · by_cases hv : v = 0
    · have hw : w ≠ 0 := fun hw => h ⟨hu, hv, hw⟩
      refine ⟨0, 1, 0, 1, by simp, by simp, fun r s hq => Or.inl ⟨s, ?_, by simp⟩⟩
      have : r ^ 2 * w = 0 := by
        have := hq; simp only [qf, hu, hv] at this; linear_combination -this
      simpa [hw] using this
    · refine ⟨0, 1, 2 * v, w, by simp, by simp [hv], fun r s hq => ?_⟩
      have hq' : r * (2 * s * v - r * w) = 0 := by
        have := hq; simp only [qf, hu] at this; linear_combination this
      rcases mul_eq_zero.1 hq' with hr | hr
      · exact Or.inl ⟨s, by simp [hr], by simp⟩
      · refine Or.inr ⟨r / (2 * v), by field_simp, ?_⟩
        field_simp
        linear_combination hr
  · obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (v ^ 2 + u * w) (n := 2) (by norm_num)
    refine ⟨u, -v + δ, u, -v - δ, by simp [hu], by simp [hu], fun r s hq => ?_⟩
    have hq' : (s * u + r * v - r * δ) * (s * u + r * v + r * δ) = 0 := by
      have := hq; simp only [qf] at this
      linear_combination u * this - r ^ 2 * hδ
    rcases mul_eq_zero.1 hq' with hr | hr
    · refine Or.inl ⟨r / u, by field_simp, ?_⟩
      field_simp
      linear_combination hr
    · refine Or.inr ⟨r / u, by field_simp, ?_⟩
      field_simp
      linear_combination hr

theorem qf_exists_pair [IsAlgClosed K] [CharZero K] (u v w : K) (h : v ^ 2 + u * w ≠ 0) :
    ∃ p q r s : K, p * s - q * r ≠ 0 ∧ qf u v w p q = 0 ∧ qf u v w r s = 0 := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  by_cases hu : u = 0
  · have hv : v ≠ 0 := by
      rintro rfl; apply h; simp [hu]
    refine ⟨0, 1, 2 * v, w, ?_, ?_, ?_⟩
    · simpa using hv
    · simp [qf, hu]
    · simp only [qf, hu]; ring
  · obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (v ^ 2 + u * w) (n := 2) (by norm_num)
    have hδ0 : δ ≠ 0 := by
      rintro rfl; apply h; rw [← hδ]; ring
    refine ⟨u, -v + δ, u, -v - δ, ?_, ?_, ?_⟩
    · have : u * (-v - δ) - (-v + δ) * u = -(2 * u * δ) := by ring
      rw [this]; simp [hu, hδ0]
    · simp only [qf]; linear_combination u * hδ
    · simp only [qf]; linear_combination u * hδ

/-- The `(1,0)` entry of a conjugate, up to the determinant: `s² U + 2 r s V - r² W`. -/
noncomputable def Pv (U V W : Polynomial K) (r s : K) : Polynomial K :=
  C (s ^ 2) * U + C (2 * r * s) * V - C (r ^ 2) * W

theorem Pv_eval (U V W : Polynomial K) (r s a : K) :
    (Pv U V W r s).eval a = qf (U.eval a) (V.eval a) (W.eval a) r s := by
  simp [Pv, qf]

theorem Pv_coeff (U V W : Polynomial K) (r s : K) (n : ℕ) :
    (Pv U V W r s).coeff n = qf (U.coeff n) (V.coeff n) (W.coeff n) r s := by
  simp only [Pv, qf, coeff_add, coeff_sub, coeff_C_mul]

theorem Pv_smul (U V W : Polynomial K) (c r s : K) :
    Pv U V W (c * r) (c * s) = C (c ^ 2) * Pv U V W r s := by
  simp only [Pv, mul_pow, C_mul, C_pow]
  ring

theorem Pv_ne_zero {U V W : Polynomial K} (hns : ¬ IsSquare (V ^ 2 + U * W)) {r s : K}
    (hrs : ¬(r = 0 ∧ s = 0)) : Pv U V W r s ≠ 0 := by
  intro h0
  apply hns
  by_cases hr : r = 0
  · have hs : s ≠ 0 := fun hs => hrs ⟨hr, hs⟩
    have hU : U = 0 := by
      have : C (s ^ 2) * U = 0 := by simpa [Pv, hr] using h0
      simpa [hs] using this
    exact ⟨V, by rw [hU]; ring⟩
  · refine ⟨V + C (s / r) * U, ?_⟩
    have hW : W = C ((s / r) ^ 2) * U + C (2 * (s / r)) * V := by
      have h1 : C (r ^ 2) * W = C (s ^ 2) * U + C (2 * r * s) * V := by
        rw [Pv] at h0; linear_combination -h0
      have h3 : C ((r ^ 2)⁻¹) * (C (r ^ 2) * W) = W := by
        rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ (pow_ne_zero 2 hr)]; simp
      rw [← h3, h1, mul_add, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]
      congr 3 <;> field_simp
    rw [hW]
    simp only [C_mul, C_pow, C_ofNat]
    ring

/-- The points `l₀` at which some nonzero zero of the form `(u, v, w)` is also a zero of the
form `(U(l₀), V(l₀), W(l₀))`. -/
def badSet (U V W : Polynomial K) (u v w : K) : Set K :=
  {l₀ | ∃ r s, ¬(r = 0 ∧ s = 0) ∧ qf u v w r s = 0 ∧ (Pv U V W r s).eval l₀ = 0}

theorem badSet_finite [IsAlgClosed K] [CharZero K] {U V W : Polynomial K}
    (hns : ¬ IsSquare (V ^ 2 + U * W)) {u v w : K} (h : ¬(u = 0 ∧ v = 0 ∧ w = 0)) :
    (badSet U V W u v w).Finite := by
  obtain ⟨r₁, s₁, r₂, s₂, h1, h2, hall⟩ := qf_zero_dirs u v w h
  refine ((Polynomial.finite_setOfPred_isRoot (Pv_ne_zero hns h1)).union
    (Polynomial.finite_setOfPred_isRoot (Pv_ne_zero hns h2))).subset ?_
  rintro l₀ ⟨r, s, hrs, hq, hev⟩
  have key : ∀ r' s' c : K, r = c * r' → s = c * s' → (Pv U V W r' s').eval l₀ = 0 := by
    intro r' s' c hr hs
    have hc : c ≠ 0 := by
      rintro rfl; exact hrs ⟨by simpa using hr, by simpa using hs⟩
    rw [hr, hs, Pv_smul, eval_mul, eval_C] at hev
    exact (mul_eq_zero.1 hev).resolve_left (pow_ne_zero 2 hc)
  rcases hall r s hq with ⟨c, hr, hs⟩ | ⟨c, hr, hs⟩
  · exact Or.inl (key _ _ c hr hs)
  · exact Or.inr (key _ _ c hr hs)

theorem mem_of_isRoot_map (k₁ : Subfield K) [IsAlgClosed k₁] {p : Polynomial k₁} (hp : p ≠ 0)
    {x : K} (hx : (p.map k₁.subtype).eval x = 0) : x ∈ k₁ := by
  have hint : IsIntegral k₁ x := by
    refine IsAlgebraic.isIntegral ⟨p, hp, ?_⟩
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact hx
  have hdeg := IsAlgClosed.degree_eq_one_of_irreducible k₁ (minpoly.irreducible hint)
  obtain ⟨a, ha⟩ := minpoly.mem_range_of_degree_eq_one k₁ x hdeg
  rw [← ha]; exact a.2

theorem isSquare_of_isSquare_map [IsAlgClosed K] (k₁ : Subfield K) [IsAlgClosed k₁]
    {f : Polynomial k₁} (h : IsSquare (f.map k₁.subtype)) : IsSquare f := by
  obtain ⟨h, hh⟩ := h
  by_cases hf : f = 0
  · exact ⟨0, by simp [hf]⟩
  have hfK : f.map k₁.subtype ≠ 0 := (Polynomial.map_ne_zero_iff k₁.subtype_injective).2 hf
  have hh0 : h ≠ 0 := by
    rintro rfl; exact hfK (by rw [hh]; ring)
  have hroots : ∀ r ∈ h.roots, r ∈ k₁ := by
    intro r hr
    have h0 : h.eval r = 0 := (Polynomial.mem_roots hh0).1 hr
    exact mem_of_isRoot_map k₁ hf (by rw [hh, eval_mul, h0, mul_zero])
  have hlead : h.leadingCoeff ∈ k₁ := by
    have h1 : h.leadingCoeff * h.leadingCoeff = (f.leadingCoeff : K) := by
      rw [← leadingCoeff_mul, ← hh, leadingCoeff_map]; rfl
    refine mem_of_isRoot_map k₁ (p := Polynomial.X ^ 2 - C f.leadingCoeff)
      (X_pow_sub_C_ne_zero (by norm_num) _) ?_
    simp [← h1, pow_two]
  have hmem : h ∈ subPoly k₁ := by
    rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (IsAlgClosed.card_roots_eq_natDegree (p := h))]
    refine Subring.mul_mem _ (C_mem_subPoly hlead) (Subring.multiset_prod_mem _ _ fun a ha => ?_)
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 ha
    exact Subring.sub_mem _ (X_mem_subPoly _) (C_mem_subPoly (hroots r hr))
  obtain ⟨h₀, hh₀⟩ := (Polynomial.lifts_iff_liftsRing _ _).2 hmem
  have hh₀' : h₀.map k₁.subtype = h := hh₀
  refine ⟨h₀, Polynomial.map_injective k₁.subtype k₁.subtype_injective ?_⟩
  rw [Polynomial.map_mul, hh, hh₀']

theorem core_fixed [IsAlgClosed K] [CharZero K] {E : Subfield K} {f : Polynomial K}
    (hf : f ∈ subPoly E) (hsqrt : ∀ a ∈ E, ∀ x : K, x ^ 2 = a → x ∈ E)
    (hfix : ∀ x : K, (∀ σ : K ≃+* K, (∀ e ∈ E, σ e = e) → σ x = x) → x ∈ E)
    {U V W : Polynomial K} (hU : U.Monic) (hroots : ∀ r ∈ U.roots, r ∈ E)
    (hVd : V.natDegree ≤ U.natDegree) (hrel : V ^ 2 + U * W = f) (hcop : IsCoprime U f)
    {l₀ : K} (hl₀E : l₀ ∈ E) (hU0 : U.eval l₀ = 0) (hW0 : W.eval l₀ = 0) :
    U ∈ subPoly E ∧ V ∈ subPoly E ∧ W ∈ subPoly E := by
  have hU0' : U ≠ 0 := hU.ne_zero
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have hUE : U ∈ subPoly E := by
    rw [← Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hU
      IsAlgClosed.card_roots_eq_natDegree]
    refine Subring.multiset_prod_mem _ _ fun a ha => ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 ha
    exact Subring.sub_mem _ (X_mem_subPoly E) (C_mem_subPoly (hroots r hr))
  have hfr : ∀ r, U.eval r = 0 → f.eval r ≠ 0 := by
    intro r hr h
    obtain ⟨a, b, hab⟩ := hcop
    have := congrArg (Polynomial.eval r) hab
    simp [hr, h] at this
  have hVr : ∀ r, U.eval r = 0 → V.eval r ∈ E ∧ V.eval r ≠ 0 := by
    intro r hr
    have hrE : r ∈ E := hroots r ((Polynomial.mem_roots hU0').2 hr)
    have h2 : V.eval r ^ 2 = f.eval r := by
      simpa [hr] using congrArg (Polynomial.eval r) hrel
    exact ⟨hsqrt _ (eval_mem hf hrE) _ h2, fun h0 => hfr r hr (by rw [← h2, h0]; ring)⟩
  have key : ∀ σ : K ≃+* K, (∀ e ∈ E, σ e = e) →
      V.map (σ : K →+* K) = V ∧ W.map (σ : K →+* K) = W := by
    intro σ hσ
    have hmap : ∀ p ∈ subPoly E, p.map (σ : K →+* K) = p := by
      intro p hp; ext d
      rw [coeff_map]; exact hσ _ (mem_subPoly.1 hp d)
    have hev : ∀ (p : Polynomial K) (a : K), a ∈ E →
        (p.map (σ : K →+* K)).eval a = σ (p.eval a) := by
      intro p a ha
      conv_lhs => rw [← hσ a ha]
      rw [Polynomial.eval_map]
      exact Polynomial.eval₂_at_apply (σ : K →+* K) a
    set V' := V.map (σ : K →+* K) with hV'
    set W' := W.map (σ : K →+* K) with hW'
    have hrel' : V' ^ 2 + U * W' = f := by
      have := congrArg (Polynomial.map (σ : K →+* K)) hrel
      rwa [hmap f hf, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul,
        hmap U hUE] at this
    have hV'r : ∀ r, U.eval r = 0 → V'.eval r = V.eval r := by
      intro r hr
      rw [hV', hev V r (hroots r ((Polynomial.mem_roots hU0').2 hr)), hσ _ (hVr r hr).1]
    have hcop2 : IsCoprime U (V' + V) := by
      rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K]
      intro a
      by_cases ha : U.eval a = 0
      · right
        rw [Polynomial.coe_aeval_eq_eval, eval_add, hV'r a ha]
        intro h
        exact (hVr a ha).2 (by
          have : 2 * V.eval a = 0 := by linear_combination h
          simpa [h2] using this)
      · left; simpa using ha
    have hdvd : U ∣ V' - V := by
      have : U ∣ (V' + V) * (V' - V) := ⟨W - W', by linear_combination hrel' - hrel⟩
      exact hcop2.dvd_of_dvd_mul_left this
    obtain ⟨q, hq⟩ := hdvd
    obtain ⟨c, hc⟩ : ∃ c, q = C c := by
      by_cases hq0 : q = 0
      · exact ⟨0, by simp [hq0]⟩
      have h1 : (V' - V).natDegree ≤ U.natDegree :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le
          ((Polynomial.natDegree_map_le).trans hVd) hVd)
      rw [hq, Polynomial.natDegree_mul hU0' hq0] at h1
      exact ⟨q.coeff 0, Polynomial.eq_C_of_natDegree_le_zero (by omega)⟩
    have hWW : W - W' = (V' + V) * C c := by
      refine mul_left_cancel₀ hU0' ?_
      have : V' - V = U * C c := by rw [hq, hc]
      linear_combination hrel - hrel' + (V' + V) * this
    have hc0 : c = 0 := by
      have := congrArg (Polynomial.eval l₀) hWW
      rw [eval_sub, hW0, hW', hev W l₀ hl₀E, hW0, map_zero, eval_mul, eval_add,
        hV'r l₀ hU0, eval_C] at this
      have h3 : 2 * V.eval l₀ * c = 0 := by linear_combination -this
      simpa [h2, (hVr l₀ hU0).2] using h3
    subst hc0
    rw [C_0, mul_zero] at hWW
    rw [hc, C_0, mul_zero] at hq
    exact ⟨by linear_combination hq, by linear_combination -hWW⟩
  refine ⟨hUE, mem_subPoly.2 fun d => hfix _ fun σ hσ => ?_,
    mem_subPoly.2 fun d => hfix _ fun σ hσ => ?_⟩
  · have := congrArg (fun p => p.coeff d) (key σ hσ).1
    simpa [coeff_map] using this
  · have := congrArg (fun p => p.coeff d) (key σ hσ).2
    simpa [coeff_map] using this

theorem conj_entries (p q r s : K) (Y : Matrix (Fin 2) (Fin 2) (Polynomial K))
    (h11 : Y 1 1 = -Y 0 0) :
    ((!![p, q; r, s].map C * Y * (!![p, q; r, s])⁻¹.map C) 1 0 =
      C (p * s - q * r)⁻¹ * Pv (Y 1 0) (Y 0 0) (Y 0 1) r s) ∧
    ((!![p, q; r, s].map C * Y * (!![p, q; r, s])⁻¹.map C) 0 1 =
      -(C (p * s - q * r)⁻¹ * Pv (Y 1 0) (Y 0 0) (Y 0 1) p q)) := by
  have hinv : (!![p, q; r, s] : Matrix (Fin 2) (Fin 2) K)⁻¹ =
      (p * s - q * r)⁻¹ • !![s, -q; -r, p] := by
    rw [Matrix.inv_def, Matrix.det_fin_two_of, Matrix.adjugate_fin_two_of, Ring.inverse_eq_inv']
  rw [hinv]
  constructor
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, Matrix.smul_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul, h11, Pv, C_mul, C_pow, C_neg, C_ofNat]
    ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, Matrix.smul_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul, h11, Pv, C_mul, C_pow, C_neg, C_ofNat]
    ring

theorem conj_props {g : Matrix (Fin 2) (Fin 2) K} (hg : IsUnit g.det)
    {Y : Matrix (Fin 2) (Fin 2) (Polynomial K)} (htr : Y.trace = 0) {F : Polynomial K}
    (hsq : Y * Y = Matrix.scalar (Fin 2) F) :
    (g.map C * Y * g⁻¹.map C) 1 1 = -(g.map C * Y * g⁻¹.map C) 0 0 ∧
    (g.map C * Y * g⁻¹.map C) 0 0 ^ 2 +
      (g.map C * Y * g⁻¹.map C) 1 0 * (g.map C * Y * g⁻¹.map C) 0 1 = F := by
  set Z := g.map Polynomial.C * Y * g⁻¹.map Polynomial.C with hZ
  have hgi : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv g hg
  have hig : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g hg
  have hAB : g.map Polynomial.C * g⁻¹.map Polynomial.C = 1 := by
    rw [← Matrix.map_mul, hgi]; simp
  have hBA : g⁻¹.map Polynomial.C * g.map Polynomial.C = 1 := by
    rw [← Matrix.map_mul, hig]; simp
  have hZtr : Z.trace = 0 := by
    rw [hZ, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hBA, Matrix.one_mul]
    exact htr
  have hZsq : Z * Z = Matrix.scalar (Fin 2) F := by
    have h1 : Z * Z = g.map Polynomial.C * (Y * Y) * g⁻¹.map Polynomial.C := by
      rw [hZ]
      calc _ = g.map Polynomial.C * Y * (g⁻¹.map Polynomial.C * g.map Polynomial.C) * Y *
            g⁻¹.map Polynomial.C := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hBA, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [h1, hsq, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul, hAB]
  have h11 : Z 1 1 = - Z 0 0 := by
    have := hZtr
    rw [Matrix.trace_fin_two] at this
    linear_combination this
  refine ⟨h11, ?_⟩
  have := congrFun (congrFun hZsq 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply, Matrix.diagonal_apply_eq]
    at this
  rw [← this]; ring

/-- Some constant conjugate of `Y` has all its entries over every subfield `E ⊇ k₁` that contains
a certain set of at most `n` elements, is closed under square roots and is the fixed field of
the automorphisms of `K` fixing it. -/
def GoodConj (k₁ : Subfield K) (n : ℕ) (Y : Matrix (Fin 2) (Fin 2) (Polynomial K)) : Prop :=
  ∃ g : Matrix (Fin 2) (Fin 2) K, IsUnit g.det ∧ ∃ S : Finset K, S.card ≤ n ∧
    ∀ E : Subfield K, k₁ ≤ E → (∀ x ∈ S, x ∈ E) → (∀ a ∈ E, ∀ x : K, x ^ 2 = a → x ∈ E) →
      (∀ x : K, (∀ σ : K ≃+* K, (∀ e ∈ E, σ e = e) → σ x = x) → x ∈ E) →
      ∀ i j, (g.map C * Y * g⁻¹.map C) i j ∈ subPoly E

theorem rel_of_sq {Y : Matrix (Fin 2) (Fin 2) (Polynomial K)} (htr : Y.trace = 0)
    {F : Polynomial K} (hsq : Y * Y = Matrix.scalar (Fin 2) F) :
    Y 1 1 = -Y 0 0 ∧ Y 0 0 ^ 2 + Y 1 0 * Y 0 1 = F := by
  refine ⟨?_, ?_⟩
  · have := htr
    rw [Matrix.trace_fin_two] at this
    linear_combination this
  · have := congrFun (congrFun hsq 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply, Matrix.diagonal_apply_eq]
      at this
    rw [← this]; ring

open scoped Classical in
theorem main_case [IsAlgClosed K] [CharZero K] (k₁ : Subfield K) [IsAlgClosed k₁] (m : ℕ)
    (f : Polynomial k₁) (hf : ¬ IsSquare f) (Y : Matrix (Fin 2) (Fin 2) (Polynomial K))
    (htr : Y.trace = 0) (hY : ∀ i j, (Y i j).natDegree ≤ m)
    (hsq : Y * Y = Matrix.scalar (Fin 2) (f.map k₁.subtype))
    (htop : ¬((Y 1 0).coeff m = 0 ∧ (Y 0 0).coeff m = 0 ∧ (Y 0 1).coeff m = 0))
    (hnz : ∀ a, ¬((Y 1 0).eval a = 0 ∧ (Y 0 0).eval a = 0 ∧ (Y 0 1).eval a = 0)) :
    GoodConj k₁ (m - 1) Y := by
  obtain ⟨h11, hrel⟩ := rel_of_sq htr hsq
  have hns : ¬ IsSquare (Y 0 0 ^ 2 + Y 1 0 * Y 0 1) := by
    rw [hrel]; exact fun h => hf (isSquare_of_isSquare_map k₁ h)
  have hf0 : f ≠ 0 := by
    rintro rfl; exact hf ⟨0, by simp⟩
  have hfK : f.map k₁.subtype ≠ 0 := (Polynomial.map_ne_zero_iff k₁.subtype_injective).2 hf0
  have hB : (({a | (f.map k₁.subtype).IsRoot a} ∪
      badSet (Y 1 0) (Y 0 0) (Y 0 1) ((Y 1 0).coeff m) ((Y 0 0).coeff m) ((Y 0 1).coeff m)) ∪
      ⋃ a ∈ {a | (f.map k₁.subtype).IsRoot a}, badSet (Y 1 0) (Y 0 0) (Y 0 1)
        ((Y 1 0).eval a) ((Y 0 0).eval a) ((Y 0 1).eval a)).Finite :=
    ((Polynomial.finite_setOfPred_isRoot hfK).union (badSet_finite hns htop)).union
      ((Polynomial.finite_setOfPred_isRoot hfK).biUnion fun a _ => badSet_finite hns (hnz a))
  obtain ⟨l₀, ⟨a₀, rfl⟩, hl₀B⟩ :=
    ((Set.infinite_range_of_injective k₁.subtype_injective).sdiff hB).nonempty
  have hl₀k : (k₁.subtype a₀ : K) ∈ k₁ := a₀.2
  obtain ⟨l₀, hl₀⟩ : ∃ l₀ : K, l₀ = k₁.subtype a₀ := ⟨_, rfl⟩
  rw [← hl₀] at hl₀B hl₀k
  have hl₀f : (f.map k₁.subtype).eval l₀ ≠ 0 := fun h => hl₀B (Or.inl (Or.inl h))
  have hl₀top : l₀ ∉ badSet (Y 1 0) (Y 0 0) (Y 0 1) ((Y 1 0).coeff m) ((Y 0 0).coeff m)
      ((Y 0 1).coeff m) := fun h => hl₀B (Or.inl (Or.inr h))
  have hl₀a : ∀ a, (f.map k₁.subtype).eval a = 0 → l₀ ∉ badSet (Y 1 0) (Y 0 0) (Y 0 1)
      ((Y 1 0).eval a) ((Y 0 0).eval a) ((Y 0 1).eval a) :=
    fun a ha h => hl₀B (Or.inr (Set.mem_biUnion (show a ∈ {a | (f.map k₁.subtype).IsRoot a}
      from ha) h))
  obtain ⟨p, q, r, s, hΔ, hpq, hrs⟩ := qf_exists_pair ((Y 1 0).eval l₀) ((Y 0 0).eval l₀)
    ((Y 0 1).eval l₀) (by
      have := congrArg (Polynomial.eval l₀) hrel
      simp only [eval_add, eval_pow, eval_mul] at this
      rw [this]; exact hl₀f)
  have hrs0 : ¬(r = 0 ∧ s = 0) := by
    rintro ⟨rfl, rfl⟩; simp at hΔ
  have hPl₀ : (Pv (Y 1 0) (Y 0 0) (Y 0 1) r s).eval l₀ = 0 := by rw [Pv_eval]; exact hrs
  have hPpq : (Pv (Y 1 0) (Y 0 0) (Y 0 1) p q).eval l₀ = 0 := by rw [Pv_eval]; exact hpq
  obtain ⟨t, ht⟩ : ∃ t, t = (Pv (Y 1 0) (Y 0 0) (Y 0 1) r s).coeff m := ⟨_, rfl⟩
  have ht0 : t ≠ 0 := by
    intro h
    rw [ht, Pv_coeff] at h
    exact hl₀top ⟨r, s, hrs0, h, hPl₀⟩
  obtain ⟨c, hc⟩ : ∃ c, c = (p * s - q * r) / t := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := by rw [hc]; exact div_ne_zero hΔ ht0
  have hdet : p * (c * s) - q * (c * r) = c * (p * s - q * r) := by ring
  obtain ⟨g, hgdef⟩ : ∃ g : Matrix (Fin 2) (Fin 2) K, g = !![p, q; c * r, c * s] := ⟨_, rfl⟩
  have hg : IsUnit g.det := by
    rw [hgdef, Matrix.det_fin_two_of, hdet]; exact (mul_ne_zero hc0 hΔ).isUnit
  obtain ⟨hZ10, hZ01⟩ := conj_entries p q (c * r) (c * s) Y h11
  rw [← hgdef] at hZ10 hZ01
  obtain ⟨hZ11, hZrel⟩ := conj_props hg htr hsq
  have hZ10' : (g.map C * Y * g⁻¹.map C) 1 0 = C t⁻¹ * Pv (Y 1 0) (Y 0 0) (Y 0 1) r s := by
    rw [hZ10, Pv_smul, ← mul_assoc, ← C_mul, hdet]
    congr 2
    rw [hc]; field_simp
  have hcoeff : ((g.map C * Y * g⁻¹.map C) 1 0).coeff m = 1 := by
    rw [hZ10', coeff_C_mul, ← ht]; exact inv_mul_cancel₀ ht0
  have hle : ((g.map C * Y * g⁻¹.map C) 1 0).natDegree ≤ m := natDegree_conj_le g g⁻¹ Y m hY 1 0
  have hmon : ((g.map C * Y * g⁻¹.map C) 1 0).Monic :=
    Polynomial.monic_of_natDegree_le_of_coeff_eq_one m hle hcoeff
  have hdeg : ((g.map C * Y * g⁻¹.map C) 1 0).natDegree = m :=
    le_antisymm hle (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero))
  have hZ10l₀ : ((g.map C * Y * g⁻¹.map C) 1 0).eval l₀ = 0 := by
    rw [hZ10', eval_mul, hPl₀, mul_zero]
  have hZ01l₀ : ((g.map C * Y * g⁻¹.map C) 0 1).eval l₀ = 0 := by
    rw [hZ01, eval_neg, eval_mul, hPpq, mul_zero, neg_zero]
  have hcop : IsCoprime ((g.map C * Y * g⁻¹.map C) 1 0) (f.map k₁.subtype) := by
    rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K]
    intro a
    by_cases ha : (f.map k₁.subtype).eval a = 0
    · left
      rw [Polynomial.coe_aeval_eq_eval, hZ10', eval_mul, eval_C]
      refine mul_ne_zero (inv_ne_zero ht0) fun h => hl₀a a ha ⟨r, s, hrs0, ?_, hPl₀⟩
      rw [← Pv_eval]; exact h
    · right; simpa using ha
  refine ⟨g, hg, (((g.map C * Y * g⁻¹.map C) 1 0).roots.erase l₀).toFinset, ?_, ?_⟩
  · refine (Multiset.toFinset_card_le _).trans ?_
    rw [Multiset.card_erase_of_mem ((Polynomial.mem_roots hmon.ne_zero).2 hZ10l₀),
      IsAlgClosed.card_roots_eq_natDegree, hdeg]
    rfl
  · intro E hkE hSE hsqrt hfix
    have hfE : f.map k₁.subtype ∈ subPoly E := by
      rw [mem_subPoly]; intro d
      rw [Polynomial.coeff_map]
      exact hkE (f.coeff d).2
    have hroots : ∀ r ∈ ((g.map C * Y * g⁻¹.map C) 1 0).roots, r ∈ E := by
      intro r hr
      by_cases h : r = l₀
      · rw [h]; exact hkE hl₀k
      · exact hSE r (Multiset.mem_toFinset.2 ((Multiset.mem_erase_of_ne h).2 hr))
    obtain ⟨hUE, hVE, hWE⟩ := core_fixed hfE hsqrt hfix hmon hroots
      (by rw [hdeg]; exact natDegree_conj_le g g⁻¹ Y m hY 0 0) hZrel hcop (hkE hl₀k)
      hZ10l₀ hZ01l₀
    intro i j
    fin_cases i <;> fin_cases j
    · exact hVE
    · exact hWE
    · exact hUE
    · change (g.map C * Y * g⁻¹.map C) 1 1 ∈ subPoly E
      rw [hZ11]; exact Subring.neg_mem _ hVE

theorem natDegree_le_of_coeff_succ {p : Polynomial K} {m : ℕ} (h : p.natDegree ≤ m + 1)
    (h0 : p.coeff (m + 1) = 0) : p.natDegree ≤ m := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rcases Nat.lt_or_ge (m + 1) N with h1 | h1
  · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h h1)
  · have : N = m + 1 := by omega
    rw [this]; exact h0

theorem goodConj_all [IsAlgClosed K] [CharZero K] (k₁ : Subfield K) [IsAlgClosed k₁] (m : ℕ) :
    ∀ (f : Polynomial k₁) (Y : Matrix (Fin 2) (Fin 2) (Polynomial K)), ¬ IsSquare f →
      Y.trace = 0 → (∀ i j, (Y i j).natDegree ≤ m) →
      Y * Y = Matrix.scalar (Fin 2) (f.map k₁.subtype) → GoodConj k₁ (m - 1) Y := by
  induction m with
  | zero =>
    intro f Y hf htr hY hsq
    exfalso
    obtain ⟨-, hrel⟩ := rel_of_sq htr hsq
    have h0 : (f.map k₁.subtype).natDegree ≤ 0 := by
      rw [← hrel]
      exact Polynomial.natDegree_add_le_of_degree_le
        ((Polynomial.natDegree_pow_le).trans (by rw [Nat.le_zero.1 (hY 0 0)]))
        (Polynomial.natDegree_mul_le_of_le (hY 1 0) (hY 0 1))
    rw [Polynomial.natDegree_map_eq_of_injective k₁.subtype_injective] at h0
    have hfC := Polynomial.eq_C_of_natDegree_le_zero h0
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (f.coeff 0) (n := 2) (by norm_num)
    exact hf ⟨C d, by rw [hfC, ← C_mul, ← hd, pow_two]⟩
  | succ m ih =>
    intro f Y hf htr hY hsq
    rw [Nat.add_sub_cancel]
    obtain ⟨h11, hrel⟩ := rel_of_sq htr hsq
    by_cases htop : (Y 1 0).coeff (m + 1) = 0 ∧ (Y 0 0).coeff (m + 1) = 0 ∧
        (Y 0 1).coeff (m + 1) = 0
    · -- all the degrees are at most `m`
      have hY' : ∀ i j, (Y i j).natDegree ≤ m := by
        intro i j
        refine natDegree_le_of_coeff_succ (hY i j) ?_
        fin_cases i <;> fin_cases j
        · exact htop.2.1
        · exact htop.2.2
        · exact htop.1
        · change (Y 1 1).coeff (m + 1) = 0
          rw [h11, coeff_neg, htop.2.1, neg_zero]
      obtain ⟨g, hg, S, hS, hE⟩ := ih f Y hf htr hY' hsq
      exact ⟨g, hg, S, hS.trans (Nat.sub_le _ _), hE⟩
    by_cases hroot : ∃ a, (Y 1 0).eval a = 0 ∧ (Y 0 0).eval a = 0 ∧ (Y 0 1).eval a = 0
    · -- a common root of the entries: divide by `X - a`
      obtain ⟨a, haU, haV, haW⟩ := hroot
      have hf0 : f ≠ 0 := by
        rintro rfl; exact hf ⟨0, by simp⟩
      have hfa : (f.map k₁.subtype).eval a = 0 := by
        rw [← hrel]; simp [haU, haV]
      have hak : a ∈ k₁ := mem_of_isRoot_map k₁ hf0 hfa
      obtain ⟨lin, hlin⟩ : ∃ lin : Polynomial K, lin = Polynomial.X - C a := ⟨_, rfl⟩
      have hlin0 : lin ≠ 0 := by rw [hlin]; exact Polynomial.X_sub_C_ne_zero a
      obtain ⟨Y', hY'def⟩ : ∃ Y' : Matrix (Fin 2) (Fin 2) (Polynomial K),
        Y' = Matrix.of fun i j => Y i j /ₘ lin := ⟨_, rfl⟩
      have hYY' : ∀ i j, Y i j = lin * Y' i j := by
        intro i j
        rw [hY'def, Matrix.of_apply, hlin]
        refine (Polynomial.mul_divByMonic_eq_iff_isRoot.2 ?_).symm
        fin_cases i <;> fin_cases j
        · exact haV
        · exact haW
        · exact haU
        · change (Y 1 1).eval a = 0
          rw [h11, eval_neg, haV, neg_zero]
      have hYs : Y = lin • Y' := by
        ext1 i j
        rw [Matrix.smul_apply, smul_eq_mul]; exact hYY' i j
      have hsq' : lin ^ 2 • (Y' * Y') = Matrix.scalar (Fin 2) (f.map k₁.subtype) := by
        rw [← hsq, hYs, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two]
      have hlinmap : (Polynomial.X - C (⟨a, hak⟩ : k₁)).map k₁.subtype = lin := by
        rw [hlin]; simp
      obtain ⟨f', hf'⟩ : (Polynomial.X - C (⟨a, hak⟩ : k₁)) ^ 2 ∣ f := by
        refine (Polynomial.map_dvd_map' k₁.subtype).1 ?_
        rw [Polynomial.map_pow, hlinmap]
        refine ⟨(Y' * Y') 0 0, ?_⟩
        have := congrFun (congrFun hsq' 0) 0
        rw [Matrix.smul_apply, smul_eq_mul, Matrix.scalar_apply, Matrix.diagonal_apply_eq] at this
        exact this.symm
      have hf'sq : ¬ IsSquare f' := by
        rintro ⟨h, rfl⟩
        exact hf ⟨(Polynomial.X - C (⟨a, hak⟩ : k₁)) * h, by rw [hf']; ring⟩
      have hsq'' : Y' * Y' = Matrix.scalar (Fin 2) (f'.map k₁.subtype) := by
        ext1 i j
        refine mul_left_cancel₀ (pow_ne_zero 2 hlin0) ?_
        have := congrFun (congrFun hsq' i) j
        rw [Matrix.smul_apply, smul_eq_mul] at this
        rw [this, hf', Polynomial.map_mul, Polynomial.map_pow, hlinmap, Matrix.scalar_apply,
          Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
        split_ifs <;> simp
      have htr' : Y'.trace = 0 := by
        have := htr
        rw [hYs, Matrix.trace_smul, smul_eq_mul] at this
        exact (mul_eq_zero.1 this).resolve_left hlin0
      have hY' : ∀ i j, (Y' i j).natDegree ≤ m := by
        intro i j
        have := Polynomial.natDegree_divByMonic (Y i j) (Polynomial.monic_X_sub_C a)
        rw [Polynomial.natDegree_X_sub_C] at this
        rw [hY'def, Matrix.of_apply, hlin, this]
        have := hY i j
        omega
      obtain ⟨g, hg, S, hS, hE⟩ := ih f' Y' hf'sq htr' hY' hsq''
      refine ⟨g, hg, S, hS.trans (Nat.sub_le _ _), fun E hkE hSE hsqrt hfix i j => ?_⟩
      have : g.map C * Y * g⁻¹.map C = lin • (g.map C * Y' * g⁻¹.map C) := by
        rw [hYs, Matrix.mul_smul, Matrix.smul_mul]
      rw [this, Matrix.smul_apply, smul_eq_mul, hlin]
      exact Subring.mul_mem _ (Subring.sub_mem _ (X_mem_subPoly E) (C_mem_subPoly (hkE hak)))
        (hE E hkE hSE hsqrt hfix i j)
    · have := main_case k₁ (m + 1) f hf Y htr hY hsq htop (fun a h => hroot ⟨a, h⟩)
      rwa [Nat.add_sub_cancel] at this

/-- **Mumford's matrix, all cases.**  A traceless `2 × 2` matrix `Y` of polynomials of degree at
most `m` with `Y² = f`, `f` over an algebraically closed subfield `k₁` and not a square, has a
constant conjugate all of whose coefficients are algebraic over `k₁(y₁, …, y_{m-1})`. -/
theorem exists_conj_coeff_isAlgebraic_of_not_isSquare [IsAlgClosed K] [CharZero K]
    (k₁ : Subfield K) [IsAlgClosed k₁] (m : ℕ) (f : Polynomial k₁) (hf : ¬ IsSquare f)
    (Y : Matrix (Fin 2) (Fin 2) (Polynomial K)) (htr : Y.trace = 0)
    (hY : ∀ i j, (Y i j).natDegree ≤ m)
    (hsq : Y * Y = Matrix.scalar (Fin 2) (f.map k₁.subtype)) :
    ∃ (g : Matrix (Fin 2) (Fin 2) K) (_ : IsUnit g.det) (y : Fin (m - 1) → K),
      ∀ i j d, IsAlgebraic (IntermediateField.adjoin k₁ (Set.range y))
        (((g.map Polynomial.C * Y * g⁻¹.map Polynomial.C) i j).coeff d) := by
  obtain ⟨g, hg, S, hS, hE⟩ := goodConj_all k₁ m f Y hf htr hY hsq
  let y : Fin (m - 1) → K := fun i =>
    if h : (i : ℕ) < S.card then (S.equivFin.symm ⟨i, h⟩ : K) else 0
  have hSy : ∀ x ∈ S, x ∈ Set.range y := by
    intro x hx
    refine ⟨⟨(S.equivFin ⟨x, hx⟩ : ℕ), lt_of_lt_of_le (S.equivFin ⟨x, hx⟩).2 hS⟩, ?_⟩
    simp [y]
  refine ⟨g, hg, y, ?_⟩
  set F := IntermediateField.adjoin k₁ (Set.range y) with hF
  let E : Subfield K := (algebraicClosure F K).toSubfield
  have hmemE : ∀ x : K, x ∈ E ↔ IsAlgebraic F x := fun x => mem_algebraicClosure_iff
  have hFE : ∀ x ∈ F, x ∈ E := fun x hx =>
    (hmemE x).2 (isAlgebraic_algebraMap (⟨x, hx⟩ : F))
  have hsqrt : ∀ a ∈ E, ∀ x : K, x ^ 2 = a → x ∈ E := by
    intro a ha x hx
    rw [hmemE] at ha ⊢
    exact IsAlgebraic.of_pow (n := 2) (by norm_num) (hx ▸ ha)
  have hfix : ∀ x : K, (∀ σ : K ≃+* K, (∀ e ∈ E, σ e = e) → σ x = x) → x ∈ E := by
    intro x hx
    have h1 : IsAlgebraic (algebraicClosure F K) x := by
      refine isAlgebraic_of_finite_orbit (k₁ := algebraicClosure F K) x
        ((Set.finite_singleton x).subset ?_)
      rintro _ ⟨σ, rfl⟩
      exact hx σ.toRingEquiv fun e he => σ.commutes ⟨e, he⟩
    rw [hmemE]
    exact IsAlgebraic.restrictScalars F h1
  intro i j d
  rw [← hmemE]
  exact mem_subPoly.1 (hE E (fun a ha => hFE a (F.algebraMap_mem ⟨a, ha⟩))
    (fun x hx => hFE x (IntermediateField.subset_adjoin _ _ (hSy x hx))) hsqrt hfix i j) d

/-- The statement of the brief (the hypotheses `hm`, `hdeg` are not needed). -/
theorem exists_conj_coeff_isAlgebraic [IsAlgClosed K] [CharZero K]
    (k₁ : Subfield K) [IsAlgClosed k₁] (m : ℕ) (_hm : 1 ≤ m) (f : Polynomial k₁)
    (hf : ¬ IsSquare f) (_hdeg : f.natDegree ≤ 2 * m)
    (Y : Matrix (Fin 2) (Fin 2) (Polynomial K)) (htr : Y.trace = 0)
    (hY : ∀ i j, (Y i j).natDegree ≤ m)
    (hsq : Y * Y = Matrix.scalar (Fin 2) (f.map k₁.subtype)) :
    ∃ (g : Matrix (Fin 2) (Fin 2) K) (_ : IsUnit g.det) (y : Fin (m - 1) → K),
      ∀ i j d, IsAlgebraic (IntermediateField.adjoin k₁ (Set.range y))
        (((g.map Polynomial.C * Y * g⁻¹.map Polynomial.C) i j).coeff d) :=
  exists_conj_coeff_isAlgebraic_of_not_isSquare k₁ m f hf Y htr hY hsq

end AbelianPetri.Spectral
