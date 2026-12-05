/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import Mathlib

/-!
# Mumford's matrix `Y`, `Y² = f`: coefficients algebraic over `k₁` and `m - 1` elements

Write a conjugate of `Y` as `[[V, W], [U, -V]]`, so `V² + U W = f`, with `deg ≤ m` entries.

## What is proved (the generic stratum)

`exists_conj_coeff_isAlgebraic_generic`: if some constant conjugate `Z = g Y g⁻¹` has
`U = Z₁₀` monic of degree exactly `m`, squarefree, coprime to `f`, with a root `l₀ ∈ k₁` where
`W = Z₀₁` also vanishes, then all coefficients of `Z` are algebraic over `k₁(y)` for
`y` = the `m - 1` other roots of `U`.  Proof: `V mod U` is the Lagrange interpolation of the
values `V(r) = ±√f(r)` at the roots `r` of `U`; `V = V₀ + c U` (`deg V ≤ deg U`); and `W(l₀) = 0`
fixes `c = W₀(l₀) / (2 V(l₀))`, `W₀ = (f - V₀²) / U` (`V(l₀)² = f(l₀) ≠ 0` by coprimality).
The core (`core`) is stated for an abstract subfield `E ⊇ k₁` closed under square roots.

## What is NOT proved

The general statement, with none of the restrictions below, is
`exists_conj_coeff_isAlgebraic` in `MumfordMatrixFull.lean`; what follows describes this file only.

The theorem of the brief (`∃ g y, ...` from `¬ IsSquare f`, `deg f ≤ 2m`, `deg ≤ m` only):
the strata `U` with repeated roots, `U` and `f` with a common root, and `deg U < m`
(a root of `U` at `∞`) are open here.  Also the existence of `g` with `U(l₀) = W(l₀) = 0`
(diagonalising `Y(l₀)`) is not formalised: it is the hypothesis `hgen`.

## The hand check, `m = 2` (done before proving)

Count: fixed `f`, the set of `(V, U, W)` with `deg ≤ m` and `V² + U W = f` has dimension
`≥ 3(m+1) - (2m+1) = m + 2`; modulo `PGL₂` (acting freely, as `Y` is not a polynomial multiple
of a constant matrix when `f` is not a square) one expects `m - 1`.  Stratum by stratum, with
`l₀` a point where `f(l₀) ≠ 0`, `Y(l₀) = diag(s, -s)`, `U` monic.  Think of `U` as a section of
`O(m)` on `P¹`: its zeros are `l₀` and the finite roots (`d = deg U` of them) plus `m - d` at `∞`;
`V` is determined modulo `U` by `V² ≡ f`; the possible freedom is at a root `a` of `U` of
multiplicity `e` where `f` vanishes to order `≥ e` (a root of `f`, possibly `∞`, where `f`
has order `2m - deg f`): `V ≡ 0` mod `(l - a)^⌈e/2⌉`, a free part of dimension `⌊e/2⌋`.
The total number of free parameters is `n + Σ ⌊e_a/2⌋` (n = distinct roots `≠ l₀, ∞`), at most
`Σ e_a ≤ m - e₀ ≤ m - 1` because `1 + ⌊e/2⌋ ≤ e` for `e ≥ 2`.  For `m = 2` the zeros of `U` are
`l₀` and one more point `r ∈ P¹` (or `l₀` twice):
* `deg f = 4`, squarefree: `r` generic (1 parameter, then `V mod U` finite, `c` from `W(l₀)=0`);
  `r` a root of `f`: `e = 1`, free part 0; `r = l₀` double: `V mod (l-l₀)²` by Hensel, `0`
  parameters; `r = ∞` (`deg U = 1`): `V = s + (l-l₀)q`, `deg q ≤ 1`, the degree-3 coefficient of
  `W` gives `q₁² = f₄ ≠ 0`, `q₀` from `W(l₀) = 0`: `0` parameters.
* `f = (l-a)²(l-b)` of degree 3 (`∞` a simple root of `f`): `r` generic: 1 parameter;
  `r = a`: `e = 1`, `0` free; `r = ∞`: `q₁² = 0` so `q₁ = 0`, `q₀` from `W(l₀) = 0`: `0`.
  `Y` divisible by `l - a` is the `m = 1` case, `0` parameters.
* `f` with a double root and degree 4: same, `a` double root of `f`, `e ≤ 1` at `a`.
The bound `m - 1` holds in every stratum for `m = 2` (and the count above for all `m`); no
stratum fails.  Where the order of vanishing at `∞` or a root of `f` exceeds the multiplicity,
the free part has dimension `⌊e/2⌋ ≤ e - 1`, absorbed in the count.

A uniform proof (not formalised, see report): with `Y' ∈ T = ker (v,u,w) ↦ 2Vv + Wu + Uw` the
tangent space, `dim T = m + 2` when `gcd(U,V,W) = 1` and the maximal degree is `m` (Hilbert–Burch),
the three conditions `u(l₀) = w(l₀) = u_d = 0` are independent on the orbit directions, so
`dim ≤ m - 1`; the missing Mathlib piece is `trdeg = dim Der` for finitely generated fields.

Deviation from the brief: the statement there reads `IsAlgebraic F (M i j).coeff d`, which parses
as an application with three arguments; here `IsAlgebraic F ((M i j).coeff d)`.
-/

open Polynomial

namespace AbelianPetri.Spectral

variable {K : Type*} [Field K]

/-- The polynomials over `K` all of whose coefficients lie in the subfield `E`. -/
noncomputable def subPoly (E : Subfield K) : Subring (Polynomial K) :=
  Polynomial.liftsRing E.subtype

theorem mem_subPoly {E : Subfield K} {p : Polynomial K} :
    p ∈ subPoly E ↔ ∀ d, p.coeff d ∈ E := by
  rw [subPoly, ← Polynomial.lifts_iff_liftsRing, Polynomial.lifts_iff_coeff_lifts]
  simp

theorem C_mem_subPoly {E : Subfield K} {a : K} (ha : a ∈ E) : C a ∈ subPoly E := by
  rw [mem_subPoly]; intro d
  rw [Polynomial.coeff_C]; split_ifs
  · exact ha
  · exact E.zero_mem

theorem X_mem_subPoly (E : Subfield K) : (Polynomial.X : Polynomial K) ∈ subPoly E := by
  rw [mem_subPoly]; intro d
  rw [Polynomial.coeff_X]; split_ifs
  · exact E.one_mem
  · exact E.zero_mem

theorem eval_mem {E : Subfield K} {p : Polynomial K} (hp : p ∈ subPoly E) {a : K} (ha : a ∈ E) :
    p.eval a ∈ E := by
  rw [Polynomial.eval_eq_sum_range]
  exact E.sum_mem fun d _ => E.mul_mem ((mem_subPoly.1 hp) d) (E.pow_mem ha d)

theorem divByMonic_mem {E : Subfield K} {p q : Polynomial K} (hp : p ∈ subPoly E)
    (hq : q ∈ subPoly E) (hm : q.Monic) : p /ₘ q ∈ subPoly E := by
  obtain ⟨P, hP⟩ := (Polynomial.lifts_iff_liftsRing _ _).2 hp
  obtain ⟨Q, hQ⟩ := (Polynomial.lifts_iff_liftsRing _ _).2 hq
  have hP' : P.map E.subtype = p := by rw [← hP]; rfl
  have hQ' : Q.map E.subtype = q := by rw [← hQ]; rfl
  have hQm : Q.Monic := by
    refine (Polynomial.monic_map_iff (f := E.subtype)).1 ?_
    rw [hQ']; exact hm
  have := Polynomial.map_divByMonic E.subtype (p := P) hQm
  rw [hP', hQ'] at this
  exact ⟨P /ₘ Q, this⟩


open scoped Classical in
theorem interp_mem {E : Subfield K} (s : Finset K) (hs : ∀ a ∈ s, a ∈ E) (r : K → K)
    (hr : ∀ a ∈ s, r a ∈ E) : Lagrange.interpolate s id r ∈ subPoly E := by
  rw [Lagrange.interpolate_apply]
  refine Subring.sum_mem _ fun i hi => Subring.mul_mem _ (C_mem_subPoly (hr i hi)) ?_
  unfold Lagrange.basis
  refine Subring.prod_mem _ fun j hj => ?_
  unfold Lagrange.basisDivisor
  have hi' := hs i hi
  have hj' := hs j (Finset.mem_of_mem_erase hj)
  exact Subring.mul_mem _ (C_mem_subPoly (E.inv_mem (E.sub_mem hi' hj')))
    (Subring.sub_mem _ (X_mem_subPoly E) (C_mem_subPoly hj'))

open scoped Classical in
theorem core {E : Subfield K} {f : Polynomial K} (hf : f ∈ subPoly E)
    (hsqrt : ∀ a ∈ E, ∀ x : K, x ^ 2 = a → x ∈ E)
    {U V W : Polynomial K} (hU : U.Monic) (hUsq : Squarefree U)
    (hroots : ∀ r ∈ U.roots, r ∈ E) (hVd : V.natDegree ≤ U.natDegree)
    (hrel : V ^ 2 + U * W = f) (hcop : IsCoprime U f) {l₀ : K} (hl₀E : l₀ ∈ E)
    (hU0 : U.eval l₀ = 0) (hW0 : W.eval l₀ = 0) [IsAlgClosed K] [CharZero K] :
    U ∈ subPoly E ∧ V ∈ subPoly E ∧ W ∈ subPoly E := by
  have hU0' : U ≠ 0 := hU.ne_zero
  have hUE : U ∈ subPoly E := by
    rw [← Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hU
      IsAlgClosed.card_roots_eq_natDegree]
    refine Subring.multiset_prod_mem _ _ fun a ha => ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 ha
    exact Subring.sub_mem _ (X_mem_subPoly E) (C_mem_subPoly (hroots r hr))
  have hnd : U.roots.Nodup := Polynomial.nodup_roots
    ((PerfectField.separable_iff_squarefree).2 hUsq)
  -- division of V by U
  set V₀ := V %ₘ U with hV₀
  set q := V /ₘ U with hq
  have hVdec : V = V₀ + U * q := (Polynomial.modByMonic_add_div V U).symm
  have hqdeg : q.natDegree ≤ 0 := by
    rw [hq, Polynomial.natDegree_divByMonic V hU]; omega
  obtain ⟨c, hc⟩ : ∃ c, q = C c := ⟨q.coeff 0, Polynomial.eq_C_of_natDegree_le_zero hqdeg⟩
  -- values at the roots
  have hval : ∀ r ∈ U.roots, V₀.eval r = V.eval r := by
    intro r hr
    have hr0 : U.eval r = 0 := (Polynomial.mem_roots hU0').1 hr
    conv_rhs => rw [hVdec]
    simp [hr0]
  have hvalE : ∀ r ∈ U.roots, V₀.eval r ∈ E := by
    intro r hr
    have hr0 : U.eval r = 0 := (Polynomial.mem_roots hU0').1 hr
    have h2 : (V.eval r) ^ 2 = f.eval r := by
      have := congrArg (Polynomial.eval r) hrel
      simpa [hr0] using this
    rw [hval r hr]
    exact hsqrt _ (eval_mem hf (hroots r hr)) _ h2
  have hcard : (U.roots.toFinset).card = U.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hnd]; exact IsAlgClosed.card_roots_eq_natDegree
  have hV₀deg : V₀.degree < ((U.roots.toFinset).card : WithBot ℕ) := by
    rw [hcard]
    exact (Polynomial.degree_modByMonic_lt V hU).trans_eq (Polynomial.degree_eq_natDegree hU0')
  have hV₀I : V₀ = Lagrange.interpolate U.roots.toFinset id (fun r => V₀.eval r) := by
    refine Lagrange.eq_interpolate_of_eval_eq (s := U.roots.toFinset) (v := id)
      (r := fun r => V₀.eval r) (hvs := Function.injective_id.injOn)
      (degree_f_lt := hV₀deg) (eval_f := ?_)
    intro i hi; rfl
  have hV₀E : V₀ ∈ subPoly E := by
    rw [hV₀I]
    exact interp_mem _ (fun a ha => hroots a (Multiset.mem_toFinset.1 ha)) _
      (fun a ha => hvalE a (Multiset.mem_toFinset.1 ha))
  -- the cofactor W₀
  have hfV₀ : f - V₀ ^ 2 ∈ subPoly E := Subring.sub_mem _ hf (Subring.pow_mem _ hV₀E 2)
  set W₀ := (f - V₀ ^ 2) /ₘ U with hW₀
  have hW₀E : W₀ ∈ subPoly E := divByMonic_mem hfV₀ hUE hU
  have hmul : f - V₀ ^ 2 = U * (2 * V₀ * C c + U * C c ^ 2 + W) := by
    have : f = V ^ 2 + U * W := hrel.symm
    rw [this, hVdec, hc]; ring
  have hW₀eq : W₀ = 2 * V₀ * C c + U * C c ^ 2 + W := by
    rw [hW₀, hmul]; exact Polynomial.mul_divByMonic_cancel_left _ hU
  -- evaluate at l₀
  have hf0 : f.eval l₀ ≠ 0 := by
    obtain ⟨a, b, hab⟩ := hcop
    have := congrArg (Polynomial.eval l₀) hab
    simp only [Polynomial.eval_add, Polynomial.eval_mul, hU0, mul_zero, zero_add,
      Polynomial.eval_one] at this
    intro h; rw [h] at this; simp at this
  have hl₀root : l₀ ∈ U.roots := (Polynomial.mem_roots hU0').2 hU0
  have hV₀l : V₀.eval l₀ ≠ 0 := by
    intro h
    have h1 : (V.eval l₀) ^ 2 = f.eval l₀ := by
      have := congrArg (Polynomial.eval l₀) hrel
      simpa [hU0] using this
    rw [← hval l₀ hl₀root, h] at h1
    exact hf0 (by rw [← h1]; ring)
  have h2E : (2 : K) ∈ E := by
    simp
  have hcE : c ∈ E := by
    have := congrArg (Polynomial.eval l₀) hW₀eq
    simp only [Polynomial.eval_add, Polynomial.eval_mul, hU0, hW0, add_zero,
      Polynomial.eval_C, Polynomial.eval_ofNat] at this
    have h2 : c = (W₀.eval l₀) / (2 * V₀.eval l₀) := by
      field_simp
      linear_combination -this
    rw [h2]
    exact E.div_mem (eval_mem hW₀E hl₀E) (E.mul_mem (h2E) (eval_mem hV₀E hl₀E))
  refine ⟨hUE, ?_, ?_⟩
  · have : V = V₀ + U * C c := by rw [hVdec, hc]
    rw [this]
    exact Subring.add_mem _ hV₀E (Subring.mul_mem _ hUE (C_mem_subPoly hcE))
  · have : W = W₀ - 2 * V₀ * C c - U * C c ^ 2 := by rw [hW₀eq]; ring
    rw [this]
    refine Subring.sub_mem _ (Subring.sub_mem _ hW₀E ?_) ?_
    · exact Subring.mul_mem _ (Subring.mul_mem _ (by simp)
        hV₀E) (C_mem_subPoly hcE)
    · exact Subring.mul_mem _ hUE (Subring.pow_mem _ (C_mem_subPoly hcE) 2)


theorem natDegree_conj_le (a b : Matrix (Fin 2) (Fin 2) K)
    (Y : Matrix (Fin 2) (Fin 2) (Polynomial K)) (m : ℕ)
    (hY : ∀ i j, (Y i j).natDegree ≤ m) (i j : Fin 2) :
    ((a.map Polynomial.C * Y * b.map Polynomial.C) i j).natDegree ≤ m := by
  have h1 : ∀ (c : K) (p : Polynomial K) (d : K), (C c * p * C d).natDegree ≤ p.natDegree := by
    intro c p d
    refine (Polynomial.natDegree_mul_le).trans ?_
    simp only [Polynomial.natDegree_C, add_zero]
    exact (Polynomial.natDegree_mul_le).trans (by simp)
  rw [Matrix.mul_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ => ?_
  simp only [Matrix.map_apply]
  exact (h1 _ _ _).trans (hY l k)


open scoped Classical in
theorem exists_conj_coeff_isAlgebraic_generic [IsAlgClosed K] [CharZero K]
    (k₁ : Subfield K) (m : ℕ) (f : Polynomial k₁)
    (Y : Matrix (Fin 2) (Fin 2) (Polynomial K)) (htr : Y.trace = 0)
    (hY : ∀ i j, (Y i j).natDegree ≤ m)
    (hsq : Y * Y = Matrix.scalar (Fin 2) (f.map k₁.subtype))
    (hgen : ∃ g : Matrix (Fin 2) (Fin 2) K, IsUnit g.det ∧ ∃ l₀ ∈ k₁,
      ((g.map Polynomial.C * Y * g⁻¹.map Polynomial.C) 1 0).Monic ∧
      ((g.map Polynomial.C * Y * g⁻¹.map Polynomial.C) 1 0).natDegree = m ∧
      Squarefree ((g.map Polynomial.C * Y * g⁻¹.map Polynomial.C) 1 0) ∧
      IsCoprime ((g.map Polynomial.C * Y * g⁻¹.map Polynomial.C) 1 0) (f.map k₁.subtype) ∧
      ((g.map Polynomial.C * Y * g⁻¹.map Polynomial.C) 1 0).eval l₀ = 0 ∧
      ((g.map Polynomial.C * Y * g⁻¹.map Polynomial.C) 0 1).eval l₀ = 0) :
    ∃ (g : Matrix (Fin 2) (Fin 2) K) (_ : IsUnit g.det) (y : Fin (m - 1) → K),
      ∀ i j d, IsAlgebraic (IntermediateField.adjoin k₁ (Set.range y))
        (((g.map Polynomial.C * Y * g⁻¹.map Polynomial.C) i j).coeff d) := by
  obtain ⟨g, hg, l₀, hl₀, hmon, hdeg, hsqf, hcop, hU0, hW0⟩ := hgen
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
  have hZsq : Z * Z = Matrix.scalar (Fin 2) (f.map k₁.subtype) := by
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
  have hrel : Z 0 0 ^ 2 + Z 1 0 * Z 0 1 = f.map k₁.subtype := by
    have := congrFun (congrFun hZsq 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply, Matrix.diagonal_apply_eq]
      at this
    rw [← this]; ring
  -- the other roots of `U`
  set U := Z 1 0 with hU
  have hroots_card : Multiset.card U.roots = m := by
    rw [IsAlgClosed.card_roots_eq_natDegree, hdeg]
  have hU0' : U ≠ 0 := hmon.ne_zero
  have hl₀root : l₀ ∈ U.roots := (Polynomial.mem_roots hU0').2 hU0
  set L := (U.roots.erase l₀).toList with hL
  have hLlen : L.length = m - 1 := by
    rw [hL, Multiset.length_toList, Multiset.card_erase_of_mem hl₀root, hroots_card]
    rfl
  let y : Fin (m - 1) → K := fun i => L.get (Fin.cast hLlen.symm i)
  refine ⟨g, hg, y, ?_⟩
  set F := IntermediateField.adjoin k₁ (Set.range y) with hF
  let E : Subfield K := (algebraicClosure F K).toSubfield
  have hmemE : ∀ x : K, x ∈ E ↔ IsAlgebraic F x := fun x => mem_algebraicClosure_iff
  have hk₁E : ∀ a ∈ k₁, a ∈ E := by
    intro a ha
    rw [hmemE]
    have : a ∈ F := F.algebraMap_mem ⟨a, ha⟩
    exact isAlgebraic_algebraMap (⟨a, this⟩ : F)
  have hyE : ∀ i, y i ∈ E := by
    intro i
    rw [hmemE]
    have : y i ∈ F := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
    exact isAlgebraic_algebraMap (⟨y i, this⟩ : F)
  have hsqrt : ∀ a ∈ E, ∀ x : K, x ^ 2 = a → x ∈ E := by
    intro a ha x hx
    rw [hmemE] at ha ⊢
    exact IsAlgebraic.of_pow (n := 2) (by norm_num) (hx ▸ ha)
  have hroots : ∀ r ∈ U.roots, r ∈ E := by
    intro r hr
    by_cases h : r = l₀
    · exact hk₁E _ (h ▸ hl₀)
    · have h1 : r ∈ L := by
        rw [hL, Multiset.mem_toList]; exact Multiset.mem_erase_of_ne h |>.2 hr
      obtain ⟨i, hi⟩ := List.mem_iff_get.1 h1
      have : r = y ⟨i, by omega⟩ := by
        rw [← hi]; rfl
      rw [this]; exact hyE _
  have hfE : f.map k₁.subtype ∈ subPoly E := by
    rw [mem_subPoly]; intro d
    rw [Polynomial.coeff_map]
    exact hk₁E _ (f.coeff d).2
  have hVd : (Z 0 0).natDegree ≤ U.natDegree := by
    rw [hdeg]; exact natDegree_conj_le g g⁻¹ Y m hY 0 0
  obtain ⟨hUE, hVE, hWE⟩ := core hfE hsqrt hmon hsqf hroots hVd
    hrel hcop (hk₁E _ hl₀) hU0 hW0
  intro i j d
  rw [← hmemE]
  fin_cases i <;> fin_cases j
  · exact mem_subPoly.1 hVE d
  · exact mem_subPoly.1 hWE d
  · exact mem_subPoly.1 hUE d
  · change (Z 1 1).coeff d ∈ E
    rw [h11, Polynomial.coeff_neg]
    exact E.neg_mem (mem_subPoly.1 hVE d)

end AbelianPetri.Spectral
