/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Plane curves: a closed relation with almost-single-valued fibres contains a Möbius graph

Pure algebra over `ℂ`, for step 4 of G1 (`NormaliseG1Core`). Points of `ℂ²` are `(x, y)`;
a polynomial `F : ℂ[X][Y]` is evaluated by `evalEval x y F` (`x` the inner variable).

## Main results

* `finite_common_zeros`: `f` irreducible of positive degree in `Y`, `f ∤ g` ⇒ finitely many
  common zeros (Gauss lemma, resultant over `ℂ(X)`).
* `evalEval_swap`: `Bivariate.swap` exchanges the two coordinates of the point.
* `natDegree_eq_one`: an irreducible `f` whose zero set lies in a set `R` with all but
  finitely many vertical fibres at most one point has degree one in `Y`.
* `exists_mobius_of_isPlaneClosed`: a closed (`IsPlaneClosed`), infinite `R ⊆ ℂ²` with finite
  fibres in both directions, almost all of them subsingletons, contains `((a y + b)/(c y + d), y)`
  for infinitely many `y`, with `ad - bc ≠ 0`.

## Not proved here

Nothing is assumed; the scheme-theoretic inputs (closedness of the coincidence relation of two
incidences, its infinitude, the fibre bounds) are the hypotheses of `NormaliseG1Core`.
-/
open Polynomial
open scoped Polynomial.Bivariate

namespace AbelianPetri.Spectral.PlaneCurve

/-- `p(x, y)` as the evaluation at `y` of `p` with coefficients evaluated at `x`. -/
theorem evalEval_eq_eval_map (x y : ℂ) (p : ℂ[X][Y]) :
    evalEval x y p = (p.map (evalRingHom x)).eval y := by
  rw [eval_map, ← coe_evalEvalRingHom, evalEvalRingHom_eq]
  rfl

/-- Swapping the variables swaps the point. -/
theorem evalEval_swap (x y : ℂ) (p : ℂ[X][Y]) :
    evalEval x y (Bivariate.swap p) = evalEval y x p := by
  have h : (evalEvalRingHom x y).comp (Bivariate.swap (R := ℂ)).toRingHom =
      evalEvalRingHom y x := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · have h' : ((evalEvalRingHom x y).comp (Bivariate.swap (R := ℂ)).toRingHom).comp C =
          (evalEvalRingHom y x).comp C := by
        refine Polynomial.ringHom_ext (fun c => ?_) ?_
        · simp [Bivariate.swap_C_C]
        · simp [Bivariate.swap_X]
      exact congrArg (fun f : ℂ[X] →+* ℂ => f a) h'
    · simp [Bivariate.swap_Y]
  exact congrArg (fun f : ℂ[X][Y] →+* ℂ => f p) h

/-- **A polynomial with one root, of degree `≥ 2`, has a multiple root.** -/
theorem exists_isRoot_derivative {g : ℂ[X]} (hg : 2 ≤ g.natDegree)
    (hs : {x | g.eval x = 0}.Subsingleton) :
    ∃ x, g.IsRoot x ∧ (derivative g).IsRoot x := by
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg
  have hcard : g.roots.card = g.natDegree := IsAlgClosed.card_roots_eq_natDegree
  obtain ⟨x, hx⟩ : ∃ x, x ∈ g.roots :=
    Multiset.card_pos_iff_exists_mem.1 (by omega)
  have hxr : g.IsRoot x := (mem_roots hg0).1 hx
  have hall : ∀ y ∈ g.roots, y = x := fun y hy =>
    hs ((mem_roots hg0).1 hy) hxr
  have hc : g.roots.count x = g.roots.card := Multiset.count_eq_card.2 fun y hy => (hall y hy).symm
  have hm : 1 < g.rootMultiplicity x := by
    rw [← count_roots, hc, hcard]; omega
  exact ⟨x, ((one_lt_rootMultiplicity_iff_isRoot hg0).1 hm)⟩

/-- **Two plane curves without a common component meet in finitely many points.** For `f`
irreducible of positive degree in `Y` and `f ∤ g`: `f`, `g` are coprime over `ℂ(X)` (Gauss), so
`f u + g v = C r` with `r ≠ 0` (the resultant); a common zero has `x` a root of `r`, and over
each such `x` the polynomial `f(x, ·)` is not zero (else `X - x` would divide `f`). -/
theorem finite_common_zeros {f g : ℂ[X][Y]} (hf : Irreducible f) (hdeg : 0 < f.natDegree)
    (hfg : ¬ f ∣ g) :
    {r : ℂ × ℂ | evalEval r.1 r.2 f = 0 ∧ evalEval r.1 r.2 g = 0}.Finite := by
  classical
  let K := FractionRing ℂ[X]
  have hprim : f.IsPrimitive := hf.isPrimitive hdeg.ne'
  have hirr : Irreducible (f.map (algebraMap ℂ[X] K)) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map).1 hf
  have hndvd : ¬ f.map (algebraMap ℂ[X] K) ∣ g.map (algebraMap ℂ[X] K) := fun h =>
    hfg (hprim.dvd_of_fraction_map_dvd_fraction_map h)
  have hcop : IsCoprime (f.map (algebraMap ℂ[X] K)) (g.map (algebraMap ℂ[X] K)) :=
    hirr.coprime_iff_not_dvd.2 hndvd
  have hinj : Function.Injective (algebraMap ℂ[X] K) := IsFractionRing.injective ℂ[X] K
  have hres : f.resultant g ≠ 0 := by
    intro h0
    apply resultant_ne_zero _ _ hcop
    rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj,
      resultant_map_map, h0, map_zero]
  obtain ⟨u, v, -, -, huv⟩ := exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl
    (Or.inl hdeg.ne')
  -- over each `x`, `f(x, ·) ≠ 0`
  have hfx : ∀ x : ℂ, f.map (evalRingHom x) ≠ 0 := by
    intro x h0
    have hdvd : C (Polynomial.X - C x) ∣ f := by
      rw [C_dvd_iff_dvd_coeff]
      intro i
      have : (f.map (evalRingHom x)).coeff i = 0 := by rw [h0, coeff_zero]
      rw [coeff_map, coe_evalRingHom] at this
      exact dvd_iff_isRoot.2 this
    obtain ⟨w, hw⟩ := hdvd
    rcases hf.isUnit_or_isUnit hw with h1 | h1
    · exact not_isUnit_X_sub_C x (isUnit_C.1 h1)
    · have : f.natDegree = 0 := by
        rw [hw]
        exact Nat.le_zero.1 ((natDegree_C_mul_le _ _).trans (natDegree_eq_zero_of_isUnit h1).le)
      omega
  refine ((f.resultant g).roots.toFinset.finite_toSet.biUnion fun x _ =>
    (((f.map (evalRingHom x)).roots.toFinset.finite_toSet).image fun y => (x, y))).subset ?_
  rintro ⟨x, y⟩ ⟨h1, h2⟩
  have hx : (f.resultant g).eval x = 0 := by
    have := congrArg (evalEval x y) huv
    rw [evalEval_add, evalEval_mul, evalEval_mul, h1, h2, evalEval_C] at this
    simpa using this.symm
  refine Set.mem_biUnion (x := x) ?_ ⟨y, ?_, rfl⟩
  · exact Finset.mem_coe.2 (Multiset.mem_toFinset.2 ((mem_roots hres).2 hx))
  · rw [evalEval_eq_eval_map] at h1
    exact Finset.mem_coe.2 (Multiset.mem_toFinset.2 ((mem_roots (hfx x)).2 h1))


/-- **A closed subset of the plane**: the common zeros of a set of polynomials. -/
def IsPlaneClosed (R : Set (ℂ × ℂ)) : Prop :=
  ∃ I : Set ℂ[X][Y], R = {r | ∀ F ∈ I, evalEval r.1 r.2 F = 0}

/-- **An irreducible factor carrying infinitely many points.** -/
theorem exists_irreducible_factor {F : ℂ[X][Y]} (hF : F ≠ 0) {S : Set (ℂ × ℂ)}
    (hS : S.Infinite) (hFS : ∀ r ∈ S, evalEval r.1 r.2 F = 0) :
    ∃ F₀, Irreducible F₀ ∧ F₀ ∣ F ∧ {r ∈ S | evalEval r.1 r.2 F₀ = 0}.Infinite := by
  induction F using WfDvdMonoid.induction_on_irreducible generalizing S with
  | zero => exact absurd rfl hF
  | unit u hu =>
    obtain ⟨r, hr⟩ := hS.nonempty
    exact absurd (hFS r hr) ((hu.map (evalEvalRingHom r.1 r.2)).ne_zero)
  | mul a i ha hi ih =>
    by_cases hinf : {r ∈ S | evalEval r.1 r.2 i = 0}.Infinite
    · exact ⟨i, hi, dvd_mul_right i a, hinf⟩
    · have hS' : {r ∈ S | evalEval r.1 r.2 i ≠ 0}.Infinite := by
        refine fun hfin => hS ((Set.not_infinite.1 hinf).union hfin |>.subset fun r hr => ?_)
        by_cases h : evalEval r.1 r.2 i = 0
        · exact Or.inl ⟨hr, h⟩
        · exact Or.inr ⟨hr, h⟩
      obtain ⟨F₀, h₀, hdvd, hinf₀⟩ := ih ha hS' fun r hr => by
        have := hFS r hr.1
        rw [evalEval_mul] at this
        exact (mul_eq_zero.1 this).resolve_left hr.2
      exact ⟨F₀, h₀, hdvd.trans (dvd_mul_left a i),
        hinf₀.mono fun r hr => ⟨hr.1.1, hr.2⟩⟩

/-- **Positive degree in `Y`** for an irreducible `f` vanishing at infinitely many points of a
set `R` with finite vertical fibres. -/
theorem natDegree_pos_of_fibres {f : ℂ[X][Y]} (hf : Irreducible f) {R : Set (ℂ × ℂ)}
    (hS : {r ∈ R | evalEval r.1 r.2 f = 0}.Infinite) (hv : ∀ x, {y | (x, y) ∈ R}.Finite) :
    0 < f.natDegree := by
  classical
  by_contra h0
  have hf0 : f = C (f.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
  have hg : f.coeff 0 ≠ 0 := fun h => hf.ne_zero (by rw [hf0, h, map_zero])
  refine hS (((f.coeff 0).roots.toFinset.finite_toSet.biUnion fun x _ =>
    (hv x).image fun y => (x, y)).subset ?_)
  rintro ⟨x, y⟩ ⟨hr, he⟩
  rw [hf0, evalEval_C] at he
  exact Set.mem_biUnion (x := x) (Finset.mem_coe.2 (Multiset.mem_toFinset.2
    ((mem_roots hg).2 he))) ⟨y, hr, rfl⟩

/-- **Degree one in `Y`.** An irreducible `f` of positive degree whose zeros lie in `R`, where
all but finitely many vertical fibres of `R` have at most one point, has degree one in `Y`:
otherwise, over a general `x`, `f(x, ·)` has degree `≥ 2` and one root, hence a multiple root
(`exists_isRoot_derivative`), a common zero with `∂f/∂Y`, of which there are finitely many
(`finite_common_zeros`). -/
theorem natDegree_eq_one {f : ℂ[X][Y]} (hf : Irreducible f) (hpos : 0 < f.natDegree)
    {R : Set (ℂ × ℂ)} (hR : ∀ r : ℂ × ℂ, evalEval r.1 r.2 f = 0 → r ∈ R)
    (hv1 : {x | ¬ {y | (x, y) ∈ R}.Subsingleton}.Finite) : f.natDegree = 1 := by
  classical
  by_contra hne
  have h2 : 2 ≤ f.natDegree := by omega
  set D := derivative f with hD
  have hD0 : D ≠ 0 := by
    intro h0
    have h1 : D.coeff (f.natDegree - 1) = 0 := by rw [h0, coeff_zero]
    rw [hD, coeff_derivative, Nat.sub_add_cancel (by omega)] at h1
    rcases mul_eq_zero.1 h1 with h1 | h1
    · exact leadingCoeff_ne_zero.2 hf.ne_zero h1
    · have : ((f.natDegree - 1 : ℕ) : ℂ[X]) + 1 = ((f.natDegree : ℕ) : ℂ[X]) := by
        rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega)]
      rw [this] at h1
      exact (Nat.cast_ne_zero.2 (by omega : f.natDegree ≠ 0)) h1
  have hnd : ¬ f ∣ D := fun h =>
    (natDegree_derivative_lt (by omega : f.natDegree ≠ 0)).not_ge (natDegree_le_of_dvd h hD0)
  have hCZ := finite_common_zeros hf hpos hnd
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hf.ne_zero
  have hbad : (({x | ¬ {y | (x, y) ∈ R}.Subsingleton} ∪ (f.leadingCoeff.roots.toFinset : Set ℂ))
      ∪ Prod.fst '' {r : ℂ × ℂ | evalEval r.1 r.2 f = 0 ∧ evalEval r.1 r.2 D = 0}).Finite :=
    (hv1.union (Finset.finite_toSet _)).union (hCZ.image _)
  obtain ⟨x, hx⟩ := Set.infinite_univ.exists_notMem_finite hbad
  have hx1 : x ∉ {x | ¬ {y | (x, y) ∈ R}.Subsingleton} := fun h => hx.2 (Or.inl (Or.inl h))
  have hx2 : x ∉ (f.leadingCoeff.roots.toFinset : Set ℂ) := fun h => hx.2 (Or.inl (Or.inr h))
  have hx3 : x ∉ Prod.fst '' {r : ℂ × ℂ | evalEval r.1 r.2 f = 0 ∧ evalEval r.1 r.2 D = 0} :=
    fun h => hx.2 (Or.inr h)
  have hlcx : (evalRingHom x) f.leadingCoeff ≠ 0 := by
    intro h0
    exact hx2 (Finset.mem_coe.2 (Multiset.mem_toFinset.2 ((mem_roots hlc).2 h0)))
  have hdg : (f.map (evalRingHom x)).natDegree = f.natDegree :=
    natDegree_map_of_leadingCoeff_ne_zero _ hlcx
  have hsub : {y | (f.map (evalRingHom x)).eval y = 0}.Subsingleton := by
    refine (not_not.1 hx1).anti fun y hy => hR (x, y) ?_
    rw [evalEval_eq_eval_map]
    exact hy
  obtain ⟨y, hy1, hy2⟩ := exists_isRoot_derivative (hdg ▸ h2) hsub
  refine hx3 ⟨(x, y), ⟨?_, ?_⟩, rfl⟩
  · rw [evalEval_eq_eval_map]; exact hy1
  · rw [evalEval_eq_eval_map, hD, ← derivative_map]
    exact hy2

/-- `natDegree (swap (C A * Y + C B)) ≤ 1` forces `A` and `B` of degree `≤ 1`. -/
theorem natDegree_le_one_of_swap {A B : ℂ[X]}
    (h : (Bivariate.swap (C A * Polynomial.X + C B)).natDegree ≤ 1) :
    A.natDegree ≤ 1 ∧ B.natDegree ≤ 1 := by
  have hs : Bivariate.swap (C A * Polynomial.X + C B) =
      A.map C * C Polynomial.X + B.map C := by
    rw [map_add, map_mul, Bivariate.swap_C, Bivariate.swap_C, Bivariate.swap_Y]
  rw [hs] at h
  have hk : ∀ k, 1 < k → C (A.coeff k) * Polynomial.X + C (B.coeff k) = 0 := fun k hk => by
    have := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h hk)
    rwa [coeff_add, coeff_mul_C, coeff_map, coeff_map] at this
  refine ⟨natDegree_le_iff_coeff_eq_zero.2 fun k hk' => ?_,
    natDegree_le_iff_coeff_eq_zero.2 fun k hk' => ?_⟩
  · have := congrArg (coeff · 1) (hk k (by exact_mod_cast hk'))
    simpa using this
  · have := congrArg (coeff · 0) (hk k (by exact_mod_cast hk'))
    simpa using this

/-- **A closed plane set whose fibres are almost all at most one point contains infinitely
many points of a Möbius graph.** Let `R ⊆ ℂ²` be closed (`IsPlaneClosed`) and infinite, with
finite fibres in both directions, all but finitely many of them with at most one point. Then
there are `a, b, c, d`, `ad - bc ≠ 0`, with `((a y + b)/(c y + d), y) ∈ R` for infinitely
many `y`. Proof: an irreducible factor `F₀` of a nonzero equation of `R` vanishing at infinitely
many points of `R`; every equation of `R` is divisible by it (`finite_common_zeros`), so
`F₀ = 0` lies in `R`; it has degree one in `Y` and in `X` (`natDegree_eq_one`, also after
`Bivariate.swap`), `F₀ = (α x + γ) y + (β x + δ)`, `αδ - βγ ≠ 0` by irreducibility and the
finiteness of the horizontal fibres; and `x = -(γ y + δ)/(α y + β)` on `F₀ = 0`. -/
theorem exists_mobius_of_isPlaneClosed {R : Set (ℂ × ℂ)} (hR : IsPlaneClosed R)
    (hinf : R.Infinite) (hv : ∀ x, {y | (x, y) ∈ R}.Finite) (hh : ∀ y, {x | (x, y) ∈ R}.Finite)
    (hv1 : {x | ¬ {y | (x, y) ∈ R}.Subsingleton}.Finite)
    (hh1 : {y | ¬ {x | (x, y) ∈ R}.Subsingleton}.Finite) :
    ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧
      {y : ℂ | c * y + d ≠ 0 ∧ ((a * y + b) / (c * y + d), y) ∈ R}.Infinite := by
  classical
  obtain ⟨I, rfl⟩ := hR
  -- a nonzero equation
  obtain ⟨F, hFI, hF0⟩ : ∃ F ∈ I, F ≠ 0 := by
    by_contra h
    push Not at h
    refine Set.infinite_univ (hv 0 |>.subset fun y _ => ?_)
    intro F hF
    rw [h F hF]
    simp
  obtain ⟨F₀, hirr, -, hS₀⟩ := exists_irreducible_factor hF0 hinf fun r hr => hr F hFI
  set R : Set (ℂ × ℂ) := {r | ∀ F ∈ I, evalEval r.1 r.2 F = 0} with hRdef
  have hpos : 0 < F₀.natDegree := natDegree_pos_of_fibres hirr hS₀ hv
  -- `F₀ = 0` lies in `R`
  have hsub : ∀ r : ℂ × ℂ, evalEval r.1 r.2 F₀ = 0 → r ∈ R := by
    intro r hr G hG
    by_cases hdvd : F₀ ∣ G
    · obtain ⟨u, rfl⟩ := hdvd
      rw [evalEval_mul, hr, zero_mul]
    · exact absurd ((finite_common_zeros hirr hpos hdvd).subset fun s hs => ⟨hs.2, hs.1 G hG⟩)
        hS₀
  have h1 : F₀.natDegree = 1 := natDegree_eq_one hirr hpos hsub hv1
  -- the swapped curve
  set G₀ := Bivariate.swap F₀ with hG₀
  have hirr' : Irreducible G₀ := (MulEquiv.irreducible_iff (Bivariate.swap (R := ℂ))).2 hirr
  let R' : Set (ℂ × ℂ) := {r | (r.2, r.1) ∈ R}
  have hS₀' : {r ∈ R' | evalEval r.1 r.2 G₀ = 0}.Infinite := by
    refine ((hS₀.image Prod.swap_injective.injOn)).mono ?_
    rintro _ ⟨⟨x, y⟩, ⟨hr, he⟩, rfl⟩
    refine ⟨hr, ?_⟩
    simp only [Prod.swap_prod_mk]
    rw [hG₀, evalEval_swap]
    exact he
  have hpos' : 0 < G₀.natDegree := natDegree_pos_of_fibres hirr' hS₀' fun y => hh y
  have h1' : G₀.natDegree = 1 := natDegree_eq_one hirr' hpos' (fun r hr => by
    refine hsub (r.2, r.1) ?_
    rw [hG₀, evalEval_swap] at hr
    exact hr) hh1
  -- the shape of `F₀`
  set A := F₀.coeff 1 with hA
  set B := F₀.coeff 0 with hB
  have hF₀ : F₀ = C A * Polynomial.X + C B := eq_X_add_C_of_natDegree_le_one h1.le
  have hA0 : A ≠ 0 := by
    have := leadingCoeff_ne_zero.2 hirr.ne_zero
    rwa [leadingCoeff, h1] at this
  obtain ⟨hAd, hBd⟩ := natDegree_le_one_of_swap (A := A) (B := B) (by rw [← hF₀, ← hG₀, h1'])
  set α := A.coeff 1
  set γ := A.coeff 0
  set β := B.coeff 1
  set δ := B.coeff 0
  have hAe : A = C α * Polynomial.X + C γ := eq_X_add_C_of_natDegree_le_one hAd
  have hBe : B = C β * Polynomial.X + C δ := eq_X_add_C_of_natDegree_le_one hBd
  have hev : ∀ x y : ℂ, evalEval x y F₀ = (α * x + γ) * y + (β * x + δ) := fun x y => by
    rw [hF₀, evalEval_add, evalEval_mul, evalEval_C, evalEval_C, evalEval_X, hAe, hBe]
    simp
  -- the determinant
  have hdet : α * δ - β * γ ≠ 0 := by
    intro hd
    by_cases hα : α = 0
    · have hγ : γ ≠ 0 := fun hγ => hA0 (by rw [hAe, hα, hγ]; simp)
      have hβ : β = 0 := by
        have : β * γ = 0 := by rw [hα] at hd; linear_combination -hd
        exact (mul_eq_zero.1 this).resolve_right hγ
      refine Set.infinite_univ ((hh (-δ / γ)).subset fun x _ => hsub (x, -δ / γ) ?_)
      rw [hev, hα, hβ]
      field_simp
      ring
    · set k := β / α
      have hδ : δ = γ * k := by
        simp only [k]; field_simp; linear_combination hd
      have hβ : β = α * k := by simp only [k]; field_simp
      have hBk : B = A * C k := by
        rw [hAe, hBe, hδ, hβ, C_mul, C_mul]; ring
      have hfac : F₀ = C A * (Polynomial.X + C (C k)) := by
        rw [hF₀, hBk, C_mul]; ring
      rcases hirr.isUnit_or_isUnit hfac with hu | hu
      · have h0 := natDegree_eq_zero_of_isUnit (isUnit_C.1 hu)
        rw [hAe, natDegree_add_C, natDegree_C_mul_X _ hα] at h0
        exact one_ne_zero h0
      · have h0 := natDegree_eq_zero_of_isUnit hu
        rw [natDegree_X_add_C] at h0
        exact one_ne_zero h0
  refine ⟨-γ, -δ, α, β, fun h => hdet (by linear_combination h), ?_⟩
  have hab : α ≠ 0 ∨ β ≠ 0 := by
    by_contra h
    push Not at h
    exact hdet (by rw [h.1, h.2]; ring)
  refine ((Set.finite_singleton (-β / α)).infinite_compl).mono fun y hy => ?_
  have hy0 : α * y + β ≠ 0 := by
    rcases hab with hα | hβ
    · intro h0
      exact hy (by rw [Set.mem_singleton_iff]; field_simp; linear_combination h0)
    · by_cases hα : α = 0
      · rw [hα, zero_mul, zero_add]; exact hβ
      · intro h0
        exact hy (by rw [Set.mem_singleton_iff]; field_simp; linear_combination h0)
  refine ⟨hy0, hsub _ ?_⟩
  rw [hev]
  field_simp
  ring

end AbelianPetri.Spectral.PlaneCurve
