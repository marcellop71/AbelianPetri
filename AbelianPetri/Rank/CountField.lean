/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Rank.Hypotheses
import AbelianPetri.CanonicalExists
import AbelianPetri.SardDegree
import AbelianPetri.Spectral.GenericOver

/-!
# The count that closes the higher-rank argument

Item W2d of the higher-rank plan (`k = 2` in every rank, the rest under (H_KLM), (H_U)). Three
independent pieces, used by the counts for `k ≥ 3` (W3c) and `k = 2` (W4a).

## Field theory (Mathlib and `Spectral/GenericOver` only)

* `false_of_count`: if the `n - 1` ratios `cᵢ / cⱼ` (for every `j`) are algebraically
  independent over `k₁` and all algebraic over `k₁(y, y')` with `y` of size `e`, `y'` of size
  `e'`, then `e + e' + 2 ≤ n` is impossible. This is the shape given by
  `Spectral.exists_nonvanishing_ratios_independent` on one side and by `HypKLM` + `HypU` (the
  conclusion of `HypU` verbatim) on the other: `k ≥ 3`, `e = 2k - 4`, `e' = n - 2r`,
  `k ≤ r + 1`.
* `false_of_count_over`: the same with the independence over `k₁(y)` itself; then
  `e' + 2 ≤ n` is impossible. `false_of_count_over_sub_two`: the instance `e' = n - 2`, the
  count for `k = 2` (`HypU₁` at a point `x` with `OrbitFinite G y x`, `c` generic over
  `k₁(y)`).
* `exists_nonvanishing_ratios_independent_adjoin`: for countable `k₁` and finitely many `y`,
  countably many hypersurfaces outside which the ratios are independent over `k₁(y)` (the
  input of `false_of_count_over`).
* Transfers of algebraicity to a larger base field (`isAlgebraic_of_ringHom`,
  `isAlgebraic_adjoin_mono`, `isAlgebraic_adjoin_append`: `k₁(y, y') ⊆ k₁(y)(y')`), and
  `countable_adjoin_range`.

## (H_U) at codimension one

* `HypU₁`: `HypU` with `y' : Fin (n - 2) → ℂ` in place of `Fin (n - 2 * r)`: the sheaves on a
  fixed dual curve that are not locally free at `0` have codimension `≥ 1`, the AIK level, which
  is all the case `k = 2` uses.
* `HypU.toHypU₁`: `HypU → HypU₁` (`n - 2r ≤ n - 2` for `r ≥ 1`; `y'` padded by zeros).

## Curves

* `two_mul_le_of_petri`: on a curve of genus `n + 1` with the Petri condition in every rank
  `≥ 1` in degree `n - 1`, a divisor `D` of degree `n ≥ 2` with `h⁰(D) = r + 1`, `r ≥ 1`, has
  `2r ≤ n`. Proof: `D - P` (`P` in the support of `D`) has degree `n - 1` and `h⁰ ∈ {r, r + 1}`;
  `ρ ≥ 0` there (`rho_nonneg_of_petri`) gives `r (r + 1) ≤ n + 1`. No Clifford.

## Countable unions

* `exists_hypersurfaces_forall`: countably many families of countably many hypersurfaces are one
  such family.
* `veryGenerically_forall`: the same for `VeryGenerically`, in one fixed coordinate basis.

Nothing geometric beyond `two_mul_le_of_petri` is proved here: in particular neither `HypU`
nor `HypKLM` is proved, and no `NoGonalSecondHomAt` is derived (W3c, W4a).
-/

namespace AbelianPetri.Rank

open AlgebraicGeometry CategoryTheory Stacks.Zeta

section Field

universe u v

variable {k₁ : Type u} {K : Type v} [Field k₁] [Field K] [Algebra k₁ K]

/-- Algebraicity moves along a ring map of base fields compatible with the maps into `K`. -/
theorem isAlgebraic_of_ringHom {A B : Type*} [Field A] [Field B] [Algebra A K] [Algebra B K]
    (f : A →+* B) (hf : ∀ a, algebraMap B K (f a) = algebraMap A K a) {x : K}
    (hx : IsAlgebraic A x) : IsAlgebraic B x := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p.map f, (Polynomial.map_ne_zero_iff f.injective).2 hp, ?_⟩
  have hc : (algebraMap B K).comp f = algebraMap A K := RingHom.ext hf
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hc, ← Polynomial.aeval_def]
  exact hpx

/-- Algebraicity over `k₁(S)` gives algebraicity over `k₁(T)` for `S ⊆ T`. -/
theorem isAlgebraic_adjoin_mono {S T : Set K} (h : S ⊆ T) {x : K}
    (hx : IsAlgebraic (IntermediateField.adjoin k₁ S) x) :
    IsAlgebraic (IntermediateField.adjoin k₁ T) x :=
  isAlgebraic_of_ringHom (IntermediateField.inclusion (IntermediateField.adjoin.mono k₁ S T h))
    (fun _ => rfl) hx

/-- Algebraicity over `k₁(y, y')` gives algebraicity over `k₁(y)(y')`. -/
theorem isAlgebraic_adjoin_append {e e' : ℕ} (y : Fin e → K) (y' : Fin e' → K) {x : K}
    (hx : IsAlgebraic (IntermediateField.adjoin k₁ (Set.range (Fin.append y y'))) x) :
    IsAlgebraic
      (IntermediateField.adjoin (IntermediateField.adjoin k₁ (Set.range y)) (Set.range y')) x := by
  set E := IntermediateField.adjoin k₁ (Set.range y)
  have hmem : ∀ a ∈ IntermediateField.adjoin k₁ (Set.range (Fin.append y y')),
      a ∈ IntermediateField.adjoin E (Set.range y') := by
    intro a ha
    have hsub : Set.range (Fin.append y y') ⊆ Set.range y ∪ Set.range y' := by
      rintro _ ⟨i, rfl⟩
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · exact Or.inl ⟨i, by simp⟩
      · exact Or.inr ⟨i, by simp⟩
    have := IntermediateField.adjoin.mono k₁ _ _ hsub ha
    rw [← IntermediateField.adjoin_adjoin_left] at this
    exact this
  let f : IntermediateField.adjoin k₁ (Set.range (Fin.append y y')) →+*
      IntermediateField.adjoin E (Set.range y') :=
    { toFun := fun a => ⟨a, hmem a a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact isAlgebraic_of_ringHom f (fun _ => rfl) hx

/-- **The count.** If for every `j` the ratios `cᵢ / cⱼ`, `i ≠ j`, are algebraically independent
over `k₁`, and all ratios are algebraic over `k₁(y₁, …, y_e, y'₁, …, y'_{e'})`, then
`e + e' + 2 ≤ n` is impossible. The hypotheses are those of
`Spectral.exists_nonvanishing_ratios_independent` and the conclusion of `HypU`. -/
theorem false_of_count {n e e' : ℕ} {c : Fin n → K} (hc : ∀ j, c j ≠ 0)
    (hind : ∀ j, AlgebraicIndependent k₁ (fun i : {i // i ≠ j} => c i / c j))
    (y : Fin e → K) (y' : Fin e' → K)
    (halg : ∀ i j, c j ≠ 0 →
      IsAlgebraic (IntermediateField.adjoin k₁ (Set.range (Fin.append y y'))) (c i / c j))
    (h : e + e' + 2 ≤ n) : False := by
  have j : Fin n := ⟨0, by omega⟩
  have hcard := Spectral.card_le_of_isAlgebraic_adjoin (Fin.append y y') (hind j)
    fun i => halg i j (hc j)
  have : Nat.card {i : Fin n // i ≠ j} = n - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_unique]
  omega

/-- **The count over `k₁(y)`.** If for every `j` the ratios `cᵢ / cⱼ` are algebraically
independent over `k₁(y)`, and all of them are algebraic over `k₁(y, y')` with `y'` of size
`e'`, then `e' + 2 ≤ n` is impossible. The size of `y` does not enter. -/
theorem false_of_count_over {n e e' : ℕ} {c : Fin n → K} (hc : ∀ j, c j ≠ 0)
    (y : Fin e → K) (y' : Fin e' → K)
    (hind : ∀ j, AlgebraicIndependent (IntermediateField.adjoin k₁ (Set.range y))
      (fun i : {i // i ≠ j} => c i / c j))
    (halg : ∀ i j, c j ≠ 0 →
      IsAlgebraic (IntermediateField.adjoin k₁ (Set.range (Fin.append y y'))) (c i / c j))
    (h : e' + 2 ≤ n) : False := by
  have j : Fin n := ⟨0, by omega⟩
  have hcard := Spectral.card_le_of_isAlgebraic_adjoin y' (hind j)
    fun i => isAlgebraic_adjoin_append y y' (halg i j (hc j))
  have : Nat.card {i : Fin n // i ≠ j} = n - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_unique]
  omega

/-- **The count for `k = 2`**: `false_of_count_over` with `n - 2` further numbers, the shape of
the conclusion of `HypU₁`. -/
theorem false_of_count_over_sub_two {n e : ℕ} (hn : 2 ≤ n) {c : Fin n → K} (hc : ∀ j, c j ≠ 0)
    (y : Fin e → K) (y' : Fin (n - 2) → K)
    (hind : ∀ j, AlgebraicIndependent (IntermediateField.adjoin k₁ (Set.range y))
      (fun i : {i // i ≠ j} => c i / c j))
    (halg : ∀ i j, c j ≠ 0 →
      IsAlgebraic (IntermediateField.adjoin k₁ (Set.range (Fin.append y y'))) (c i / c j)) :
    False :=
  false_of_count_over hc y y' hind halg (by omega)

/-- `k₁(y)` is countable when `k₁` is and `y` is finite. -/
theorem countable_adjoin_range [Countable k₁] {m : ℕ} (y : Fin m → K) :
    Countable (IntermediateField.adjoin k₁ (Set.range y)) := by
  have : Countable (MvPolynomial (Fin m) k₁) :=
    Countable.of_equiv ((Fin m →₀ ℕ) →₀ k₁)
      (AddMonoidAlgebra.coeffEquiv (R := k₁) (M := Fin m →₀ ℕ)).symm
  let g : MvPolynomial (Fin m) k₁ × MvPolynomial (Fin m) k₁ → K :=
    fun p => MvPolynomial.aeval y p.1 / MvPolynomial.aeval y p.2
  have hsub : (IntermediateField.adjoin k₁ (Set.range y) : Set K) ⊆ Set.range g := by
    intro a ha
    obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 ha
    rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
    obtain ⟨p, rfl⟩ := hr
    obtain ⟨q, rfl⟩ := hs
    exact ⟨(p, q), rfl⟩
  exact ((Set.countable_range g).mono hsub).to_subtype

/-- For countable `k₁` and finitely many `y`: countably many nonzero polynomials outside whose
zero sets no coordinate vanishes and the ratios are algebraically independent over `k₁(y)`. -/
theorem exists_nonvanishing_ratios_independent_adjoin [Countable k₁] {m : ℕ} (y : Fin m → K)
    (n : ℕ) :
    ∃ Q : ℕ → MvPolynomial (Fin n) K, (∀ i, Q i ≠ 0) ∧
      ∀ c : Fin n → K, (∀ i, MvPolynomial.eval c (Q i) ≠ 0) →
        (∀ j, c j ≠ 0) ∧ ∀ j, AlgebraicIndependent (IntermediateField.adjoin k₁ (Set.range y))
          (fun i : {i // i ≠ j} => c i / c j) := by
  have := countable_adjoin_range (k₁ := k₁) y
  exact Spectral.exists_nonvanishing_ratios_independent n

end Field

section Union

variable {K : Type*} [Field K]

/-- **Countable unions of countable families of hypersurfaces.** If for each `i` of a countable
index type the property `P i` holds outside countably many hypersurfaces, then outside countably
many hypersurfaces all `P i` hold at once. -/
theorem exists_hypersurfaces_forall {n : ℕ} {ι : Type*} [Countable ι]
    (P : ι → (Fin n → K) → Prop)
    (h : ∀ i, ∃ Q : ℕ → MvPolynomial (Fin n) K, (∀ k, Q k ≠ 0) ∧
      ∀ c, (∀ k, MvPolynomial.eval c (Q k) ≠ 0) → P i c) :
    ∃ Q : ℕ → MvPolynomial (Fin n) K, (∀ k, Q k ≠ 0) ∧
      ∀ c, (∀ k, MvPolynomial.eval c (Q k) ≠ 0) → ∀ i, P i c := by
  choose Q hQ hP using h
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨fun _ => 1, fun _ => one_ne_zero, fun c _ i => isEmptyElim i⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat ι
  refine ⟨fun k => Q (f k.unpair.1) k.unpair.2, fun k => hQ _ _, fun c hc i => ?_⟩
  obtain ⟨a, rfl⟩ := hf i
  exact hP _ c fun k => by simpa using hc (Nat.pair a k)

/-- **`VeryGenerically` over a countable index, in one coordinate basis.** If for each `i` of a
countable type, in the coordinates of the basis `b`, `P i` holds outside countably many
hypersurfaces, then `∀ i, P i` holds very generically. -/
theorem veryGenerically_forall (X : Over (Spec (.of ℂ))) (L : X.left.Modules) {n : ℕ}
    {ι : Type*} [Countable ι] (b : Fin n → Γ(L, ⊤)) (hb : GenericAlg.IsCoordBasis b)
    (P : ι → Γ(L, ⊤) → Prop)
    (h : ∀ i, ∃ Q : ℕ → MvPolynomial (Fin n) ℂ, (∀ k, Q k ≠ 0) ∧
      ∀ c, (∀ k, MvPolynomial.eval c (Q k) ≠ 0) → P i (GenericAlg.comb b c)) :
    DegreeGMinusOne.VeryGenerically X L n (fun t => ∀ i, P i t) := by
  obtain ⟨Q, hQ, hP⟩ := exists_hypersurfaces_forall (fun i c => P i (GenericAlg.comb b c)) h
  exact ⟨b, Q, hb, hQ, hP⟩

end Union

section Curve

variable {C : Scheme.{0}} (f : C ⟶ Spec (.of ℂ)) [IsProper f] [Smooth f] [IsCurve ℂ f]
  [IsLocallyNoetherian C]

/-- **`2r ≤ n` from Petri in degree `n - 1`.** On a curve of genus `n + 1` satisfying the Petri
condition in every rank `≥ 1` in degree `n - 1`, a divisor of degree `n ≥ 2` with
`h⁰(D) = r + 1`, `r ≥ 1`, has `2r ≤ n`: `D - P` has degree `n - 1` and `h⁰ ≥ r`, and `ρ ≥ 0`
there gives `r (r + 1) ≤ n + 1`. -/
theorem two_mul_le_of_petri {n r : ℕ} (hn : 2 ≤ n) (hg : genus f = n + 1)
    (hP : ∀ r', 1 ≤ r' → PetriCondition f r' (n - 1)) (D : ClosedPoint C →₀ ℤ)
    (hdeg : divDeg D = n) (hh : h0 f D = r + 1) (hr : 1 ≤ r) : 2 * r ≤ n := by
  classical
  rcases Nat.lt_or_ge r 2 with h1 | h2
  · omega
  have hD0 : D ≠ 0 := by
    rintro rfl
    have : divDeg (0 : ClosedPoint C →₀ ℤ) = 0 := by simp [divDeg]
    omega
  obtain ⟨P, -⟩ := Finsupp.support_nonempty_iff.2 hD0
  set D' := D - Finsupp.single P 1 with hD'
  have hdeg' : divDeg D' = ((n - 1 : ℕ) : ℤ) := by
    rw [hD', divDeg_sub, Sard.Deg.divDeg_single, hdeg]
    omega
  have hle1 : h0 f D ≤ h0 f D' + 1 := Sard.Deg.finrank_le_sub_single f D P
  have hle2 : h0 f D' ≤ h0 f D := by
    let := ffAlg f
    have : IsIntegral C := inferInstance
    have : FiniteDimensional ℂ (rrSpace f D) := rrSpaceFinite f D
    exact Submodule.finrank_mono (rrSpace_mono f
      (sub_le_self _ (Finsupp.single_nonneg.2 zero_le_one)))
  obtain ⟨r', hr'⟩ : ∃ r', h0 f D' = r' + 1 := ⟨h0 f D' - 1, by omega⟩
  have hρ := rho_nonneg_of_petri f r' (n - 1) D' hdeg' hr' (hP r' (by omega))
  rw [hg, rho_nonneg_iff] at hρ
  have hc : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  have hrr : (r : ℤ) ≤ r' + 1 := by omega
  rw [hc] at hρ
  push_cast at hρ
  have h2' : (2 : ℤ) ≤ r := by exact_mod_cast h2
  nlinarith

end Curve

section HypU

variable (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ)

open DegreeGMinusOne in
/-- **(H_U) at codimension one.** `HypU` with `n - 2` further numbers in place of `n - 2r`: the
sheaves on a fixed dual curve that are not locally free at the origin have codimension `≥ 1`
(the AIK level). This is all the case `k = 2` uses; `HypU.toHypU₁` derives it from `HypU`. -/
def HypU₁ : Prop :=
  ∀ (b : Fin n → Γ(L, ⊤)), GenericAlg.IsCoordBasis b →
  ∀ (G : Spectral.GaloisData X L b), PointDefinable.HasModel G →
  ∀ {m : ℕ} (y : Fin m → ℂ) (x : X.left),
    Rigidity.IsNonRationalPoint X x → OrbitFinite G y x →
  ∀ (c : Fin n → ℂ) (r : ℕ), 1 ≤ r →
    IsSmoothCurveOfGenus X L (GenericAlg.comb b c) (n + 1) →
  ∀ [IsProper (curveOf X L (GenericAlg.comb b c))] [Smooth (curveOf X L (GenericAlg.comb b c))]
    [IsCurve ℂ (curveOf X L (GenericAlg.comb b c))]
    [IsLocallyNoetherian
      (Stacks.RegularSectionSequence.zeroScheme X.left L (GenericAlg.comb b c)).subscheme]
    (D K : ClosedPoint
      (Stacks.RegularSectionSequence.zeroScheme X.left L (GenericAlg.comb b c)).subscheme →₀ ℤ),
    IsCanonicalDivisor (curveOf X L (GenericAlg.comb b c)) K →
    IsBasePointFree (curveOf X L (GenericAlg.comb b c)) D →
    h0 (curveOf X L (GenericAlg.comb b c)) D = r + 1 → divDeg D = n →
    x ∈ closure (KLVanish.pointOf X '' dualCurve X L (GenericAlg.comb b c) D K) →
    ∃ y' : Fin (n - 2) → ℂ, ∀ i j, c j ≠ 0 →
      IsAlgebraic (IntermediateField.adjoin G.k₁ (Set.range (Fin.append y y'))) (c i / c j)

variable {X L n}

omit [IsAbelianVariety ℂ X] in
/-- **`HypU` gives `HypU₁`**: `n - 2r ≤ n - 2` for `r ≥ 1`, and the `n - 2r` numbers are padded
by zeros. -/
theorem HypU.toHypU₁ (hU : HypU X L n) : HypU₁ X L n := by
  intro b hb G hG m y x hx hox c r hr hsm _ _ _ _ D K hK hbpf hh hdeg hmem
  obtain ⟨y', hy'⟩ := hU b hb G hG y x hx hox c r hr hsm D K hK hbpf hh hdeg hmem
  refine ⟨fun i => if h : (i : ℕ) < n - 2 * r then y' ⟨i, h⟩ else 0,
    fun i j hj => isAlgebraic_adjoin_mono ?_ (hy' i j hj)⟩
  rintro _ ⟨i, rfl⟩
  refine Fin.addCases (fun i => ⟨Fin.castAdd _ i, by simp⟩) (fun i => ?_) i
  refine ⟨Fin.natAdd m ⟨i, by omega⟩, ?_⟩
  rw [Fin.append_right, Fin.append_right]
  exact dite_eq_left_of_eq_true (eq_true i.2)

end HypU

end AbelianPetri.Rank
