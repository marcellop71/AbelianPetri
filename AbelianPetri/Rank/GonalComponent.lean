/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.IncidenceRational
import AbelianPetri.Rank.InftyChart
import AbelianPetri.Rank.Hypotheses

/-!
# A second homomorphism has a gonal component, in every rank

Item W2b of the plan for the case `k = 2` in every rank. Setting of `Rank/IncidenceRank.lean`
and `Rank/InftyChart.lean`: `X` an abelian surface over `ℂ` with `NS(X) = ℤ[L]`,
`h⁰(L) = n ≥ 2`, `C = C_t ∈ |L|` smooth of genus `n + 1`, `A = 𝒪_C(D)` base-point-free of degree
`n` with `h⁰(A) = r + 1`, the canonical sequence `0 → 𝒪_X^m → E → Q → 0` with quotient `q`, a
second homomorphism `φ ∉ ℂ q`, and the incidence `Z = {(a, l) : Hom(P_a, ker(φ - l q)) ≠ 0}`.

## Proved here

* **The general fibre of a curve over `𝔸¹`** (commutative algebra, then schemes).
  `exists_finite_encard_fibre_le_finrank` (and `…_of_aeval`): for a domain `A` of finite type
  over `k[X]` (`k` algebraically closed of characteristic `0`) with `Frac A` finite over `k(X)`,
  all fibres of `MaxSpec A` over `k` but finitely many have **at most** `[Frac A : k(X)]` points:
  a primitive element `a ∈ A` integral over `k[X]`, a `g ≠ 0` with `g^N A ⊆ k[X][a]`
  (`exists_pow_smul_mem`), and off the roots of `g` a point of the fibre over `c` is determined
  by the value of `a`, a root of the specialised minimal polynomial. With the lower bound of
  `DegreeFibre`: `exists_finite_encard_closedPoints_eq` (an integral `W` over `𝔸¹` whose proper
  closed subsets are finite has exactly `[ℂ(W) : ℂ(l)]` closed points over all `c` but finitely
  many) and **`exists_generic_ncard`** (the same for `|{a | (a, l) ∈ Z₀}|`, `Z₀ ⊂ X × 𝔸¹`).
* **The class count is generically constant.** `exists_generic_ncard_fibreClasses`: for a
  component `Z₀` of a `K(L)`-stable `Z` (`K(L)` finite), outside finitely many `l` the fibre of
  `Z₀` is a union of orbits of its stabiliser `H ⊆ K(L)`, each orbit one class
  (`IncidenceAction.exists_finite_mem_stab`), so `|Z₀,l| = |H| · |φ_L(Z₀,l)|`.
* `exists_component_infinite_of`: a component of `Z` with infinitely many `l` carrying a point
  with a given property (here `φ_L(a) ≠ 0`); `genPt_mem_closure`: the generic point of such a
  component lies over the closure of the points it meets infinitely often; `exists_closeds_inv`:
  `l ↦ l⁻¹` on a closed set over `𝔾_m`, through the charts of `Spectral.PencilChart`.
* **`exists_gonalComponent`**: for `φ ∉ ℂ q`, the closed incidence `Z` has an irreducible
  component `Z₀`, integral, with `IsGonal X L k Z₀` for some `1 ≤ k ≤ r + 1`, two different
  `X`-coordinates, and `genPt X Z₀` in the closure of the dual curve. The clauses of `IsGonal`:
  `fibre_finite` (`finite_inZ_fibre_higherRank`), `dominant` (from the infinite dual curve,
  `globalDualCurveInfinite_rank`), `degree` (`exists_generic_ncard_fibreClasses`; `0` is not a
  class off finitely many `l` because `Z₀` is not a vertical line over `K(L)`), `birational`
  (`finite_twoEigen_classes_of_A2`, from `hA2`), `infty` (`exists_closeds_inv` intersected with
  the chart `Z^∞` of `exists_closeds_inZ_inZInfty`, whose fibre at `u = 0` is `K(L)`).

## Hypotheses

* **`hA2`** (in `exists_gonalComponent`): the points `a ∉ K(L)` with `dim Hom(P_a, E) ≥ 2` lie
  in a finite set, in exactly the shape of `Rank.finite_twoEigen_classes_of_A2`. It is used
  only for the clause `birational`. It is proved for pencils
  (`Spectral.Theta.exists_A2_finite_lmE`), not in rank `r`; it is left to be discharged.
* `IsSmoothCurveOfGenus X L t (n + 1)` and `divDeg D = n`: the setting of degree `g - 1`, used
  only to know that the dual curve is infinite (`globalDualCurveInfinite_rank`).

## Not proved here

* That `K(L) × 𝔸¹ ⊄ Z` (it can fail in rank `r ≥ 2`); the component is chosen among those with
  infinitely many points off `K(L)`, so this is not needed.
* That the class count `k` is the degree of `l` on the normalization of the dual curve, or any
  zero-sum property of the fibres (W2c, for `k = 2`).
* The value of `k` beyond `1 ≤ k ≤ r + 1`: it is `[ℂ(Z₀) : ℂ(l)] / |H|` by the proof, with `H`
  the stabiliser of `Z₀` in `K(L)`, but neither `H` nor the degree is computed.
-/


open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory TopologicalSpace
open Polynomial IntermediateField

namespace AbelianPetri.Rank

/-- If `A` is generated over `B` by `s` and `b • z ∈ S` for every `z ∈ s`, every element of `A`
lands in the subalgebra `S` after multiplication by a power of `b`. -/
theorem exists_pow_smul_mem {B A : Type*} [CommRing B] [CommRing A] [Algebra B A]
    (S : Subalgebra B A) (s : Set A) (hs : Algebra.adjoin B s = ⊤) (b : B)
    (hb : ∀ z ∈ s, b • z ∈ S) (x : A) : ∃ n : ℕ, b ^ n • x ∈ S := by
  have hx : x ∈ Algebra.adjoin B s := hs ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem z hz => exact ⟨1, by simp [hb z hz]⟩
  | algebraMap r => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    refine ⟨n + m, ?_⟩
    have e : b ^ (n + m) • (x + y) = b ^ m • (b ^ n • x) + b ^ n • (b ^ m • y) := by
      rw [smul_add, smul_smul, smul_smul, pow_add, mul_comm]
    rw [e]
    exact S.add_mem (S.smul_mem hn _) (S.smul_mem hm _)
  | mul x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    refine ⟨n + m, ?_⟩
    rw [pow_add, ← smul_mul_smul_comm]
    exact S.mul_mem hn hm

section FibreUpper

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {A : Type*} [CommRing A] [IsDomain A]
  [Algebra k[X] A] [Algebra.FiniteType k[X] A] (K L : Type*) [Field K] [Field L] [Algebra k[X] K]
  [IsFractionRing k[X] K] [Algebra A L] [IsFractionRing A L] [Algebra K L] [Algebra k[X] L]
  [IsScalarTower k[X] K L] [IsScalarTower k[X] A L]

omit [IsAlgClosed k] [CharZero k] [IsDomain A] [Algebra.FiniteType k[X] A] in
/-- In a `k[X]`-algebra, `p - p(c)` lies in every ideal containing `X - c`. -/
theorem sub_C_eval_mem {I : Ideal A} {c : k}
    (hI : algebraMap k[X] A (Polynomial.X - C c) ∈ I) (p : k[X]) :
    algebraMap k[X] A p - algebraMap k[X] A (C (p.eval c)) ∈ I := by
  obtain ⟨q, hq⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := c) (p := p)
  rw [← map_sub, hq, map_mul]
  exact I.mul_mem_right _ hI

/-- **General fibres have at most `[Frac A : k(X)]` points.** For `A` a domain of finite type
over `k[X]` with `Frac A` finite over `k(X)` (`k` algebraically closed of characteristic `0`),
all fibres of the maximal spectrum over `k` but finitely many have at most `[Frac A : k(X)]`
points. A primitive element `a ∈ A`, integral over `k[X]`, with `g A ⊆ k[X][a]` after
inverting one `g ≠ 0`: off the roots of `g`, a point of the fibre over `c` is determined by the
value of `a`, a root of the specialised minimal polynomial. -/
theorem exists_finite_encard_fibre_le_finrank [FiniteDimensional K L] :
    ∃ T : Set k, T.Finite ∧ ∀ c ∉ T,
      (DegreeFibre.fibre A c).encard ≤ Module.finrank K L := by
  classical
  have hRA : Function.Injective (algebraMap k[X] A) := by
    have h : Function.Injective (algebraMap k[X] L) := by
      rw [IsScalarTower.algebraMap_eq k[X] K L]
      exact (algebraMap K L).injective.comp (IsFractionRing.injective k[X] K)
    rw [IsScalarTower.algebraMap_eq k[X] A L] at h
    exact Function.Injective.of_comp h
  have hAL := IsFractionRing.injective A L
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
    rw [haL, DegreeFibre.adjoin_simple_smul hgr, hθ]
  have hαint : IsIntegral k[X] (algebraMap A L a) := hg.map (IsScalarTower.toAlgHom k[X] A L)
  have hmin : minpoly K (algebraMap A L a) = (minpoly k[X] a).map (algebraMap k[X] K) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' K hαint, minpoly.algebraMap_eq hAL]
  have hdeg : Module.finrank K L = (minpoly k[X] a).natDegree := by
    rw [← IntermediateField.finrank_top', ← hprim,
      IntermediateField.adjoin.finrank hαint.tower_top, hmin, (minpoly.monic hg).natDegree_map]
  -- every element of `A` lies in `k[X][a]` after multiplication by a nonzero polynomial
  have hden : ∀ z : A, ∃ b : k[X], b ≠ 0 ∧ b • z ∈ Algebra.adjoin k[X] {a} := by
    intro z
    have hz : algebraMap A L z ∈ (K⟮algebraMap A L a⟯).toSubalgebra := by
      rw [hprim]
      trivial
    rw [adjoin_simple_toSubalgebra_of_isAlgebraic hαint.tower_top.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hz
    obtain ⟨p, hp⟩ := hz
    obtain ⟨b, hb, hbp⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors k[X]) p
    refine ⟨b, nonZeroDivisors.ne_zero hb, ?_⟩
    have h1 : algebraMap A L
        (aeval a (IsLocalization.integerNormalization (nonZeroDivisors k[X]) p)) =
        algebraMap A L (b • z) := by
      have hp' : aeval (algebraMap A L a) p = algebraMap A L z := hp
      rw [← aeval_algebraMap_apply, ← aeval_map_algebraMap K, hbp, Algebra.smul_def, map_mul,
        Polynomial.algebraMap_apply, aeval_C, ← IsScalarTower.algebraMap_apply k[X] K L, hp',
        Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply k[X] A L]
    rw [← hAL h1]
    exact aeval_mem_adjoin_singleton _ _
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k[X]) (A := A)
  choose bz hbz0 hbz using hden
  set e : k[X] := ∏ z ∈ s, bz z with he
  have he0 : e ≠ 0 := Finset.prod_ne_zero_iff.2 fun z _ => hbz0 z
  have hes : ∀ z ∈ (s : Set A), e • z ∈ Algebra.adjoin k[X] {a} := by
    intro z hz
    rw [he, ← Finset.mul_prod_erase s bz (Finset.mem_coe.1 hz), mul_comm, ← smul_smul]
    exact Subalgebra.smul_mem _ (hbz z) _
  refine ⟨{c | e.IsRoot c}, Polynomial.finite_setOfPred_isRoot he0, fun c hc => ?_⟩
  have hec : e.eval c ≠ 0 := hc
  set P := minpoly k[X] a with hP
  have hPm : P.Monic := minpoly.monic hg
  set Pc := P.map (evalRingHom c) with hPc
  have hPcm : Pc.Monic := hPm.map _
  have hsplit := (IsAlgClosed.splits Pc).eq_prod_roots_of_monic hPcm
  have hunit : ∀ v : k, v ≠ 0 → ∀ I : Ideal A, I ≠ ⊤ → algebraMap k[X] A (C v) ∉ I := by
    intro v hv I hI hmem
    exact hI (Ideal.eq_top_of_isUnit_mem _ hmem ((isUnit_C.2 hv.isUnit).map _))
  -- a point of the fibre gives a root of `P_c`
  have hroot : ∀ m ∈ DegreeFibre.fibre A c, ∃ v ∈ Pc.roots,
      a - algebraMap k[X] A (C v) ∈ m.asIdeal := by
    intro m hm
    have := m.isMaximal.isPrime
    let π := Ideal.Quotient.mk m.asIdeal
    have h1 : π.comp (algebraMap k[X] A) =
        ((π.comp (algebraMap k[X] A)).comp C).comp (evalRingHom c) := by
      refine RingHom.ext fun p => ?_
      exact Ideal.Quotient.eq.2 (sub_C_eval_mem hm p)
    have h2 : π (aeval a P) = 0 := by rw [minpoly.aeval, map_zero]
    rw [aeval_def, hom_eval₂, h1, ← eval₂_map, ← hPc, hsplit, eval₂_multiset_prod,
      Multiset.prod_eq_zero_iff] at h2
    simp only [Multiset.map_map, Function.comp_apply, eval₂_sub, eval₂_X, eval₂_C,
      Multiset.mem_map] at h2
    obtain ⟨v, hv, hv0⟩ := h2
    refine ⟨v, hv, Ideal.Quotient.eq_zero_iff_mem.1 ?_⟩
    rw [map_sub]
    exact hv0
  choose! f hf using hroot
  have hinj : Set.InjOn f (DegreeFibre.fibre A c) := by
    intro m hm m' hm' hmm
    have hQ : ∀ w ∈ Algebra.adjoin k[X] ({a} : Set A), ∃ v : k,
        w - algebraMap k[X] A (C v) ∈ m.asIdeal ∧ w - algebraMap k[X] A (C v) ∈ m'.asIdeal := by
      intro w hw
      induction hw using Algebra.adjoin_induction with
      | mem w hw =>
        rw [Set.mem_singleton_iff.1 hw]
        exact ⟨f m, (hf m hm).2, hmm ▸ (hf m' hm').2⟩
      | algebraMap p => exact ⟨p.eval c, sub_C_eval_mem hm p, sub_C_eval_mem hm' p⟩
      | add w w' _ _ hw hw' =>
        obtain ⟨v, h1, h2⟩ := hw
        obtain ⟨v', h1', h2'⟩ := hw'
        refine ⟨v + v', ?_, ?_⟩
        · have e : w + w' - algebraMap k[X] A (C (v + v')) =
              (w - algebraMap k[X] A (C v)) + (w' - algebraMap k[X] A (C v')) := by
            rw [C_add, map_add]; ring
          rw [e]; exact Ideal.add_mem _ h1 h1'
        · have e : w + w' - algebraMap k[X] A (C (v + v')) =
              (w - algebraMap k[X] A (C v)) + (w' - algebraMap k[X] A (C v')) := by
            rw [C_add, map_add]; ring
          rw [e]; exact Ideal.add_mem _ h2 h2'
      | mul w w' _ _ hw hw' =>
        obtain ⟨v, h1, h2⟩ := hw
        obtain ⟨v', h1', h2'⟩ := hw'
        have e : w * w' - algebraMap k[X] A (C (v * v')) =
            w * (w' - algebraMap k[X] A (C v')) +
              algebraMap k[X] A (C v') * (w - algebraMap k[X] A (C v)) := by
          rw [C_mul, map_mul]; ring
        refine ⟨v * v', ?_, ?_⟩
        · rw [e]
          exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1') (Ideal.mul_mem_left _ _ h1)
        · rw [e]
          exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h2') (Ideal.mul_mem_left _ _ h2)
    have hle : m.asIdeal ≤ m'.asIdeal := by
      intro z hz
      obtain ⟨n, hn⟩ := exists_pow_smul_mem _ (s : Set A) hs e hes z
      obtain ⟨v, h1, h2⟩ := hQ _ hn
      have hsm : e ^ n • z ∈ m.asIdeal := by
        rw [Algebra.smul_def]
        exact Ideal.mul_mem_left _ _ hz
      have hv : v = 0 := by
        by_contra hv
        refine hunit v hv _ m.isMaximal.ne_top ?_
        have := Ideal.sub_mem _ hsm h1
        rwa [sub_sub_cancel] at this
      rw [hv, C_0, map_zero, sub_zero, Algebra.smul_def, map_pow] at h2
      rcases m'.isMaximal.isPrime.mem_or_mem h2 with h3 | h3
      · have h4 := m'.isMaximal.isPrime.mem_of_pow_mem n h3
        refine absurd ?_ (hunit _ hec _ m'.isMaximal.ne_top)
        have := Ideal.sub_mem _ h4 (sub_C_eval_mem hm' e)
        rwa [sub_sub_cancel] at this
      · exact h3
    exact MaximalSpectrum.ext (m.isMaximal.eq_of_le m'.isMaximal.ne_top hle)
  calc (DegreeFibre.fibre A c).encard
      = (f '' DegreeFibre.fibre A c).encard := hinj.encard_image.symm
    _ ≤ ((Pc.roots.toFinset : Finset k) : Set k).encard :=
        Set.encard_le_encard (by
          rintro _ ⟨m, hm, rfl⟩
          exact Multiset.mem_toFinset.2 (hf m hm).1)
    _ = (Pc.roots.toFinset.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ Module.finrank K L := by
        rw [hdeg]
        exact_mod_cast (Multiset.toFinset_card_le _).trans
          ((card_roots' _).trans (hPm.natDegree_map _).le)

end FibreUpper

section Aeval

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {A : Type*} [CommRing A] [IsDomain A]
  [Algebra k A] [Algebra.FiniteType k A] (t : A) (K L : Type*) [Field K] [Field L]
  [Algebra k[X] K] [IsFractionRing k[X] K] [Algebra A L] [IsFractionRing A L] [Algebra K L]

/-- `exists_finite_encard_fibre_le_finrank` for a domain `A` of finite type over `k` and `t : A`,
the `k[X]`-structure being `X ↦ t`. -/
theorem exists_finite_encard_fibre_le_finrank_of_aeval [FiniteDimensional K L]
    (hKL : ∀ p : k[X], algebraMap K L (algebraMap k[X] K p) = algebraMap A L (aeval t p)) :
    ∃ T : Set k, T.Finite ∧ ∀ c ∉ T,
      {m : MaximalSpectrum A | t - algebraMap k A c ∈ m.asIdeal}.encard ≤ Module.finrank K L := by
  let _ : Algebra k[X] A := (aeval t).toRingHom.toAlgebra
  let _ : Algebra k[X] L := ((algebraMap A L).comp (algebraMap k[X] A)).toAlgebra
  have : IsScalarTower k[X] A L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k[X] K L := IsScalarTower.of_algebraMap_eq fun p => (hKL p).symm
  have : IsScalarTower k k[X] A := IsScalarTower.of_algebraMap_eq fun c =>
    (aeval_C t c).symm
  have : Algebra.FiniteType k[X] A := Algebra.FiniteType.of_restrictScalars_finiteType k k[X] A
  obtain ⟨T, hT, h⟩ := exists_finite_encard_fibre_le_finrank (k := k) (A := A) K L
  refine ⟨T, hT, fun c hc => (h c hc).trans_eq' ?_⟩
  congr 1
  ext m
  change aeval t (Polynomial.X - C c) ∈ m.asIdeal ↔ _
  simp

end Aeval

section SchemeFibre

open PencilFamily PencilIncidence DegreeGMinusOne IncidenceScheme IncidenceDegree

variable {W : Scheme.{0}} [IsIntegral W] (g : W ⟶ aff1)

omit [IsIntegral W] in
/-- For `U` affine, a polynomial lying in the prime of `ℂ[T]` under the point `q` of `U` pulls
back into `q` (converse of `IncidenceDegree.mem_asIdeal_of_polyToSections_mem`). -/
theorem polyToSections_mem_of_mem {U : W.Opens} (hU : IsAffineOpen U)
    (q : PrimeSpectrum Γ(W, U)) (r : ℂ[X])
    (h : r ∈ PrimeSpectrum.asIdeal (g.base (hU.fromSpec.base q))) :
    polyToSections g U r ∈ q.asIdeal := by
  by_contra hr
  have h4 : q ∈ PrimeSpectrum.basicOpen (polyToSections g U r) := hr
  rw [← hU.fromSpec_preimage_basicOpen] at h4
  have h3 : hU.fromSpec.base q ∈ W.basicOpen (polyToSections g U r) := h4
  change _ ∈ W.basicOpen (W.presheaf.map (homOfLE le_top).op _) at h3
  rw [Scheme.basicOpen_res] at h3
  have h2 := h3.2
  have e := Scheme.preimage_basicOpen g ((Scheme.ΓSpecIso (.of ℂ[X])).inv.hom r)
  have h1 : g.base (hU.fromSpec.base q) ∈
      aff1.basicOpen ((Scheme.ΓSpecIso (.of ℂ[X])).inv.hom r) :=
    (congrArg (fun V : W.Opens => hU.fromSpec.base q ∈ V) e).mpr h2
  rw [basicOpen_eq_of_affine] at h1
  exact h1 h

/-- The prime of the `ℂ`-point `c` of `𝔸¹` contains `T - c`. -/
theorem X_sub_C_mem_aff1Pt (c : ℂ) :
    Polynomial.X - C c ∈ PrimeSpectrum.asIdeal ((aff1Pt c).base (IsLocalRing.closedPoint ℂ)) := by
  change eval c (Polynomial.X - C c) ∈ IsLocalRing.maximalIdeal ℂ
  simp

/-- **The general fibre of an integral curve over `𝔸¹` has exactly `[ℂ(W) : ℂ(l)]` closed
points.** For an integral `W`, locally of finite type over `ℂ`, with a dominant `g : W ⟶ 𝔸¹`,
`ℂ(W)` finite over `ℂ(l)` and every proper closed subset finite (a curve), all `c : ℂ` but
finitely many have exactly `[ℂ(W) : ℂ(l)]` closed points of `W` over them. The lower bound is
`DegreeFibre`, the upper bound `exists_finite_encard_fibre_le_finrank_of_aeval`, on an affine
open whose complement (finite) is avoided. -/
theorem exists_finite_encard_closedPoints_eq [IsDominant g] [LocallyOfFiniteType (g ≫ aff1Str)]
    (hC : ∀ C : Set W, IsClosed C → C ≠ Set.univ → C.Finite)
    (hfd : letI := ffAlgebra g; FiniteDimensional ℂ⟮coordOf g⟯ W.functionField) :
    letI := ffAlgebra g
    ∃ T : Set ℂ, T.Finite ∧ ∀ c ∉ T, {w : W | IsClosed ({w} : Set W) ∧
      g.base w = (aff1Pt c).base (IsLocalRing.closedPoint ℂ)}.encard =
        Module.finrank ℂ⟮coordOf g⟯ W.functionField := by
  let _ := ffAlgebra g
  obtain ⟨U, hU, hne⟩ : ∃ U : W.Opens, IsAffineOpen U ∧ Nonempty U := by
    obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (genericPoint W)) isOpen_univ
    exact ⟨U, hU, ⟨⟨_, hx⟩⟩⟩
  let _ := sectionsAlgebra g U
  have hft := finiteType_sections g hU
  have htr := transcendental_coordOf g
  let e := RatFunc.algEquivOfTranscendental (coordOf g) htr
  let _ : Algebra ℂ[X] ℂ⟮coordOf g⟯ :=
    ((e : RatFunc ℂ →+* ℂ⟮coordOf g⟯).comp (algebraMap ℂ[X] (RatFunc ℂ))).toAlgebra
  have : IsFractionRing ℂ[X] ℂ⟮coordOf g⟯ :=
    IsLocalization.isLocalization_of_algEquiv _
      (AlgEquiv.ofRingEquiv (f := e.toRingEquiv) fun _ => rfl)
  have := functionField_isFractionRing_of_isAffineOpen W U hU
  have : JacobsonSpace W := LocallyOfFiniteType.jacobsonSpace (g ≫ aff1Str)
  have hKL : ∀ p : ℂ[X], algebraMap ℂ⟮coordOf g⟯ W.functionField
      (algebraMap ℂ[X] ℂ⟮coordOf g⟯ p) =
      algebraMap Γ(W, U) W.functionField (aeval (polyToSections g U Polynomial.X) p) := by
    intro p
    have h1 : algebraMap ℂ[X] ℂ⟮coordOf g⟯ p = aeval (AdjoinSimple.gen ℂ (coordOf g)) p :=
      RatFunc.algEquivOfTranscendental_algebraMap (coordOf g) htr p
    have h2 := congrArg (fun k : ℂ[X] →+* Γ(W, U) => k p) (aeval_polyToSections g U)
    have h3 := congrArg (fun k : ℂ[X] →+* W.functionField => k p) (aeval_coordOf g)
    simp only [RingHom.coe_coe] at h2 h3
    rw [h1, h2, algebraMap_polyToSections, ← h3]
    exact (aeval_algebraMap_apply W.functionField (AdjoinSimple.gen ℂ (coordOf g)) p).symm
  have := hfd
  obtain ⟨T₁, hT₁⟩ := DegreeFibre.exists_finset_finrank_le_encard_fibre_of_aeval
    (polyToSections g U Polynomial.X) ℂ⟮coordOf g⟯ W.functionField hKL
  obtain ⟨T₂, hT₂, hT₂'⟩ := exists_finite_encard_fibre_le_finrank_of_aeval
    (polyToSections g U Polynomial.X) ℂ⟮coordOf g⟯ W.functionField hKL
  -- the points outside `U` lie over finitely many `c`
  have hout : ((U : Set W)ᶜ).Finite := by
    refine hC _ U.isOpen.isClosed_compl fun h => ?_
    obtain ⟨⟨w, hw⟩⟩ := hne
    exact (Set.eq_univ_iff_forall.1 h w) hw
  let T₃ : Set ℂ := ⋃ w ∈ (U : Set W)ᶜ,
    {c : ℂ | g.base w = (aff1Pt c).base (IsLocalRing.closedPoint ℂ)}
  have hT₃ : T₃.Finite := hout.biUnion fun w _ => Set.Subsingleton.finite fun c hc c' hc' =>
    aff1Pt_apply_injective (hc.symm.trans hc')
  refine ⟨(T₁ : Set ℂ) ∪ T₂ ∪ T₃, ((T₁.finite_toSet.union hT₂).union hT₃), fun c hc => ?_⟩
  simp only [Set.mem_union, not_or] at hc
  obtain ⟨⟨hc₁, hc₂⟩, hc₃⟩ := hc
  set Fib := {w : W | IsClosed ({w} : Set W) ∧
    g.base w = (aff1Pt c).base (IsLocalRing.closedPoint ℂ)}
  set Ma := {m : MaximalSpectrum Γ(W, U) |
    polyToSections g U Polynomial.X - algebraMap ℂ Γ(W, U) c ∈ m.asIdeal}
  let f : MaximalSpectrum Γ(W, U) → W := fun m =>
    hU.fromSpec.base ⟨m.asIdeal, m.isMaximal.isPrime⟩
  have hMaFib : Ma.encard ≤ Fib.encard := by
    refine Set.encard_le_encard_of_injOn (f := f) (fun m hm => ⟨?_, ?_⟩)
      (fun m _ m' _ hmm => ?_)
    · have h1 : (⟨m.asIdeal, m.isMaximal.isPrime⟩ : ↥(Spec Γ(W, U))) ∈
          closedPoints ↥(Spec Γ(W, U)) :=
        mem_closedPoints_iff.2 ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2 m.isMaximal)
      rw [← hU.fromSpec.isOpenEmbedding.preimage_closedPoints] at h1
      exact mem_closedPoints_iff.1 h1
    · refine eq_aff1Pt_of_mem _ c
        (mem_asIdeal_of_polyToSections_mem g hU ⟨m.asIdeal, m.isMaximal.isPrime⟩ _ ?_)
      have h1 : polyToSections g U Polynomial.X - algebraMap ℂ Γ(W, U) c ∈ m.asIdeal := hm
      rwa [map_sub]
    · have h1 := hU.fromSpec.isOpenEmbedding.injective hmm
      exact MaximalSpectrum.ext (congrArg PrimeSpectrum.asIdeal h1)
  have hFibMa : Fib.encard ≤ Ma.encard := by
    have key : ∀ w ∈ Fib, ∃ m ∈ Ma, f m = w := by
      rintro w ⟨hw, hwc⟩
      have hwU : w ∈ (U : Set W) := by
        by_contra h
        exact hc₃ (Set.mem_biUnion h hwc)
      rw [← hU.range_fromSpec] at hwU
      obtain ⟨p, rfl⟩ := hwU
      have hcl : IsClosed ({p} : Set ↥(Spec Γ(W, U))) := by
        have h1 : ({p} : Set ↥(Spec Γ(W, U))) = hU.fromSpec.base ⁻¹' {hU.fromSpec.base p} := by
          ext p'
          simp only [Set.mem_singleton_iff, Set.mem_preimage]
          exact ⟨fun h => h ▸ rfl, fun h => hU.fromSpec.isOpenEmbedding.injective h⟩
        rw [h1]
        exact hw.preimage hU.fromSpec.continuous
      have hpmax : p.asIdeal.IsMaximal :=
        (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).1 hcl
      refine ⟨⟨p.asIdeal, hpmax⟩, ?_, rfl⟩
      have h1 := polyToSections_mem_of_mem g hU p _ (hwc ▸ X_sub_C_mem_aff1Pt c)
      change _ ∈ p.asIdeal
      rwa [map_sub] at h1
    choose! h hh using key
    refine Set.encard_le_encard_of_injOn (f := h) (fun w hw => (hh w hw).1)
      fun w hw w' hw' hww => ?_
    rw [← (hh w hw).2, ← (hh w' hw').2, hww]
  refine le_antisymm (hFibMa.trans (hT₂' c hc₂)) ((hT₁ c ?_).trans hMaFib)
  exact fun h => hc₁ (Finset.mem_coe.2 h)

end SchemeFibre

section Curve

open PencilFamily PencilIncidence DegreeGMinusOne IncidenceScheme IncidenceDegree IncidenceAction

variable {X : Over (Spec (.of ℂ))} [LocallyOfFiniteType X.hom] [CompactSpace X.left]

/-- **The general fibre of a curve `Z₀ ⊂ X × 𝔸¹` has a constant number of points**
(`exists_generic_ncard`): for `Z₀` integral, dominating `𝔸¹`, with finite fibres, there is `d`
(`= [ℂ(Z₀) : ℂ(l)]`) with `|{a | (a, l) ∈ Z₀}| = d` for all `l` outside a finite set. -/
theorem exists_generic_ncard (Z₀ : Closeds (fam X)) [IsIntegral (redSub Z₀)]
    [IsDominant (redA Z₀)] (hfin : ∀ l : ℂ, {a | PtIn X Z₀ a l}.Finite) :
    ∃ d : ℕ, ∃ T : Set ℂ, T.Finite ∧ ∀ l ∉ T, {a | PtIn X Z₀ a l}.ncard = d := by
  have : LocallyOfFiniteType (redA Z₀ ≫ aff1Str) := by
    rw [redA_str]
    infer_instance
  obtain ⟨T, hT, h⟩ := exists_finite_encard_closedPoints_eq (redA Z₀)
    (finite_of_isClosed_of_ne_univ Z₀ hfin)
    (finiteDimensional_adjoin_coordOf (redA Z₀) (finite_functionField Z₀ hfin))
  let := ffAlgebra (redA Z₀)
  refine ⟨Module.finrank ℂ⟮coordOf (redA Z₀)⟯ (redSub Z₀).functionField, T, hT, fun l hl => ?_⟩
  have heq : {a | PtIn X Z₀ a l}.encard = {w : redSub Z₀ | IsClosed ({w} : Set (redSub Z₀)) ∧
      (redA Z₀).base w = (aff1Pt l).base (IsLocalRing.closedPoint ℂ)}.encard := by
    refine le_antisymm ?_ ?_
    · have key : ∀ a ∈ {a | PtIn X Z₀ a l}, ∃ w : redSub Z₀,
          (IsClosed ({w} : Set (redSub Z₀)) ∧
            (redA Z₀).base w = (aff1Pt l).base (IsLocalRing.closedPoint ℂ)) ∧
          (redι Z₀).base w = (incPt a l).base (IsLocalRing.closedPoint ℂ) := by
        intro a ha
        obtain ⟨w, hw, h1⟩ := exists_isClosed_of_ptIn Z₀ ha
        refine ⟨w, ⟨hw, ?_⟩, h1⟩
        rw [← famA_incPt_apply a l, ← h1]
        rfl
      choose! F hF using key
      refine Set.encard_le_encard_of_injOn (f := F) (fun a ha => (hF a ha).1)
        fun a ha a' ha' e => (incPt_apply_injective (l := l) (l' := l) ?_).1
      rw [← (hF a ha).2, ← (hF a' ha').2, e]
    · have key : ∀ w ∈ {w : redSub Z₀ | IsClosed ({w} : Set (redSub Z₀)) ∧
          (redA Z₀).base w = (aff1Pt l).base (IsLocalRing.closedPoint ℂ)},
          ∃ a, PtIn X Z₀ a l ∧
            (redι Z₀).base w = (incPt a l).base (IsLocalRing.closedPoint ℂ) := by
        rintro w ⟨hw, hwc⟩
        obtain ⟨a, l', h1, h2⟩ := exists_ptIn_of_isClosed Z₀ w hw
        have hl : l' = l := by
          refine aff1Pt_apply_injective ?_
          rw [← hwc, ← famA_incPt_apply a l', ← h2]
          rfl
        subst hl
        exact ⟨a, h1, h2⟩
      rcases Set.eq_empty_or_nonempty {w : redSub Z₀ | IsClosed ({w} : Set (redSub Z₀)) ∧
          (redA Z₀).base w = (aff1Pt l).base (IsLocalRing.closedPoint ℂ)} with h0 | ⟨w₀, hw₀⟩
      · rw [h0]
        simp
      · obtain ⟨a₀, -⟩ := key w₀ hw₀
        have : Nonempty (𝟙_ (Over (Spec (.of ℂ))) ⟶ X) := ⟨a₀⟩
        choose! f hf using key
        refine Set.encard_le_encard_of_injOn (f := f) (fun w hw => (hf w hw).1)
          fun w hw w' hw' e => redι_injective Z₀ ?_
        rw [(hf w hw).2, (hf w' hw').2, e]
  rw [Set.ncard_def, heq, h l hl, ENat.toNat_natCast]

open scoped CategoryTheory.MonObj
open PencilIncidenceFibres in
/-- **The number of classes in a general fibre is constant.** For `Z` closed and stable under
`K(L)` (finite), and `Z₀` an irreducible component of `Z`, integral, dominating `𝔸¹`, with
finite fibres: outside finitely many `l` the fibre of `Z₀` is a union of orbits of the
stabiliser `H ⊆ K(L)` of `Z₀` (`IncidenceAction.exists_finite_mem_stab`), each orbit being one
class, so `|Z₀,l| = |H| · |φ_L(Z₀,l)|`; with `exists_generic_ncard` the class count is
`d / |H|` for all `l` but finitely many. -/
theorem exists_generic_ncard_fibreClasses [GrpObj X] [IsAbelianVariety ℂ X] {L : X.left.Modules}
    [Stacks.Ample.IsInvertibleModule X.left L] (Z Z₀ : Closeds (fam X))
    [IsIntegral (redSub Z₀)] [IsDominant (redA Z₀)] (hZ₀Z : Z₀ ≤ Z)
    (hirr : IsIrreducible (Z₀ : Set (fam X)))
    (hmax : ∀ V : Set (fam X), IsIrreducible V → V ⊆ Z → (Z₀ : Set (fam X)) ⊆ V →
      V = (Z₀ : Set (fam X)))
    (hfin : ∀ l : ℂ, {a | PtIn X Z₀ a l}.Finite) (hK : (KL.kernelSet X L).Finite)
    (hstab : ∀ (a k : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (l : ℂ), k ∈ KL.kernelSet X L →
      PtIn X Z a l → PtIn X Z (a * k) l) :
    ∃ k : ℕ, ∃ T : Set ℂ, T.Finite ∧ ∀ l ∉ T, (Rank.fibreClasses X L Z₀ l).ncard = k := by
  classical
  have : Finite (klSubgroup X L) := hK.to_subtype
  let ρ := transFam X (klSubgroup X L)
  have hZ : stab ρ Z = ⊤ := stab_eq_top ρ Z fun k a l ha => by
    rw [transFam_pt]
    exact hstab a _ l ((klSubgroup X L).inv_mem k.2) ha
  obtain ⟨B, hB, hBst⟩ := exists_finite_mem_stab Z₀ ρ hfin hZ₀Z hirr hmax hZ
  obtain ⟨d, T, hT, hd⟩ := exists_generic_ncard Z₀ hfin
  set H := stab ρ Z₀ with hH
  have hHpos : 0 < Nat.card H := Nat.card_pos
  refine ⟨d / Nat.card H, B ∪ T, hB.union hT, fun l hl => ?_⟩
  simp only [Set.mem_union, not_or] at hl
  set F := {a | PtIn X Z₀ a l} with hFdef
  set C := Rank.fibreClasses X L Z₀ l with hC
  have hrep : ∀ c ∈ C, ∃ a ∈ F, KL.phi X L a = c := fun c hc => hc
  choose! rep hrepF hrepc using hrep
  have hmemH : ∀ (h : H) (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X), a ∈ F →
      a * (((h : klSubgroup X L) : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X))⁻¹ ∈ F := by
    intro h a ha
    have h1 : (ρ (h : klSubgroup X L)).asIso.hom.base (pt a l) ∈ (Z₀ : Set (fam X)) :=
      (mem_stab ρ).1 h.2 ▸ ⟨pt a l, ha, rfl⟩
    rw [transFam_pt] at h1
    exact h1
  let Φ : H × C → F := fun p => ⟨rep p.2.1 * (((p.1 : klSubgroup X L) :
    𝟙_ (Over (Spec (.of ℂ))) ⟶ X))⁻¹, hmemH p.1 _ (hrepF _ p.2.2)⟩
  have hphi : ∀ (h : H) (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X),
      KL.phi X L (a * (((h : klSubgroup X L) : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X))⁻¹) =
        KL.phi X L a := by
    intro h a
    rw [KL.phi_mul, phi_inv, (mem_klSubgroup L).1 (h : klSubgroup X L).2, neg_zero, add_zero]
  have hbij : Function.Bijective Φ := by
    refine ⟨fun p p' hpp => ?_, fun a => ?_⟩
    · have e1 : rep p.2.1 * (((p.1 : klSubgroup X L) : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X))⁻¹ =
          rep p'.2.1 * (((p'.1 : klSubgroup X L) : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X))⁻¹ :=
        congrArg Subtype.val hpp
      have e2 : p.2.1 = p'.2.1 := by
        have := congrArg (KL.phi X L) e1
        rwa [hphi, hphi, hrepc _ p.2.2, hrepc _ p'.2.2] at this
      have e3 : p.2 = p'.2 := Subtype.ext e2
      rw [e3] at e1
      have e4 := inv_injective (mul_left_cancel e1)
      exact Prod.ext (Subtype.ext (Subtype.ext e4)) e3
    · obtain ⟨a, ha⟩ := a
      have hc : KL.phi X L a ∈ C := ⟨a, ha, rfl⟩
      set r := rep (KL.phi X L a)
      have hk : a⁻¹ * r ∈ klSubgroup X L := by
        rw [mem_klSubgroup, KL.phi_mul, phi_inv, hrepc _ hc, neg_add_cancel]
      have hpt : (ρ ⟨a⁻¹ * r, hk⟩).asIso.hom.base (pt r l) ∈ (Z₀ : Set (fam X)) := by
        rw [transFam_pt]
        change pt (r * (a⁻¹ * r)⁻¹) l ∈ (Z₀ : Set (fam X))
        rw [mul_inv_rev, inv_inv, mul_inv_cancel_left]
        exact ha
      have hkH : (⟨a⁻¹ * r, hk⟩ : klSubgroup X L) ∈ H :=
        hBst _ r l hl.1 (hrepF _ hc) hpt
      refine ⟨(⟨⟨a⁻¹ * r, hk⟩, hkH⟩, ⟨KL.phi X L a, hc⟩), Subtype.ext ?_⟩
      change r * (a⁻¹ * r)⁻¹ = a
      rw [mul_inv_rev, inv_inv, mul_inv_cancel_left]
  have hcard : F.ncard = Nat.card H * C.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq C, ← Nat.card_prod]
    exact (Nat.card_eq_of_bijective Φ hbij).symm
  rw [hd l hl.2] at hcard
  rw [hcard, Nat.mul_div_cancel_left _ hHpos]

end Curve

section Components

open PencilFamily PencilIncidence DegreeGMinusOne IncidenceScheme IncidenceAction

variable {X : Over (Spec (.of ℂ))} [LocallyOfFiniteType X.hom] [CompactSpace X.left]

/-- **A component carrying infinitely many marked points.** If infinitely many `l` carry a
point `(a, l) ∈ Z` with `p a l`, some irreducible component `Z₀` of `Z` does too
(`IncidenceScheme.exists_component_infinite` with a predicate on the points). -/
theorem exists_component_infinite_of (Z : Closeds (fam X))
    (p : (𝟙_ (Over (Spec (.of ℂ))) ⟶ X) → ℂ → Prop)
    (hinf : {l : ℂ | ∃ a, PtIn X Z a l ∧ p a l}.Infinite) :
    ∃ Z₀ : Closeds (fam X), IsIrreducible (Z₀ : Set (fam X)) ∧ Z₀ ≤ Z ∧
      (∀ V : Set (fam X), IsIrreducible V → V ⊆ Z → (Z₀ : Set (fam X)) ⊆ V →
        V = (Z₀ : Set (fam X))) ∧
      {l : ℂ | ∃ a, PtIn X Z₀ a l ∧ p a l}.Infinite := by
  have : IsLocallyNoetherian (fam X) :=
    LocallyOfFiniteType.isLocallyNoetherian (famX X ≫ X.hom)
  obtain ⟨S, hS, hirr, hZ⟩ := NoetherianSpace.exists_finite_set_closeds_irreducible Z
  let U : Closeds (fam X) :=
    ⟨⋃ T' ∈ S, (T' : Set (fam X)), hS.isClosed_biUnion fun T' _ => T'.2⟩
  have hU : Z ≤ U := by
    rw [hZ]
    exact sSup_le fun T' hT' => SetLike.coe_subset_coe.1 (Set.subset_biUnion_of_mem hT')
  obtain ⟨T, hT, hTinf⟩ : ∃ T ∈ S, {l : ℂ | ∃ a, PtIn X T a l ∧ p a l}.Infinite := by
    by_contra hcon
    push Not at hcon
    refine hinf ((hS.biUnion fun T hT => hcon T hT).subset ?_)
    rintro l ⟨a, ha, hp⟩
    obtain ⟨T, hT, h2⟩ := Set.mem_iUnion₂.1
      (show (incPt a l).base (IsLocalRing.closedPoint ℂ) ∈ (U : Set (fam X)) from hU ha)
    exact Set.mem_iUnion₂.2 ⟨T, hT, a, h2, hp⟩
  obtain ⟨Z₀, hTZ₀, hmax⟩ := hS.exists_le_maximal hT
  have hle : ∀ T' ∈ S, T' ≤ Z := fun T' hT' => hZ ▸ le_sSup hT'
  refine ⟨Z₀, hirr Z₀ hmax.1, hle Z₀ hmax.1, fun V hV hVZ hZ₀V => ?_, hTinf.mono ?_⟩
  · have hcov : V ⊆ ⋃₀ ↑(hS.toFinset.image fun T' : Closeds (fam X) => (T' : Set (fam X))) := by
      intro v hv
      obtain ⟨T', hT', h2⟩ := Set.mem_iUnion₂.1 (show v ∈ (U : Set (fam X)) from hU (hVZ hv))
      exact Set.mem_sUnion.2 ⟨T', Finset.mem_coe.2 (Finset.mem_image.2
        ⟨T', hS.mem_toFinset.2 hT', rfl⟩), h2⟩
    obtain ⟨z, hz, hVz⟩ := isIrreducible_iff_sUnion_isClosed.1 hV _ (by
      intro z hz
      obtain ⟨T', -, rfl⟩ := Finset.mem_image.1 hz
      exact T'.2) hcov
    obtain ⟨T', hT', rfl⟩ := Finset.mem_image.1 hz
    have hT'S : T' ∈ S := hS.mem_toFinset.1 hT'
    have h3 : Z₀ ≤ T' := SetLike.coe_subset_coe.1 (hZ₀V.trans hVz)
    have h4 : T' ≤ Z₀ := hmax.2 hT'S h3
    exact subset_antisymm (hVz.trans (SetLike.coe_subset_coe.2 h4)) hZ₀V
  · rintro l ⟨a, ha, hp⟩
    exact ⟨a, hTZ₀ ha, hp⟩

/-- **The generic point of `Z₀` lies over the closure of a set of points it meets infinitely
often.** If infinitely many `l` carry a point `(a, l) ∈ Z₀` with `a ∈ S`, then the image
`genPt X Z₀` in `X` of the generic point of `Z₀` lies in the closure of the points of `S`: the
points of `Z₀` over `S` are infinitely many, so they are dense in the curve `Z₀`
(`IncidenceAction.finite_of_isClosed_of_ne_univ`). -/
theorem genPt_mem_closure (Z₀ : Closeds (fam X)) [IsIntegral (redSub Z₀)]
    (hfin : ∀ l : ℂ, {a | PtIn X Z₀ a l}.Finite) (S : Set (𝟙_ (Over (Spec (.of ℂ))) ⟶ X))
    (hinf : {l : ℂ | ∃ a ∈ S, PtIn X Z₀ a l}.Infinite) :
    Rigidity.genPt X Z₀ ∈ closure (KLVanish.pointOf X '' S) := by
  let T : Set (redSub Z₀) := {w | ∃ a ∈ S, ∃ l : ℂ,
    (redι Z₀).base w = (incPt a l).base (IsLocalRing.closedPoint ℂ)}
  have hTinf : T.Infinite := by
    have key : ∀ l ∈ {l : ℂ | ∃ a ∈ S, PtIn X Z₀ a l}, ∃ w ∈ T,
        (redA Z₀).base w = (aff1Pt l).base (IsLocalRing.closedPoint ℂ) := by
      rintro l ⟨a, ha, hal⟩
      obtain ⟨w, -, h1⟩ := exists_isClosed_of_ptIn Z₀ hal
      refine ⟨w, ⟨a, ha, l, h1⟩, ?_⟩
      rw [← famA_incPt_apply a l, ← h1]
      rfl
    choose! F hF using key
    refine Set.infinite_of_injOn_mapsTo (f := F) (fun l hl l' hl' e => ?_)
      (fun l hl => (hF l hl).1) hinf
    exact aff1Pt_apply_injective ((hF l hl).2.symm.trans (e ▸ (hF l' hl').2))
  have hcl : closure T = Set.univ := by
    by_contra hne
    exact hTinf ((finite_of_isClosed_of_ne_univ Z₀ hfin _ isClosed_closure hne).subset
      subset_closure)
  have hgen : genericPoint (redSub Z₀) ∈ closure T := hcl ▸ Set.mem_univ _
  have h1 : (Rigidity.toX X Z₀).base '' T ⊆ KLVanish.pointOf X '' S := by
    rintro _ ⟨w, ⟨a, ha, l, h⟩, rfl⟩
    refine ⟨a, ha, ?_⟩
    change a.left.base (IsLocalRing.closedPoint ℂ) = (famX X).base ((redι Z₀).base w)
    rw [h, ← incPt_famX a l]
    rfl
  exact closure_mono h1 (image_closure_subset_closure_image (Rigidity.toX X Z₀).continuous
    ⟨_, hgen, rfl⟩)

end Components

section Infinity

open PencilFamily PencilIncidence DegreeGMinusOne IncidenceScheme LaurentPolynomial
open Spectral.PencilChart

/-- The `ℂ`-point `v` of `𝔾_m`. -/
noncomputable abbrev gmPt (v : ℂˣ) : Spec (.of ℂ) ⟶ gm :=
  Spec.map (CommRingCat.ofHom (LaurentPolynomial.eval₂ (RingHom.id ℂ) v))

theorem gmPt_gmStr (v : ℂˣ) : gmPt v ≫ gmStr = 𝟙 _ := by
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext x
  simp

theorem gmPt_gmTo_one (v : ℂˣ) : gmPt v ≫ gmTo (T 1) = aff1Pt (v : ℂ) := by
  rw [← Spec.map_comp]
  refine congrArg Spec.map (CommRingCat.hom_ext (Polynomial.ringHom_ext (fun x => ?_) ?_))
  · simp
  · simp

theorem gmPt_gmTo_neg_one (v : ℂˣ) : gmPt v ≫ gmTo (T (-1)) = aff1Pt ((v : ℂ)⁻¹) := by
  rw [← Spec.map_comp]
  refine congrArg Spec.map (CommRingCat.hom_ext (Polynomial.ringHom_ext (fun x => ?_) ?_))
  · simp
  · simp

variable {X : Over (Spec (.of ℂ))}

/-- The `ℂ`-point `(a, v)` of `X × 𝔾_m`. -/
noncomputable def famGmPt (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (v : ℂˣ) :
    Spec (.of ℂ) ⟶ famGm X :=
  pullback.lift a.left (gmPt v) (by
    have h : a.left ≫ X.hom = 𝟙 _ := Over.w a
    rw [h, gmPt_gmStr]
    rfl)

theorem famGmPt_chart_one (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (v : ℂˣ) :
    famGmPt a v ≫ chart X (T 1) = incPt a (v : ℂ) := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, chart_famX, famGmPt, pullback.lift_fst, incPt, pullback.lift_fst]
  · rw [Category.assoc, chart_famA, famGmPt, pullback.lift_snd_assoc, gmPt_gmTo_one, incPt,
      pullback.lift_snd]

theorem famGmPt_chart_neg_one (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (v : ℂˣ) :
    famGmPt a v ≫ chart X (T (-1)) = incPt a ((v : ℂ)⁻¹) := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, chart_famX, famGmPt, pullback.lift_fst, incPt, pullback.lift_fst]
  · rw [Category.assoc, chart_famA, famGmPt, pullback.lift_snd_assoc, gmPt_gmTo_neg_one, incPt,
      pullback.lift_snd]

/-- **The inversion `l ↦ l⁻¹` of a closed set, over `𝔾_m`.** For a closed `Z₀ ⊂ X × 𝔸¹` there
is a closed `Y` with `(a, u) ∈ Y ↔ (a, u⁻¹) ∈ Z₀` for `u ≠ 0`: the closure of the image of
`Z₀ ∩ (X × 𝔾_m)` under the chart `u = l⁻¹` (`Spectral.PencilChart.chart`, open immersions). -/
theorem exists_closeds_inv (Z₀ : Closeds (fam X)) :
    ∃ Y : Closeds (fam X), ∀ (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (u : ℂ), u ≠ 0 →
      (PtIn X Y a u ↔ PtIn X Z₀ a u⁻¹) := by
  let e₁ := chart X (T 1)
  let e₂ := chart X (T (-1))
  let C : Set (famGm X) := e₁.base ⁻¹' (Z₀ : Set (fam X))
  have hC : IsClosed C := Z₀.isClosed.preimage e₁.continuous
  refine ⟨⟨closure (e₂.base '' C), isClosed_closure⟩, fun a u hu => ?_⟩
  let v : ℂˣ := Units.mk0 u⁻¹ (inv_ne_zero hu)
  let p : famGm X := (famGmPt a v).base (IsLocalRing.closedPoint ℂ)
  have hp₁ : e₁.base p = (incPt a u⁻¹).base (IsLocalRing.closedPoint ℂ) := by
    change (famGmPt a v ≫ e₁).base _ = _
    rw [famGmPt_chart_one]
    rfl
  have hp₂ : e₂.base p = (incPt a u).base (IsLocalRing.closedPoint ℂ) := by
    change (famGmPt a v ≫ e₂).base _ = _
    rw [famGmPt_chart_neg_one]
    simp [v]
  change (incPt a u).base (IsLocalRing.closedPoint ℂ) ∈ closure (e₂.base '' C) ↔
    (incPt a u⁻¹).base (IsLocalRing.closedPoint ℂ) ∈ (Z₀ : Set (fam X))
  rw [← hp₁, ← hp₂]
  constructor
  · intro h
    have h1 : p ∈ e₂.base ⁻¹' closure (e₂.base '' C) := h
    rw [← e₂.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image, hC.closure_eq] at h1
    exact h1
  · intro h
    exact subset_closure ⟨p, h, rfl⟩

end Infinity

section Main

open PencilFamily PencilIncidence DegreeGMinusOne IncidenceScheme IncidenceAction
  PencilIncidenceFibres Stacks.Zeta KLVanish
open scoped CategoryTheory.MonObj

attribute [local instance] AlgebraicGeometry.modulesLinear

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- **A second homomorphism has a gonal component** (item W2b). For a base-point-free `D` of
degree `n` with `h⁰(D) = r + 1` on a smooth `C_t` of genus `n + 1`, the canonical sequence
`0 → 𝒪_X^m → E → Q → 0` and `φ : E → Q` not a multiple of `q`, the incidence
`Z = {(a, l) : Hom(P_a, ker(φ - l q)) ≠ 0}` (closed) has an irreducible component `Z₀`,
integral with its reduced structure, which is `IsGonal k` for some `1 ≤ k ≤ r + 1`, has two
different `X`-coordinates, and whose generic point lies over the closure of the dual curve.

**Hypothesis `hA2`** (the shape of `Rank.finite_twoEigen_classes_of_A2`): the points
`a ∉ K(L)` with `dim Hom(P_a, E) ≥ 2` lie in a finite set. It is used only for the clause
`birational` of `IsGonal`; it is proved for pencils (`Spectral.Theta.exists_A2_finite_lmE`),
not in rank `r`. -/
theorem exists_gonalComponent (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) (ht : IsSmoothCurveOfGenus X L t (n + 1))
    [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K) (hD : IsBasePointFree (curveOf X L t) D)
    (r : ℕ) (hr : h0 (curveOf X L t) D = r + 1) (hdeg : divDeg D = n)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections) (hs : IsLMData L t D s)
    {m : ℕ} (j : trivialSheaf X.left m ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact) (hq : q ≠ 0)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hφ : ∀ c : ℂ, φ ≠ c • q)
    (hA2 : ∃ A₂ : Set (𝟙_ (Over (Spec (.of ℂ))) ⟶ X), A₂.Finite ∧
      ∀ a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X, KL.phi X L a ≠ 0 →
        2 ≤ Module.finrank ℂ (fibreBundle L a ⟶ lmE _ s) → a ∈ A₂) :
    ∃ Z : Set (fam X), IsClosed Z ∧ (∀ a l, PtIn X Z a l ↔ InZ L φ q a l) ∧
      ∃ (Z₀ : Closeds (fam X)) (_ : IsIntegral (redSub Z₀)) (k : ℕ),
        (Z₀ : Set (fam X)) ⊆ Z ∧ 1 ≤ k ∧ k ≤ r + 1 ∧ IsGonal X L k Z₀ ∧
        (∃ a a' l l', PtIn X Z₀ a l ∧ PtIn X Z₀ a' l' ∧ a ≠ a') ∧
        Rigidity.genPt X Z₀ ∈ closure (KLVanish.pointOf X '' dualCurve X L t D K) := by
  classical
  have : LocallyOfFiniteType X.hom := inferInstance
  have : CompactSpace X.left := inferInstance
  have hpos : 0 < h0 (curveOf X L t) D := by omega
  have hK : (KL.kernelSet X L).Finite := openKLFinite X hdim L hamp n hn hh0 hNS
  obtain ⟨Z, Zinf, hZ, -, hZinv, hZinf0⟩ := exists_closeds_inZ_inZInfty hdim hamp n hn hh0 hNS
    t D K hKc s hD hs hpos j q w hS hq φ hφ
  -- the dual curve is infinite, so infinitely many `l` carry a point off `K(L)`
  have hinfD := globalDualCurveInfinite_rank L hdim hamp n hn hh0 hNS t ht D K hKc
    (by omega) hdeg
  have hcurve : {x | KL.phi X L x ≠ 0 ∧ ∃ u : fibreBundle L x ⟶ lmE _ s, u ≠ 0} =
      dualCurve X L t D K :=
    (fst_image_inZ_eq hdim hamp n hn hh0 hNS t D K s hD hs j q w hS φ).symm.trans
      (fst_image_inZ_eq_curve hdim hamp n hn hh0 hNS t D K hKc s hD hs j q w hS φ)
  have hsnd := infinite_snd_image_inZ hdim hamp n hn hh0 hNS t D K hKc s hD hs j q w hS φ hφ
    (by rwa [hcurve])
  have hmemD : ∀ a l, KL.phi X L a ≠ 0 → InZ L φ q a l → a ∈ dualCurve X L t D K := by
    intro a l ha hal
    exact (fst_image_inZ_eq_curve hdim hamp n hn hh0 hNS t D K hKc s hD hs j q w hS φ).subset
      ⟨(a, l), ⟨ha, hal⟩, rfl⟩
  have hinfZ : {l : ℂ | ∃ a, PtIn X Z a l ∧ KL.phi X L a ≠ 0}.Infinite := by
    refine hsnd.mono ?_
    rintro l ⟨p, ⟨hp, hpz⟩, rfl⟩
    exact ⟨p.1, (hZ _ _).2 hpz, hp⟩
  -- the component
  obtain ⟨Z₀, hirr, hle, hmax, hinf₀⟩ :=
    exists_component_infinite_of Z (fun a _ => KL.phi X L a ≠ 0) hinfZ
  have hsub : ∀ a l, PtIn X Z₀ a l → InZ L φ q a l := fun a l h => (hZ a l).1 (hle h)
  have hfin₀ : ∀ l : ℂ, {a | PtIn X Z₀ a l}.Finite := fun l =>
    (finite_inZ_fibre_higherRank hdim hamp n hn hh0 hNS t D K hKc s hD hs q φ hφ l).subset
      fun a ha => hsub a l ha
  have hint := isIntegral_redSub Z₀ hirr
  have hinfl : {l : ℂ | ∃ a, PtIn X Z₀ a l}.Infinite :=
    hinf₀.mono fun l (hl : ∃ a, PtIn X Z₀ a l ∧ KL.phi X L a ≠ 0) => hl.imp fun _ h => h.1
  have hdom := isDominant_redA Z₀ hinfl
  -- the number of classes in a general fibre
  obtain ⟨k, T, hT, hTk⟩ := exists_generic_ncard_fibreClasses (L := L) Z Z₀ hle hirr hmax
    hfin₀ hK fun a κ l hκ h => (hZ _ _).2 (inZ_mul_of_mem_kernelSet L φ q hκ ((hZ a l).1 h))
  -- the points of `Z₀` over `K(L)` lie over finitely many `l`
  have hptX : ∀ (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (l : ℂ),
      (famX X).base ((incPt a l).base (IsLocalRing.closedPoint ℂ)) = KLVanish.pointOf X a := by
    intro a l
    change (incPt a l ≫ famX X).base _ = _
    rw [incPt_famX]
  have hT₀ : {l : ℂ | ∃ a, PtIn X Z₀ a l ∧ KL.phi X L a = 0}.Finite := by
    let C : (𝟙_ (Over (Spec (.of ℂ))) ⟶ X) → Closeds (fam X) := fun κ =>
      Z₀ ⊓ ⟨(famX X).base ⁻¹' {KLVanish.pointOf X κ}, by
        have hκ : κ.left ≫ X.hom = 𝟙 _ := Over.w κ
        exact (pointEquivClosedPoint X.hom ⟨κ.left, hκ⟩).2.preimage (famX X).continuous⟩
    have hCne : ∀ κ ∈ KL.kernelSet X L, C κ ≠ Z₀ := by
      intro κ hκ hC
      obtain ⟨l, a, ha, hφa⟩ := hinf₀.nonempty
      have h1 : PtIn X (C κ) a l := hC ▸ ha
      have h2 : KLVanish.pointOf X a = KLVanish.pointOf X κ := (hptX a l).symm.trans h1.2
      have ha' : a.left ≫ X.hom = 𝟙 _ := Over.w a
      have hκ' : κ.left ≫ X.hom = 𝟙 _ := Over.w κ
      have h3 : a = κ := Over.OverMorphism.ext (ext_of_apply_closedPoint_eq X.hom ha' hκ' h2)
      exact hφa (h3 ▸ (KL.mem_kernelSet_iff X L κ).1 hκ)
    refine (hK.biUnion fun κ hκ =>
      finite_ptIn_of_lt Z₀ hfin₀ (C κ) inf_le_left (hCne κ hκ)).subset ?_
    rintro l ⟨a, ha, h0⟩
    exact Set.mem_biUnion ((KL.mem_kernelSet_iff X L a).2 h0) ⟨a, ha, hptX a l⟩
  have hgon : IsGonal X L k Z₀ := by
    refine ⟨hfin₀, hinfl, ?_, ?_, ?_⟩
    · refine Filter.eventually_cofinite.2 ((hT.union hT₀).subset fun l hl => ?_)
      by_contra hl'
      simp only [Set.mem_union, not_or] at hl'
      refine hl ⟨hTk l hl'.1, ?_⟩
      rintro ⟨a, ha, h0⟩
      exact hl'.2 ⟨a, ha, h0⟩
    · exact finite_twoEigen_classes_of_A2 hdim hamp n hn hh0 hNS t D K s hD hs j q w hS φ hA2
        Z₀ hsub
    · obtain ⟨Y, hY⟩ := exists_closeds_inv Z₀
      refine ⟨Y ⊓ Zinf, fun a u hu => ?_, fun a ha => (hZinf0 a).1 ha.2⟩
      change PtIn X Y a u ∧ PtIn X Zinf a u ↔ _
      rw [hY a u hu, hZinv a u hu]
      exact ⟨fun h => h.1, fun h => ⟨h, hle h⟩⟩
  have hk : k ≤ r + 1 := hgon.k_le fun l => by
    obtain ⟨hfinC, hcard⟩ := classes_inZ_fibre hdim hamp n hn hh0 hNS t D K hKc s hD hs q φ hφ l
    refine ⟨hfinC.toFinset, ?_, fun a ha => hfinC.mem_toFinset.2 ⟨a, hsub a l ha, rfl⟩⟩
    rw [← Set.ncard_eq_toFinset_card _ hfinC, ← hr]
    exact hcard
  -- two different `X`-coordinates
  have htwo : ∃ a a' l l', PtIn X Z₀ a l ∧ PtIn X Z₀ a' l' ∧ a ≠ a' := by
    obtain ⟨l, a, ha, hφa⟩ := hinf₀.nonempty
    have hE := KernelsEigen.isCoherent_lmE hdim hamp n hn hh0 hNS t D s hD hs
    have hfinE := finite_eigen_of_phi_ne_zero hdim hamp hNS hE j q w hS φ hφa
    obtain ⟨l', ⟨a', ha'⟩, hl'⟩ := (hinfl.sdiff hfinE).nonempty
    refine ⟨a, a', l, l', ha, ha', fun h => hl' ?_⟩
    rw [h]
    exact hsub a' l' ha'
  refine ⟨Z, Z.isClosed, hZ, Z₀, hint, k, hle, hgon.one_le, hk, hgon, htwo, ?_⟩
  refine genPt_mem_closure Z₀ hfin₀ _ (hinf₀.mono ?_)
  rintro l ⟨a, ha, hφa⟩
  exact ⟨a, hmemD a l hφa (hsub a l ha), ha⟩

end Main

end AbelianPetri.Rank
