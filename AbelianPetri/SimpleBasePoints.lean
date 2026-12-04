/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.CokernelInvertible
import StacksFrontier.RingTheory.NodalChart.Regularity
import StacksFrontier.RingTheory.RegularLocalRing.Colimit


/-!
# Bertini in characteristic 0 with simple base points

`BertiniInput X L n` (end of `CharZeroBertini.lean`) for `n = 2` is reduced to one named
geometric statement, `SimpleBasePoints X L`: the base points of `|L|` are closed points, and at
each of them some section is not in `m²` (read on the trivializing charts).

* Ring level (`AbelianPetri.SimpleBertini`):
  - `exists_residue`: Nullstellensatz, `A/m ≅ k` for `A` of finite type over `k` algebraically
    closed.
  - `eq_map_C_of_disjoint`: a prime of `A[x]` over the generic point of `k[x]` containing `m[x]` is
    `m[x]`.
  - `mul_notMem_map_C_sq`: the tangent computation `s·∑ xᵢfᵢ ∉ m²[x]` (via a map `A → k[ε]`
    built from a functional on `m/m²`).
  - `isRegularLocalRing_ulq_atPrime`: `A[x]/(∑ xᵢfᵢ)` is regular along the generic fibre
    (derivation `∂/∂xⱼ` away from base points, the tangent computation at them).
  - `exists_smooth_away_of_genericRegular`: generic smoothness needs regularity along the generic
    fibre only.
* Scheme level: `ChartSimpleBasePoints`, `isRegularLocalRing_chart`,
  `exists_basicOpen_subset_smoothLocus_of_simple`, `forGeneral_smooth_of_simpleBasePoints`.
* `AbelianPetri.SimpleBasePoints`, `simpleBasePoints_of_basePointFree`,
  `smoothGenerically_of_simpleBasePoints` (any `n ≥ 1`), `bertiniInput_of`.

The hypothesis "closed points" is needed: with a curve in the base locus (`f₁ = y`, `f₂ = ty`)
the generic member `y(x₁ + x₂t)` is singular although `y ∉ m²` everywhere.
-/

open MvPolynomial IsLocalRing

universe u

namespace AbelianPetri.SimpleBertini

open AbelianPetri.CharZeroBertini

section Residue

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A]

/-- Nullstellensatz: a maximal ideal of a finite type algebra over an algebraically closed field
has residue field `k`, through a ring map `r : A → k` with `a - r a ∈ m`. -/
theorem exists_residue [IsAlgClosed k] [Algebra.FiniteType k A] (m : Ideal A) [m.IsMaximal] :
    ∃ r : A →+* k, (∀ a, a - algebraMap k A (r a) ∈ m) ∧ (∀ a, r a = 0 ↔ a ∈ m) := by
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  have : Module.Finite k (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  have hsurj : Function.Surjective (algebraMap k (A ⧸ m)) := by
    intro y
    have hy : IsIntegral k y := Algebra.IsIntegral.isIntegral y
    obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one k y
      (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hy))
    exact ⟨c, hc⟩
  let e := RingEquiv.ofBijective (algebraMap k (A ⧸ m)) ⟨(algebraMap k (A ⧸ m)).injective, hsurj⟩
  refine ⟨e.symm.toRingHom.comp (Ideal.Quotient.mk m), fun a => ?_, fun a => ?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, Ideal.Quotient.mk_algebraMap]
    have : algebraMap k (A ⧸ m) (e.symm (Ideal.Quotient.mk m a)) = Ideal.Quotient.mk m a :=
      e.apply_symm_apply _
    simp [this]
  · simp [map_eq_zero_iff _ e.symm.injective, Ideal.Quotient.eq_zero_iff_mem]

end Residue

section Ring

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A]
  {ι : Type u} [Fintype ι]

omit [Fintype ι] in
/-- A prime of `A[x]` containing `m[x]` and no nonzero element of `k[x]` is `m[x]`. -/
theorem eq_map_C_of_disjoint [IsAlgClosed k] [Algebra.FiniteType k A] (m : Ideal A) [m.IsMaximal]
    (Q : Ideal (MvPolynomial ι A)) (hmQ : Ideal.map C m ≤ Q)
    (hdisj : ∀ g : MvPolynomial ι k, g ≠ 0 → MvPolynomial.map (algebraMap k A) g ∉ Q) :
    Q = Ideal.map C m := by
  obtain ⟨r, hr, -⟩ := exists_residue (k := k) m
  refine le_antisymm (fun b hb => ?_) hmQ
  have hdiff : b - MvPolynomial.map (algebraMap k A) (MvPolynomial.map r b) ∈ Ideal.map C m := by
    rw [MvPolynomial.mem_map_C_iff]
    intro μ
    rw [coeff_sub, coeff_map, coeff_map]
    exact hr _
  by_cases hg : MvPolynomial.map r b = 0
  · rw [hg, map_zero, sub_zero] at hdiff
    exact hdiff
  · exfalso
    refine hdisj _ hg ?_
    have := Q.sub_mem hb (hmQ hdiff)
    rwa [sub_sub_cancel] at this

omit [Fintype ι] in
theorem dual_eps_mul (p : MvPolynomial ι (DualNumber k)) :
    C DualNumber.eps * p = C DualNumber.eps *
      MvPolynomial.map (TrivSqZeroExt.inlHom k k)
        (MvPolynomial.map (TrivSqZeroExt.fstHom k k k).toRingHom p) := by
  refine MvPolynomial.ext _ _ fun μ => ?_
  simp only [coeff_C_mul, coeff_map]
  refine TrivSqZeroExt.ext ?_ ?_ <;> simp

omit [Fintype ι] in
theorem eq_zero_of_dual_eps_mul (g : MvPolynomial ι k)
    (h : C DualNumber.eps * MvPolynomial.map (TrivSqZeroExt.inlHom k k) g = 0) : g = 0 := by
  refine MvPolynomial.ext _ _ fun μ => ?_
  have := congrArg (fun p => TrivSqZeroExt.snd (p.coeff μ)) h
  simpa [coeff_C_mul, coeff_map] using this

/-- **The tangent computation at a simple base point.** If every `fᵢ` vanishes at the closed
point `m` (residue field `k`) and some `fⱼ ∉ m²`, then `s · ∑ xᵢ fᵢ ∉ m²[x]` for `s ∉ m[x]`. -/
theorem mul_notMem_map_C_sq [IsAlgClosed k] [Algebra.FiniteType k A] (m : Ideal A) [m.IsMaximal]
    (f : ι → A) (hf : ∀ i, f i ∈ m) (j : ι) (hj : f j ∉ m ^ 2) (s : MvPolynomial ι A)
    (hs : s ∉ Ideal.map C m) :
    s * Algebra.universalLinearForm f ∉ Ideal.map C (m ^ 2) := by
  classical
  obtain ⟨r, hr, hr0⟩ := exists_residue (k := k) m
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual k m.Cotangent, φ (m.toCotangent ⟨f j, hf j⟩) ≠ 0 := by
    by_contra h
    push Not at h
    have := (Module.forall_dual_apply_eq_zero_iff k _).1 h
    rw [Ideal.toCotangent_eq_zero] at this
    exact hj this
  let δ : A → k := fun a => φ (m.toCotangent ⟨a - algebraMap k A (r a), hr a⟩)
  have hδadd : ∀ a b, δ (a + b) = δ a + δ b := by
    intro a b
    simp only [δ, ← map_add]
    congr 2
    ext
    simp only [map_add, Submodule.coe_add]
    ring
  have hδmul : ∀ a b, δ (a * b) = r a * δ b + r b * δ a := by
    intro a b
    have hab : (a - algebraMap k A (r a)) * (b - algebraMap k A (r b)) ∈ m ^ 2 := by
      rw [sq]
      exact Ideal.mul_mem_mul (hr a) (hr b)
    have heq : (⟨a * b - algebraMap k A (r (a * b)), hr _⟩ : m) =
        ⟨(a - algebraMap k A (r a)) * (b - algebraMap k A (r b)),
          m.mul_mem_right (b - algebraMap k A (r b)) (hr a)⟩ +
        r a • (⟨b - algebraMap k A (r b), hr b⟩ : m) +
        r b • (⟨a - algebraMap k A (r a), hr a⟩ : m) := by
      ext
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Algebra.smul_def, map_mul]
      ring
    have h0 : m.toCotangent ⟨_, m.mul_mem_right (b - algebraMap k A (r b)) (hr a)⟩ = 0 :=
      (Ideal.toCotangent_eq_zero _ _).2 hab
    simp only [δ]
    rw [heq]
    simp only [map_add, LinearMap.map_smul_of_tower, h0, zero_add, smul_eq_mul]
  let ψ0 : A →+* DualNumber k :=
    { toFun := fun a => TrivSqZeroExt.inl (r a) + TrivSqZeroExt.inr (δ a)
      map_one' := by
        have : δ 1 = 0 := by
          have h := hδmul 1 1
          simp only [mul_one, map_one, one_mul] at h
          exact left_eq_add.1 h
        ext <;> simp [this]
      map_mul' := fun a b => by
        ext
        · simp
        · simp [hδmul]; ring
      map_zero' := by
        have : δ 0 = 0 := by
          have h := hδadd 0 0
          rw [add_zero] at h
          exact left_eq_add.1 h
        ext <;> simp [this]
      map_add' := fun a b => by ext <;> simp [hδadd] }
  have hψ0m : ∀ a ∈ m, ψ0 a = TrivSqZeroExt.inr (δ a) := by
    intro a ha
    have : r a = 0 := (hr0 a).2 ha
    ext <;> simp [ψ0, this]
  have hker : m ^ 2 ≤ RingHom.ker ψ0 := by
    rw [sq, Ideal.mul_le]
    intro a ha b hb
    rw [RingHom.mem_ker, map_mul, hψ0m a ha, hψ0m b hb, TrivSqZeroExt.inr_mul_inr]
  let ψ := MvPolynomial.map (σ := ι) ψ0
  let ℓ : MvPolynomial ι k := ∑ i, C (δ (f i)) * X i
  have hψF : ψ (Algebra.universalLinearForm f) =
      C DualNumber.eps * MvPolynomial.map (TrivSqZeroExt.inlHom k k) ℓ := by
    simp only [ψ, ℓ, Algebra.universalLinearForm, map_sum, map_mul, map_C, map_X, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, ← C_mul, hψ0m _ (hf i)]
    congr 2
    refine TrivSqZeroExt.ext ?_ ?_ <;> simp
  have hfst : MvPolynomial.map (TrivSqZeroExt.fstHom k k k).toRingHom (ψ s) =
      MvPolynomial.map r s := by
    have hc : ((TrivSqZeroExt.fstHom k k k).toRingHom).comp ψ0 = r :=
      RingHom.ext fun a => by simp [ψ0]
    simp only [ψ, MvPolynomial.map_map]
    exact congrArg (fun φ => MvPolynomial.map φ s) hc
  have hfstℓ : MvPolynomial.map (TrivSqZeroExt.fstHom k k k).toRingHom
      (MvPolynomial.map (TrivSqZeroExt.inlHom k k) ℓ) = ℓ := by
    rw [MvPolynomial.map_map]
    convert MvPolynomial.map_id ℓ
    refine RingHom.ext fun a => ?_
    simp
  intro hmem
  have hz : ψ (s * Algebra.universalLinearForm f) = 0 := by
    have hle : Ideal.map C (m ^ 2) ≤ RingHom.ker ψ := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      simp only [Ideal.mem_comap, RingHom.mem_ker, ψ, map_C]
      rw [show ψ0 a = 0 from hker ha, C_0]
    exact hle hmem
  rw [map_mul, hψF, mul_left_comm, dual_eps_mul, map_mul, hfst, hfstℓ] at hz
  have hprod := eq_zero_of_dual_eps_mul _ hz
  rcases mul_eq_zero.1 hprod with h | h
  · apply hs
    rw [MvPolynomial.mem_map_C_iff]
    intro μ
    have := congrArg (fun p => p.coeff μ) h
    rw [coeff_map, AddMonoidAlgebra.coeff_zero] at this
    exact (hr0 _).1 this
  · have hev := congrArg (MvPolynomial.eval (Pi.single j (1 : k))) h
    simp only [ℓ, map_sum, map_mul, eval_C, eval_X, map_zero] at hev
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)] at hev
    simp only [Pi.single_eq_same, mul_one] at hev
    apply hφ
    have : (⟨f j, hf j⟩ : m) = ⟨f j - algebraMap k A (r (f j)), hr _⟩ := by
      ext
      simp [(hr0 _).2 (hf j)]
    rw [this]
    exact hev

section Generic

omit [Fintype ι] in
/-- Copy of the private `isLocalization_quotient_atPrime` of Stacks `NodalChart/Regularity`. -/
theorem isLocalization_quotient_atPrime' {R : Type u} [CommRing R] (f : R) {p : Ideal R}
    [p.IsPrime] {q : Ideal (R ⧸ Ideal.span {f})} [q.IsPrime]
    (hpq : ∀ r : R, Ideal.Quotient.mk (Ideal.span {f}) r ∈ q ↔ r ∈ p) :
    IsLocalization q.primeCompl
      (Localization.AtPrime p ⧸
        (Ideal.span {f}).map (algebraMap R (Localization.AtPrime p))) := by
  have hloc : IsLocalization
      (Algebra.algebraMapSubmonoid (R ⧸ Ideal.span {f}) p.primeCompl)
      (Localization.AtPrime p ⧸
        (Ideal.span {f}).map (algebraMap R (Localization.AtPrime p))) :=
    IsLocalization.of_surjective p.primeCompl (Localization.AtPrime p)
      (Ideal.Quotient.mk (Ideal.span {f})) Ideal.Quotient.mk_surjective
      (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective rfl
      (by
        intro a ha
        rw [Ideal.mk_ker] at ha ⊢
        exact ha)
  have hsub : Algebra.algebraMapSubmonoid (R ⧸ Ideal.span {f}) p.primeCompl = q.primeCompl := by
    ext y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    constructor
    · rintro ⟨s, hs, heq⟩ hqr
      refine hs ((hpq s).mp ?_)
      change (algebraMap R (R ⧸ Ideal.span {f})) s ∈ q
      rw [heq]
      exact hqr
    · intro hr
      exact ⟨r, fun hrp ↦ hr ((hpq r).mpr hrp), rfl⟩
  rwa [hsub] at hloc

omit [Fintype ι] in
/-- Copy of the private `isRegularLocalRing_quotient_atPrime_iff` of Stacks. -/
theorem isRegularLocalRing_quotient_atPrime_iff' {R : Type u} [CommRing R] (f : R)
    {p : Ideal R} [p.IsPrime] {q : Ideal (R ⧸ Ideal.span {f})} [q.IsPrime]
    (hpq : ∀ r : R, Ideal.Quotient.mk (Ideal.span {f}) r ∈ q ↔ r ∈ p) :
    IsRegularLocalRing
        (Localization.AtPrime p ⧸ Ideal.span {algebraMap R (Localization.AtPrime p) f}) ↔
      IsRegularLocalRing (Localization.AtPrime q) := by
  have _ := isLocalization_quotient_atPrime' f hpq
  have hJ : (Ideal.span {f}).map (algebraMap R (Localization.AtPrime p))
      = Ideal.span {algebraMap R (Localization.AtPrime p) f} := by
    simp [Ideal.map_span]
  rw [← hJ]
  have e := (IsLocalization.algEquiv q.primeCompl
    (Localization.AtPrime p ⧸ (Ideal.span {f}).map (algebraMap R (Localization.AtPrime p)))
    (Localization.AtPrime q)).toRingEquiv
  exact ⟨fun _ ↦ IsRegularLocalRing.of_ringEquiv e, fun _ ↦ IsRegularLocalRing.of_ringEquiv e.symm⟩

set_option linter.unusedDecidableInType false in
omit [Algebra k A] in
theorem pderiv_universalLinearForm [DecidableEq ι] (f : ι → A) (j : ι) :
    _root_.MvPolynomial.pderiv j (Algebra.universalLinearForm f) = C (f j) := by
  simp [Algebra.universalLinearForm, Pi.single_apply]

set_option linter.unusedDecidableInType false in
/-- **Regularity of `H_univ` along the generic fibre, at simple base points.** `A` smooth over an
algebraically closed `k`; the common zeros of the `fᵢ` are closed points, at each of which some
`fᵢ ∉ m²`. Then `A[x]/(∑ xᵢfᵢ)` is regular at every prime meeting no nonzero element of
`k[x]`. -/
theorem isRegularLocalRing_ulq_atPrime [IsAlgClosed k] [Algebra.Smooth k A] [DecidableEq ι]
    (f : ι → A)
    (hcl : ∀ p : Ideal A, p.IsPrime → (∀ i, f i ∈ p) → p.IsMaximal)
    (hsq : ∀ m : Ideal A, m.IsMaximal → (∀ i, f i ∈ m) → ∃ i, f i ∉ m ^ 2)
    (Q : Ideal (ULQ f)) [Q.IsPrime]
    (hQ : ∀ g : MvPolynomial ι k, g ≠ 0 →
      Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap k A) g) ∉ Q) :
    IsRegularLocalRing (Localization.AtPrime Q) := by
  set F := Algebra.universalLinearForm f
  let Q' : Ideal (MvPolynomial ι A) := Q.comap (Ideal.Quotient.mk (Ideal.span {F}))
  have hQ' : Q'.IsPrime := Ideal.IsPrime.comap _
  have hFQ : F ∈ Q' := by
    change Ideal.Quotient.mk _ F ∈ Q
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self F)]
    exact Q.zero_mem
  have : Algebra.Smooth k (MvPolynomial ι A) := Algebra.Smooth.comp k A _
  have : IsRegularRing (MvPolynomial ι A) := Algebra.isRegularRing_of_smooth k _
  have hx : algebraMap _ (Localization.AtPrime Q') F ∈ maximalIdeal (Localization.AtPrime Q') := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal Q']
    exact Ideal.mem_map_of_mem _ hFQ
  have hx2 : algebraMap _ (Localization.AtPrime Q') F ∉
      maximalIdeal (Localization.AtPrime Q') ^ 2 := by
    by_cases h : ∃ j, C (f j) ∉ Q'
    · obtain ⟨j, hj⟩ := h
      refine Stacks.notMem_sq_of_derivation
        ((_root_.MvPolynomial.pderiv j).restrictScalars ℤ) ?_
      rw [Derivation.coe_restrictScalars, pderiv_universalLinearForm]
      exact hj
    · push Not at h
      let p : Ideal A := Q'.comap C
      have : p.IsPrime := Ideal.IsPrime.comap _
      have hpm : p.IsMaximal := hcl p inferInstance h
      have hQeq : Q' = Ideal.map C p :=
        eq_map_C_of_disjoint (k := k) p Q' Ideal.map_comap_le (fun g hg hmem => hQ g hg hmem)
      obtain ⟨j, hj⟩ := hsq p hpm h
      intro hsq2
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal Q', ← Ideal.map_pow,
        IsLocalization.mem_map_algebraMap_iff Q'.primeCompl] at hsq2
      obtain ⟨⟨x, t⟩, hxt⟩ := hsq2
      rw [← map_mul] at hxt
      obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists Q'.primeCompl _).1 hxt
      have hmem : ((c : MvPolynomial ι A) * t) * F ∈ Ideal.map C (p ^ 2) := by
        rw [Ideal.map_pow, ← hQeq]
        have : ((c : MvPolynomial ι A) * t) * F = c * x := by rw [← hc]; ring
        rw [this]
        exact Ideal.mul_mem_left _ _ x.2
      have hct : ((c : MvPolynomial ι A) * t) ∉ Ideal.map C p := by
        rw [← hQeq]
        exact fun hm => (hQ'.mem_or_mem hm).elim c.2 t.2
      exact mul_notMem_map_C_sq (k := k) p f h j hj _ hct hmem
  exact (isRegularLocalRing_quotient_atPrime_iff' (p := Q') (q := Q) F fun _ => Iff.rfl).mp
    (Stacks.RegularLocalRing.DirectedColimit.isRegularLocalRing_quotient_span_singleton hx hx2)

end Generic

end Ring

/-- **Generic smoothness from regularity along the generic fibre.** Like
`CharZeroBertini.exists_smooth_away_of_isRegularRing`, assuming `T` regular only at the primes
meeting no nonzero element of `P`. -/
theorem exists_smooth_away_of_genericRegular {P T : Type u} [CommRing P] [IsDomain P]
    [PerfectField (FractionRing P)] [CommRing T] [Algebra P T] [Algebra.FinitePresentation P T]
    [IsNoetherianRing T]
    (hT : ∀ (Q : Ideal T) [Q.IsPrime], (∀ s : P, s ≠ 0 → algebraMap P T s ∉ Q) →
      IsRegularLocalRing (Localization.AtPrime Q)) :
    ∃ s : P, s ≠ 0 ∧ ∀ Q : PrimeSpectrum T,
      algebraMap P T s ∉ Q.asIdeal → Q ∈ Algebra.smoothLocus P T := by
  let M := Algebra.algebraMapSubmonoid T (nonZeroDivisors P)
  let F := FractionRing P
  let R := Localization M
  let : Algebra F R := localizationAlgebra (Rₘ := F) (Sₘ := R) (nonZeroDivisors P) T
  have : IsScalarTower P F R := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply P T R x]
    exact (IsLocalization.map_eq (S := F) (Q := R) (T := M)
      (g := algebraMap P T) _ x).symm
  have : Algebra.IsPushout P T F R :=
    Algebra.isPushout_of_isLocalization (nonZeroDivisors P) F T R
  have : IsNoetherianRing R := IsLocalization.isNoetherianRing M R inferInstance
  have : IsRegularRing R := by
    rw [isRegularRing_iff]
    intro P' hP'
    let Q := P'.comap (algebraMap T R)
    have : Q.IsPrime := Ideal.IsPrime.comap _
    have hQ : ∀ s : P, s ≠ 0 → algebraMap P T s ∉ Q := by
      intro s hs hmem
      have hu : IsUnit (algebraMap T R (algebraMap P T s)) :=
        IsLocalization.map_units R
          (⟨algebraMap P T s, ⟨s, mem_nonZeroDivisors_of_ne_zero hs, rfl⟩⟩ : M)
      exact hP'.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hu)
    have := hT Q hQ
    have : IsLocalization.AtPrime (Localization.AtPrime P') Q :=
      IsLocalization.isLocalization_atPrime_localization_atPrime M P'
    exact IsRegularLocalRing.of_ringEquiv (IsLocalization.algEquiv Q.primeCompl
      (Localization.AtPrime Q) (Localization.AtPrime P')).toRingEquiv
  have : Algebra.FinitePresentation F R := by
    have : Algebra.IsPushout P F T R := Algebra.IsPushout.symm inferInstance
    exact Algebra.FinitePresentation.equiv (R := F)
      (A := TensorProduct P F T) (B := R)
      (Algebra.IsPushout.equiv P F T R)
  have : Algebra.Smooth F R := Stacks.RingTheory.SmoothDescent.smooth_of_isRegularRing F R
  have hloc : Algebra.smoothLocus F R = Set.univ :=
    Algebra.smoothLocus_eq_univ_iff.2 inferInstance
  have hcomap := Algebra.smoothLocus_comap_of_isPushout P T F R
  have hdisj : ∀ (Q : Ideal T) (hQ : Q.IsPrime), Disjoint (M : Set T) Q →
      (⟨Q, hQ⟩ : PrimeSpectrum T) ∈ Algebra.smoothLocus P T := by
    intro Q hQ hd
    have hQ' := IsLocalization.isPrime_of_isPrime_disjoint M R Q hQ hd
    have hmem : (⟨Ideal.map (algebraMap T R) Q, hQ'⟩ : PrimeSpectrum R) ∈
        Algebra.smoothLocus F R := by rw [hloc]; trivial
    rw [← hcomap] at hmem
    have heq := IsLocalization.under_map_of_isPrime_disjoint M R hQ hd
    have hpt : (⟨Q, hQ⟩ : PrimeSpectrum T) =
        PrimeSpectrum.comap (algebraMap T R) ⟨_, hQ'⟩ := PrimeSpectrum.ext heq.symm
    rw [hpt]
    exact hmem
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1
    (Algebra.isOpen_smoothLocus (R := P) (A := T)).isClosed_compl
  have hnd : ¬ Disjoint (I : Set T) M := by
    intro hd
    obtain ⟨p, hp, hIp, hpd⟩ := Ideal.exists_le_prime_disjoint I M hd
    have h1 := hdisj p hp hpd.symm
    have h2 : (⟨p, hp⟩ : PrimeSpectrum T) ∈ (Algebra.smoothLocus P T)ᶜ := by
      rw [hI]
      exact hIp
    exact h2 h1
  obtain ⟨t, htI, htM⟩ := Set.not_disjoint_iff.1 hnd
  obtain ⟨s, hs, rfl⟩ := Submonoid.mem_map.1 htM
  refine ⟨s, nonZeroDivisors.ne_zero hs, fun Q hQ => ?_⟩
  by_contra hns
  have hc : Q ∈ (Algebra.smoothLocus P T)ᶜ := hns
  rw [hI] at hc
  exact hQ (hc htI)

section Scheme

open AlgebraicGeometry CategoryTheory Stacks.Bertini

universe v

variable (D : FamilyDivisors.{u, v})

/-- **Simple base points, read on the trivializing charts.** On every chart the common zeros of
the chart equations are closed points, and at each of them some chart equation is not in `m²`
(some member of the system is smooth there). -/
def ChartSimpleBasePoints : Prop :=
  ∀ c : D.Chart,
    (∀ p : Ideal Γ(c.U.toScheme, ⊤), p.IsPrime →
      (∀ i, D.chartEquationIndex c.U c.triv i ∈ p) → p.IsMaximal) ∧
    (∀ m : Ideal Γ(c.U.toScheme, ⊤), m.IsMaximal →
      (∀ i, D.chartEquationIndex c.U c.triv i ∈ m) → ∃ i, D.chartEquationIndex c.U c.triv i ∉ m ^ 2)

/-- A base-point-free system has simple base points (there are none). -/
theorem chartSimpleBasePoints_of_commonZeroSet_eq_empty (hbpf : D.commonZeroSet = ∅) :
    ChartSimpleBasePoints D := by
  intro c
  have hspan := CharZeroBertini.span_chartEquationIndex D hbpf c
  have hno : ∀ p : Ideal Γ(c.U.toScheme, ⊤), p ≠ ⊤ →
      ¬ ∀ i, D.chartEquationIndex c.U c.triv i ∈ p := by
    intro p hp h
    apply hp
    rw [eq_top_iff, ← hspan, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact h i
  exact ⟨fun p hp h => (hno p hp.ne_top h).elim, fun m hm h => (hno m hm.ne_top h).elim⟩

/-- The chart ring of `H_univ` is regular along the generic fibre over the parameter space. -/
theorem isRegularLocalRing_chart [Smooth D.toBase] [IsAlgClosed D.k]
    (h : ChartSimpleBasePoints D) (c : D.Chart)
    (Q : Ideal Γ(D.universalDivisorScheme, D.chartDivisorOpen c.U)) [Q.IsPrime]
    (hQ : ∀ s : Γ(D.parameterBase, ⊤), s ≠ 0 →
      (D.universalFamilyMap.appLE ⊤ (D.chartDivisorOpen c.U) le_top).hom s ∉ Q) :
    IsRegularLocalRing (Localization.AtPrime Q) := by
  let : Algebra D.k Γ(c.U.toScheme, ⊤) := (FamilyDivisors.chartRingHom c.U).toAlgebra
  have : Algebra.Smooth D.k Γ(c.U.toScheme, ⊤) :=
    RingHom.smooth_algebraMap.1 (CharZeroBertini.smooth_chartRingHom D c.U)
  classical
  let e : Γ(D.universalDivisorScheme, D.chartDivisorOpen c.U) ≃+*
      CharZeroBertini.ULQ (D.chartEquationIndex c.U c.triv) := D.chartSubschemeΓEquiv c.U c.triv
  let Qs : Ideal (CharZeroBertini.ULQ (D.chartEquationIndex c.U c.triv)) :=
    Q.comap (e.symm : _ →+* _)
  have : Qs.IsPrime := Ideal.IsPrime.comap _
  have hQs : ∀ g : MvPolynomial D.basisIndex D.k, g ≠ 0 →
      Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap D.k Γ(c.U.toScheme, ⊤)) g) ∉ Qs := by
    intro g hg hmem
    have h1 : D.chartDivisorParameterMap c (D.parameterBaseΓEquiv g) =
        Ideal.Quotient.mk _ (MvPolynomial.map (FamilyDivisors.chartRingHom c.U) g) :=
      D.chartDivisorParameterMap_parameterBaseΓEquiv c g
    have h2 : D.chartDivisorParameterMap c (D.parameterBaseΓEquiv g) =
        e ((D.universalFamilyMap.appLE ⊤ (D.chartDivisorOpen c.U) le_top).hom
          (D.parameterBaseΓEquiv g)) := rfl
    have hne : D.parameterBaseΓEquiv g ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ D.parameterBaseΓEquiv.injective]
      exact hg
    apply hQ _ hne
    have : e.symm (Ideal.Quotient.mk _ (MvPolynomial.map (FamilyDivisors.chartRingHom c.U) g)) ∈
        Q :=
      hmem
    have key := h2.symm.trans h1
    have key2 := (e.symm_apply_apply _).symm.trans (congrArg e.symm key)
    exact (congrArg (· ∈ Q) key2).mpr this
  have hreg : IsRegularLocalRing (Localization.AtPrime Qs) :=
    isRegularLocalRing_ulq_atPrime (k := D.k) (D.chartEquationIndex c.U c.triv) (h c).1 (h c).2
      Qs hQs
  have hmap : Q.primeCompl.map (e : _ →* _) = Qs.primeCompl := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change e.symm (e x) ∉ Q
      simpa using hx
    · intro hy
      exact ⟨e.symm y, hy, by simp⟩
  exact IsRegularLocalRing.of_ringEquiv (R := Localization.AtPrime Qs)
    (IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime Q) (Localization.AtPrime Qs) e
      hmap).symm

/-- **Generic smoothness of `H_univ → 𝔸^r` for a system with simple base points.** -/
theorem exists_basicOpen_subset_smoothLocus_of_simple [Smooth D.toBase] [CharZero D.k]
    [IsAlgClosed D.k] [CompactSpace D.X] (h : ChartSimpleBasePoints D) :
    ∃ d : Γ(D.parameterBase, ⊤), d ≠ 0 ∧
      (D.universalFamilyMap ⁻¹ᵁ D.parameterBase.basicOpen d : Set D.universalDivisorScheme) ⊆
        D.universalFamilyMap.smoothLocus := by
  have := D.locallyOfFinitePresentation_universalFamilyMap
  have : IsDomain Γ(D.parameterBase, ⊤) :=
    Function.Injective.isDomain D.parameterBaseΓEquiv.symm.toRingHom
      D.parameterBaseΓEquiv.symm.injective
  have : IsNoetherianRing Γ(D.parameterBase, ⊤) :=
    isNoetherianRing_of_ringEquiv _ D.parameterBaseΓEquiv
  have : CharZero Γ(D.parameterBase, ⊤) :=
    charZero_of_injective_ringHom (f := D.parameterBaseΓEquiv.toRingHom)
      D.parameterBaseΓEquiv.injective
  have : CharZero (FractionRing Γ(D.parameterBase, ⊤)) :=
    charZero_of_injective_ringHom (IsFractionRing.injective Γ(D.parameterBase, ⊤) _)
  have hs : ∀ c : D.Chart, ∃ s : Γ(D.parameterBase, ⊤), s ≠ 0 ∧
      ∀ (z : D.universalDivisorScheme) (hz : z ∈ D.chartDivisorOpen c.U),
        D.universalFamilyMap z ∈ D.parameterBase.basicOpen s →
          z ∈ D.universalFamilyMap.smoothLocus := by
    intro c
    have hV := D.isAffineOpen_chartDivisorOpen c.U
    let : Algebra Γ(D.parameterBase, ⊤) Γ(D.universalDivisorScheme, D.chartDivisorOpen c.U) :=
      (D.universalFamilyMap.appLE ⊤ (D.chartDivisorOpen c.U) le_top).hom.toAlgebra
    have : Algebra.FinitePresentation Γ(D.parameterBase, ⊤)
        Γ(D.universalDivisorScheme, D.chartDivisorOpen c.U) :=
      HasRingHomProperty.appLE @LocallyOfFinitePresentation D.universalFamilyMap inferInstance
        ⟨⊤, isAffineOpen_top _⟩ ⟨_, hV⟩ le_top
    have : IsNoetherianRing Γ(D.universalDivisorScheme, D.chartDivisorOpen c.U) :=
      Algebra.FiniteType.isNoetherianRing Γ(D.parameterBase, ⊤) _
    obtain ⟨s, hs0, hs⟩ := exists_smooth_away_of_genericRegular (P := Γ(D.parameterBase, ⊤))
      (T := Γ(D.universalDivisorScheme, D.chartDivisorOpen c.U))
      (fun Q _ hQ => isRegularLocalRing_chart D h c Q hQ)
    refine ⟨s, hs0, fun z hz hzs => ?_⟩
    rw [Scheme.Hom.mem_smoothLocus,
      formallySmooth_stalkMap_iff ⊤ (isAffineOpen_top _) _ hV le_top hz]
    apply hs
    intro hmem
    have e := Scheme.basicOpen_appLE D.universalFamilyMap (D.chartDivisorOpen c.U) ⊤ le_top s
    have h1 : z ∈ D.universalDivisorScheme.basicOpen
        (algebraMap Γ(D.parameterBase, ⊤) Γ(D.universalDivisorScheme, D.chartDivisorOpen c.U) s) :=
      (congrArg (z ∈ ·) e).mpr ⟨hz, hzs⟩
    have h3 : hV.primeIdealOf ⟨z, hz⟩ ∈ hV.fromSpec ⁻¹ᵁ D.universalDivisorScheme.basicOpen
        (algebraMap Γ(D.parameterBase, ⊤) Γ(D.universalDivisorScheme, D.chartDivisorOpen c.U) s) :=
      (Scheme.Hom.mem_preimage _).2 (by rw [hV.fromSpec_primeIdealOf]; exact h1)
    have h2 := (congrArg (hV.primeIdealOf ⟨z, hz⟩ ∈ ·) (hV.fromSpec_preimage_basicOpen
      (algebraMap Γ(D.parameterBase, ⊤) Γ(D.universalDivisorScheme, D.chartDivisorOpen c.U) s))).mp
          h3
    exact h2 hmem
  classical
  choose s hs0 hs using hs
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun c : D.Chart => (c.U : Set D.X))
    (fun c => c.U.isOpen) (by
      intro x _
      obtain ⟨c, -, hx⟩ := D.exists_chart_le ⊤ x trivial
      exact Set.mem_iUnion.2 ⟨c, hx⟩)
  refine ⟨∏ c ∈ F, s c, Finset.prod_ne_zero_iff.2 fun c _ => hs0 c, fun z hz => ?_⟩
  obtain ⟨c, hcF, hxc⟩ : ∃ c ∈ F,
      (𝔸(D.basisIndex; D.X) ↘ D.X) (D.universalDivisor.subschemeι z) ∈ c.U := by
    have := hF (Set.mem_univ ((𝔸(D.basisIndex; D.X) ↘ D.X) (D.universalDivisor.subschemeι z)))
    simpa using this
  have hzc : z ∈ D.chartDivisorOpen c.U := by
    change D.universalDivisor.subschemeι z ∈ (D.chartOpen c.U : D.parameterSpace.Opens)
    rw [FamilyDivisors.chartOpen_coe]
    exact hxc
  apply hs c z hzc
  have hz' : D.universalFamilyMap z ∈ D.parameterBase.basicOpen (∏ c ∈ F, s c) := hz
  rw [← Finset.mul_prod_erase F s hcF, Scheme.basicOpen_mul] at hz'
  exact hz'.1

/-- **Bertini in characteristic `0` with simple base points**: a general member of a linear
system on a smooth quasi-compact `X` over an algebraically closed field of characteristic `0`,
whose base points are closed and each lies on some member smooth there, is smooth. -/
theorem forGeneral_smooth_of_simpleBasePoints [Smooth D.toBase] [CharZero D.k] [IsAlgClosed D.k]
    [CompactSpace D.X] (h : ChartSimpleBasePoints D) :
    D.ForGeneral (fun K _ _ w =>
      ∀ a : Fin (Module.finrank D.k D.V) → K,
        w = ∑ i, TensorProduct.tmul D.k (D.basis i) (a i) →
          Smooth ((D.specializedDivisor K a).subschemeι ≫ D.baseChangeToSpec K)) := by
  obtain ⟨d, hd0, hd⟩ := exists_basicOpen_subset_smoothLocus_of_simple D h
  have := D.locallyOfFinitePresentation_universalFamilyMap
  refine D.smooth_specializedDivisor_forGeneral _ ?_ hd
  have := D.isIntegral_parameterBase
  rw [Set.nonempty_iff_ne_empty]
  intro h'
  have hbot : D.parameterBase.basicOpen d = ⊥ :=
    TopologicalSpace.Opens.ext (h'.trans TopologicalSpace.Opens.coe_bot.symm)
  exact hd0 ((Scheme.isNilpotent_iff_basicOpen_eq_bot d).2 hbot).eq_zero

end Scheme

end AbelianPetri.SimpleBertini

namespace AbelianPetri

open AlgebraicGeometry CategoryTheory

/-- **The base points of `|L|` are simple**: closed, and on every trivializing chart some section
is not in `m²` at each of them (some member of `|L|` is smooth there). Holds vacuously when
`|L|` is base-point-free. -/
def SimpleBasePoints (X : Over (Spec (.of ℂ))) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] : Prop :=
  ∀ [FiniteDimensional ℂ (Stacks.Bertini.globalSections ℂ X.hom L)],
    SimpleBertini.ChartSimpleBasePoints (GenericAlg.sectionsFamily X L)

theorem simpleBasePoints_of_basePointFree (X : Over (Spec (.of ℂ))) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (h : LinearSystemBasePointFree X L) :
    SimpleBasePoints X L := fun {_} =>
  SimpleBertini.chartSimpleBasePoints_of_commonZeroSet_eq_empty _
    ((GenericAlg.sectionsFamily X L).commonZeroSet_eq_empty_of_generates h)

/-- **Bertini for `|L|` with simple base points** (any `n`): the generic `C_t` is a smooth curve
of genus `n + 1`. -/
theorem smoothGenerically_of_simpleBasePoints (X : Over (Spec (.of ℂ))) [GrpObj X]
    [IsAbelianVariety ℂ X] (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L)
    (n : ℕ) (hn : 1 ≤ n) (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (h : SimpleBasePoints X L) : InfBN.SmoothGenerically X L n := by
  have := GenericAlg.finiteDimensional_globalSections hn hh0
  refine GenericAlg.genericSmoothCurve_of_genericSmoothMember X hdim L hamp n hn hh0 ?_
  refine GenericAlg.genericSmoothMember_of_forGeneral hn hh0 ?_
  have : Smooth (GenericAlg.sectionsFamily X L).toBase := smooth_hom X
  have : CompactSpace (GenericAlg.sectionsFamily X L).X :=
    QuasiCompact.compactSpace_of_compactSpace X.hom
  have : IsAlgClosed (GenericAlg.sectionsFamily X L).k := Complex.isAlgClosed
  exact SimpleBertini.forGeneral_smooth_of_simpleBasePoints (GenericAlg.sectionsFamily X L) h

/-- **`BertiniInput` from base-point-freeness for `n ≥ 3` and simple base points for `n = 2`.** -/
theorem bertiniInput_of (X : Over (Spec (.of ℂ))) [GrpObj X]
    [IsAbelianVariety ℂ X] (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L)
    (n : ℕ) (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (h3 : 3 ≤ n → LinearSystemBasePointFree X L) (h2 : n = 2 → SimpleBasePoints X L) :
    BertiniInput X L n :=
  ⟨h3, fun hn => smoothGenerically_of_simpleBasePoints X hdim L hamp n (by omega) hh0 (h2 hn)⟩

end AbelianPetri

open AlgebraicGeometry CategoryTheory

namespace AbelianPetri

/-- **The base locus of `|L|`**: none for `n ≥ 3`, simple closed points for `n = 2`. -/
def BaseLocus (X : Over (Spec (.of ℂ))) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ) : Prop :=
  (3 ≤ n → LinearSystemBasePointFree X L) ∧ (n = 2 → SimpleBasePoints X L)

/-- The named statements left about `(X, L, n)`, Bertini's input reduced to the base locus. -/
def SurfaceBackground58 (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ) : Prop :=
  CanSeq.CokernelClassInv X L ∧ BaseLocus X L n ∧ Sard.ExistsBNFamily X L n ∧
    Sard.TrivialExtends X L ∧ Sard.Pareschi18NormalSpan X L n

/-- **The thesis's theorem from 6 named statements**, Bertini proved with simple base points. -/
theorem mainTheorem_of_58 (hS : Sard.ExistsSmoothPiece)
    (hX : ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
      topologicalKrullDim X.left = 2 →
      ∀ (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L],
      Scheme.Modules.IsAmple X.left L →
      ∀ n : ℕ, 2 ≤ n → Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n →
      (∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) →
      SurfaceBackground58 X L n) :
    MainTheorem :=
  mainTheorem_of_57 hS fun X _ _ hdim L _ hamp n hn hh0 hNS => by
    obtain ⟨hc, ⟨h3, h2⟩, hF, htriv, hp⟩ := hX X hdim L hamp n hn hh0 hNS
    exact ⟨hc, bertiniInput_of X hdim L hamp n hh0 h3 h2, hF, htriv, hp⟩

end AbelianPetri
