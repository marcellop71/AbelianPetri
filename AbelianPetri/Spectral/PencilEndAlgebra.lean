/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.LocalProperties.Projective
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The algebra of a pencil's endomorphism ring: free of rank two, `Y² = f`, and two charts

Pure commutative algebra (Mathlib only), written for the following use: `E` is the endomorphism
ring of a rank-two bundle over `X × 𝔸¹`, an algebra (not assumed commutative) over `R = ℂ[T]`.
Geometry is to supply local "kernel models" and fibre dimensions; this file turns them into a
normal form and compares the normal forms on the two charts of the projective line.

## Proved

* `finite_and_torsionFree_of_localModels`: over a Noetherian domain `A`, a module `M` such that
  every maximal ideal `p` has some `g ∉ p` with `M[1/g]` embedded `A`-linearly in a finite free
  `A[1/g]`-module is finite and torsion-free. `free_of_localModels`: over a principal ideal
  domain it is free and finite.
* `finrank_eq_of_localizedModule_equiv`: for `M` free over a domain, one `g ≠ 0` with
  `M[1/g] ≃ A[1/g]^r` gives `finrank A M = r`.
* Normal form of a rank-two algebra (`R` a commutative domain, `E` a ring with `Algebra R E`):
  - `exists_basis_one_mul_self_eq`: `R` a principal ideal domain with `2` a unit, `E` free of
    rank `2`, and `1 : E` not divisible by a non-unit: there is a basis `(1, Y)` with
    `Y * Y = f • 1`.
  - `eq_smul_one_or_eq_smul_of_mul_self_eq`: for such a basis, when `2 ≠ 0`, every `Z` with
    `Z * Z = g • 1` is a multiple of `1` or a multiple of `Y`.
  - `exists_unit_smul_of_two_normalForms`: two such bases have `Y' = u • Y`, `f' = u ^ 2 * f`
    with `u` a unit.
* Laurent polynomials `ℂ[T;T⁻¹]`: a principal ideal ring (instance
  `isPrincipalIdealRing_laurentPolynomial`; the domain instance is Mathlib's); the evaluation
  `evalAt l hl` at `l ≠ 0` and its kernel (`evalAt_eq_zero_iff`, `ker_evalAt`); the units are
  the `C c * T k` with `c ≠ 0` (`isUnit_iff_eq_C_mul_T`, `exists_eq_C_mul_T_of_not_dvd`,
  `exists_toLaurent_dvd_of_not_isUnit`); the primitivity criterion `isUnit_of_smul_eq`,
  `isUnit_of_smul_eq_one`; finiteness of the set of linear factors of a nonzero element
  (`finite_setOf_toLaurent_dvd`).
* `pencil_comparison`: two normal forms over `ℂ[T;T⁻¹]`, one with `Y₀² = f(T)` and one with
  `Y₁² = f₁(T⁻¹)` (`f f₁ : ℂ[X]`; `T ↦ T⁻¹` is Mathlib's `LaurentPolynomial.invert`), satisfy
  `Y₁ = c T^(-m) Y₀`, and, when `f ≠ 0`: `0 ≤ m`, `deg f ≤ 2m`, `deg f₁ ≤ 2m` and
  `f₁ = c² · f.reflect (2m)`. `pencil_comparison_normalised`: after rescaling `Y₁` by `c⁻¹`.

## Not proved here

Nothing geometric: no bundle, no endomorphism sheaf, and none of the hypotheses (the local
models, the rank, the primitivity of `1`, the two bases over the Laurent ring) is established
for a geometric object. The statements about `ℂ[T;T⁻¹]` are for `ℂ` only (an algebraically
closed field of characteristic not two would do; not stated). No converse of
`pencil_comparison` (gluing two normal forms into an algebra over the projective line) is stated.
-/

open Module

namespace AbelianPetri.Spectral.PencilEndAlgebra

/-- **Finite and torsion-free from local models.** Over a Noetherian domain, a module which,
around every maximal ideal, embeds after inverting some `g` in a finite free module over
`A[1/g]`, is finite and torsion-free. -/
theorem finite_and_torsionFree_of_localModels {A : Type*} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] {M : Type*} [AddCommGroup M] [Module A M]
    (h : ∀ p : Ideal A, p.IsMaximal → ∃ g : A, g ∉ p ∧ ∃ (n : ℕ)
      (j : LocalizedModule (Submonoid.powers g) M →ₗ[A] (Fin n → Localization.Away g)),
      Function.Injective j) :
    Module.Finite A M ∧ ∀ (a : A) (x : M), a • x = 0 → a = 0 ∨ x = 0 := by
  classical
  constructor
  · let G : Set A := {g | ∃ (n : ℕ)
      (j : LocalizedModule (Submonoid.powers g) M →ₗ[A] (Fin n → Localization.Away g)),
      Function.Injective j}
    have hG : Ideal.span G = ⊤ := by
      by_contra hne
      obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal _ hne
      obtain ⟨g, hgp, n, j, hj⟩ := h p hp
      exact hgp (hle (Ideal.subset_span ⟨n, j, hj⟩))
    obtain ⟨t, htG, ht⟩ := (Ideal.span_eq_top_iff_finite G).1 hG
    refine Module.Finite.of_localizationSpan_finite t ht fun g => ?_
    obtain ⟨n, j, hj⟩ := htG g.2
    exact Module.Finite.of_injective (j.extendScalarsOfIsLocalization
      (Submonoid.powers g.1) (Localization.Away g.1)) hj
  · intro a x hax
    by_contra! hcon
    obtain ⟨ha, hx⟩ := hcon
    let I : Ideal A := LinearMap.ker (LinearMap.toSpanSingleton A M x)
    have hI : I.radical = ⊤ := by
      by_contra hne
      obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal _ hne
      obtain ⟨g, hgp, n, j, hj⟩ := h p hp
      apply hgp
      apply hle
      have hg0 : g ≠ 0 := fun h0 => hgp (h0 ▸ p.zero_mem)
      have hle' : Submonoid.powers g ≤ nonZeroDivisors A :=
        powers_le_nonZeroDivisors_of_noZeroDivisors hg0
      have hzero : LocalizedModule.mkLinearMap (Submonoid.powers g) M x = 0 := by
        apply hj
        rw [map_zero]
        have h1 : a • j (LocalizedModule.mkLinearMap (Submonoid.powers g) M x) = 0 := by
          rw [← map_smul, ← map_smul, hax, map_zero, map_zero]
        have : IsDomain (Localization.Away g) := IsLocalization.isDomain_localization hle'
        funext i
        have h2 := congrFun h1 i
        simp only [Pi.smul_apply, Pi.zero_apply, Algebra.smul_def, mul_eq_zero] at h2
        rcases h2 with h2 | h2
        · exact absurd ((map_eq_zero_iff _ (IsLocalization.injective _ hle')).1 h2) ha
        · exact h2
      obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers g)
        (LocalizedModule.mkLinearMap (Submonoid.powers g) M)).1 hzero
      exact ⟨k, by simpa [I, LinearMap.toSpanSingleton_apply, Submonoid.smul_def] using hk⟩
    have h1 : (1 : A) ∈ I := by
      rw [Ideal.radical_eq_top.1 hI]
      trivial
    exact hx (by simpa [I] using h1)

/-- Over a principal ideal domain, a module with local models as in
`finite_and_torsionFree_of_localModels` is free and finite. -/
theorem free_of_localModels {A : Type*} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]
    {M : Type*} [AddCommGroup M] [Module A M]
    (h : ∀ p : Ideal A, p.IsMaximal → ∃ g : A, g ∉ p ∧ ∃ (n : ℕ)
      (j : LocalizedModule (Submonoid.powers g) M →ₗ[A] (Fin n → Localization.Away g)),
      Function.Injective j) :
    Module.Free A M ∧ Module.Finite A M := by
  obtain ⟨hfin, htf⟩ := finite_and_torsionFree_of_localModels h
  have := hfin
  have : Module.IsTorsionFree A M := Module.IsTorsionFree.of_smul_eq_zero htf
  exact ⟨inferInstance, hfin⟩

/-- **Rank from one free local model.** -/
theorem finrank_eq_of_localizedModule_equiv {A : Type*} [CommRing A] [IsDomain A] {M : Type*}
    [AddCommGroup M] [Module A M] [Module.Free A M] [Module.Finite A M] (g : A) (hg : g ≠ 0)
    (r : ℕ) (e : LocalizedModule (Submonoid.powers g) M ≃ₗ[A] (Fin r → Localization.Away g)) :
    Module.finrank A M = r := by
  have : Nontrivial (Localization.Away g) :=
    (IsLocalization.isDomain_localization
      (powers_le_nonZeroDivisors_of_noZeroDivisors hg)).toNontrivial
  rw [← Module.finrank_of_isLocalizedModule_of_free (Localization.Away g) (Submonoid.powers g)
    (LocalizedModule.mkLinearMap (Submonoid.powers g) M),
    (e.extendScalarsOfIsLocalization (Submonoid.powers g) (Localization.Away g)).finrank_eq,
    Module.finrank_fin_fun]

section NormalForm

variable {R : Type*} [CommRing R] {E : Type*} [Ring E] [Algebra R E]

/-- In a rank-two algebra with basis `(1, Y)`, `Y * Y = f • 1`, over a domain where `2 ≠ 0`:
an element whose square is a scalar is a multiple of `1` or a multiple of `Y`. -/
theorem eq_smul_one_or_eq_smul_of_mul_self_eq [IsDomain R] (h2 : (2 : R) ≠ 0)
    (b : Basis (Fin 2) R E) (f : R) (hb0 : b 0 = 1) (hb1 : b 1 * b 1 = f • (1 : E))
    {Z : E} {g : R} (hZ : Z * Z = g • (1 : E)) :
    (∃ a : R, Z = a • (1 : E)) ∨ (∃ c : R, Z = c • b 1) := by
  obtain ⟨a, c, rfl⟩ : ∃ a c : R, Z = a • (1 : E) + c • b 1 :=
    ⟨b.repr Z 0, b.repr Z 1, by
      conv_lhs => rw [← b.sum_repr Z, Fin.sum_univ_two, hb0]⟩
  have hsq : (a • (1 : E) + c • b 1) * (a • (1 : E) + c • b 1)
      = (a * a + c * c * f) • (1 : E) + (2 * a * c) • b 1 := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hb1]
    module
  rw [hZ, ← hb0] at hsq
  have h3 : (0 : R) = 2 * a * c := by simpa using congrArg (fun v => b.repr v 1) hsq
  rcases mul_eq_zero.1 h3.symm with h4 | rfl
  · rw [mul_eq_zero.1 h4 |>.resolve_left h2]
    exact Or.inr ⟨c, by simp⟩
  · exact Or.inl ⟨a, by simp⟩

/-- **Uniqueness of the normal form.** Two bases `(1, Y)`, `(1, Y')` with `Y * Y = f • 1` and
`Y' * Y' = f' • 1` differ by a unit: `Y' = u • Y` and `f' = u ^ 2 * f`. -/
theorem exists_unit_smul_of_two_normalForms [IsDomain R] (h2 : (2 : R) ≠ 0)
    (b b' : Basis (Fin 2) R E) (f f' : R) (hb0 : b 0 = 1) (hb1 : b 1 * b 1 = f • (1 : E))
    (hb0' : b' 0 = 1) (hb1' : b' 1 * b' 1 = f' • (1 : E)) :
    ∃ u : Rˣ, b' 1 = (u : R) • b 1 ∧ f' = (u : R) ^ 2 * f := by
  have key : ∀ (b b' : Basis (Fin 2) R E) (f f' : R), b 0 = 1 → b 1 * b 1 = f • (1 : E) →
      b' 0 = 1 → b' 1 * b' 1 = f' • (1 : E) → ∃ c : R, b' 1 = c • b 1 := by
    intro b b' f f' hb0 hb1 hb0' hb1'
    rcases eq_smul_one_or_eq_smul_of_mul_self_eq h2 b f hb0 hb1 hb1' with ⟨a, ha⟩ | hc
    · exfalso
      rw [← hb0'] at ha
      have h3 := congrArg (fun v => b'.repr v 1) ha
      simp at h3
    · exact hc
  obtain ⟨c, hc⟩ := key b b' f f' hb0 hb1 hb0' hb1'
  obtain ⟨c', hc'⟩ := key b' b f' f hb0' hb1' hb0 hb1
  have hcc : c' * c = 1 := by
    have h3 := congrArg (fun v => b.repr v 1) hc'
    rw [hc, smul_smul] at h3
    simpa using h3.symm
  refine ⟨Units.mkOfMulEqOne c c' (by rw [mul_comm]; exact hcc), hc, ?_⟩
  have h4 : f' • b 0 = (c ^ 2 * f) • b 0 := by
    rw [hb0, ← hb1', hc, smul_mul_smul_comm, hb1, smul_smul]
    ring_nf
  have h5 := congrArg (fun v => b.repr v 0) h4
  simpa using h5

/-- **The rank-two normal form.** Over a principal ideal domain in which `2` is a unit, an
algebra (not assumed commutative) which is free of rank two and in which `1` is not divisible by
a non-unit has a basis `(1, Y)` with `Y * Y = f • 1`. -/
theorem exists_basis_one_mul_self_eq [IsDomain R] [IsPrincipalIdealRing R] (h2 : IsUnit (2 : R))
    [Module.Free R E] [Module.Finite R E] (hrank : Module.finrank R E = 2)
    (hprim : ∀ (r : R) (y : E), r • y = 1 → IsUnit r) :
    ∃ (b : Basis (Fin 2) R E) (f : R), b 0 = 1 ∧ b 1 * b 1 = f • (1 : E) := by
  -- any two vectors spanning `E` form a basis
  have mk : ∀ v₀ v₁ : E, (∀ S : Submodule R E, v₀ ∈ S → v₁ ∈ S → S = ⊤) →
      ∃ b : Basis (Fin 2) R E, b 0 = v₀ ∧ b 1 = v₁ := by
    intro v₀ v₁ hS
    have hspan : ⊤ ≤ Submodule.span R (Set.range ![v₀, v₁]) :=
      (hS (Submodule.span R (Set.range ![v₀, v₁])) (Submodule.subset_span ⟨0, rfl⟩)
        (Submodule.subset_span ⟨1, rfl⟩)).ge
    refine ⟨basisOfTopLeSpanOfCardEqFinrank ![v₀, v₁] hspan (by simp [hrank]), ?_, ?_⟩ <;>
      simp
  let c := Module.finBasisOfFinrankEq R E hrank
  obtain ⟨x, y, h1⟩ : ∃ x y : R, (1 : E) = x • c 0 + y • c 1 :=
    ⟨c.repr 1 0, c.repr 1 1, by
      conv_lhs => rw [← c.sum_repr 1, Fin.sum_univ_two]⟩
  obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal (Ideal.span {x, y})).principal
  rw [Ideal.submodule_span_eq] at hd
  obtain ⟨x', hx'⟩ := Ideal.mem_span_singleton'.1
    (hd ▸ Ideal.subset_span (by simp) : x ∈ Ideal.span {d})
  obtain ⟨y', hy'⟩ := Ideal.mem_span_singleton'.1
    (hd ▸ Ideal.subset_span (by simp) : y ∈ Ideal.span {d})
  obtain ⟨p, q, hpq⟩ := Ideal.mem_span_pair.1
    (hd ▸ Ideal.subset_span (by simp) : d ∈ Ideal.span {x, y})
  have hdu : IsUnit d := hprim d (x' • c 0 + y' • c 1) (by
    rw [h1, ← hx', ← hy']
    module)
  obtain ⟨d', hd'⟩ := isUnit_iff_exists_inv.1 hdu
  have hPQ : (d' * p) * x + (d' * q) * y = 1 := by linear_combination d' * hpq + hd'
  generalize d' * p = P at hPQ
  generalize d' * q = Q at hPQ
  obtain ⟨b₁, hb₁0, hb₁1⟩ := mk 1 (-Q • c 0 + P • c 1) (by
    intro S h0 h1'
    rw [eq_top_iff, ← c.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have e0 : c 0 = P • (1 : E) - y • (-Q • c 0 + P • c 1) := by
      rw [h1]
      conv_lhs => rw [← one_smul R (c 0), ← hPQ]
      module
    have e1 : c 1 = Q • (1 : E) + x • (-Q • c 0 + P • c 1) := by
      rw [h1]
      conv_lhs => rw [← one_smul R (c 1), ← hPQ]
      module
    fin_cases i
    · exact e0 ▸ S.sub_mem (S.smul_mem _ h0) (S.smul_mem _ h1')
    · exact e1 ▸ S.add_mem (S.smul_mem _ h0) (S.smul_mem _ h1'))
  obtain ⟨a, s, hY⟩ : ∃ a s : R, b₁ 1 * b₁ 1 = a • (1 : E) + s • b₁ 1 :=
    ⟨b₁.repr (b₁ 1 * b₁ 1) 0, b₁.repr (b₁ 1 * b₁ 1) 1, by
      conv_lhs => rw [← b₁.sum_repr (b₁ 1 * b₁ 1), Fin.sum_univ_two, hb₁0]⟩
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.1 h2
  obtain ⟨t, rfl⟩ : ∃ t, s = 2 * t := ⟨s * u, by linear_combination (-s) * hu⟩
  obtain ⟨b, hb0, hb1⟩ := mk 1 (b₁ 1 - t • (1 : E)) (by
    intro S h0 h1'
    rw [eq_top_iff, ← b₁.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hb₁0 ▸ h0
    · have e : b₁ 1 = (b₁ 1 - t • (1 : E)) + t • (1 : E) := by simp
      exact e ▸ S.add_mem h1' (S.smul_mem _ h0))
  refine ⟨b, a + t * t, hb0, ?_⟩
  rw [hb1]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hY]
  module

end NormalForm


section Laurent

open LaurentPolynomial

/-- The Laurent polynomials over `ℂ` form a principal ideal ring: a localisation of `ℂ[X]`. -/
instance isPrincipalIdealRing_laurentPolynomial :
    IsPrincipalIdealRing (LaurentPolynomial ℂ) := by
  refine ⟨fun I => ?_⟩
  obtain ⟨p, hp⟩ := (IsPrincipalIdealRing.principal
    (I.comap (algebraMap (Polynomial ℂ) (LaurentPolynomial ℂ)))).principal
  refine ⟨⟨algebraMap _ _ p, ?_⟩⟩
  rw [← IsLocalization.map_under (Submonoid.powers (Polynomial.X : Polynomial ℂ))
    (LaurentPolynomial ℂ) I, Ideal.under, hp, Ideal.submodule_span_eq, Ideal.map_span,
    Set.image_singleton, Ideal.submodule_span_eq]

/-- Evaluation of a Laurent polynomial at a nonzero complex number. -/
noncomputable def evalAt (l : ℂ) (hl : l ≠ 0) : LaurentPolynomial ℂ →+* ℂ :=
  LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 l hl)

/-- `evalAt` on a polynomial is evaluation. -/
@[simp]
theorem evalAt_toLaurent (l : ℂ) (hl : l ≠ 0) (p : Polynomial ℂ) :
    evalAt l hl (Polynomial.toLaurent p) = p.eval l := by
  simp [evalAt, Polynomial.eval₂_id]

/-- `evalAt` on a power of `T`. -/
@[simp]
theorem evalAt_T (l : ℂ) (hl : l ≠ 0) (k : ℤ) : evalAt l hl (T k) = l ^ k := by
  simp [evalAt]

/-- `evalAt` on a constant. -/
@[simp]
theorem evalAt_C (l : ℂ) (hl : l ≠ 0) (c : ℂ) : evalAt l hl (C c) = c := by
  simp [evalAt]

/-- A Laurent polynomial vanishes at `l ≠ 0` exactly when `T - l` divides it. -/
theorem evalAt_eq_zero_iff (l : ℂ) (hl : l ≠ 0) (g : LaurentPolynomial ℂ) :
    evalAt l hl g = 0 ↔ Polynomial.toLaurent (Polynomial.X - Polynomial.C l) ∣ g := by
  constructor
  · intro h
    obtain ⟨n, p, hp⟩ := g.exists_T_pow
    have hroot : p.IsRoot l := by
      have h1 := congrArg (evalAt l hl) hp
      rw [evalAt_toLaurent, map_mul, h, zero_mul] at h1
      exact h1
    have hd : Polynomial.toLaurent (Polynomial.X - Polynomial.C l) ∣ g * T n :=
      hp ▸ map_dvd _ (Polynomial.dvd_iff_isRoot.2 hroot)
    exact (IsUnit.dvd_mul_right (isUnit_T n)).1 hd
  · rintro ⟨q, rfl⟩
    simp

/-- The negated form of `evalAt_eq_zero_iff`. -/
theorem evalAt_ne_zero_iff (l : ℂ) (hl : l ≠ 0) (g : LaurentPolynomial ℂ) :
    evalAt l hl g ≠ 0 ↔ ¬ Polynomial.toLaurent (Polynomial.X - Polynomial.C l) ∣ g :=
  (evalAt_eq_zero_iff l hl g).not

/-- The kernel of the evaluation at `l ≠ 0` is generated by `T - l`. -/
theorem ker_evalAt (l : ℂ) (hl : l ≠ 0) :
    RingHom.ker (evalAt l hl) =
      Ideal.span {Polynomial.toLaurent (Polynomial.X - Polynomial.C l)} := by
  ext g
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, evalAt_eq_zero_iff]

/-- A nonzero Laurent polynomial has finitely many linear factors `T - l`. (The set contains
`l = 0`, since `T` is a unit.) -/
theorem finite_setOf_toLaurent_dvd {g : LaurentPolynomial ℂ} (hg : g ≠ 0) :
    {l : ℂ | Polynomial.toLaurent (Polynomial.X - Polynomial.C l) ∣ g}.Finite := by
  obtain ⟨n, p, hp⟩ := g.exists_T_pow
  have hp0 : p ≠ 0 := by
    rintro rfl
    rw [map_zero] at hp
    exact hg ((isUnit_T n).mul_left_eq_zero.1 hp.symm)
  refine ((Multiset.finite_toSet p.roots).insert 0).subset fun l hl => ?_
  by_cases h0 : l = 0
  · exact Or.inl h0
  · refine Or.inr ?_
    have h1 := congrArg (evalAt l h0) hp
    rw [evalAt_toLaurent, map_mul, (evalAt_eq_zero_iff l h0 g).2 hl, zero_mul] at h1
    exact (Polynomial.mem_roots hp0).2 h1

/-- `c T^k` with `c ≠ 0` is a unit. -/
theorem isUnit_C_mul_T {c : ℂ} (hc : c ≠ 0) (k : ℤ) :
    IsUnit (C c * T k : LaurentPolynomial ℂ) :=
  ((isUnit_iff_ne_zero.2 hc).map C).mul (isUnit_T k)

/-- A nonzero Laurent polynomial over `ℂ` with no factor `T - l`, `l ≠ 0`, is `c T^k` with
`c ≠ 0`. -/
theorem exists_eq_C_mul_T_of_not_dvd {b : LaurentPolynomial ℂ} (hb : b ≠ 0)
    (h : ∀ l : ℂ, l ≠ 0 → ¬ Polynomial.toLaurent (Polynomial.X - Polynomial.C l) ∣ b) :
    ∃ (c : ℂ) (k : ℤ), c ≠ 0 ∧ b = C c * T k := by
  obtain ⟨n, p, hp⟩ := b.exists_T_pow
  have hp0 : p ≠ 0 := by
    rintro rfl
    rw [map_zero] at hp
    exact hb ((isUnit_T n).mul_left_eq_zero.1 hp.symm)
  obtain ⟨q, hq, hXq⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 0
  have hdeg : q.degree = 0 := by
    by_contra hd
    obtain ⟨l, hl⟩ := IsAlgClosed.exists_root q hd
    have hdvd : Polynomial.X - Polynomial.C l ∣ q := Polynomial.dvd_iff_isRoot.2 hl
    by_cases h0 : l = 0
    · exact hXq (h0 ▸ hdvd)
    · refine h l h0 ?_
      have h1 : Polynomial.toLaurent (Polynomial.X - Polynomial.C l) ∣ b * T n :=
        hp ▸ map_dvd _ (hdvd.trans (hq ▸ dvd_mul_left _ _))
      exact (IsUnit.dvd_mul_right (isUnit_T n)).1 h1
  obtain ⟨c, rfl⟩ : ∃ c, q = Polynomial.C c := ⟨_, Polynomial.eq_C_of_degree_eq_zero hdeg⟩
  generalize p.rootMultiplicity 0 = k at hq
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, mul_zero] at hq
    exact hp0 hq
  refine ⟨c, (k : ℤ) - n, hc0, ?_⟩
  have hb' : b = Polynomial.toLaurent p * T (-n) := by
    rw [hp, mul_T_assoc, add_neg_cancel, T_zero, mul_one]
  rw [hb', hq, T_sub]
  simp only [map_zero, sub_zero, map_mul, map_pow, Polynomial.toLaurent_X,
    Polynomial.toLaurent_C, T_pow, mul_one]
  ring

/-- The units of `ℂ[T;T⁻¹]` are the `c T^k` with `c ≠ 0`. -/
theorem isUnit_iff_eq_C_mul_T {b : LaurentPolynomial ℂ} :
    IsUnit b ↔ ∃ (c : ℂ) (k : ℤ), c ≠ 0 ∧ b = C c * T k := by
  constructor
  · intro hu
    refine exists_eq_C_mul_T_of_not_dvd hu.ne_zero fun l hl => ?_
    exact (evalAt_ne_zero_iff l hl b).1 (hu.map (evalAt l hl)).ne_zero
  · rintro ⟨c, k, hc, rfl⟩
    exact isUnit_C_mul_T hc k

/-- A nonzero non-unit of `ℂ[T;T⁻¹]` is divisible by some `T - l` with `l ≠ 0`. -/
theorem exists_toLaurent_dvd_of_not_isUnit {b : LaurentPolynomial ℂ} (hb : b ≠ 0)
    (hu : ¬ IsUnit b) :
    ∃ l : ℂ, l ≠ 0 ∧ Polynomial.toLaurent (Polynomial.X - Polynomial.C l) ∣ b := by
  by_contra! hcon
  exact hu (isUnit_iff_eq_C_mul_T.2 (exists_eq_C_mul_T_of_not_dvd hb hcon))

/-- **Primitivity from the fibres.** If a nonzero element `e` of a module over `ℂ[T;T⁻¹]` is
not divisible by any `T - l`, `l ≠ 0`, then it is divisible only by units. (No torsion-freeness
is needed.) -/
theorem isUnit_of_smul_eq {N : Type*} [AddCommGroup N] [Module (LaurentPolynomial ℂ) N]
    {e : N} (he : e ≠ 0)
    (h : ∀ l : ℂ, l ≠ 0 → ∀ y : N,
      Polynomial.toLaurent (Polynomial.X - Polynomial.C l) • y ≠ e)
    (r : LaurentPolynomial ℂ) (y : N) (hr : r • y = e) : IsUnit r := by
  by_contra hu
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact he (by rw [← hr, zero_smul])
  obtain ⟨l, hl, q, rfl⟩ := exists_toLaurent_dvd_of_not_isUnit hr0 hu
  exact h l hl (q • y) (by rw [smul_smul]; exact hr)

/-- `isUnit_of_smul_eq` for the unit of a nontrivial algebra: the hypothesis `hprim` of
`exists_basis_one_mul_self_eq`. -/
theorem isUnit_of_smul_eq_one {N : Type*} [Ring N] [Algebra (LaurentPolynomial ℂ) N]
    [Nontrivial N]
    (h : ∀ l : ℂ, l ≠ 0 → ∀ y : N,
      Polynomial.toLaurent (Polynomial.X - Polynomial.C l) • y ≠ 1) :
    ∀ (r : LaurentPolynomial ℂ) (y : N), r • y = 1 → IsUnit r :=
  isUnit_of_smul_eq one_ne_zero h

/-- The coefficients of `toLaurent p` in non-negative degrees are those of `p`. -/
theorem coeff_toLaurent_natCast (p : Polynomial ℂ) (n : ℕ) :
    (Polynomial.toLaurent p).coeff (n : ℤ) = p.coeff n := by
  rw [coeff_toLaurent, ← Polynomial.toFinsupp_apply]
  exact Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective _ _

/-- `toLaurent p` has no coefficient in negative degree. -/
theorem coeff_toLaurent_of_neg (p : Polynomial ℂ) {j : ℤ} (hj : j < 0) :
    (Polynomial.toLaurent p).coeff j = 0 := by
  rw [coeff_toLaurent]
  refine Finsupp.mapDomain_of_notMem_range _ _ ?_
  rintro ⟨n, rfl⟩
  exact absurd hj (by simp)

/-- **The comparison of the two charts.** Over `ℂ[T;T⁻¹]`, a basis `(1, Y₀)` with
`Y₀ * Y₀ = f(T) • 1` and a basis `(1, Y₁)` with `Y₁ * Y₁ = f₁(T⁻¹) • 1`, `f f₁ : ℂ[X]`, satisfy
`Y₁ = (c T^(-m)) • Y₀` with `c ≠ 0`; when `f ≠ 0`, `m ≥ 0`, `deg f ≤ 2m`, `deg f₁ ≤ 2m` and
`f₁ = c² · f.reflect (2m)`. -/
theorem pencil_comparison {N : Type*} [Ring N] [Algebra (LaurentPolynomial ℂ) N]
    (b₀ b₁ : Basis (Fin 2) (LaurentPolynomial ℂ) N) (h₀ : b₀ 0 = 1) (h₁ : b₁ 0 = 1)
    (f f₁ : Polynomial ℂ) (hf : b₀ 1 * b₀ 1 = Polynomial.toLaurent f • (1 : N))
    (hf₁ : b₁ 1 * b₁ 1 = invert (Polynomial.toLaurent f₁) • (1 : N)) :
    ∃ (m : ℤ) (c : ℂ), c ≠ 0 ∧ b₁ 1 = (C c * T (-m)) • b₀ 1 ∧
      invert (Polynomial.toLaurent f₁) = C (c ^ 2) * T (-2 * m) * Polynomial.toLaurent f ∧
      (f ≠ 0 → 0 ≤ m ∧ (f.natDegree : ℤ) ≤ 2 * m ∧ f₁.natDegree ≤ 2 * m.toNat ∧
        f₁ = Polynomial.C (c ^ 2) * f.reflect (2 * m.toNat)) ∧
      (f = 0 → f₁ = 0) := by
  have h2 : (2 : LaurentPolynomial ℂ) ≠ 0 := by
    intro h
    have h3 := congrArg (evalAt 1 one_ne_zero) h
    rw [map_ofNat, map_zero] at h3
    exact two_ne_zero h3
  obtain ⟨u, hu1, hu2⟩ := exists_unit_smul_of_two_normalForms h2 b₀ b₁ _ _ h₀ hf h₁ hf₁
  obtain ⟨c, k, hc, huk⟩ := isUnit_iff_eq_C_mul_T.1 u.isUnit
  have hI : invert (Polynomial.toLaurent f₁)
      = C (c ^ 2) * T (-2 * (-k)) * Polynomial.toLaurent f := by
    rw [hu2, huk, mul_pow, T_pow, map_pow]
    congr 3
    push_cast
    ring
  refine ⟨-k, c, hc, by rw [hu1, huk, neg_neg], hI, ?_, ?_⟩
  · intro hf0
    have hK : ∀ j : ℤ, (Polynomial.toLaurent f₁).coeff j
        = c ^ 2 * (Polynomial.toLaurent f).coeff (2 * (-k) - j) := by
      intro j
      have h3 := congrArg (fun g => g.coeff (-j)) hI
      simp only [invert_apply, neg_neg, ← single_eq_C_mul_T,
        AddMonoidAlgebra.coeff_single_mul_apply] at h3
      rw [h3]
      congr 2
      ring
    generalize -k = m at hK ⊢
    have hd : f.coeff f.natDegree ≠ 0 := by simpa using hf0
    have hm2 : (f.natDegree : ℤ) ≤ 2 * m := by
      by_contra hlt
      have h3 := hK (2 * m - f.natDegree)
      rw [coeff_toLaurent_of_neg f₁ (by omega), sub_sub_cancel, coeff_toLaurent_natCast] at h3
      exact mul_ne_zero (pow_ne_zero 2 hc) hd h3.symm
    have hm0 : 0 ≤ m := by omega
    have hcoeff : ∀ i : ℕ, 2 * m.toNat < i → f₁.coeff i = 0 := by
      intro i hi
      rw [← coeff_toLaurent_natCast, hK, coeff_toLaurent_of_neg f (by omega), mul_zero]
    refine ⟨hm0, hm2, Polynomial.natDegree_le_iff_coeff_eq_zero.2 hcoeff, ?_⟩
    ext i
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_reflect]
    rcases le_or_gt i (2 * m.toNat) with hi | hi
    · rw [Polynomial.revAt_le hi, ← coeff_toLaurent_natCast, hK, ← coeff_toLaurent_natCast f]
      congr 2
      omega
    · rw [Polynomial.revAt_eq_self_of_lt hi, hcoeff i hi,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  · rintro rfl
    simpa using hI

/-- `pencil_comparison` after rescaling the second generator by `c⁻¹`: the rescaled generator
is `T^(-m) • Y₀` and its square is `(f.reflect (2m))(T⁻¹) • 1`. -/
theorem pencil_comparison_normalised {N : Type*} [Ring N] [Algebra (LaurentPolynomial ℂ) N]
    (b₀ b₁ : Basis (Fin 2) (LaurentPolynomial ℂ) N) (h₀ : b₀ 0 = 1) (h₁ : b₁ 0 = 1)
    (f f₁ : Polynomial ℂ) (hf : b₀ 1 * b₀ 1 = Polynomial.toLaurent f • (1 : N))
    (hf₁ : b₁ 1 * b₁ 1 = invert (Polynomial.toLaurent f₁) • (1 : N)) (hf0 : f ≠ 0) :
    ∃ (m : ℤ) (c : ℂ), c ≠ 0 ∧ 0 ≤ m ∧ (f.natDegree : ℤ) ≤ 2 * m ∧
      (C c⁻¹ : LaurentPolynomial ℂ) • b₁ 1 = (T (-m) : LaurentPolynomial ℂ) • b₀ 1 ∧
      Polynomial.C (c⁻¹ ^ 2) * f₁ = f.reflect (2 * m.toNat) ∧
      ((C c⁻¹ : LaurentPolynomial ℂ) • b₁ 1) * ((C c⁻¹ : LaurentPolynomial ℂ) • b₁ 1)
        = invert (Polynomial.toLaurent (f.reflect (2 * m.toNat))) • (1 : N) := by
  obtain ⟨m, c, hc, hb, -, h3, -⟩ := pencil_comparison b₀ b₁ h₀ h₁ f f₁ hf hf₁
  obtain ⟨hm0, hm2, -, hrefl⟩ := h3 hf0
  have h4 : Polynomial.C (c⁻¹ ^ 2) * f₁ = f.reflect (2 * m.toNat) := by
    rw [hrefl, ← mul_assoc, ← map_mul, ← mul_pow, inv_mul_cancel₀ hc, one_pow, map_one, one_mul]
  refine ⟨m, c, hc, hm0, hm2, ?_, h4, ?_⟩
  · rw [hb, smul_smul, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
  · rw [smul_mul_smul_comm, hf₁, smul_smul, ← h4, map_mul, map_mul, Polynomial.toLaurent_C,
      invert_C, map_pow, pow_two]

end Laurent

end AbelianPetri.Spectral.PencilEndAlgebra
