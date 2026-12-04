/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Petri.MainProof

/-!
# Tests of the definitions

Every theorem here is a test of the definitions of `AbelianPetri/Statement.lean`: an obvious
property they must satisfy if they mean what a geometer reads into them, or a consequence of the
main theorem in recognisable form. They are written for readers who review the *statement* of the
theorem; `paper/guide.pdf` lists them in ordinary notation.
-/


open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct Stacks.Zeta

-- The tests are stated in one setting each; the style linters are off for this file only.
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.deprecated false

namespace AbelianPetri.Sanity

/-! ## 1. The Brill–Noether number -/

/-- ρ(g, r, d) = g − (r + 1)(g − d + r), by definition. -/
theorem rho_def (g r d : ℤ) : rho g r d = g - (r + 1) * (g - d + r) := rfl

/-- ρ(g, r, d) = (r + 1)(d − r) − r g: the dimension count dim G^r_d ≥ ρ in its other form. -/
theorem rho_eq (g r d : ℤ) : rho g r d = (r + 1) * (d - r) - r * g := by unfold rho; ring

/-- Serre duality symmetry: ρ is unchanged under A ↦ K ⊗ A⁻¹, i.e.
(r, d) ↦ (g − d + r − 1, 2g − 2 − d). -/
theorem rho_serre (g r d : ℤ) : rho g (g - d + r - 1) (2 * g - 2 - d) = rho g r d := by
  unfold rho; ring

/-- ρ(g, 0, d) = d: effective divisors of degree d move in a d-dimensional family. -/
theorem rho_zero (g d : ℤ) : rho g 0 d = d := by unfold rho; ring

/-- ρ(g, r, d + 1) = ρ(g, r, d) + r + 1: ρ increases with the degree. -/
theorem rho_succ (g r d : ℤ) : rho g r (d + 1) = rho g r d + (r + 1) := by unfold rho; ring

/-- The canonical series g^{g−1}_{2g−2} has ρ = 0. -/
theorem rho_canonical (g : ℤ) : rho g (g - 1) (2 * g - 2) = 0 := by unfold rho; ring

/-- Numeric examples: a g¹₃ in genus 4 has ρ = 0; a g¹₂ in genus 3 has ρ = −1; a g²₆ in genus 10
(a plane sextic) has ρ = −8. -/
theorem rho_examples : rho 4 1 3 = 0 ∧ rho 3 1 2 = -1 ∧ rho 10 2 6 = -8 := by
  unfold rho; norm_num

/-- For pencils: ρ(g, 1, d) = 2d − g − 2, so ρ ≥ 0 iff d ≥ (g + 2)/2 (the gonality bound). -/
theorem rho_pencil (g d : ℤ) : rho g 1 d = 2 * d - g - 2 := by unfold rho; ring

/-- The threshold of part 1: ρ(g, r, d) < −r(r + 2) iff (r + 1) d < r (g − 1), i.e.
deg A < (1 − 1/h⁰(A)) (g − 1). -/
theorem rho_lt_iff (g r d : ℤ) : rho g r d < -(r * (r + 2)) ↔ (r + 1) * d < r * (g - 1) := by
  have : rho g r d = (r + 1) * d - r * (g - 1) - r * (r + 2) := by unfold rho; ring
  rw [this]; constructor <;> intro h <;> linarith

/-- **The threshold of part 1 is stable upwards in r.** If ρ(g, r, d) < −r(r + 2) and r ≤ r'
then ρ(g, r', d) < −r'(r' + 2). (The hypothesis forces d < g − 1, and then
ρ + r(r + 2) = g − (r + 1)(g − d) + r is non-increasing in r.) -/
theorem rho_lt_mono (g r r' d : ℕ) (hrr : r ≤ r') (h : rho g r d < -(r * (r + 2))) :
    rho g r' d < -(r' * (r' + 2)) := by
  rw [rho_lt_iff] at h ⊢
  have hr : (0 : ℤ) ≤ r := Int.natCast_nonneg _
  have hd : (0 : ℤ) ≤ d := Int.natCast_nonneg _
  have hrr' : (r : ℤ) ≤ r' := by exact_mod_cast hrr
  have hdg : (d : ℤ) < g - 1 := by
    by_contra hc
    push Not at hc
    have := mul_le_mul_of_nonneg_left hc hr
    linarith
  have h2 := mul_le_mul_of_nonneg_left hdg.le (sub_nonneg.2 hrr')
  linarith

/-- **ρ < 0 is stable upwards in r.** If ρ(g, r, d) < 0 and r ≤ r' then ρ(g, r', d) < 0.
(ρ < 0 forces g − d + r > 0, and ρ(g, r + 1, d) = ρ(g, r, d) − (g − d + 2r + 2).) -/
theorem rho_neg_mono (g r r' d : ℕ) (hrr : r ≤ r') (h : rho g r d < 0) : rho g r' d < 0 := by
  induction r', hrr using Nat.le_induction with
  | base => exact h
  | succ k hk ih =>
    have hg : (0 : ℤ) ≤ g := Int.natCast_nonneg _
    have hk0 : (0 : ℤ) ≤ k := Int.natCast_nonneg _
    have e : rho (g : ℤ) ((k + 1 : ℕ) : ℤ) (d : ℤ) =
        rho g k d - ((g : ℤ) - d + 2 * k + 2) := by unfold rho; push_cast; ring
    have hpos : (0 : ℤ) < (g : ℤ) - d + k := by
      by_contra hc
      push Not at hc
      have : ((k : ℤ) + 1) * ((g : ℤ) - d + k) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) hc
      unfold rho at ih
      linarith
    rw [e]
    linarith

/-! ## 2. Divisors, degrees and `h⁰` on a smooth projective curve over ℂ -/

section Curve

variable {C : Scheme.{0}} (g : C ⟶ Spec (.of ℂ)) [IsProper g] [Smooth g] [IsCurve ℂ g]
  [IsLocallyNoetherian C]

/-- deg 0 = 0. -/
theorem divDeg_zero : divDeg (0 : ClosedPoint C →₀ ℤ) = 0 := by
  unfold divDeg; exact Finsupp.sum_zero_index

/-- deg (D + E) = deg D + deg E. (`Sard.Deg.divDeg_add`) -/
theorem divDeg_add (D E : ClosedPoint C →₀ ℤ) : divDeg (D + E) = divDeg D + divDeg E :=
  Sard.Deg.divDeg_add D E

/-- deg (D − E) = deg D − deg E. (`divDeg_sub`) -/
theorem divDeg_sub (D E : ClosedPoint C →₀ ℤ) : divDeg (D - E) = divDeg D - divDeg E :=
  AbelianPetri.divDeg_sub D E

/-- deg (−D) = −deg D. -/
theorem divDeg_neg (D : ClosedPoint C →₀ ℤ) : divDeg (-D) = -divDeg D := by
  have := AbelianPetri.divDeg_sub (0 : ClosedPoint C →₀ ℤ) D
  rw [zero_sub, divDeg_zero] at this; omega

/-- A point has degree 1. (`Sard.Deg.divDeg_single`) -/
theorem divDeg_point (P : ClosedPoint C) : divDeg (Finsupp.single P 1) = 1 :=
  Sard.Deg.divDeg_single P 1

/-- deg (k·P) = k. -/
theorem divDeg_single (P : ClosedPoint C) (k : ℤ) : divDeg (Finsupp.single P k) = k :=
  Sard.Deg.divDeg_single P k

/-- D ≤ E implies deg D ≤ deg E. (`divDeg_mono`) -/
theorem divDeg_mono {D E : ClosedPoint C →₀ ℤ} (h : D ≤ E) : divDeg D ≤ divDeg E :=
  AbelianPetri.divDeg_mono h

/-- A principal divisor has degree 0. (`Stacks.Zeta.degree_divOf`) -/
theorem divDeg_principal :
    haveI : IsIntegral C := inferInstance
    ∀ {φ : C.functionField} (hφ : φ ≠ 0), divDeg (divOf g hφ) = 0 := by
  haveI : IsIntegral C := inferInstance
  intro φ hφ
  have h := degree_divOf g hφ
  exact h

/-- L(D) is finite dimensional. (`rrSpaceFinite`) So `h0` is never a junk value of `finrank`. -/
theorem rrSpace_finiteDimensional (D : ClosedPoint C →₀ ℤ) :
    letI := ffAlg g
    haveI : IsIntegral C := inferInstance
    FiniteDimensional ℂ (rrSpace g D) := rrSpaceFinite g D

/-- `h0 g D` is h⁰ of the invertible sheaf of the class of D, as sheaf cohomology.
(`h0_eq_finrank_rep`, from `Stacks.Zeta.finrank_rrSpace`) -/
theorem h0_eq_sheaf_h0 (D : ClosedPoint C →₀ ℤ) :
    h0 g D = Module.finrank ℂ (cohomologyOverField ℂ g
      (Stacks.Picard.picardRepresentative C.toRingedSpace (divisorClass g D)).obj 0) :=
  h0_eq_finrank_rep g D

/-- Every invertible sheaf class is the class of a divisor: quantifying over divisors is
quantifying over line bundles. (`Stacks.Zeta.exists_divisorClass_eq`) -/
theorem every_class_is_a_divisor (c : Stacks.Picard.ofScheme C) :
    ∃ D : ClosedPoint C →₀ ℤ, divisorClass g D = c :=
  exists_divisorClass_eq g c

/-- Linearly equivalent divisors have the same h⁰: h⁰(D + div φ) = h⁰(D).
(`Stacks.Zeta.finrank_rrSpace_add_divOf`) -/
theorem h0_add_principal (D : ClosedPoint C →₀ ℤ) :
    haveI : IsIntegral C := inferInstance
    ∀ {φ : C.functionField} (hφ : φ ≠ 0), h0 g (D + divOf g hφ) = h0 g D := by
  haveI : IsIntegral C := inferInstance
  intro φ hφ
  have h := finrank_rrSpace_add_divOf g D hφ
  exact h

/-- h⁰(D) = 0 when deg D < 0. (`Sard.Deg.finrank_eq_zero_of_divDeg_neg`) -/
theorem h0_eq_zero_of_deg_neg {D : ClosedPoint C →₀ ℤ} (h : divDeg D < 0) : h0 g D = 0 :=
  Sard.Deg.finrank_eq_zero_of_divDeg_neg g h

/-- h⁰(D) ≥ 1 implies deg D ≥ 0. -/
theorem deg_nonneg_of_h0_pos {D : ClosedPoint C →₀ ℤ} (h : 1 ≤ h0 g D) : 0 ≤ divDeg D := by
  by_contra hneg
  have := h0_eq_zero_of_deg_neg g (not_le.1 hneg)
  omega

/-- h⁰(D) ≤ deg D + 1 when h⁰(D) ≥ 1. (`Sard.Deg.degreeBound`) -/
theorem h0_le_deg_add_one {D : ClosedPoint C →₀ ℤ} (h : 1 ≤ h0 g D) :
    (h0 g D : ℤ) ≤ divDeg D + 1 :=
  Sard.Deg.degreeBound g D h

/-- D ≤ E implies h⁰(D) ≤ h⁰(E). (`rrSpace_mono`) -/
theorem h0_mono {D E : ClosedPoint C →₀ ℤ} (h : D ≤ E) : h0 g D ≤ h0 g E := by
  letI := ffAlg g
  haveI : IsIntegral C := inferInstance
  haveI : FiniteDimensional ℂ (rrSpace g E) := rrSpaceFinite g E
  exact Submodule.finrank_mono (rrSpace_mono g h)

/-! ### Canonical divisors and Riemann–Roch -/

/-- A canonical divisor exists. (`exists_isCanonicalDivisor`) -/
theorem exists_canonical : ∃ K : ClosedPoint C →₀ ℤ, IsCanonicalDivisor g K :=
  exists_isCanonicalDivisor g

/-- A divisor of the dualizing sheaf ω_C exists and is canonical in the numerical sense used by
the statement. (`exists_isDualizingDivisor`, `isCanonicalDivisor_of_isDualizingDivisor`) -/
theorem exists_dualizing_canonical :
    ∃ K : ClosedPoint C →₀ ℤ, IsDualizingDivisor g K ∧ IsCanonicalDivisor g K :=
  let ⟨K, hK⟩ := exists_isDualizingDivisor g
  ⟨K, hK, isCanonicalDivisor_of_isDualizingDivisor g hK⟩

/-- Conversely a numerically canonical divisor (deg = 2g − 2, h⁰ = g) is linearly equivalent to a
divisor of ω_C: the numerical definition picks out exactly the canonical class.
(`Sard.exists_eq_add_divOf_of_isCanonicalDivisor`) -/
theorem canonical_is_dualizing_class {K Kω : ClosedPoint C →₀ ℤ}
    (hK : IsCanonicalDivisor g K) (hω : IsDualizingDivisor g Kω) :
    haveI : IsIntegral C := inferInstance
    ∃ (φ : C.functionField) (hφ : φ ≠ 0), Kω = K + divOf g hφ :=
  Sard.exists_eq_add_divOf_of_isCanonicalDivisor g hK hω

/-- Two canonical divisors are linearly equivalent: they have the same class in Pic C. -/
theorem canonical_unique_class {K K' : ClosedPoint C →₀ ℤ}
    (hK : IsCanonicalDivisor g K) (hK' : IsCanonicalDivisor g K') :
    divisorClass g K = divisorClass g K' := by
  obtain ⟨Kω, hω⟩ := exists_isDualizingDivisor g
  obtain ⟨φ, hφ, e⟩ := Sard.exists_eq_add_divOf_of_isCanonicalDivisor g hK hω
  obtain ⟨φ', hφ', e'⟩ := Sard.exists_eq_add_divOf_of_isCanonicalDivisor g hK' hω
  have h1 : divisorClass g Kω = divisorClass g K := by
    rw [e, map_add, divisorClass_divOf, add_zero]
  have h2 : divisorClass g Kω = divisorClass g K' := by
    rw [e', map_add, divisorClass_divOf, add_zero]
  exact h1.symm.trans h2

/-- deg K = 2g − 2 for a canonical divisor (by definition). -/
theorem deg_canonical {K : ClosedPoint C →₀ ℤ} (hK : IsCanonicalDivisor g K) :
    divDeg K = 2 * (genus g : ℤ) - 2 := hK.1

/-- h⁰(K) = g for a canonical divisor (by definition). -/
theorem h0_canonical {K : ClosedPoint C →₀ ℤ} (hK : IsCanonicalDivisor g K) :
    h0 g K = genus g := hK.2

/-- Riemann–Roch with Serre duality: h⁰(D) − h⁰(K − D) = deg D + 1 − g, for every canonical K.
(`Sard.h0_canonical_sub`, from `h0_sub_h0_canonical`) -/
theorem riemann_roch {K : ClosedPoint C →₀ ℤ} (hK : IsCanonicalDivisor g K)
    (D : ClosedPoint C →₀ ℤ) :
    (h0 g D : ℤ) - (h0 g (K - D) : ℤ) = divDeg D + 1 - (genus g : ℤ) := by
  have := Sard.h0_canonical_sub g (D := D) hK
  omega

/-- h⁰(K − D) = h⁰(D) − deg D − 1 + g. (`Sard.h0_canonical_sub`) -/
theorem h0_residual {K : ClosedPoint C →₀ ℤ} (hK : IsCanonicalDivisor g K)
    (D : ClosedPoint C →₀ ℤ) :
    (h0 g (K - D) : ℤ) = (h0 g D : ℤ) - divDeg D - 1 + (genus g : ℤ) :=
  Sard.h0_canonical_sub g hK

/-- Riemann–Roch in sheaf form: h⁰ − h¹ = deg + 1 − g, where h¹ is sheaf cohomology and
the genus is `Stacks.genus` = h¹(𝒪_C). (`Stacks.Zeta.h0_sub_h1`, `picardDegree_divisorClass`) -/
theorem riemann_roch_sheaf (D : ClosedPoint C →₀ ℤ) :
    (h0 g D : ℤ) - (Module.finrank ℂ (cohomologyOverField ℂ g
        (Stacks.Picard.picardRepresentative C.toRingedSpace (divisorClass g D)).obj 1) : ℤ) =
      divDeg D + 1 - (genus g : ℤ) := by
  have hRR := h0_sub_h1 g (divisorClass g D)
  rw [picardDegree_divisorClass] at hRR
  rw [h0_eq_finrank_rep]
  exact hRR

/-- h⁰(𝒪_C) = 1: L(0) is the constants. -/
theorem h0_zero : h0 g 0 = 1 := by
  obtain ⟨K, hK⟩ := exists_isCanonicalDivisor g
  have h := Sard.h0_canonical_sub g (D := K) hK
  rw [sub_self, hK.1, hK.2] at h
  omega

/-- h⁰(D) = deg D + 1 − g when deg D ≥ 2g − 1 (non-special range). -/
theorem h0_of_large_degree {D : ClosedPoint C →₀ ℤ} (h : 2 * (genus g : ℤ) - 1 ≤ divDeg D) :
    (h0 g D : ℤ) = divDeg D + 1 - (genus g : ℤ) := by
  obtain ⟨K, hK⟩ := exists_isCanonicalDivisor g
  have hneg : divDeg (K - D) < 0 := by rw [AbelianPetri.divDeg_sub, hK.1]; omega
  have h0 := h0_eq_zero_of_deg_neg g hneg
  have := riemann_roch g hK D
  omega

/-- h⁰(D) ≥ deg D + 1 − g (Riemann's inequality). -/
theorem riemann_inequality (D : ClosedPoint C →₀ ℤ) :
    divDeg D + 1 - (genus g : ℤ) ≤ (h0 g D : ℤ) := by
  obtain ⟨K, hK⟩ := exists_isCanonicalDivisor g
  have := riemann_roch g hK D
  omega

/-- A divisor of degree 0 has h⁰ ≤ 1. -/
theorem h0_le_one_of_deg_zero {D : ClosedPoint C →₀ ℤ} (h : divDeg D = 0) : h0 g D ≤ 1 := by
  by_contra hc
  have := h0_le_deg_add_one g (D := D) (by omega)
  omega

/-- Clifford-type consistency at the two ends: h⁰(K − K) = 1 and h⁰(K − 0) = g. -/
theorem h0_canonical_ends {K : ClosedPoint C →₀ ℤ} (hK : IsCanonicalDivisor g K) :
    h0 g (K - K) = 1 ∧ h0 g (K - 0) = genus g := by
  rw [sub_self, sub_zero]; exact ⟨h0_zero g, hK.2⟩

/-- The genus is at least h⁰(K − D) for every effective-type D with a section: no junk in the
definition of canonical (h⁰(K − D) ≤ g when h⁰(D) ≥ 1). -/
theorem h0_residual_le_genus {K : ClosedPoint C →₀ ℤ} (hK : IsCanonicalDivisor g K)
    {D : ClosedPoint C →₀ ℤ} (h : 1 ≤ h0 g D) : h0 g (K - D) ≤ genus g := by
  have h1 := h0_le_deg_add_one g h
  have h2 := h0_residual g hK D
  omega

/-! ### `NoLineBundle` has teeth -/

/-- `NoLineBundle` is not trivially true: 𝒪_C is a line bundle with h⁰ = 1 and degree 0, so
"no g⁰₀" is false. -/
theorem not_noLineBundle_zero_zero : ¬ NoLineBundle g 0 0 := fun h =>
  h 0 (by rw [divDeg_zero]; rfl) (by rw [h0_zero])

/-- In genus g ≥ 1 the canonical series exists: "no g^{g−1}_{2g−2}" is false. -/
theorem not_noLineBundle_canonical (hg : 1 ≤ genus g) :
    ¬ NoLineBundle g (genus g - 1) (2 * genus g - 2) := by
  obtain ⟨K, hK⟩ := exists_isCanonicalDivisor g
  intro h
  refine h K ?_ ?_
  · rw [hK.1]; omega
  · rw [hK.2]; omega

/-- There is no g^r_d with d < r (h⁰ ≤ deg + 1): `NoLineBundle` is true where it must be. -/
theorem noLineBundle_of_lt {r d : ℕ} (h : d < r) : NoLineBundle g r d := by
  intro D hdeg hh
  have := h0_le_deg_add_one g (D := D) (by omega)
  omega

/-- `NoLineBundle g r d` says exactly: every divisor of degree d has h⁰ ≠ r + 1 (unfolding). -/
theorem noLineBundle_iff (r d : ℕ) :
    NoLineBundle g r d ↔ ¬ ∃ D : ClosedPoint C →₀ ℤ, divDeg D = d ∧ h0 g D = r + 1 := by
  unfold NoLineBundle; push Not; rfl

/-- For a curve given with its instances the primed form (properties as hypotheses) is the plain
one: nothing is hidden in the instance arguments. -/
theorem noLineBundle'_iff (r d : ℕ) : NoLineBundle' g r d ↔ NoLineBundle g r d :=
  ⟨fun h => h, fun h => by intro _ _ _ _; exact h⟩

/-- The same for the Petri condition. -/
theorem petriCondition'_iff (r d : ℕ) : PetriCondition' g r d ↔ PetriCondition g r d :=
  ⟨fun h => h, fun h => by intro _ _ _ _; exact h⟩

/-! ### The Petri map -/

/-- The Petri map sends a ⊗ b to the product a·b of rational functions. (`petriMap_tmul`) -/
theorem petriMap_pure (D K : ClosedPoint C →₀ ℤ)
    (a : letI := ffAlg g; rrSpace g D) (b : letI := ffAlg g; rrSpace g (K - D)) :
    letI := ffAlg g
    petriMap g D K (a ⊗ₜ b) = (a : C.functionField) * (b : C.functionField) :=
  petriMap_tmul g D K a b

/-- The Petri map lands in L(K): L(D)·L(K − D) ⊆ L(K). (`petriMap_mem`) -/
theorem petriMap_lands_in_canonical (D K : ClosedPoint C →₀ ℤ)
    (z : letI := ffAlg g; rrSpace g D ⊗[ℂ] rrSpace g (K - D)) :
    letI := ffAlg g
    petriMap g D K z ∈ rrSpace g K :=
  petriMap_mem g D K z

/-- The Petri map is not the zero map when both factors have sections. -/
theorem petriMap_ne_zero (D K : ClosedPoint C →₀ ℤ) (h1 : 1 ≤ h0 g D) (h2 : 1 ≤ h0 g (K - D)) :
    petriMap g D K ≠ 0 := by
  letI := ffAlg g
  haveI : IsIntegral C := inferInstance
  haveI f1 : FiniteDimensional ℂ (rrSpace g D) := rrSpaceFinite g D
  haveI f2 : FiniteDimensional ℂ (rrSpace g (K - D)) := rrSpaceFinite g (K - D)
  obtain ⟨a, ha⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℂ) (M := rrSpace g D)).1 h1
  obtain ⟨b, hb⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)
    (M := rrSpace g (K - D))).1 h2
  intro h0
  have h := petriMap_tmul g D K a b
  rw [h0, LinearMap.zero_apply] at h
  rcases mul_eq_zero.1 h.symm with h | h
  · exact ha (Subtype.ext h)
  · exact hb (Subtype.ext h)

/-- Whether the Petri map is injective does not depend on the canonical divisor chosen.
(`Sard.petriMap_injective_iff_of_isCanonicalDivisor`) -/
theorem petri_injective_indep (D : ClosedPoint C →₀ ℤ) {K K' : ClosedPoint C →₀ ℤ}
    (hK : IsCanonicalDivisor g K) (hK' : IsCanonicalDivisor g K') :
    Function.Injective (petriMap g D K) ↔ Function.Injective (petriMap g D K') :=
  Sard.petriMap_injective_iff_of_isCanonicalDivisor g D hK hK'

/-- If h⁰(D) = 1 the Petri map L(D) ⊗ L(K − D) → ℂ(C) is injective (multiplication by one
nonzero function). In particular for D = 0. -/
theorem petriMap_injective_of_h0_eq_one (D K : ClosedPoint C →₀ ℤ) (h : h0 g D = 1) :
    Function.Injective (petriMap g D K) := by
  letI := ffAlg g
  haveI : IsIntegral C := inferInstance
  have h' : Module.finrank ℂ (rrSpace g D) = 1 := h
  obtain ⟨x0, hx0, hsp⟩ := finrank_eq_one_iff'.1 h'
  have key : ∀ z : rrSpace g D ⊗[ℂ] rrSpace g (K - D), ∃ v, z = x0 ⊗ₜ[ℂ] v := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul x y =>
      obtain ⟨c, rfl⟩ := hsp x
      exact ⟨c • y, TensorProduct.smul_tmul c x0 y⟩
    | add a b ha hb =>
      obtain ⟨v, rfl⟩ := ha
      obtain ⟨w, rfl⟩ := hb
      exact ⟨v + w, (TensorProduct.tmul_add x0 v w).symm⟩
  intro z z' hzz
  obtain ⟨v, rfl⟩ := key z
  obtain ⟨v', rfl⟩ := key z'
  rw [petriMap_tmul, petriMap_tmul] at hzz
  have hx : (x0 : C.functionField) ≠ 0 := fun h0 => hx0 (Subtype.ext h0)
  have := mul_left_cancel₀ hx hzz
  rw [Subtype.ext this]

/-- The Petri map of the trivial bundle, L(0) ⊗ L(K) → L(K), is injective. -/
theorem petriMap_zero_injective (K : ClosedPoint C →₀ ℤ) :
    Function.Injective (petriMap g 0 K) :=
  petriMap_injective_of_h0_eq_one g 0 K (h0_zero g)

/-- The Petri condition for r = 0 always holds: it has content only for r ≥ 1, the range of the
theorem. -/
theorem petriCondition_zero (d : ℕ) : PetriCondition g 0 d := fun D K _ _ hh =>
  petriMap_injective_of_h0_eq_one g D K (by simpa using hh)

/-- An injective Petri map forces h⁰(D)·h⁰(K − D) ≤ g. (`h0_mul_le_of_petri`) -/
theorem petri_dimension_bound (D K : ClosedPoint C →₀ ℤ) (hK : IsCanonicalDivisor g K)
    (hinj : Function.Injective (petriMap g D K)) : h0 g D * h0 g (K - D) ≤ genus g :=
  hK.2 ▸ h0_mul_le_of_petri g D K hinj

/-- The Petri condition forces ρ ≥ 0 as soon as a g^r_d exists. (`rho_nonneg_of_petri`) -/
theorem rho_nonneg_of_petriCondition (r d : ℕ) (D : ClosedPoint C →₀ ℤ) (hdeg : divDeg D = d)
    (hh : h0 g D = r + 1) (hP : PetriCondition g r d) : 0 ≤ rho (genus g) r d :=
  rho_nonneg_of_petri g r d D hdeg hh hP

/-- `PetriCondition` has teeth: it FAILS on any curve carrying a g^r_d with ρ < 0. -/
theorem not_petriCondition_of_rho_neg (r d : ℕ) (D : ClosedPoint C →₀ ℤ) (hdeg : divDeg D = d)
    (hh : h0 g D = r + 1) (hρ : rho (genus g) r d < 0) : ¬ PetriCondition g r d := fun hP =>
  absurd (rho_nonneg_of_petri g r d D hdeg hh hP) (not_le.2 hρ)

/-- The Petri condition in (r, d) implies Brill–Noether non-existence in (r, d) when ρ < 0. -/
theorem noLineBundle_of_petriCondition (r d : ℕ) (hρ : rho (genus g) r d < 0)
    (hP : PetriCondition g r d) : NoLineBundle g r d := fun D hdeg hh =>
  not_petriCondition_of_rho_neg g r d D hdeg hh hρ hP

end Curve

/-! ## 3. `Generically` -/

section Generic

variable {X : Over (Spec (.of ℂ))} {L : X.left.Modules} {n : ℕ}

/-- A generic property holds at some point: a nonzero polynomial over ℂ does not vanish
everywhere. No hypothesis on n. -/
theorem generically_exists {P : Γ(L, ⊤) → Prop} (h : Generically X L n P) : ∃ t, P t := by
  obtain ⟨b, Q, _, _, hQ, hP⟩ := h
  by_contra hne
  apply hQ
  apply MvPolynomial.funext
  intro c
  by_contra hc
  exact hne ⟨_, hP c (by simpa using hc)⟩

/-- A generic property holds at some NONZERO section when n ≥ 1. (`Generically.exists`) -/
theorem generically_exists_ne_zero {P : Γ(L, ⊤) → Prop} (hn : 1 ≤ n)
    (h : Generically X L n P) : ∃ t, t ≠ 0 ∧ P t :=
  Generically.exists hn h

/-- The empty property is not generic: `Generically` is not trivially true. -/
theorem not_generically_false : ¬ Generically X L n (fun _ => False) := fun h =>
  let ⟨_, ht⟩ := generically_exists h; ht

/-- Monotone: if P ⇒ Q and P is generic then Q is generic. (`Generically.mono`) -/
theorem generically_mono {P Q : Γ(L, ⊤) → Prop} (h : ∀ t, P t → Q t)
    (hP : Generically X L n P) : Generically X L n Q :=
  Generically.mono h hP

/-- Two generic properties hold generically together. (`Generically.and`) -/
theorem generically_and {P Q : Γ(L, ⊤) → Prop} (hP : Generically X L n P)
    (hQ : Generically X L n Q) : Generically X L n (fun t => P t ∧ Q t) :=
  Generically.and hP hQ

/-- A property and its negation are not both generic (the two open sets would meet). -/
theorem not_generically_and_not {P : Γ(L, ⊤) → Prop} (hP : Generically X L n P)
    (hN : Generically X L n (fun t => ¬ P t)) : False :=
  not_generically_false (Generically.mono (fun _ h => h.2 h.1) (Generically.and hP hN))

/-- Finitely many generic properties hold generically together. (`Generically.forall_finite`) -/
theorem generically_forall_finite {ι : Type} [Finite ι] {P : ι → Γ(L, ⊤) → Prop}
    (h0 : Generically X L n (fun _ => True)) (h : ∀ j, Generically X L n (P j)) :
    Generically X L n (fun t => ∀ j, P j t) :=
  Generically.forall_finite h0 h

/-- The generic section is nonzero (n ≥ 1). (`Generically.ne_zero`) -/
theorem generically_ne_zero (hn : 1 ≤ n) (h : Generically X L n (fun _ => True)) :
    Generically X L n (fun t => t ≠ 0) :=
  Generically.mono (fun _ h => h.1) (Generically.ne_zero hn h)

/-- With h⁰(L) = n ≥ 1 the trivial property is generic: the basis demanded by the definition
exists. (`GenericAlg.generically_true`) -/
theorem generically_true (hn : 1 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n) :
    Generically X L n (fun _ => True) :=
  GenericAlg.generically_true X L hn hh0

/-- "Generic" does not depend on the basis: in any other basis b' the property holds off the zero
set of another nonzero polynomial. (`Generically.ofBasis`) -/
theorem generically_any_basis {P : Γ(L, ⊤) → Prop} (h : Generically X L n P)
    {b' : Fin n → Γ(L, ⊤)} (hb' : GenericAlg.IsCoordBasis b') :
    ∃ Q' : MvPolynomial (Fin n) ℂ, Q' ≠ 0 ∧
      ∀ c, MvPolynomial.eval c Q' ≠ 0 → P (GenericAlg.comb b' c) :=
  Generically.ofBasis h hb'

/-- A property that is generic (n ≥ 1) cannot hold only at the zero section. -/
theorem generically_not_only_zero {P : Γ(L, ⊤) → Prop} (hn : 1 ≤ n) (h : Generically X L n P) :
    ¬ ∀ t, P t → t = 0 := fun hall =>
  let ⟨t, ht0, ht⟩ := Generically.exists hn h; ht0 (hall t ht)

end Generic

/-! ## 4. The surface: the hypotheses behave like an abelian surface of type (1, n) -/

section Surface

variable (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]
  (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]

/-- The hypotheses of `MainTheorem` on (X, L, n), verbatim: dim X = 2, L ample, n ≥ 2,
h⁰(L) = n, Pic X = ℤ[L] + Pic⁰ X. -/
def Hyp (n : ℕ) : Prop :=
  topologicalKrullDim X.left = 2 ∧
  Scheme.Modules.IsAmple X.left L ∧
  2 ≤ n ∧
  Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n ∧
  ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
    c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
      (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
      Faltings.picZero ℂ X

/-- `MainTheorem` is literally: for all (X, L, n) with `Hyp`, the two conclusions. This pins
`Hyp` to the statement (so the lemmas below are about the theorem's own hypotheses). -/
theorem mainTheorem_iff_hyp :
    MainTheorem ↔
    ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]
      (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ), Hyp X L n →
      (∀ t : Γ(L, ⊤), t ≠ 0 → Smooth (curveOf X L t) →
        IsSmoothCurveOfGenus X L t (n + 1) ∧
        ∀ r d : ℕ, 1 ≤ r → rho (n + 1) r d < -(r * (r + 2)) →
          NoLineBundle' (curveOf X L t) r d) ∧
      Generically X L n (fun t =>
        IsSmoothCurveOfGenus X L t (n + 1) ∧
        ∀ r d : ℕ, 1 ≤ r → d ≠ n → PetriCondition' (curveOf X L t) r d) :=
  ⟨fun h X _ _ L _ n ⟨h1, h2, h3, h4, h5⟩ => h X h1 L h2 n h3 h4 h5,
   fun h X _ _ h1 L _ h2 n h3 h4 h5 => h X L n ⟨h1, h2, h3, h4, h5⟩⟩

variable {X L} {n : ℕ}

/-- X is smooth over ℂ (not assumed: Cartier). (`smooth_hom`) -/
theorem surface_smooth : Smooth X.hom := smooth_hom X

/-- X is a projective variety. (`isProjectiveVariety`) -/
theorem surface_projective (h : Hyp X L n) : IsProjectiveVariety ℂ X.hom :=
  isProjectiveVariety X L h.2.1

/-- The canonical sheaf ⋀²Ω_X is trivial. (`canonical_iso_unit`) -/
theorem surface_canonical_trivial (h : Hyp X L n) :
    Nonempty (Scheme.Modules.exteriorPower X.hom.relativeDifferentials 2 ≅
      SheafOfModules.unit X.left.ringCatSheaf) :=
  canonical_iso_unit X h.1

/-- h⁰(𝒪_X) = 1. (`hi_unit_zero`) -/
theorem surface_h0_O : hi X (structureModule X.left) 0 = 1 := hi_unit_zero X

/-- h¹(𝒪_X) = 2: the irregularity of an abelian surface. (`hi_unit_one_eq_two`) -/
theorem surface_h1_O (h : Hyp X L n) : hi X (structureModule X.left) 1 = 2 :=
  hi_unit_one_eq_two X h.1 L h.2.1

/-- h²(𝒪_X) = 1. (`hi_unit_two`) -/
theorem surface_h2_O (h : Hyp X L n) : hi X (structureModule X.left) 2 = 1 :=
  hi_unit_two X L h.2.1 h.1

/-- χ(𝒪_X) = 0. (`chiStructureZero`) -/
theorem surface_chi_O (h : Hyp X L n) : chi X (SheafOfModules.unit X.left.ringCatSheaf) = 0 :=
  chiStructureZero X h.1 L h.2.1

/-- H^i(X, L) = 0 for i > 0 (Kodaira/Mumford vanishing). (`finrank_cohomology_eq_zero_of_pos`) -/
theorem surface_hi_L (h : Hyp X L n) (i : ℕ) (hi : 0 < i) :
    Module.finrank ℂ (cohomologyOverField ℂ X.hom L i) = 0 :=
  finrank_cohomology_eq_zero_of_pos X h.1 L h.2.1 i hi

/-- χ(L) = n. (`chi_eq_h0`) -/
theorem surface_chi_L (h : Hyp X L n) : chi X L = n := by
  rw [chi_eq_h0 X h.1 L h.2.1, h.2.2.2.1]

/-- L·L = 2n, in the form deg(L|_C) = χ(L|_C) − χ(𝒪_C) = 2n on every smooth projective curve
C = Z(t) of |L|. (`curveDegree_of`) -/
theorem surface_L_sq (h : Hyp X L n) (t : Γ(L, ⊤)) [IsProper (curveOf X L t)]
    [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme] :
    chiOn (curveOf X L t) ((Scheme.Modules.pullback (curveι L t)).obj L) -
      chiOn (curveOf X L t) (SheafOfModules.unit
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf) =
      2 * (n : ℤ) := by
  have := curveDegree_of X h.1 L h.2.1 (chiStructureZero X h.1 L h.2.1) t
  rw [surface_chi_L h] at this
  exact this

/-! ## 5. The curves of |L| -/

/-- The zero section does not cut out a curve, although its zero scheme (= X) is smooth.
(`not_isSmoothCurveOfGenus_zero`) -/
theorem zero_section_not_curve (h : Hyp X L n) (g : ℕ) :
    Smooth (curveOf X L 0) ∧ ¬ IsSmoothCurveOfGenus X L 0 g :=
  not_isSmoothCurveOfGenus_zero X h.1 L g

/-- A section cutting out a smooth projective curve is nonzero. (`ne_zero_of_isCurve`) -/
theorem ne_zero_of_curve' (h : Hyp X L n) (t : Γ(L, ⊤)) (g : ℕ)
    (hc : IsSmoothCurveOfGenus X L t g) : t ≠ 0 := by
  rintro rfl
  exact (not_isSmoothCurveOfGenus_zero X h.1 L g).2 hc

/-- The genus is determined by the curve. -/
theorem genus_unique (t : Γ(L, ⊤)) {g g' : ℕ} (h : IsSmoothCurveOfGenus X L t g)
    (h' : IsSmoothCurveOfGenus X L t g') : g = g' :=
  h.2.symm.trans h'.2

/-- `IsSmoothCurveOfGenus` unfolded: proper, smooth, integral of dimension 1, with
h¹(𝒪_C) = g. (`Stacks.genus`) -/
theorem isSmoothCurveOfGenus_iff (t : Γ(L, ⊤)) (g : ℕ) :
    IsSmoothCurveOfGenus X L t g ↔
      (IsProper (curveOf X L t) ∧ Smooth (curveOf X L t) ∧ IsCurve ℂ (curveOf X L t) ∧
        IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme) ∧
      genus (curveOf X L t) = g := Iff.rfl

/-! ## 6. Consequences of the main theorem -/

/-- Adjunction: every smooth member C_t (t ≠ 0) of |L| is a smooth projective curve of genus
n + 1. (part 1 of `mainTheorem`) -/
theorem smooth_member_genus (h : Hyp X L n) (t : Γ(L, ⊤)) (ht : t ≠ 0)
    (hs : Smooth (curveOf X L t)) : IsSmoothCurveOfGenus X L t (n + 1) :=
  ((mainTheorem X h.1 L h.2.1 n h.2.2.1 h.2.2.2.1 h.2.2.2.2).1 t ht hs).1

/-- |L| contains a smooth curve of genus n + 1 (Bertini), cut out by a nonzero section.
(part 2 of `mainTheorem`, `Generically.exists`) -/
theorem exists_smooth_member (h : Hyp X L n) :
    ∃ t : Γ(L, ⊤), t ≠ 0 ∧ IsSmoothCurveOfGenus X L t (n + 1) := by
  obtain ⟨t, ht, hs, -⟩ := Generically.exists (by have := h.2.2.1; omega)
    (mainTheorem X h.1 L h.2.1 n h.2.2.1 h.2.2.2.1 h.2.2.2.2).2
  exact ⟨t, ht, hs⟩

/-- **Existence of a Petri curve.** There is a nonzero section t whose curve is smooth of genus
n + 1 and satisfies the Petri condition for every r ≥ 1 and every d ≠ n = g − 1. -/
theorem exists_petri_curve (h : Hyp X L n) :
    ∃ t : Γ(L, ⊤), t ≠ 0 ∧ IsSmoothCurveOfGenus X L t (n + 1) ∧
      ∀ r d : ℕ, 1 ≤ r → d ≠ n → PetriCondition' (curveOf X L t) r d := by
  obtain ⟨t, ht, hs, hP⟩ := Generically.exists (by have := h.2.2.1; omega)
    (mainTheorem X h.1 L h.2.1 n h.2.2.1 h.2.2.2.1 h.2.2.2.2).2
  exact ⟨t, ht, hs, hP⟩

/-- The same with the instances discharged: on that curve, for every divisor D with
h⁰(D) = r + 1 ≥ 2 and deg D ≠ g − 1 and every canonical divisor K, the multiplication map
L(D) ⊗ L(K − D) → ℂ(C) is injective. -/
theorem exists_petri_curve_explicit (h : Hyp X L n) :
    ∃ (t : Γ(L, ⊤)) (_ : t ≠ 0) (hc : IsSmoothProjectiveCurve (curveOf X L t)),
      haveI := hc.1; haveI := hc.2.1; haveI := hc.2.2.1; haveI := hc.2.2.2
      genus (curveOf X L t) = n + 1 ∧
      ∀ (r d : ℕ), 1 ≤ r → d ≠ n →
      ∀ D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ,
        IsCanonicalDivisor (curveOf X L t) K →
        divDeg D = d →
        h0 (curveOf X L t) D = r + 1 →
        Function.Injective
          (petriMap (curveOf X L t) D K) := by
  obtain ⟨t, ht, hs, hP⟩ := exists_petri_curve h
  refine ⟨t, ht, hs.1, hs.2, fun r d hr hd D K hK hdeg hh => ?_⟩
  exact @hP r d hr hd hs.1.1 hs.1.2.1 hs.1.2.2.1 hs.1.2.2.2 D K hK hdeg hh

/-- **Brill–Noether on the generic curve.** There is a nonzero t with C_t smooth of genus
g = n + 1 on which, for r ≥ 1 and d ≠ g − 1, ρ(g, r, d) < 0 implies there is no g^r_d.
(from `mainTheoremFull`) -/
theorem exists_brill_noether_curve (h : Hyp X L n) :
    ∃ t : Γ(L, ⊤), t ≠ 0 ∧ IsSmoothCurveOfGenus X L t (n + 1) ∧
      ∀ r d : ℕ, 1 ≤ r → d ≠ n → rho (n + 1) r d < 0 → NoLineBundle' (curveOf X L t) r d := by
  obtain ⟨t, ht, hs, hP⟩ := Generically.exists (by have := h.2.2.1; omega)
    (mainTheoremFull X h.1 L h.2.1 n h.2.2.1 h.2.2.2.1 h.2.2.2.2).2
  exact ⟨t, ht, hs, fun r d hr hd => (hP r d hr hd).2⟩

/-- On that curve, a line bundle A with h⁰(A) = r + 1 ≥ 2 and deg A = d ≠ g − 1 has
ρ(g, r, d) ≥ 0, and also h⁰(A)·h⁰(K − A) ≤ g. -/
theorem exists_curve_rho_nonneg (h : Hyp X L n) :
    ∃ (t : Γ(L, ⊤)) (_ : t ≠ 0) (hc : IsSmoothProjectiveCurve (curveOf X L t)),
      haveI := hc.1; haveI := hc.2.1; haveI := hc.2.2.1; haveI := hc.2.2.2
      genus (curveOf X L t) = n + 1 ∧
      ∀ (r d : ℕ), 1 ≤ r → d ≠ n →
      ∀ D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ,
        divDeg D = d →
        h0 (curveOf X L t) D = r + 1 →
        0 ≤ rho (n + 1) r d := by
  obtain ⟨t, ht, hs, hP⟩ := exists_brill_noether_curve h
  refine ⟨t, ht, hs.1, hs.2, fun r d hr hd D hdeg hh => ?_⟩
  by_contra hneg
  exact @hP r d hr hd (not_le.1 hneg) hs.1.1 hs.1.2.1 hs.1.2.2.1 hs.1.2.2.2 D hdeg hh

/-- **Gonality of every smooth member.** A smooth C ∈ |L| (genus g = n + 1) carries no pencil of
degree d with 2d < g − 1 = n. (part 1 with r = 1) -/
theorem no_pencil_of_small_degree (h : Hyp X L n) (t : Γ(L, ⊤)) (ht : t ≠ 0)
    (hs : Smooth (curveOf X L t)) (d : ℕ) (hd : 2 * d < n) :
    NoLineBundle' (curveOf X L t) 1 d := by
  refine ((mainTheorem X h.1 L h.2.1 n h.2.2.1 h.2.2.2.1 h.2.2.2.2).1 t ht hs).2 1 d le_rfl ?_
  have : (2 : ℤ) * d < n := by exact_mod_cast hd
  unfold rho; push_cast; linarith

/-- In particular no smooth C ∈ |L| is hyperelliptic when n ≥ 5 (g ≥ 6), nor trigonal when
n ≥ 7. -/
theorem not_hyperelliptic_not_trigonal (h : Hyp X L n) (t : Γ(L, ⊤)) (ht : t ≠ 0)
    (hs : Smooth (curveOf X L t)) :
    (5 ≤ n → NoLineBundle' (curveOf X L t) 1 2) ∧ (7 ≤ n → NoLineBundle' (curveOf X L t) 1 3) :=
  ⟨fun h5 => no_pencil_of_small_degree h t ht hs 2 (by omega),
   fun h7 => no_pencil_of_small_degree h t ht hs 3 (by omega)⟩

/-- **Corollario 2.2 as a degree bound.** On every smooth C ∈ |L|, a line bundle A with
h⁰(A) = r + 1 ≥ 2 has deg A ≥ (1 − 1/h⁰(A))(g − 1), i.e. (r + 1)·deg A ≥ r·n. -/
theorem degree_bound_on_smooth_member (h : Hyp X L n) (t : Γ(L, ⊤)) (ht : t ≠ 0)
    [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (r : ℕ) (hr : 1 ≤ r) (hh : h0 (curveOf X L t) D = r + 1) :
    (r : ℤ) * n ≤ (r + 1) * divDeg D := by
  have hd0 : 0 ≤ divDeg D := deg_nonneg_of_h0_pos (curveOf X L t) (by omega)
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le hd0
  by_contra hlt
  rw [hd] at hlt
  have hρ : rho (n + 1) r d < -(r * (r + 2)) := by
    rw [rho_lt_iff]; push Not at hlt; linarith
  exact ((mainTheorem X h.1 L h.2.1 n h.2.2.1 h.2.2.2.1 h.2.2.2.2).1 t ht inferInstance).2
    r d hr hρ D hd hh

/-- **No g^r_d in the classical sense.** On every smooth C ∈ |L|, if ρ(g, r, d) < −r(r + 2)
with r ≥ 1, then EVERY divisor of degree d has h⁰ ≤ r: h⁰ ≥ r + 1 is excluded, not only
h⁰ = r + 1 as `NoLineBundle` literally says. (part 1 of `mainTheorem` at r' = h⁰(D) − 1, with
`rho_lt_mono`) -/
theorem no_grd_classical (h : Hyp X L n) (t : Γ(L, ⊤)) (ht : t ≠ 0)
    [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (r d : ℕ) (hr : 1 ≤ r) (hρ : rho (n + 1) r d < -(r * (r + 2)))
    (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hdeg : divDeg D = d) : h0 (curveOf X L t) D ≤ r := by
  by_contra hc
  push Not at hc
  obtain ⟨r', hr'⟩ : ∃ r' : ℕ, h0 (curveOf X L t) D = r' + 1 := ⟨h0 (curveOf X L t) D - 1, by omega⟩
  have hrr : r ≤ r' := by omega
  have hρ' := rho_lt_mono (n + 1) r r' d hrr (by push_cast; exact hρ)
  push_cast at hρ'
  exact ((mainTheorem X h.1 L h.2.1 n h.2.2.1 h.2.2.2.1 h.2.2.2.2).1 t ht inferInstance).2
    r' d (by omega) hρ' D hdeg hr'

/-- The same as a statement about the classical notion: under the hypothesis of part 1 there is
no divisor of degree d with h⁰ ≥ r + 1. -/
theorem no_grd_classical' (h : Hyp X L n) (t : Γ(L, ⊤)) (ht : t ≠ 0)
    [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (r d : ℕ) (hr : 1 ≤ r) (hρ : rho (n + 1) r d < -(r * (r + 2))) :
    ¬ ∃ D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ,
      divDeg D = d ∧ r + 1 ≤ h0 (curveOf X L t) D := by
  rintro ⟨D, hdeg, hh⟩
  have := no_grd_classical h t ht r d hr hρ D hdeg
  omega

/-- **Brill–Noether on the generic curve, classical form.** On the curve of
`exists_brill_noether_curve`, for r ≥ 1, d ≠ g − 1 and ρ(g, r, d) < 0, every divisor of degree d
has h⁰ ≤ r: h⁰ ≥ r + 1 is excluded, not only h⁰ = r + 1. (`mainTheoremFull`, `rho_neg_mono`) -/
theorem exists_brill_noether_curve_classical (h : Hyp X L n) :
    ∃ (t : Γ(L, ⊤)) (_ : t ≠ 0) (hc : IsSmoothProjectiveCurve (curveOf X L t)),
      haveI := hc.1; haveI := hc.2.1; haveI := hc.2.2.1; haveI := hc.2.2.2
      genus (curveOf X L t) = n + 1 ∧
      ∀ (r d : ℕ), 1 ≤ r → d ≠ n → rho (n + 1) r d < 0 →
      ∀ D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ,
        divDeg D = d → h0 (curveOf X L t) D ≤ r := by
  obtain ⟨t, ht, hs, hP⟩ := exists_brill_noether_curve h
  refine ⟨t, ht, hs.1, hs.2, fun r d hr hd hρ D hdeg => ?_⟩
  haveI := hs.1.1; haveI := hs.1.2.1; haveI := hs.1.2.2.1; haveI := hs.1.2.2.2
  change h0 (curveOf X L t) D ≤ r
  by_contra hc
  push Not at hc
  obtain ⟨r', hr'⟩ : ∃ r' : ℕ, h0 (curveOf X L t) D = r' + 1 :=
    ⟨h0 (curveOf X L t) D - 1, by omega⟩
  have hρ' := rho_neg_mono (n + 1) r r' d (by omega) (by push_cast; exact hρ)
  push_cast at hρ'
  exact hP r' d (by omega) hd hρ' D hdeg hr'

end Surface

end AbelianPetri.Sanity

#print axioms AbelianPetri.Sanity.exists_petri_curve_explicit
#print axioms AbelianPetri.Sanity.exists_curve_rho_nonneg
#print axioms AbelianPetri.Sanity.degree_bound_on_smooth_member
#print axioms AbelianPetri.Sanity.no_grd_classical
#print axioms AbelianPetri.Sanity.exists_brill_noether_curve_classical
#print axioms AbelianPetri.Sanity.h0_zero
#print axioms AbelianPetri.Sanity.surface_L_sq
