/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Rank.RankTwoKernel
import AbelianPetri.Rank.HomToPetri
import AbelianPetri.Petri.MainProof
import AbelianPetri.Pareschi.R2

/-!
# No second homomorphism of tensor rank two on the generic curve (W3b)

Let `C = C_t` be a smooth curve of `|L|` on an abelian surface, of genus `n + 1`, `D` a divisor
of degree `n = g - 1`, `s` the data of the Costruzione (`IsLMData`), and
`0 → 𝒪_X^m → E → i_* 𝒪_C(K - D) → 0` the canonical sequence through `jCan`, with quotient `q`.
For `φ : E → i_* 𝒪_C(K - D)` the sections `bᵢ ∈ L(K - D)` of `jCan ≫ φ` span a space of
dimension `ρ = rhoV (jCan _ s) φ` (`Rank/HomToPetri.lean`). This file shows that on the generic
curve of `|L|`, every `φ` that is not a multiple of `q` has `ρ ≥ 3`. No hypothesis is left.

## The argument

`ρ ≥ 2` is `two_le_rhoV`; the independence of the `sᵢ` in `L(D)` it needs comes from
`IsLMData` (`H⁰(E^∨) = 0`, `R2.linearIndependent_of_hi_lmDual_eq_zero`, carried to the curve by
`R2.linearIndependent_aSec` and to `L(D)` by the frame isomorphism `HomToPetri.toRR`). If
`ρ = 2`, take a basis `β₀, β₁` of `span(bᵢ)` and write `bᵢ = Σₖ cᵢₖ βₖ`. With
`aₖ = Σᵢ cᵢₖ sᵢ ∈ L(D)` the relation `Σ sᵢ bᵢ = 0` (`sum_mul_vPart_eq_zero`) becomes
`a₀ β₀ + a₁ β₁ = 0`. The `aₖ` are independent: if `Σₖ λₖ aₖ = 0` then `Σₖ λₖ cᵢₖ = 0` for every
`i` (independence of the `sᵢ`), so the functional `Σₖ λₖ βₖ^*` vanishes on every `bᵢ`, hence on
their span, hence `λₖ = 0`. This contradicts `noRankTwoKernel_of_petri`, whose hypotheses on the
generic curve are Petri in every rank below degree `n` (`mainTheorem`, part 2) and
`NoThetaPencil` (`claimT`).

## Proved here

* `exists_rankTwo_regroup`: the regrouping above, for any bilinear map.
* `linearIndependent_secRR_of_isLMData`: `IsLMData` makes the `sᵢ` independent in `L(D)`.
* `rhoV_ne_two`: on a curve with Petri in every rank in degrees `< n` and `NoThetaPencil`,
  `ρ ≠ 2` for the canonical sequence, `deg D = n`, `K` canonical (any `φ`).
* `three_le_rhoV`: the same hypotheses, `φ ∉ ℂ q`: `ρ ≥ 3`.
* `rhoV_ge_three_generic`: on the generic curve of `|L|`, under the hypotheses of
  `MainTheorem`, `ρ ≥ 3` for every `φ ∉ ℂ q` in degree `g - 1`.

## Not proved here

* Nothing about `ρ ≥ 3`: such `φ` are not excluded, and the relation of `ρ` with the degree `k`
  of the gonal components (`ρ ≥ k`, plan-k2 §1.4) is not formalized.
* The corollary for pencils (`r = 1`: `ρ ≤ h⁰(D) = 2`, so every `φ` is a multiple of `q`) is not
  stated here; through `claimT` it would be circular, `claimT` itself using the pencil case.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Stacks.Zeta

namespace AbelianPetri.Rank

open HomToPetri

/-- **Regrouping a relation of rank two** (linear algebra). For a bilinear `μ`, independent
`xᵢ` and `bᵢ` spanning a plane, there are independent `a₀, a₁` (combinations of the `xᵢ`) and
independent `β₀, β₁` (a basis of the plane) with `μ a₀ β₀ + μ a₁ β₁ = Σ μ xᵢ bᵢ`. -/
theorem exists_rankTwo_regroup {K A B W : Type*} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [AddCommGroup W] [Module K W] (μ : A →ₗ[K] B →ₗ[K] W)
    {m : ℕ} {x : Fin m → A} {b : Fin m → B} (hx : LinearIndependent K x)
    (hb : Module.finrank K (Submodule.span K (Set.range b)) = 2) :
    ∃ (a : Fin 2 → A) (β : Fin 2 → B), LinearIndependent K a ∧ LinearIndependent K β ∧
      μ (a 0) (β 0) + μ (a 1) (β 1) = ∑ i, μ (x i) (b i) := by
  let V := Submodule.span K (Set.range b)
  have hfin : Module.Finite K V := Module.Finite.span_of_finite K (Set.finite_range _)
  let β' : Module.Basis (Fin 2) K V := Module.finBasisOfFinrankEq K V hb
  let v : Fin m → V := fun i => ⟨b i, Submodule.subset_span (Set.mem_range_self i)⟩
  let c : Fin m → Fin 2 → K := fun i k => β'.repr (v i) k
  have hbc : ∀ i, b i = ∑ k, c i k • (β' k : B) := by
    intro i
    have := congrArg (fun y : V => (y : B)) (β'.sum_repr (v i))
    simp only [Submodule.coe_sum, Submodule.coe_smul] at this
    exact this.symm
  refine ⟨fun k => ∑ i, c i k • x i, fun k => (β' k : B), ?_,
    β'.linearIndependent.map' V.subtype (Submodule.ker_subtype _), ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro l hl
    have hμ : ∀ i, ∑ k, l k * c i k = 0 := by
      have e : ∑ k, l k • ∑ i, c i k • x i = ∑ i, (∑ k, l k * c i k) • x i := by
        simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
        exact Finset.sum_comm
      rw [e] at hl
      exact fun i => (Fintype.linearIndependent_iff.1 hx) _ hl i
    obtain ⟨f, hfd⟩ : ∃ f : V →ₗ[K] K, f = ∑ k, l k • β'.coord k := ⟨_, rfl⟩
    have hf : ∀ i, f (v i) = 0 := fun i => by
      simpa [hfd, c, mul_comm] using hμ i
    have hf0 : ∀ y (hy : y ∈ V), f ⟨y, hy⟩ = 0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨i, rfl⟩ := hz
        exact hf i
      | zero => exact map_zero f
      | add y z hy hz ihy ihz =>
        have e : (⟨y + z, add_mem hy hz⟩ : V) = ⟨y, hy⟩ + ⟨z, hz⟩ := rfl
        rw [e, map_add, ihy, ihz, add_zero]
      | smul r y hy ih =>
        have e : (⟨r • y, Submodule.smul_mem _ r hy⟩ : V) = r • ⟨y, hy⟩ := rfl
        rw [e, map_smul, ih, smul_zero]
    intro k
    have := hf0 _ (β' k).2
    fin_cases k <;> simpa [hfd, Finsupp.single_apply] using this
  · rw [← Fin.sum_univ_two (fun k => μ (∑ i, c i k • x i) (β' k : B))]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hbc i, map_sum]
    simp only [map_smul]

section Curve

variable {X : Over (Spec (.of ℂ))} {L : X.left.Modules} {t : Γ(L, ⊤)}
  [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]

/-- **The `sᵢ` of the Costruzione are independent in `L(D)`**: `H⁰(E^∨) = 0` (`IsLMData`). -/
theorem linearIndependent_secRR_of_isLMData [IsProper X.hom]
    {D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ}
    {s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections}
    (hs : IsLMData L t D s) :
    letI := ffAlg (curveOf X L t)
    LinearIndependent ℂ fun i => secRR L t D (s i) := by
  let := ffAlg (curveOf X L t)
  let : AddCommGroup
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.functionField :=
    Ring.toAddCommGroup
  have := R2.nontrivial_gammaTop_X L t
  have h := R2.linearIndependent_aSec L t D s
    (R2.linearIndependent_of_hi_lmDual_eq_zero _ s hs.2)
  have e : (fun i => secRR L t D (s i)) =
      (toRR (curveOf X L t) D) ∘ fun j => R2.topVal (curveOf X L t) (R2.aSec L t D s j) := by
    funext j
    change toRR (curveOf X L t) D ((s j).val (op ⊤)) = toRR (curveOf X L t) D
      ((R2.aSec L t D s j).val (op ⊤))
    rw [R2.aSec_val]
  rw [e]
  exact h.map' (toRR (curveOf X L t) D).toLinearMap (toRR (curveOf X L t) D).ker

/-- **`ρ ≠ 2`** for the canonical sequence, on a curve of genus `n + 1` with Petri in every rank
in degrees `< n` and `NoThetaPencil`, for `deg D = n` and `K` canonical. -/
theorem rhoV_ne_two [IsIntegral X.left] [IsLocallyNoetherian X.left]
    [Stacks.Ample.IsInvertibleModule X.left L] (ht : t ≠ 0) {n : ℕ}
    (hg : genus (curveOf X L t) = n + 1)
    (hP : ∀ r d : ℕ, 1 ≤ r → d < n → PetriCondition (curveOf X L t) r d)
    (hT : NoThetaPencil (curveOf X L t))
    {D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ}
    (hK : IsCanonicalDivisor (curveOf X L t) K) (hdeg : divDeg D = n)
    {m : ℕ} (s : Fin m → (pushedLineBundle L t D).sections)
    (hind : letI := ffAlg (curveOf X L t); LinearIndependent ℂ fun i => secRR L t D (s i))
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) :
    rhoV (D := D) (jCan _ s) φ ≠ 2 := by
  let := ffAlg (curveOf X L t)
  let : AddCommGroup
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.functionField :=
    Ring.toAddCommGroup
  intro h2
  obtain ⟨a, β, ha, hβ, hrel⟩ := exists_rankTwo_regroup
    ((LinearMap.mul ℂ _).compl₁₂ (rrSpace (curveOf X L t) D).subtype
      (rrSpace (curveOf X L t) (K - D)).subtype) hind h2
  exact noRankTwoKernel_of_petri (curveOf X L t) hK hg hdeg hP hT a β ha hβ
    (hrel.trans (sum_mul_vPart_eq_zero ht s φ))

attribute [local instance] AlgebraicGeometry.modulesLinear in
/-- **`ρ ≥ 3`** for every `φ ∉ ℂ q`, on a curve of genus `n + 1` with Petri in every rank in
degrees `< n` and `NoThetaPencil`, in degree `n = g - 1`, for the canonical sequence. -/
theorem three_le_rhoV [GrpObj X] [IsAbelianVariety ℂ X] [IsLocallyNoetherian X.left]
    [Stacks.Ample.IsInvertibleModule X.left L] (ht : t ≠ 0) {n : ℕ}
    (hg : genus (curveOf X L t) = n + 1)
    (hP : ∀ r d : ℕ, 1 ≤ r → d < n → PetriCondition (curveOf X L t) r d)
    (hT : NoThetaPencil (curveOf X L t))
    {D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ}
    (hK : IsCanonicalDivisor (curveOf X L t) K) (hdeg : divDeg D = n)
    {m : ℕ} (s : Fin m → (pushedLineBundle L t D).sections)
    (hind : letI := ffAlg (curveOf X L t); LinearIndependent ℂ fun i => secRR L t D (s i))
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : jCan _ s ≫ q = 0)
    (hS : (ShortComplex.mk (jCan _ s) q w).ShortExact)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hφ : ∀ c : ℂ, φ ≠ c • q) :
    3 ≤ rhoV (D := D) (jCan _ s) φ := by
  have h2 := two_le_rhoV ht s hind q w hS φ hφ
  have hne := rhoV_ne_two ht hg hP hT hK hdeg s hind φ
  omega

end Curve

attribute [local instance] AlgebraicGeometry.modulesLinear in
/-- **On the generic curve of `|L|`, every second homomorphism has `ρ ≥ 3`** (unconditional).
Under the hypotheses of `MainTheorem`: for `D` of degree `n = g - 1`, `K` canonical, `s` the
data of the Costruzione and `0 → 𝒪_X^h → E → i_* 𝒪_C(K - D) → 0` the canonical sequence through
`jCan` with quotient `q`, every `φ : E → i_* 𝒪_C(K - D)` that is not a multiple of `q` has
`ρ = rhoV (jCan _ s) φ ≥ 3`. -/
theorem rhoV_ge_three_generic (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]
    (hdim : topologicalKrullDim X.left = 2)
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
    (hamp : Scheme.Modules.IsAmple X.left L)
    (n : ℕ) (hn : 2 ≤ n) (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
      c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
        (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
        Faltings.picZero ℂ X) :
    Generically X L n (fun t =>
      IsSmoothCurveOfGenus X L t (n + 1) →
      ∀ [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
        [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
        (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ),
        IsCanonicalDivisor (curveOf X L t) K → divDeg D = n →
      ∀ (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections),
        IsLMData L t D s →
      ∀ (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : jCan _ s ≫ q = 0),
        (ShortComplex.mk (jCan _ s) q w).ShortExact →
      ∀ φ : lmE _ s ⟶ pushedLineBundle L t (K - D), (∀ c : ℂ, φ ≠ c • q) →
        3 ≤ rhoV (D := D) (jCan _ s) φ) := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  refine Generically.mono ?_ (Generically.and (mainTheorem X hdim L hamp n hn hh0 hNS).2
    (claimT X hdim L hamp n hn hh0 hNS))
  rintro t ⟨⟨-, hpet⟩, hT⟩ hsm _ _ _ _ D K hK hdeg s hs q w hS φ hφ
  have ht := ne_zero_of_isCurve X L hdim t
  have hP : ∀ r d : ℕ, 1 ≤ r → d < n → PetriCondition (curveOf X L t) r d := by
    intro r d hr hd
    exact hpet r d hr (by omega)
  have hT' : NoThetaPencil (curveOf X L t) := by
    exact hT hsm
  exact three_le_rhoV ht hsm.2 hP hT' hK hdeg s (linearIndependent_secRR_of_isLMData hs) q w hS
    φ hφ

end AbelianPetri.Rank
