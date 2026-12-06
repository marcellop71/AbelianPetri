/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.HomLocus

/-!
# Petri in degree `g - 1` in every rank, from `hom(E, Q) = 1` very generically

`HomLocus.petri_of_homIsOne_veryGeneric` reduces the Petri property for pencils on the generic
curve of `|L|` to `hom(E_{C,A}, i_*(A^∨ ⊗ K_C)) = 1` for the base-point-free pencils `A` of
degree `n = g - 1` on the very generic curve. None of its ingredients is specific to pencils:
`mainTheorem` covers `d ≠ n` in every rank, base-point removal keeps `h⁰`, the Brill–Noether
pieces with tangents exist in every stratum `(r, d)` (`Sard.ExistsPiecesWithTangents`), and
`PencilChiZero.exists_not_extendsWithSections` (Lemma 1.10 with Proposizione 1.8) only needs
`h⁰(A) ≥ 2`. This file states and proves the rank-`r` reduction (statement S0 of the plan for
higher rank).

## Proved here

* `HomIsOneAtR X L n r t`: `homTwist = 1` for every base-point-free `A` with `h⁰(A) = r + 1`
  and `deg A = n` on `C_t`; for `r = 1` it is `PencilChiZero.HomIsOneAt` (`homIsOneAtR_one_iff`).
* `petriCondition_of_basePointFree_rank`: on a curve, Petri in rank `r` and degree `g - 1` from
  Petri in rank `r` and lower degrees and from the base-point-free `A` with `h⁰(A) = r + 1` of
  degree `g - 1` (base-point removal keeps `h⁰`, lowers the degree, and the degree `g - 1` case
  is then base-point free).
* `sardStepRank_veryGeneral_of`: the Sard step in the stratum `(r, n)` at a very general point,
  with the conclusion `SardConclusionRankAt`.
* `petri_rank_of_homIsOne_veryGeneric`: if `hom = 1` holds very generically in rank `r`, Petri in
  rank `r` holds in every degree on the generic curve.
* `petri_allRanks_of_homIsOne`: if it holds very generically in every rank `1 ≤ r ≤ n`, Petri
  holds in every rank and every degree on the generic curve. Ranks `r > n` are vacuous in degree
  `n` (`h⁰(A) ≤ deg A + 1`); the finitely many ranks `r ≤ n` are combined with
  `Generically.forall_finite`.
* `petri_of_homIsOne_veryGeneric_rankOne`: the case `r = 1` is
  `HomLocus.petri_of_homIsOne_veryGeneric`, same hypothesis, same conclusion (sanity check of
  the statements).

## Not proved here

* `hom(E, Q) = 1` itself in rank `r ≥ 2` (`HomIsOneAtR`) is a hypothesis: it is the content of
  the rest of the higher-rank plan (incidence, gonal datum, spectral count).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Zeta

namespace AbelianPetri.Rank

open InfBN DegreeGMinusOne PencilChiZero HomLocus

/-! ### On one curve -/

section Curve

variable {C : Scheme.{0}} (f : C ⟶ Spec (.of ℂ)) [IsProper f] [Smooth f] [IsCurve ℂ f]
  [IsLocallyNoetherian C]

/-- **Petri in rank `r` and degree `g - 1`** from Petri in rank `r` and lower degrees and Petri for
the base-point-free `A` with `h⁰(A) = r + 1` of degree `g - 1`: removing the base points of `A`
keeps `h⁰(A) = r + 1` and the Petri property descends (`petri_of_removal`); the residual
divisor has degree `< g - 1` or is base-point free of degree `g - 1`. -/
theorem petriCondition_of_basePointFree_rank (r : ℕ)
    (hlow : ∀ d : ℕ, (d : ℤ) < genus f - 1 → PetriCondition f r d)
    (hbpf : ∀ D K : ClosedPoint C →₀ ℤ, IsCanonicalDivisor f K → IsBasePointFree f D →
      h0 f D = r + 1 → divDeg D = ((genus f - 1 : ℕ) : ℤ) →
        Function.Injective (petriMap f D K)) :
    PetriCondition f r (genus f - 1) := by
  intro D K hK hdeg hh0
  obtain ⟨D', hle, hbpf', hh⟩ := basePointRemoval f D (by omega)
  refine petri_of_removal f hle hh (by omega) ?_
  have hd0 : 0 ≤ divDeg D' := Sanity.deg_nonneg_of_h0_pos f (by omega)
  have hd1 := divDeg_mono hle
  by_cases hlt : divDeg D' < genus f - 1
  · exact hlow (divDeg D').toNat (by omega) D' K hK (by omega) (by omega)
  · exact hbpf D' K hK hbpf' (by omega) (by omega)

end Curve

/-! ### The rank-`r` hom condition and the Sard step in the stratum `(r, n)` -/

section Defs

variable (X : Over (Spec (.of ℂ))) (L : X.left.Modules) (n : ℕ)

/-- **`hom(E_{C,A}, i_*(A^∨ ⊗ K_C)) = 1` for the base-point-free `A` with `h⁰(A) = r + 1` of
degree `n = g - 1` on `C_t`**: `PencilChiZero.HomIsOneAt` with `h⁰(D) = r + 1`. -/
def HomIsOneAtR (r : ℕ) (t : Γ(L, ⊤)) : Prop :=
  ∀ [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ),
    IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
    h0 (curveOf X L t) D = r + 1 → divDeg D = n →
    ∀ s, IsLMData L t D s → homTwist L t D K s = 1

/-- At `t`: `C_t` is smooth of genus `n + 1` and carries a base-point-free `A` with
`h⁰(A) = r + 1` of degree `n` whose Petri map is not injective and which extends with its sections
along every deformation of `C_t` inside `|L|` (`PencilChiZero.SardConclusionPencilAt` in the
stratum `(r, n)`). -/
def SardConclusionRankAt (r : ℕ) (t : Γ(L, ⊤)) : Prop :=
  IsSmoothCurveOfGenus X L t (n + 1) ∧
    ∃ (_ : IsProper (curveOf X L t)) (_ : Smooth (curveOf X L t)) (_ : IsCurve ℂ (curveOf X L t))
      (_ : IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme)
      (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ),
      IsCanonicalDivisor (curveOf X L t) K ∧ IsBasePointFree (curveOf X L t) D ∧
      h0 (curveOf X L t) D = r + 1 ∧ divDeg D = n ∧
      ¬ Function.Injective (petriMap (curveOf X L t) D K) ∧
      ∀ v : EmbeddedFirstOrder X L t, Sard.IsLinearDeformation v → ExtendsWithSections v D

variable {X L n}

/-- For `r = 1`, `HomIsOneAtR` is `PencilChiZero.HomIsOneAt`. -/
theorem homIsOneAtR_one_iff (t : Γ(L, ⊤)) : HomIsOneAtR X L n 1 t ↔ HomIsOneAt X L n t :=
  Iff.rfl

/-- For `r = 1`, `SardConclusionRankAt` is `PencilChiZero.SardConclusionPencilAt`. -/
theorem sardConclusionRankAt_one_iff (t : Γ(L, ⊤)) :
    SardConclusionRankAt X L n 1 t ↔ SardConclusionPencilAt X L n t :=
  Iff.rfl

end Defs

section Sard

variable {X : Over (Spec (.of ℂ))} {L : X.left.Modules} {n : ℕ}

/-- **The Sard step in the stratum `(r, n)` at a very general point**, from the Brill–Noether
piece with tangents of that stratum (`HomLocus.sardStepPencil_veryGeneral_of` with `(r, n)` in
place of `(1, n)`). If the curves failing with a base-point-free `A`, `h⁰(A) = r + 1`, of degree
`n` are Zariski dense in the open set `Q₀ ≠ 0`, then outside any countable family of
hypersurfaces `Qᵢ = 0` one of them has a failing `A` that extends with its sections along every
deformation inside `|L|`. -/
theorem sardStepRank_veryGeneral_of [hi : IsIntegral X.left] [hp : IsProper X.hom]
    (hA : Sard.LinearIsDirection X L n) (hP : Sard.ExistsPiecesWithTangents X L n)
    (r : ℕ) (hr : 1 ≤ r)
    (b : Fin n → Γ(L, ⊤)) (hb : IsCoordBasis X L b) (Q₀ : MvPolynomial (Fin n) ℂ)
    (hd : ∀ Q : MvPolynomial (Fin n) ℂ,
      (∀ c, MvPolynomial.eval c Q₀ ≠ 0 → Sard.FailsWith X L n r n (comb X L b c) →
        MvPolynomial.eval c Q = 0) → Q = 0)
    (Q : ℕ → MvPolynomial (Fin n) ℂ) (hQ : ∀ i, Q i ≠ 0) :
    ∃ c, MvPolynomial.eval c Q₀ ≠ 0 ∧ (∀ i, MvPolynomial.eval c (Q i) ≠ 0) ∧
      SardConclusionRankAt X L n r (comb X L b c) := by
  have hQ₀ : Q₀ ≠ 0 := by
    rintro rfl
    exact one_ne_zero (hd 1 fun c hc => absurd (map_zero _) hc)
  obtain ⟨F⟩ := hP b hb r n hr
  have := F.ft
  have := F.qc
  have hdense : Sard.PointsDense F.s F.p := fun Q' hQ' =>
    hd Q' fun c _ hf => hQ' c (F.cover c hf)
  obtain ⟨c, w, hc, hws, hwp, hl⟩ := sardLift_veryGeneral F.W F.s F.p F.hover hdense
    (fun i => Q₀ * Q i) fun i => mul_ne_zero hQ₀ (hQ i)
  obtain ⟨hs, i1, i2, i3, i4, D, K, hK, hD, -, ⟨hdeg, hh⟩, hni, hext⟩ := F.realize c w hws hwp
  refine ⟨c, fun h0 => hc 0 (by rw [map_mul, h0, zero_mul]),
    fun i h0 => hc i (by rw [map_mul, h0, mul_zero]),
    hs, i1, i2, i3, i4, D, K, hK, hD, hh, hdeg, hni, fun v hv => ?_⟩
  obtain ⟨u, hu⟩ := hA hi hp b hb c hs v hv
  obtain ⟨ξ', h1, h2⟩ := hl (Sard.dualPt c u) (by rw [Sard.dualClosedPoint_dualPt, hwp])
  exact hext u ⟨ξ', h1, h2⟩ v hu

end Sard

/-! ### The generic curve -/

section Capstone

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L] {n : ℕ}

/-- **Petri in rank `r`, every degree, on the generic curve of `|L|`, from `hom(E, Q) = 1` in
rank `r` on the very generic curve.** For `d ≠ n` this is `mainTheorem`. In degree `n`: if the
curves failing in the stratum `(r, n)` were Zariski dense, the Sard step
(`sardStepRank_veryGeneral_of`) would produce one outside the countably many hypersurfaces of
the hypothesis, where `hom = 1` and a failing Petri map give a deformation inside `|L|` (or a
translation, whose extension is automatic) along which `A` does not extend
(`exists_not_extendsWithSections`, which needs `h⁰(A) ≥ 2` only); so they are not dense, and
`petriCondition_of_basePointFree_rank` handles the base points. -/
theorem petri_rank_of_homIsOne_veryGeneric (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (r : ℕ) (hr : 1 ≤ r)
    (H : VeryGenerically X L n
      (fun t => IsSmoothCurveOfGenus X L t (n + 1) → HomIsOneAtR X L n r t)) :
    Generically X L n (fun t =>
      IsSmoothCurveOfGenus X L t (n + 1) ∧ ∀ d : ℕ, PetriCondition' (curveOf X L t) r d) := by
  have : IsProper X.hom := inferInstance
  have : IsIntegral X.left := inferInstance
  obtain ⟨b, Q, hb, hQ, hH⟩ := H
  obtain ⟨Q₀, hQ₀, hG⟩ := Generically.ofBasis (mainTheorem X hdim L hamp n hn hh0 hNS).2 hb
  have hb' : IsCoordBasis X L b := hb
  have hG' : ∀ c : Fin n → ℂ, MvPolynomial.eval c Q₀ ≠ 0 →
      IsSmoothCurveOfGenus X L (comb X L b c) (n + 1) ∧
        ∀ r d : ℕ, 1 ≤ r → d ≠ n → PetriCondition' (curveOf X L (comb X L b c)) r d := hG
  have hH' : ∀ c : Fin n → ℂ, (∀ i, MvPolynomial.eval c (Q i) ≠ 0) →
      IsSmoothCurveOfGenus X L (comb X L b c) (n + 1) → HomIsOneAtR X L n r (comb X L b c) := hH
  by_cases hd : ∀ Q : MvPolynomial (Fin n) ℂ,
      (∀ c, MvPolynomial.eval c Q₀ ≠ 0 → Sard.FailsWith X L n r n (comb X L b c) →
        MvPolynomial.eval c Q = 0) → Q = 0
  · exfalso
    obtain ⟨c, -, hcQ, hsm, i1, i2, i3, i4, D, K, hK, hD, hrD, hdeg, hni, hall⟩ :=
      sardStepRank_veryGeneral_of
        (Sard.linearIsDirection_of Sard.zeroSchemeClosedFibre Sard.sameZeroSchemeUnit)
        (openExistsPiecesWithTangents X hdim L hamp n hn hh0 hNS) r hr b hb' Q₀ hd Q hQ
    obtain ⟨_, s, hs⟩ := lmGeneration X L (comb X L b c) D hD
    have hom : homTwist L (comb X L b c) D K s = 1 := hH' c hcQ hsm D K hK hD hrD hdeg s hs
    obtain ⟨v, hV, hv⟩ := exists_not_extendsWithSections hdim hamp n hn hh0 hNS (comb X L b c)
      D K hK hD (by omega) s hs hom hni
    rcases hV with hV | hV
    · exact hv (hall v hV)
    · exact hv (Sard.trivialExtends_of (Sard.lineBundleH0 X L) Sard.trivialH0 _ v hV D)
  · push Not at hd
    obtain ⟨Q', hQv, hQ'⟩ := hd
    refine ⟨b, Q₀ * Q', hb'.1, hb'.2, mul_ne_zero hQ₀ hQ', fun c hc => ?_⟩
    rw [map_mul] at hc
    obtain ⟨hsm, hpet⟩ := hG' c (left_ne_zero_of_mul hc)
    change IsSmoothCurveOfGenus X L (comb X L b c) (n + 1) ∧
      ∀ d : ℕ, PetriCondition' (curveOf X L (comb X L b c)) r d
    refine ⟨hsm, fun d _ _ _ _ => ?_⟩
    have hg : genus (curveOf X L (comb X L b c)) = n + 1 := hsm.2
    by_cases hdn : d = n
    · have h := petriCondition_of_basePointFree_rank (curveOf X L (comb X L b c)) r
        (fun e he => hpet r e hr (by omega)) (fun D K hK hD hrD hdeg => by
          by_contra hni
          refine right_ne_zero_of_mul hc (hQv c (left_ne_zero_of_mul hc)
            ⟨hsm, ‹_›, ‹_›, ‹_›, ‹_›, D, K, hK, hD, hrD, ?_, hni⟩)
          rw [hdeg, hg, Nat.add_sub_cancel])
      rw [hg, Nat.add_sub_cancel] at h
      rw [hdn]
      exact h
    · exact hpet r d hr hdn

/-- **Petri in every rank and every degree on the generic curve of `|L|`, from `hom(E, Q) = 1`
very generically in every rank `1 ≤ r ≤ n`.** Ranks `r > n` are vacuous in degree `n`
(`h⁰(A) ≤ deg A + 1 = n + 1`) and covered by `mainTheorem` in the other degrees; the ranks
`1 ≤ r ≤ n` are `petri_rank_of_homIsOne_veryGeneric`, finitely many generic conditions
(`Generically.forall_finite`). -/
theorem petri_allRanks_of_homIsOne (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (H : ∀ r, 1 ≤ r → r ≤ n → VeryGenerically X L n (fun t =>
        IsSmoothCurveOfGenus X L t (n + 1) → HomIsOneAtR X L n r t)) :
    Generically X L n (fun t => IsSmoothCurveOfGenus X L t (n + 1) ∧
        ∀ r d : ℕ, 1 ≤ r → PetriCondition' (curveOf X L t) r d) := by
  have hmain := (mainTheorem X hdim L hamp n hn hh0 hNS).2
  have hall : Generically X L n (fun t => ∀ j : Fin n,
      IsSmoothCurveOfGenus X L t (n + 1) ∧
        ∀ d : ℕ, PetriCondition' (curveOf X L t) ((j : ℕ) + 1) d) :=
    Generically.forall_finite (Generically.true hmain) fun j =>
      petri_rank_of_homIsOne_veryGeneric hdim hamp hn hh0 hNS ((j : ℕ) + 1) (by omega)
        (H _ (by omega) (by omega))
  refine Generically.mono ?_ (Generically.and hmain hall)
  rintro t ⟨⟨hsm, hpet⟩, hj⟩
  refine ⟨hsm, fun r d hr => ?_⟩
  by_cases hdn : d = n
  · by_cases hrn : r ≤ n
    · obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
      exact (hj ⟨k, by omega⟩).2 d
    · intro D K _ hdeg hh
      exfalso
      have := Sanity.h0_le_deg_add_one (curveOf X L t) (D := D) (by omega)
      omega
  · exact hpet r d hr hdn

/-- **The case `r = 1` is `HomLocus.petri_of_homIsOne_veryGeneric`**: same hypothesis
(`HomIsOneAtR _ _ _ 1 = HomIsOneAt`, `homIsOneAtR_one_iff`), same conclusion. -/
theorem petri_of_homIsOne_veryGeneric_rankOne (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (H : VeryGenerically X L n
      (fun t => IsSmoothCurveOfGenus X L t (n + 1) → HomIsOneAt X L n t)) :
    Generically X L n (fun t =>
      IsSmoothCurveOfGenus X L t (n + 1) ∧ ∀ d : ℕ, PetriCondition' (curveOf X L t) 1 d) :=
  petri_rank_of_homIsOne_veryGeneric hdim hamp hn hh0 hNS 1 le_rfl H

end Capstone

end AbelianPetri.Rank
