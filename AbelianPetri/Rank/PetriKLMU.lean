/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Rank.CountHigh
import AbelianPetri.Rank.CountTwo
import AbelianPetri.Rank.GonalTwo
import AbelianPetri.Rank.A2Rank
import AbelianPetri.Rank.IncidenceRank
import AbelianPetri.Rank.PetriFromHom
import AbelianPetri.Rank.GoodEvalPoint

/-!
# Petri at degree `g - 1` in every rank, from (H_KLM) and (H_U)

Item W4b of the plan for the higher rank (`k = 2` plan, §4). Setting: `X` an abelian surface
over `ℂ` with `NS(X) = ℤ[L]`, `h⁰(L) = n ≥ 2`, `C_t ∈ |L|` smooth of genus `n + 1`.

## Proved here

* `goodEvalPointAll`: every Lazarsfeld–Mukai datum `s` of a base-point-free `D` of degree `n`
  with `h⁰(D) > 0` on a smooth `C_t` of genus `n + 1` has a good evaluation point
  (`GoodEvalPointAll X L n`): `goodEvalPoint_of_lmData` (`Rank/GoodEvalPoint.lean`), with the
  short exact sequence `0 → O^m → E → ω_C(-D) → 0` of `KernelsChiZero.exists_canonical_pencil`.
* `homIsOneAtR_of_noGonal`: at a smooth `t` of genus `n + 1`, if no second homomorphism has a
  gonal component of degree `k` for any `1 ≤ k ≤ r + 1` (`NoGonalSecondHomAt X L n r k t`),
  then `hom(E, Q) = 1` (`HomIsOneAtR X L n r t`). A `φ ∉ ℂ q` would give, through
  `exists_gonalComponent` (whose hypothesis `hA2` is
  `exists_A2_finite_lmE_rank_of_goodEvalPoint` with `goodEvalPointAll`), an integral component
  `Z₀` of its incidence that is `IsGonal k` for some `1 ≤ k ≤ r + 1` with two different
  `X`-coordinates.
* `VeryGenerically.ofBasis`, `VeryGenerically.and`: a very generic condition holds very
  generically in every coordinate basis; two of them hold together very generically.
* **`petri_degree_gMinusOne_allRanks_of_KLM_U`**, the final theorem of the plan: from
  `HypKLM` and `HypU` alone, Petri holds in every rank and every degree on the generic curve
  of `|L|`. The cases are `k = 1` (`noGonalOne`,
  unconditional), `k = 2` (`noGonalTwo_veryGeneric`, from `HypU₁`, i.e. `HypU.toHypU₁`),
  `3 ≤ k` (`noGonalHigh_veryGeneric`, from `HypKLM` and `HypU`); then
  `homIsOneAtR_of_noGonal` and `petri_allRanks_of_homIsOne`.

## Hypotheses, NOT proved here

* `HypKLM`, `HypU` (`Rank/Hypotheses.lean`): the two published results, named hypotheses.

No other hypothesis: the good evaluation points (`GoodEvalPointAll`) are proved here
(`goodEvalPointAll`), and the final theorem no longer takes them.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory TopologicalSpace
  Stacks.Zeta
open scoped CategoryTheory.MonObj

namespace AbelianPetri.Rank

open Stacks.AlgebraicGeometry.ReflexiveModules KLVanish PencilIncidenceFibres PencilChiZero
  DegreeGMinusOne

attribute [local instance] AlgebraicGeometry.modulesLinear

/-! ### Very generic conditions in any basis -/

section VeryGeneric

variable {X : Over (Spec (.of ℂ))} {L : X.left.Modules} {n : ℕ}

/-- **Basis independence of `VeryGenerically`**: a very generic condition holds outside countably
many hypersurfaces in the coordinates of any coordinate basis `b'`. -/
theorem VeryGenerically.ofBasis {P : Γ(L, ⊤) → Prop} (h : VeryGenerically X L n P)
    {b' : Fin n → Γ(L, ⊤)} (hb' : GenericAlg.IsCoordBasis b') :
    ∃ Q' : ℕ → MvPolynomial (Fin n) ℂ, (∀ k, Q' k ≠ 0) ∧
      ∀ c, (∀ k, MvPolynomial.eval c (Q' k) ≠ 0) → P (GenericAlg.comb b' c) := by
  obtain ⟨b, Q, hb, hQ, hP⟩ := h
  let T := GenericAlg.transition hb b'
  have hTinj : Function.Injective T := by
    intro c d hcd
    apply GenericAlg.comb_injective hb'
    rw [← GenericAlg.comb_transition hb b' c, ← GenericAlg.comb_transition hb b' d]
    exact congrArg (GenericAlg.comb b) hcd
  have hTsurj : Function.Surjective T := LinearMap.surjective_of_injective hTinj
  choose Q' hQ' using fun k => GenericAlg.exists_poly_comp T (Q k)
  refine ⟨Q', fun k h0 => ?_, fun c hc => ?_⟩
  · apply hQ k
    apply MvPolynomial.funext
    intro x
    obtain ⟨c, rfl⟩ := hTsurj x
    rw [← hQ', h0]
    simp
  · have := hP (T c) fun k => by rw [← hQ']; exact hc k
    rwa [GenericAlg.comb_transition] at this

/-- **Conjunction of two very generic conditions.** -/
theorem VeryGenerically.and {P P' : Γ(L, ⊤) → Prop} (h : VeryGenerically X L n P)
    (h' : VeryGenerically X L n P') : VeryGenerically X L n (fun t => P t ∧ P' t) := by
  obtain ⟨b, Q, hb, hQ, hP⟩ := h
  obtain ⟨Q', hQ', hP'⟩ := VeryGenerically.ofBasis h' hb
  obtain ⟨b₁, R, hb₁, hR, hall⟩ := veryGenerically_forall X L b hb
    (fun i : Bool => if i then P else P') fun i => by
      cases i
      · exact ⟨Q', hQ', fun c hc => by simpa using hP' c hc⟩
      · exact ⟨Q, hQ, fun c hc => by simpa using hP c hc⟩
  exact ⟨b₁, R, hb₁, hR, fun c hc => ⟨by simpa using hall c hc true,
    by simpa using hall c hc false⟩⟩

/-- **Monotonicity of `VeryGenerically`.** -/
theorem VeryGenerically.mono {P P' : Γ(L, ⊤) → Prop} (hPP' : ∀ t, P t → P' t)
    (h : VeryGenerically X L n P) : VeryGenerically X L n P' := by
  obtain ⟨b, Q, hb, hQ, hP⟩ := h
  exact ⟨b, Q, hb, hQ, fun c hc => hPP' _ (hP c hc)⟩

end VeryGeneric

/-! ### `hom(E, Q) = 1` from the absence of gonal components -/

section Hom

variable (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ)

/-- **Good evaluation points everywhere it is needed**: every Lazarsfeld–Mukai datum `s` of a
base-point-free `D` of degree `n` with `h⁰(D) > 0` on a smooth `C_t` of genus `n + 1` has a
good evaluation point (`GoodEvalPoint`, `Rank/A2Rank.lean`). The hypothesis of
`exists_A2_finite_lmE_rank_of_goodEvalPoint`, quantified over its setting. -/
def GoodEvalPointAll : Prop :=
  ∀ (t : Γ(L, ⊤)), IsSmoothCurveOfGenus X L t (n + 1) →
  ∀ [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ),
    IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
    0 < h0 (curveOf X L t) D → divDeg D = n →
    ∀ (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections), IsLMData L t D s →
      GoodEvalPoint t s

variable {X L n}

/-- **Good evaluation points exist everywhere they are needed**: `GoodEvalPointAll X L n`, from
`goodEvalPoint_of_lmData` with the short exact sequence of
`KernelsChiZero.exists_canonical_pencil`. -/
theorem goodEvalPointAll (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) :
    GoodEvalPointAll X L n := by
  intro t ht _ _ _ _ D K hKc hD hpos hdeg s hs
  obtain ⟨m, j, q, w, hS, -⟩ :=
    KernelsChiZero.exists_canonical_pencil hdim hamp n hn hh0 hNS t D K hKc s hD hs
  exact goodEvalPoint_of_lmData hdim hamp n hn hh0 hNS t D K hKc s hD hs hpos j q w hS hdeg
    ht

/-- **`hom(E, Q) = 1` when no second homomorphism has a gonal component.** At a smooth `t` of
genus `n + 1`: if `NoGonalSecondHomAt X L n r k t` for every `1 ≤ k ≤ r + 1`, then
`HomIsOneAtR X L n r t`. A `φ ∉ ℂ q` would have, by `exists_gonalComponent` (with `hA2` from
`exists_A2_finite_lmE_rank_of_goodEvalPoint` and `goodEvalPointAll`), an integral component of
its incidence that is `IsGonal k` for some `1 ≤ k ≤ r + 1` and has two different `X`-coordinates. -/
theorem homIsOneAtR_of_noGonal (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (r : ℕ) (t : Γ(L, ⊤))
    (ht : IsSmoothCurveOfGenus X L t (n + 1))
    (hno : ∀ k, 1 ≤ k → k ≤ r + 1 → NoGonalSecondHomAt X L n r k t) :
    HomIsOneAtR X L n r t := by
  intro _ _ _ _ D K hKc hD hr hdeg s hs
  obtain ⟨m, j, q, w, hS, hq, -⟩ :=
    KernelsChiZero.exists_canonical_pencil hdim hamp n hn hh0 hNS t D K hKc s hD hs
  have hall : ∀ φ : lmE _ s ⟶ pushedLineBundle L t (K - D), ∃ c : ℂ, c • q = φ := by
    intro φ
    by_contra hc
    have hφ : ∀ c : ℂ, φ ≠ c • q := fun c h => hc ⟨c, h.symm⟩
    have hA2 := exists_A2_finite_lmE_rank_of_goodEvalPoint hdim hamp n hn hh0 hNS t D K hKc s
      hD hs (by omega) j q w hS φ hq hφ hdeg ht
      (goodEvalPointAll hdim hamp hn hh0 hNS t ht D K hKc hD (by omega) hdeg s hs)
    obtain ⟨Z, -, hZ, Z₀, _, k, hZ₀, hk1, hkr, hgon, hne, -⟩ :=
      exists_gonalComponent hdim hamp n hn hh0 hNS t ht D K hKc hD r hr hdeg s hs j q w hS hq
        φ hφ hA2
    exact hno k hk1 hkr D K hKc hD hr hdeg s hs j q w hS hq φ hφ Z hZ Z₀ hZ₀ ⟨hgon, hne⟩
  rw [homTwist_eq_finrank_hom hdim t D K s hs, KernelsPicZero.finrank_hom_linearOverBase]
  exact (finrank_eq_one_iff_of_nonzero' q hq).2 hall

end Hom

/-! ### The final theorem -/

section Final

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L] {n : ℕ}

/-- **Petri at degree `g - 1` in every rank and every degree on the generic curve of `|L|`,
from two named hypotheses**: (H_KLM) the zero-sum `k`-gonal dual curves with poles over the
origin move in dimension `≤ 2k - 4` for `3 ≤ k` (KLM Thm 5.3 as applied in the paper), and
(H_U) the sheaves on a fixed dual curve with `s` generators at the origin have codimension
`≥ 2s - 3` (Lemma `lem:U`, weakened), both in transcendence-degree form on the side of `X`.
The case `k = 2` uses (H_U) only, at codimension `1` (`noGonalTwo_veryGeneric` with
`HypU.toHypU₁`). The finiteness of `A₂` comes from the good evaluation points, proved
(`goodEvalPointAll`).

Consistency at `r = 1`: there `k ≤ r + 1 = 2`, so `HypKLM` and the count of
`noGonalHigh_veryGeneric` are not used in rank `1` (only `k = 1`, unconditional, and `k = 2`,
from `HypU₁`); the pencil case is then `homIsOneAtR_one_iff` with
`HomLocus.petri_of_homIsOne_veryGeneric`, as in `petri_of_homIsOne_veryGeneric_rankOne`. -/
theorem petri_degree_gMinusOne_allRanks_of_KLM_U
    (hdim : topologicalKrullDim X.left = 2) (hamp : Scheme.Modules.IsAmple X.left L)
    (hn : 2 ≤ n) (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (hKLM : HypKLM X L n) (hU : HypU X L n) :
    Generically X L n (fun t => IsSmoothCurveOfGenus X L t (n + 1) ∧
      ∀ r d : ℕ, 1 ≤ r → PetriCondition' (curveOf X L t) r d) := by
  refine Rank.petri_allRanks_of_homIsOne hdim hamp hn hh0 hNS fun r hr _ => ?_
  refine VeryGenerically.mono ?_ (VeryGenerically.and
    (noGonalHigh_veryGeneric hdim hamp hn hh0 hNS hKLM hU r hr)
    (noGonalTwo_veryGeneric hdim hamp hn hh0 hNS hU.toHypU₁ r hr))
  rintro t ⟨hhigh, htwo⟩ ht
  refine homIsOneAtR_of_noGonal hdim hamp hn hh0 hNS r t ht fun k hk1 hkr => ?_
  rcases (by omega : k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | hk
  · exact noGonalOne X L hdim hamp n hn hh0 hNS r t
  · exact htwo ht
  · exact hhigh ht k hk

end Final

end AbelianPetri.Rank
