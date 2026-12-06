/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Rank.GonalComponent
import AbelianPetri.Rank.CountField
import AbelianPetri.Rigidity.AssemblyCount
import AbelianPetri.Petri.MainProof

/-!
# No gonal second homomorphism of degree `k ≥ 3`, from (H_KLM) and (H_U)

Item W3c of the plan for the case `k = 2` in every rank and the rest under (H_KLM), (H_U).
Setting: `X` an abelian surface over `ℂ` with `NS(X) = ℤ[L]`, `h⁰(L) = n ≥ 2`, `C_t ∈ |L|`
smooth of genus `n + 1`, `A = 𝒪(D)` base-point-free of degree `n` with `h⁰(A) = r + 1`.

## Proved here

* `mem_closure_dualCurve_of_isGonal`: an integral `Z₀` inside the incidence
  `Z = {(a, l) : Hom(P_a, ker(φ - l q)) ≠ 0}` of a second homomorphism that is `IsGonal k` has its
  generic point `genPt X Z₀` in the closure of the dual curve. Off finitely many `l` the fibre of
  `Z₀` carries classes, none of them `0` (`IsGonal.degree`), and a point of `Z` with
  `φ_L(a) ≠ 0` lies on the dual curve (`fst_image_inZ_eq_curve`); then
  `genPt_mem_closure`. So the premise of `HypKLM` / `HypU` on the dual curve is **derived** for
  every component quantified over in `NoGonalSecondHomAt`; the predicate is not strengthened.
* `IsGonal.le_succ_of_inZ`: such a `Z₀` has `k ≤ r + 1` (`classes_inZ_fibre`).
* **`noGonalHigh_veryGeneric_forall`**: outside countably many hypersurfaces of `|L|`, in one
  coordinate basis, `NoGonalSecondHomAt X L n r k t` holds for every `r ≥ 1` and every `k ≥ 3` at
  once, on every smooth `C_t` of genus `n + 1`. The proof: the basis `b` and the polynomial
  `Q₀` of `mainTheorem` (part 2: smooth of genus `n + 1`, Petri in every degree `≠ n`); one
  `GaloisData G` for `b` with a model over a countable field `k₁`
  (`PointDefinable.exists_galoisData_hasModel_ge`); countably many hypersurfaces outside which
  the `n - 1` ratios of `c` are algebraically independent over `k₁`
  (`Spectral.exists_nonvanishing_ratios_independent`). At such a `c` and a gonal component `Z₀`
  of degree `k ≥ 3`: `HypKLM` gives `2k - 4` numbers `y` over which `genPt X Z₀` is defined up
  to finite ambiguity; `genPt X Z₀` is not a closed point (two different `X`-coordinates,
  `Rigidity.isNonRationalPoint_genPt`); `HypU` with the same `y` gives `n - 2r` more numbers
  over which all ratios are algebraic; `2r ≤ n` holds by Petri in degree `n - 1`
  (`two_mul_le_of_petri`, from `mainTheorem` since `n - 1 ≠ n`), and `k ≤ r + 1`; so
  `(2k - 4) + (n - 2r) + 2 ≤ n` and `false_of_count` closes.
* **`noGonalHigh_veryGeneric`**: the per-`r` form asked by the plan (row W3c).

The generic condition "Petri in degree `n - 1`" is **derived** (from `mainTheorem`, folded into
the countable family of hypersurfaces), not added to the predicate.

## Not proved here

* (H_KLM) and (H_U) themselves (named hypotheses, `Rank/Hypotheses.lean`).
* The cases `k = 1` and `k = 2` (W3a, W4a), and the existence of a gonal component for a
  `φ ∉ ℂ q` (`exists_gonalComponent`, which needs the finiteness of A₂).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory TopologicalSpace
open scoped CategoryTheory.MonObj

namespace AbelianPetri.Rank

open PencilFamily PencilIncidence DegreeGMinusOne IncidenceScheme IncidenceAction
  PencilIncidenceFibres Stacks.Zeta KLVanish

attribute [local instance] AlgebraicGeometry.modulesLinear

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L]

section Component

variable (hdim : topologicalKrullDim X.left = 2) (hamp : Scheme.Modules.IsAmple X.left L)
  {n : ℕ} (hn : 2 ≤ n) (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
  (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
    c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
      (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
      Faltings.picZero ℂ X)
  (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
  (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
  (hKc : IsCanonicalDivisor (curveOf X L t) K) (hD : IsBasePointFree (curveOf X L t) D)
  (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections) (hs : IsLMData L t D s)
  {m : ℕ} (j : trivialSheaf X.left m ⟶ lmE _ s)
  (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
  (hS : (ShortComplex.mk j q w).ShortExact) (φ : lmE _ s ⟶ pushedLineBundle L t (K - D))
  (Z : Set (fam X)) (hZ : ∀ a l, PtIn X Z a l ↔ InZ L φ q a l)
  (Z₀ : Closeds (fam X)) [IsIntegral (redSub Z₀)] (hZ₀Z : (Z₀ : Set (fam X)) ⊆ Z)

include hdim hamp hn hh0 hNS hKc hD hs hS hZ hZ₀Z in
/-- **A gonal component of the incidence meets the dual curve generically.** An integral
`Z₀ ⊆ Z` with `IsGonal k` has its generic point over the closure of the dual curve: off finitely
many `l` its fibre has classes, none `0`, and a point `(a, l) ∈ Z` with `φ_L(a) ≠ 0` has `a` on
the dual curve. -/
theorem mem_closure_dualCurve_of_isGonal {k : ℕ} (hgon : IsGonal X L k Z₀) :
    Rigidity.genPt X Z₀ ∈ closure (KLVanish.pointOf X '' dualCurve X L t D K) := by
  have : LocallyOfFiniteType X.hom := inferInstance
  have : CompactSpace X.left := inferInstance
  refine genPt_mem_closure Z₀ hgon.fibre_finite _ ?_
  have hbad := Filter.eventually_cofinite.1 hgon.degree
  refine (hgon.dominant.sdiff hbad).mono ?_
  rintro l ⟨⟨a, ha⟩, hl⟩
  have hl' : (0 : Stacks.Picard.ofScheme X.left) ∉ fibreClasses X L Z₀ l := (not_not.1 hl).2
  have hφa : KL.phi X L a ≠ 0 := fun h0 => hl' ⟨a, ha, h0⟩
  refine ⟨a, ?_, ha⟩
  exact (fst_image_inZ_eq_curve hdim hamp n hn hh0 hNS t D K hKc s hD hs j q w hS φ).subset
    ⟨(a, l), ⟨hφa, (hZ a l).1 (hZ₀Z ha)⟩, rfl⟩

omit [IsIntegral (redSub Z₀)] in
include hdim hamp hn hh0 hNS hKc hD hs hZ hZ₀Z in
/-- **`k ≤ r + 1`** for a gonal component of the incidence of `φ ∉ ℂ q` with `h⁰(D) = r + 1`
(`classes_inZ_fibre`). -/
theorem IsGonal.le_succ_of_inZ (hφ : ∀ c : ℂ, φ ≠ c • q) {r k : ℕ}
    (hr : h0 (curveOf X L t) D = r + 1) (hgon : IsGonal X L k Z₀) : k ≤ r + 1 :=
  hgon.k_le fun l => by
    obtain ⟨hfinC, hcard⟩ := classes_inZ_fibre hdim hamp n hn hh0 hNS t D K hKc s hD hs q φ hφ l
    refine ⟨hfinC.toFinset, ?_, fun a ha => hfinC.mem_toFinset.2 ⟨a, (hZ a l).1 (hZ₀Z ha), rfl⟩⟩
    rw [← Set.ncard_eq_toFinset_card _ hfinC, ← hr]
    exact hcard

end Component

section Count

/-- **No gonal second homomorphism of degree `k ≥ 3`, in every rank at once, very generically,
from (H_KLM) and (H_U).** In the coordinate basis of `mainTheorem`, outside countably many
hypersurfaces: on every smooth `C_t` of genus `n + 1`, for every `r ≥ 1` and `k ≥ 3`, no
base-point-free `g^r_n` has a second homomorphism with an integral gonal component of degree `k`
in its incidence. `HypKLM` (`2k - 4` numbers) and `HypU` (`n - 2r` more) would make the `n - 1`
independent ratios of `c` algebraic over `2k - 4 + n - 2r ≤ n - 2` numbers (`k ≤ r + 1`,
`2r ≤ n` by Petri in degree `n - 1`). -/
theorem noGonalHigh_veryGeneric_forall (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) {n : ℕ} (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (hKLM : HypKLM X L n) (hU : HypU X L n) :
    VeryGenerically X L n (fun t => IsSmoothCurveOfGenus X L t (n + 1) →
      ∀ r k : ℕ, 1 ≤ r → 3 ≤ k → NoGonalSecondHomAt X L n r k t) := by
  have : LocallyOfFiniteType X.hom := inferInstance
  have : QuasiCompact X.hom := inferInstance
  obtain ⟨b, Q₀, hb1, hb2, hQ₀, hP⟩ := (mainTheorem X hdim L hamp n hn hh0 hNS).2
  have hb : GenericAlg.IsCoordBasis b := ⟨hb1, hb2⟩
  have hk₁ : Countable (⊥ : Subfield ℂ) := by
    rw [← Subfield.closure_empty, ← Cardinal.mk_le_aleph0_iff]
    exact (Subfield.cardinalMk_closure_le_max _).trans (max_le (by simp) le_rfl)
  obtain ⟨G, hG, hcount, -, -⟩ := PointDefinable.exists_galoisData_hasModel_ge X L b ⊥
  have : Countable G.k₁ := hcount
  obtain ⟨Qr, hQr, hind⟩ :=
    Spectral.exists_nonvanishing_ratios_independent (k₁ := G.k₁) (K := ℂ) n
  let Q : ℕ → MvPolynomial (Fin n) ℂ := fun i => Nat.casesOn i Q₀ fun i => Qr i
  refine ⟨b, Q, hb, fun i => ?_, fun c hc => ?_⟩
  · cases i with
    | zero => exact hQ₀
    | succ i => exact hQr i
  intro hsm r k hr hk _ _ _ _ D K hKc hD hrD hdeg s hs m j q w hS hq φ hφ Z hZ Z₀ _ hZ₀Z
    ⟨hgon, htwo⟩
  have hc0 : MvPolynomial.eval c Q₀ ≠ 0 := hc 0
  obtain ⟨hcne, hcind⟩ := hind c fun i => hc (i + 1)
  -- `2r ≤ n`, from Petri in degree `n - 1`
  have hPet : ∀ r' d : ℕ, 1 ≤ r' → d ≠ n →
      PetriCondition' (curveOf X L (GenericAlg.comb b c)) r' d := (hP c hc0).2
  have h2r : 2 * r ≤ n :=
    two_mul_le_of_petri (curveOf X L (GenericAlg.comb b c)) hn hsm.2
      (fun r' hr' => hPet r' (n - 1) hr' (by omega)) D hdeg hrD hr
  -- `k ≤ r + 1`
  have hkr : k ≤ r + 1 := IsGonal.le_succ_of_inZ hdim hamp hn hh0 hNS _ D K hKc hD s hs q φ Z hZ
    Z₀ hZ₀Z hφ hrD hgon
  -- the generic point of `Z₀` is over the closure of the dual curve, and not closed
  have hmem := mem_closure_dualCurve_of_isGonal hdim hamp hn hh0 hNS _ D K hKc hD s hs j q w hS φ
    Z hZ Z₀ hZ₀Z hgon
  have hnr := Rigidity.isNonRationalPoint_genPt X Z₀ htwo
  obtain ⟨y, hy⟩ := hKLM b G hG k hk c r D K hKc hD hrD hdeg Z₀ hgon hmem
  obtain ⟨y', hy'⟩ := hU b hb G hG y _ hnr hy c r hr hsm D K hKc hD hrD hdeg hmem
  exact false_of_count hcne hcind y y' hy' (by omega)

/-- **No gonal second homomorphism of degree `k ≥ 3` in rank `r`, very generically, from (H_KLM)
and (H_U)** (row W3c of the plan): `noGonalHigh_veryGeneric_forall` at one `r`. -/
theorem noGonalHigh_veryGeneric (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) {n : ℕ} (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (hKLM : HypKLM X L n) (hU : HypU X L n) :
    ∀ r, 1 ≤ r → VeryGenerically X L n (fun t => IsSmoothCurveOfGenus X L t (n + 1) →
      ∀ k, 3 ≤ k → NoGonalSecondHomAt X L n r k t) := by
  intro r hr
  obtain ⟨b, Q, hb, hQ, h⟩ := noGonalHigh_veryGeneric_forall hdim hamp hn hh0 hNS hKLM hU
  exact ⟨b, Q, hb, hQ, fun c hc hsm k hk => h c hc hsm r k hr hk⟩

end Count

end AbelianPetri.Rank
