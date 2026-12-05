/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.CountSplit
import AbelianPetri.HomLocus
import AbelianPetri.DualCurveInfinite

/-!
# Pencils of degree `g - 1`: the count with the second homomorphism kept

`CountSplit` splits the remaining hypothesis in rigidity (R) and a statement (J) about all
pencils with a given dual curve. The argument available on paper for (J) uses the second
homomorphism `E ⟶ Q`, so it proves less: for a special dual curve `S`, outside countably many
hypersurfaces of `|L|` every pencil with dual curve `S` has `hom(E, Q) = 1`. This is
`SplitThin`, and with (R) it is enough.

## Proved here

* `homIsOne_veryGeneric_of_rigidity_of_splitThin`: (R) and `SplitThin` give `hom(E, Q) = 1`
  very generically.
* `petri_pencils_degree_gMinusOne_of_rigidity_of_splitThin`: the Petri property for pencils in
  every degree on the generic curve of `|L|`, from (R) and `SplitThin`.

## Not proved

(R) `CountSplit.Rigidity` and `SplitThin` themselves.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Stacks.Zeta

namespace AbelianPetri.SplitCount

open DegreeGMinusOne IncidenceRational IncidenceScheme PencilChiZero CountSplit InfBN
open Stacks.AlgebraicGeometry.ReflexiveModules KLVanish

attribute [local instance] AlgebraicGeometry.modulesLinear

section Defs
variable (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ)

/-- hom(E, Q) = 1 for every pencil on `C_t` whose dual curve is `S`. -/
def HomIsOneWithDualCurveAt (S : Set (𝟙_ (Over (Spec (.of ℂ))) ⟶ X)) (t : Γ(L, ⊤)) : Prop :=
  ∀ [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ),
    IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
    h0 (curveOf X L t) D = 2 → divDeg D = n → dualCurve X L t D K = S →
    ∀ s, IsLMData L t D s → homTwist L t D K s = 1

/-- For one `S`: outside countably many hypersurfaces of `|L|`, in the coordinates of `b`,
every base-point-free pencil of degree `n` with dual curve `S` on a smooth `C_t` has
`hom(E, Q) = 1`. -/
def SplitThinAt (b : Fin n → Γ(L, ⊤)) (S : Set (𝟙_ (Over (Spec (.of ℂ))) ⟶ X)) : Prop :=
  ∃ Q : ℕ → MvPolynomial (Fin n) ℂ, (∀ i, Q i ≠ 0) ∧ ∀ c : Fin n → ℂ,
    (∀ i, MvPolynomial.eval c (Q i) ≠ 0) →
    IsSmoothCurveOfGenus X L (GenericAlg.comb b c) (n + 1) →
    HomIsOneWithDualCurveAt X L n S (GenericAlg.comb b c)

/-- **A fixed special dual curve carries a second homomorphism on few curves**: `SplitThinAt`
for every special dual curve, in the coordinates of one basis. -/
def SplitThin : Prop :=
  ∃ b : Fin n → Γ(L, ⊤), GenericAlg.IsCoordBasis b ∧
    ∀ S ∈ SpecialDualCurves X L n, SplitThinAt X L n b S
end Defs

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L] {n : ℕ}

/-- (R) and `SplitThin` give `hom(E, Q) = 1` outside countably many hypersurfaces. -/
theorem homIsOne_veryGeneric_of_rigidity_of_splitThin
    (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (hR : Rigidity X L n) (hJ : SplitThin X L n) :
    VeryGenerically X L n
      (fun t => IsSmoothCurveOfGenus X L t (n + 1) → HomIsOneAt X L n t) := by
  obtain ⟨b, hb, hthin⟩ := hJ
  have hG0 := DualCurveInfinite.globalDualCurveInfinite L hdim hamp n hn hh0 hNS
  have key : ∀ (Q : ℕ → MvPolynomial (Fin n) ℂ) (c : Fin n → ℂ),
      (∀ S ∈ SpecialDualCurves X L n,
        IsSmoothCurveOfGenus X L (GenericAlg.comb b c) (n + 1) →
        HomIsOneWithDualCurveAt X L n S (GenericAlg.comb b c)) →
      IsSmoothCurveOfGenus X L (GenericAlg.comb b c) (n + 1) →
      HomIsOneAt X L n (GenericAlg.comb b c) := by
    intro _ c hall hsm _ _ _ _ D K hKc hD h2 hdeg s hs
    by_contra hne
    obtain ⟨m, j, q, w, hS, hq, -⟩ :=
      KernelsChiZero.exists_canonical_pencil hdim hamp n hn hh0 hNS _ D K hKc s hD hs
    have hex : ∃ φ : lmE _ s ⟶ pushedLineBundle L _ (K - D), ∀ c : ℂ, φ ≠ c • q := by
      by_contra hc
      push Not at hc
      apply hne
      rw [homTwist_eq_finrank_hom hdim _ D K s hs, KernelsPicZero.finrank_hom_linearOverBase]
      exact (finrank_eq_one_iff_of_nonzero' q hq).2 fun φ => by
        obtain ⟨c, hc⟩ := hc φ
        exact ⟨c, hc.symm⟩
    obtain ⟨φ, hφ⟩ := hex
    obtain ⟨Z₀, hZ₀⟩ := exists_rationalQuotientDatum_of_not_mem_span hdim hamp n hn hh0 hNS _ D K
      hKc s hD hs h2 (hG0 _ hsm D K hKc hD h2 hdeg) j q w hS hq φ hφ
    have hmem : dualCurve X L (GenericAlg.comb b c) D K ∈ SpecialDualCurves X L n :=
      ⟨_, hsm, ‹_›, ‹_›, ‹_›, ‹_›, D, K, Z₀, hKc, hD, h2, hdeg, hZ₀, rfl⟩
    exact hne (hall _ hmem hsm D K hKc hD h2 hdeg rfl s hs)
  rcases (SpecialDualCurves X L n).eq_empty_or_nonempty with hempty | hnon
  · refine ⟨b, fun _ => 1, hb, fun _ => one_ne_zero, fun c _ hsm => ?_⟩
    exact key (fun _ => 1) c (fun S hS => by rw [hempty] at hS; exact hS.elim) hsm
  · obtain ⟨f, hf⟩ := hR.exists_eq_range hnon
    have hfi : ∀ i, SplitThinAt X L n b (f i) := fun i => hthin _ (hf ▸ Set.mem_range_self i)
    choose Q hQ hbad using hfi
    refine ⟨b, fun k => Q k.unpair.1 k.unpair.2, hb, fun k => hQ _ _, fun c hc hsm => ?_⟩
    refine key (fun _ => 1) c (fun S hS hsm' => ?_) hsm
    rw [hf] at hS
    obtain ⟨i, rfl⟩ := hS
    exact hbad i c (fun j => by simpa using hc (Nat.pair i j)) hsm'

/-- **Pencils in degree `g - 1` from rigidity (R) and `SplitThin`.** -/
theorem petri_pencils_degree_gMinusOne_of_rigidity_of_splitThin
    (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (hR : Rigidity X L n) (hJ : SplitThin X L n) :
    Generically X L n (fun t =>
      IsSmoothCurveOfGenus X L t (n + 1) ∧ ∀ d : ℕ, PetriCondition' (curveOf X L t) 1 d) :=
  HomLocus.petri_of_homIsOne_veryGeneric hdim hamp hn hh0 hNS
    (homIsOne_veryGeneric_of_rigidity_of_splitThin hdim hamp hn hh0 hNS hR hJ)

end AbelianPetri.SplitCount
