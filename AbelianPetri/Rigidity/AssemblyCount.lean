/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Rigidity.AssemblyForms
import AbelianPetri.SplitThin

/-!
# Pencils of degree `g - 1`: the count indexed by the curve under the datum

`SplitThin` indexes the count by the special dual curve `S`, a set of `ℂ`-points, and needs
rigidity (R), that is hypothesis (E) `DualCurveDetermined` of `AssemblyRigidity.lean`: the passage
from the curve `Γ ⊂ X` under a datum to the set `S`. Here the count is indexed by `Γ` itself, in
the form of its generic point `x = genPt X Z₀`, a non-closed point of `X`. The points `x` that
occur are countably many (`exists_countable_genPt`), so neither (E) nor (R) is used.

## What is proved

* `isNonRationalPoint_genPt`: the point under a `Z₀` with two different `X`-coordinates is not
  closed (its residue field is not `ℂ`).
* `homIsOne_veryGeneric_of_splitThinPoint`: (D), (Z) and `SplitThinPoint` give `hom(E, Q) = 1`
  very generically, on an abelian surface with `NS = ℤ[L]`.
* `petri_pencils_degree_gMinusOne_of_splitThinPoint`: the Petri property for pencils in every
  degree on the generic curve of `|L|`, from (D), (Z) and `SplitThinPoint`;
  `petri_pencils_degree_gMinusOne_of_spreadingOut` with (F) ⟹ (D) in place of (D).

The degenerate data `{a} × 𝔸¹` do not obstruct: on a smooth curve the dual curve is infinite
(`DualCurveInfinite.globalDualCurveInfinite`), so a datum has two different `X`-coordinates
(`exists_ptIn_ne_of_datum`) and its point is not closed. `SplitThinPoint` is therefore asked at
the non-closed points only.

## What is not proved

* (D) `FormsDescend` (or (F) ⟹ (D): spreading out) and (Z) `CountableZeroCurves`.
* `SplitThinPoint`: for a fixed non-closed point `x` of `X`, outside countably many
  hypersurfaces of `|L|` every pencil with a rational quotient datum over `x` has
  `hom(E, Q) = 1`. The datum in the statement is any datum over `x`, not the one built from a
  second homomorphism: `IncidenceRational.exists_rationalQuotientDatum_of_not_mem_span` is an
  existence statement and gives no relation between `Z₀` and `φ` to state. A proof may still
  start from a second homomorphism, since the conclusion is `hom(E, Q) = 1`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory TopologicalSpace
open Stacks.Zeta

namespace AbelianPetri.Rigidity

open PencilFamily DegreeGMinusOne IncidenceRational IncidenceScheme IncidenceAction
open PencilChiZero CountSplit InfBN
open Stacks.AlgebraicGeometry.ReflexiveModules KLVanish

attribute [local instance] AlgebraicGeometry.modulesLinear

section Point

variable (X : Over (Spec (.of ℂ))) [LocallyOfFiniteType X.hom]
  (Z₀ : Closeds (fam X)) [IsIntegral (redSub Z₀)]

/-- The point of `X` under a `Z₀` with two different `X`-coordinates is not closed. -/
theorem isNonRationalPoint_genPt
    (h : ∃ (a a' : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (l l' : ℂ),
      PtIn X Z₀ a l ∧ PtIn X Z₀ a' l' ∧ a ≠ a') : IsNonRationalPoint X (genPt X Z₀) := by
  obtain ⟨s, hs⟩ := notContracted X Z₀ h
  refine ⟨s, fun c ↦ isUnit_of_stalkToFF_ne_zero X Z₀ ?_⟩
  rw [map_sub, stalkToFF_algebraMap]
  exact sub_ne_zero.2 (hs c)

end Point

section Defs

variable (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ)

/-- `hom(E, Q) = 1` for every pencil on `C_t` having a rational quotient datum `Z₀` over the
point `x` of `X`: the generic point of `Z₀ ⊂ X × 𝔸¹` projects to `x`. -/
def HomIsOneOverPointAt (x : X.left) (t : Γ(L, ⊤)) : Prop :=
  ∀ [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ),
    IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
    h0 (curveOf X L t) D = 2 → divDeg D = n →
    (∃ (Z₀ : Closeds (fam X)) (_ : IsIntegral (redSub Z₀)),
      RationalQuotientDatum X L t D K Z₀ ∧ genPt X Z₀ = x) →
    ∀ s, IsLMData L t D s → homTwist L t D K s = 1

/-- For one point `x`: outside countably many hypersurfaces of `|L|`, in the coordinates of `b`,
every base-point-free pencil of degree `n` on a smooth `C_t` with a rational quotient datum over
`x` has `hom(E, Q) = 1`. -/
def SplitThinPointAt (b : Fin n → Γ(L, ⊤)) (x : X.left) : Prop :=
  ∃ Q : ℕ → MvPolynomial (Fin n) ℂ, (∀ i, Q i ≠ 0) ∧ ∀ c : Fin n → ℂ,
    (∀ i, MvPolynomial.eval c (Q i) ≠ 0) →
    IsSmoothCurveOfGenus X L (GenericAlg.comb b c) (n + 1) →
    HomIsOneOverPointAt X L n x (GenericAlg.comb b c)

/-- **A fixed curve of `X` carries a second homomorphism on few curves of `|L|`**:
`SplitThinPointAt` at every non-closed point `x` of `X` (the generic point of a curve `Γ ⊂ X`),
in the coordinates of one basis. -/
def SplitThinPoint : Prop :=
  ∃ b : Fin n → Γ(L, ⊤), GenericAlg.IsCoordBasis b ∧
    ∀ x : X.left, IsNonRationalPoint X x → SplitThinPointAt X L n b x

end Defs

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L] {n : ℕ}

/-- (D), (Z) and `SplitThinPoint` give `hom(E, Q) = 1` outside countably many hypersurfaces:
the points under the data are countably many (`exists_countable_genPt`). -/
theorem homIsOne_veryGeneric_of_splitThinPoint
    (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (hD : FormsDescend X L) (hZ : CountableZeroCurves X) (hJ : SplitThinPoint X L n) :
    VeryGenerically X L n
      (fun t => IsSmoothCurveOfGenus X L t (n + 1) → HomIsOneAt X L n t) := by
  obtain ⟨b, hb, hthin⟩ := hJ
  have hG0 := DualCurveInfinite.globalDualCurveInfinite L hdim hamp n hn hh0 hNS
  obtain ⟨C, hCc, hCmem⟩ :=
    exists_countable_genPt hD (hasCentres X) (actsThroughX X L) (notContracted X) hZ
  have key : ∀ c : Fin n → ℂ,
      (∀ x ∈ {x ∈ C | IsNonRationalPoint X x},
        HomIsOneOverPointAt X L n x (GenericAlg.comb b c)) →
      IsSmoothCurveOfGenus X L (GenericAlg.comb b c) (n + 1) →
      HomIsOneAt X L n (GenericAlg.comb b c) := by
    intro c hall hsm _ _ _ _ D K hKc hD' h2 hdeg s hs
    by_contra hne
    obtain ⟨m, j, q, w, hS, hq, -⟩ :=
      KernelsChiZero.exists_canonical_pencil hdim hamp n hn hh0 hNS _ D K hKc s hD' hs
    have hex : ∃ φ : lmE _ s ⟶ pushedLineBundle L _ (K - D), ∀ c : ℂ, φ ≠ c • q := by
      by_contra hc
      push Not at hc
      apply hne
      rw [homTwist_eq_finrank_hom hdim _ D K s hs, KernelsPicZero.finrank_hom_linearOverBase]
      exact (finrank_eq_one_iff_of_nonzero' q hq).2 fun φ => by
        obtain ⟨c, hc⟩ := hc φ
        exact ⟨c, hc.symm⟩
    obtain ⟨φ, hφ⟩ := hex
    have hinf := hG0 _ hsm D K hKc hD' h2 hdeg
    obtain ⟨Z₀, hZ₀⟩ := exists_rationalQuotientDatum_of_not_mem_span hdim hamp n hn hh0 hNS _ D K
      hKc s hD' hs h2 hinf j q w hS hq φ hφ
    obtain ⟨hint, hdom, -, hrat⟩ := hZ₀.rational
    have hpt := exists_ptIn_ne_of_datum hZ₀ hinf
    exact hne (hall _ ⟨hCmem Z₀ hZ₀.fibre_finite hrat hpt, isNonRationalPoint_genPt X Z₀ hpt⟩
      D K hKc hD' h2 hdeg ⟨Z₀, hint, hZ₀, rfl⟩ s hs)
  rcases {x ∈ C | IsNonRationalPoint X x}.eq_empty_or_nonempty with hempty | hnon
  · refine ⟨b, fun _ => 1, hb, fun _ => one_ne_zero, fun c _ hsm => ?_⟩
    exact key c (fun x hx => by rw [hempty] at hx; exact hx.elim) hsm
  · obtain ⟨f, hf⟩ := (hCc.mono (Set.sep_subset _ _)).exists_eq_range hnon
    have hfi : ∀ i, SplitThinPointAt X L n b (f i) := fun i =>
      hthin _ (hf ▸ Set.mem_range_self i : f i ∈ {x ∈ C | IsNonRationalPoint X x}).2
    choose Q hQ hbad using hfi
    refine ⟨b, fun k => Q k.unpair.1 k.unpair.2, hb, fun k => hQ _ _, fun c hc hsm => ?_⟩
    refine key c (fun x hx => ?_) hsm
    rw [hf] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hbad i c (fun j => by simpa using hc (Nat.pair i j)) hsm

/-- **Pencils in degree `g - 1` from (D), (Z) and `SplitThinPoint`**: neither rigidity (R) nor
(E) `DualCurveDetermined` is used. -/
theorem petri_pencils_degree_gMinusOne_of_splitThinPoint
    (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (hD : FormsDescend X L) (hZ : CountableZeroCurves X) (hJ : SplitThinPoint X L n) :
    Generically X L n (fun t =>
      IsSmoothCurveOfGenus X L t (n + 1) ∧ ∀ d : ℕ, PetriCondition' (curveOf X L t) 1 d) :=
  HomLocus.petri_of_homIsOne_veryGeneric hdim hamp hn hh0 hNS
    (homIsOne_veryGeneric_of_splitThinPoint hdim hamp hn hh0 hNS hD hZ hJ)

/-- **Pencils in degree `g - 1` from (F) ⟹ (D), (Z) and `SplitThinPoint`**: (F) is
`formsInvariant`. -/
theorem petri_pencils_degree_gMinusOne_of_spreadingOut
    (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (hS : FormsInvariant X L → FormsDescend X L) (hZ : CountableZeroCurves X)
    (hJ : SplitThinPoint X L n) :
    Generically X L n (fun t =>
      IsSmoothCurveOfGenus X L t (n + 1) ∧ ∀ d : ℕ, PetriCondition' (curveOf X L t) 1 d) :=
  petri_pencils_degree_gMinusOne_of_splitThinPoint hdim hamp hn hh0 hNS
    (hS (formsInvariant X L hdim)) hZ hJ

end AbelianPetri.Rigidity
