/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.PencilDegreeGMinusOne

/-!
# The count (G′) split in two: rigidity (R) and thinness (J)

`PencilDegreeGMinusOne.petri_pencils_degree_gMinusOne_of_count` leaves one hypothesis, (G′)
`IncidenceRational.GlobalNoRationalQuotient`. This file reduces it to two named statements.

Call a subset of `X(ℂ)` a **special dual curve** (`SpecialDualCurves`) if it is the dual curve
`DegreeGMinusOne.dualCurve` of a base-point-free pencil of degree `n` on a smooth curve of
`|L|` of genus `n + 1` that admits a `RationalQuotientDatum`.

* **(R)** `Rigidity`: the special dual curves are countably many. On paper this is "rational
  curves on a Kummer surface are countable" (`paper/degree-g-1.pdf`, Theorem `thm:T2`): a datum
  makes the dual curve symmetric with rational quotient, so its image in the Kummer surface of
  the dual abelian surface is a rational curve, and a Kummer surface is not uniruled.
* **(J)** `FixedDualCurveThin`: for one special dual curve `S`, the curves of `|L|` carrying a
  base-point-free pencil of degree `n` with dual curve `S` lie in a hypersurface of `|L|`. On
  paper: the pairs (curve, pencil) with a given dual curve are sheaves on that curve that are
  not locally free at the origin (`prop:fm`, the Fourier–Mukai dictionary), and these form a
  family of dimension less than that of `|L|` (compactified Jacobians: Altman–Iarrobino–Kleiman).
  `FixedDualCurveThin'` is the same for every subset `S` of `X(ℂ)`, special or not.

## Proved here

* `fixedDualCurveThin_of_thin'`: the statement for every `S` gives (J).
* `globalNoRationalQuotient_of_rigidity_of_thin`: (R) and (J) give (G′). The countably many
  hypersurfaces are those of (J) along an enumeration of the special dual curves; if there is
  no special dual curve, the constant polynomial `1` will do.
* `petri_pencils_degree_gMinusOne_of_rigidity_of_thin`: the Petri property for pencils in every
  degree on the generic curve of `|L|`, from (R) and (J).

## Not proved

(R) and (J) themselves. Neither the Kummer surface, nor the Fourier–Mukai transform, nor
compactified Jacobians are in the libraries this project depends on.

As in `DegreeGMinusOne.VeryGenerically`, (J) fixes one coordinate basis of `H⁰(X, L)`, the same
for every `S`: that is what the union over the special dual curves needs.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Stacks.Zeta

namespace AbelianPetri.CountSplit

open DegreeGMinusOne IncidenceRational IncidenceScheme PencilChiZero

section Defs

variable (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ)

/-- **The special dual curves**: the subsets of `X(ℂ)` that are the dual curve of a
base-point-free pencil `D` of degree `n` on a smooth curve `C_t` of genus `n + 1` having a
`RationalQuotientDatum`. -/
def SpecialDualCurves : Set (Set (𝟙_ (Over (Spec (.of ℂ))) ⟶ X)) :=
  {S | ∃ (t : Γ(L, ⊤)) (_ : IsSmoothCurveOfGenus X L t (n + 1))
    (_ : IsProper (curveOf X L t)) (_ : Smooth (curveOf X L t)) (_ : IsCurve ℂ (curveOf X L t))
    (_ : IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme)
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (Z₀ : TopologicalSpace.Closeds (PencilFamily.fam X)),
    IsCanonicalDivisor (curveOf X L t) K ∧ IsBasePointFree (curveOf X L t) D ∧
    h0 (curveOf X L t) D = 2 ∧ divDeg D = n ∧ RationalQuotientDatum X L t D K Z₀ ∧
    S = dualCurve X L t D K}

/-- **(R) Rigidity**: the special dual curves are countably many (paper, Theorem `thm:T2`:
rational curves on a Kummer surface are countable). -/
def Rigidity : Prop :=
  (SpecialDualCurves X L n).Countable

/-- No base-point-free pencil of degree `n` on `C_t` has dual curve `S`. -/
def NoPencilWithDualCurveAt (S : Set (𝟙_ (Over (Spec (.of ℂ))) ⟶ X)) (t : Γ(L, ⊤)) : Prop :=
  ∀ [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ),
    IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
    h0 (curveOf X L t) D = 2 → divDeg D = n → dualCurve X L t D K ≠ S

/-- The curves of `|L|` carrying a pencil with dual curve `S` lie in a hypersurface, in the
coordinates of the basis `b`: for a nonzero polynomial `Q`, no base-point-free pencil of degree
`n` on a smooth `C_{∑ cᵢ bᵢ}` has dual curve `S` when `Q(c) ≠ 0`. -/
def ThinAt (b : Fin n → Γ(L, ⊤)) (S : Set (𝟙_ (Over (Spec (.of ℂ))) ⟶ X)) : Prop :=
  ∃ Q : MvPolynomial (Fin n) ℂ, Q ≠ 0 ∧ ∀ c : Fin n → ℂ, MvPolynomial.eval c Q ≠ 0 →
    IsSmoothCurveOfGenus X L (GenericAlg.comb b c) (n + 1) →
    NoPencilWithDualCurveAt X L n S (GenericAlg.comb b c)

/-- **(J) A fixed special dual curve is the dual curve of few curves** (paper, Prop. `prop:fm`
and the dimension count of Altman–Iarrobino–Kleiman): in the coordinates of one basis of
`H⁰(X, L)`, for every special dual curve `S` the curves of `|L|` with a base-point-free pencil
of degree `n` of dual curve `S` lie in a hypersurface. -/
def FixedDualCurveThin : Prop :=
  ∃ b : Fin n → Γ(L, ⊤), GenericAlg.IsCoordBasis b ∧
    ∀ S ∈ SpecialDualCurves X L n, ThinAt X L n b S

/-- **(J), for every subset `S` of `X(ℂ)`**, special or not. -/
def FixedDualCurveThin' : Prop :=
  ∃ b : Fin n → Γ(L, ⊤), GenericAlg.IsCoordBasis b ∧
    ∀ S : Set (𝟙_ (Over (Spec (.of ℂ))) ⟶ X), ThinAt X L n b S

end Defs

section Proofs

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L] {n : ℕ}

/-- The statement for every `S` gives (J). -/
theorem fixedDualCurveThin_of_thin' (h : FixedDualCurveThin' X L n) :
    FixedDualCurveThin X L n := by
  obtain ⟨b, hb, hS⟩ := h
  exact ⟨b, hb, fun S _ => hS S⟩

/-- **(R) and (J) give (G′).** Outside the hypersurfaces of (J) for the countably many special
dual curves, a `RationalQuotientDatum` for a pencil on `C_t` would make its dual curve special,
and no pencil on `C_t` has a special dual curve. -/
theorem globalNoRationalQuotient_of_rigidity_of_thin (hR : Rigidity X L n)
    (hJ : FixedDualCurveThin X L n) : GlobalNoRationalQuotient X L n := by
  obtain ⟨b, hb, hthin⟩ := hJ
  rcases (SpecialDualCurves X L n).eq_empty_or_nonempty with hempty | hne
  · refine ⟨b, fun _ => 1, hb, fun _ => one_ne_zero, fun c _ hsm => ?_⟩
    intro _ _ _ _ D K hK hD h2 hdeg Z₀ hZ₀
    have hmem : dualCurve X L (GenericAlg.comb b c) D K ∈ SpecialDualCurves X L n :=
      ⟨_, hsm, ‹_›, ‹_›, ‹_›, ‹_›, D, K, Z₀, hK, hD, h2, hdeg, hZ₀, rfl⟩
    rw [hempty] at hmem
    exact hmem
  · obtain ⟨f, hf⟩ := hR.exists_eq_range hne
    have hfi : ∀ i, ThinAt X L n b (f i) := fun i => hthin _ (hf ▸ Set.mem_range_self i)
    choose Q hQ hbad using hfi
    refine ⟨b, Q, hb, hQ, fun c hc hsm => ?_⟩
    intro _ _ _ _ D K hK hD h2 hdeg Z₀ hZ₀
    have hmem : dualCurve X L (GenericAlg.comb b c) D K ∈ SpecialDualCurves X L n :=
      ⟨_, hsm, ‹_›, ‹_›, ‹_›, ‹_›, D, K, Z₀, hK, hD, h2, hdeg, hZ₀, rfl⟩
    rw [hf] at hmem
    obtain ⟨i, hi⟩ := hmem
    exact hbad i c (hc i) hsm D K hK hD h2 hdeg hi.symm

/-- **Pencils in degree `g - 1` from rigidity (R) and thinness (J).** On an abelian surface
with `NS = ℤ[L]`, the generic curve of `|L|` satisfies the Petri condition for pencils in every
degree, provided the special dual curves are countably many and each of them is the dual curve
of pencils on the curves of a hypersurface of `|L|` only. -/
theorem petri_pencils_degree_gMinusOne_of_rigidity_of_thin
    (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (hR : Rigidity X L n) (hJ : FixedDualCurveThin X L n) :
    Generically X L n (fun t =>
      IsSmoothCurveOfGenus X L t (n + 1) ∧ ∀ d : ℕ, PetriCondition' (curveOf X L t) 1 d) :=
  PencilDegreeGMinusOne.petri_pencils_degree_gMinusOne_of_count hdim hamp n hn hh0 hNS
    (globalNoRationalQuotient_of_rigidity_of_thin hR hJ)

end Proofs

end AbelianPetri.CountSplit
