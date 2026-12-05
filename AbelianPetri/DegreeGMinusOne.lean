/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.PencilChiZero
import AbelianPetri.PencilIncidenceFibres
import Mathlib.Analysis.Complex.Cardinality

/-!
# Pencils in degree `g - 1`: the capstone, conditional on the global steps

**Later files.** Hypothesis (C) is removed in `HomLocus.lean` and hypothesis (G0) is proved in
`DualCurveInfinite.lean`; `PencilDegreeGMinusOne.lean` states the result with (G′) alone. As
written, (G′) also implies a small part of (G0) (a dual curve with a single class up to sign
admits a degenerate datum), so it is the count of the note together with that.

`PencilChiZero.petri_of_homIsOne_generic` gives the Petri property for pencils in **every**
degree on the generic curve of `|L|` from `HomIsOneAt` (`hom(E_{C,A}, Q) = 1` for the
base-point-free pencils `A` of degree `n = g - 1`) on the generic curve. This file proves
`HomIsOneAt` generically from three named statements, `GlobalDualCurveInfinite`,
`GlobalNoEigenCorrespondence` and `HomLocusConstructible`, which are the parts of the second
proof for pencils (`paper/degree-g-1.pdf`, §7 `sec:kernels`, §9 `sec:hrk`) that are global on
`X̂` or on families of curves and are not formalized. They are hypotheses (definitions of
`Prop`s), not axioms. None of them mentions `E_{C,A}`, `Q`, a homomorphism `E → Q` or Petri.

Notation as in `PencilIncidenceFibres`: `x` ranges over `ℂ`-points of `X`, `φ_L(x)` is the
class of `P_x = t_x^* L ⊗ L⁻¹` in `Pic⁰`, `B = 𝒪_C(K - D) = A^∨ ⊗ K_C`, and `dualCurve` is
`{x : φ_L(x) ≠ 0, h⁰(C, B ⊗ (P_x|_C)^∨) ≠ 0}`, the preimage under `φ_L` of the dual curve
`D_B ⊂ X̂` minus the origin (up to `x ↦ -x`). It depends on `(C, A)` only.

## The hypotheses

* **(G0) `GlobalDualCurveInfinite`**: on every smooth `C_t` and for every base-point-free pencil
  of degree `n`, `φ_L(dualCurve)` is infinite. On paper: Lemma `lem:G` and Prop. `prop:fm` (1),
  `D_B` is the support of `Q̂`, an integral curve of class `Ĥ`.
* **(G) `GlobalNoEigenCorrespondence`**: outside countably many hypersurfaces of `|L|`
  (`VeryGenerically`), no base-point-free pencil of degree `n` on a smooth `C_t` admits an
  `EigenCorrespondence`: a closed `Z ⊂ X × 𝔸¹` whose `ℂ`-fibres `Z_l` are finite and lie over
  one pair `±c` of classes, invariant under `K(L)` and (off `2`-torsion) under `x ↦ -x`, with
  projection to `X` (off `φ_L = 0`) equal to `dualCurve` and infinite projection to `𝔸¹`. On
  paper this is three steps: (G1) such a `Z` makes the eigenvalue a rational function of
  degree `2` on `D_B` with fibres `{α, -α}`, so `D_B` is symmetric and `D_B/ι` is rational
  (Remark `rem:eigen` (3), Lemma `lem:gonal`: dimension of `Z`, its projections as morphisms,
  Lüroth); (G2) these curves form a countable set (rational curves on the Kummer K3 surface of
  `X̂`, Theorem `thm:T2`; or KLM Thm 5.3 with `2k - 4 = 0`, Theorem `thm:hrk` for `r = 1`);
  (G3) for each such `D` the pairs `(C, A)` with `D_B = D` are sheaves on `D` not locally free
  at `0` (Prop. `prop:fm`), a proper closed subset of its compactified Jacobian, so they do not
  fill the family of curves. (G2) and (G3) give a countable union of proper subvarieties, which
  is why (G) is stated very generically and not generically: the locus where an eigenvalue
  correspondence exists has no reason to be constructible, and could be Zariski dense.
* **(C) `HomLocusConstructible`**: in coordinates on `H⁰(X, L)`, the set of smooth `C_t`
  carrying a base-point-free pencil of degree `n` with `hom(E, Q) ≠ 1` is constructible
  (semicontinuity of `dim Hom` in the family of pencils, Chevalley). The paper uses it tacitly
  in Theorem `thm:T2` ("does not dominate", hence generic).

## Proved here (from what the repository proves)

* `eigenCorrespondence_of_not_mem_span`: a `φ : E → Q` not a multiple of the canonical `q`, on
  a base-point-free pencil with infinite dual curve, gives an eigenvalue correspondence: the
  incidence `{(x, l) : Hom(P_x, ker(φ - l q)) ≠ 0}`, closed by
  `PencilIncidence.isClosed_incidence_lmE`, with (F1)–(F5) of `PencilIncidenceFibres`
  (`exists_inZ_fibre_subset`, `finite_inZ_fibre`, `inZ_mul_of_mem_kernelSet`, `inZ_inv`,
  `fst_image_inZ_eq_curve`, `infinite_snd_image_inZ`), which rest on `KernelsEigen`,
  `KernelsPicZero`, `KernelsDet`, `KernelsSymmetry`, `KernelsHigherRank`, `PencilFamily`,
  `PicZeroFamily`.
* `homIsOneAt_of`: (G0) and (G) at `t` give `HomIsOneAt` at `t`: every `φ` is a multiple of
  `q ≠ 0` (`KernelsChiZero.exists_canonical_pencil`), so `dim Hom(E, Q) = 1`, which is
  `homTwist` (`PencilChiZero.homTwist_eq_finrank_hom`,
  `KernelsPicZero.finrank_hom_linearOverBase`).
* `exists_eval_ne_zero_of_countable` (countably many hypersurfaces do not cover `ℂⁿ`) and
  `exists_poly_of_constructible` (a constructible set missing every very generic point lies in
  a hypersurface).
* `homIsOneAt_generic_of`: (G0), (G), (C) give `HomIsOneAt` on the generic curve.
* `petri_pencils_degree_gMinusOne_of`: (G0), (G), (C) give, on the generic curve, the Petri
  property for pencils in every degree.

## What the hypotheses are not

(G) is not `HomIsOneAt` in disguise: it quantifies over all closed subsets of `X × 𝔸¹`, not over
homomorphisms, and at a single curve it is a statement about `D_B` (roughly: `D_B/ι` is not
rational) that implies `hom = 1` but is not implied by it. What separates this file from an
unconditional theorem is exactly (G0), (G1)–(G3) and (C).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Stacks.Zeta
open scoped CategoryTheory.MonObj

namespace AbelianPetri.DegreeGMinusOne

open Stacks.AlgebraicGeometry.ReflexiveModules KLVanish PencilIncidenceFibres PencilChiZero

attribute [local instance] AlgebraicGeometry.modulesLinear

section Genericity

/-! ### Very generic and generic -/

/-- **Countably many hypersurfaces do not cover `ℂⁿ`** (`ℂ` is uncountable; induction on `n`
through `finSuccEquiv`). -/
theorem exists_eval_ne_zero_of_countable :
    ∀ (n : ℕ) (Q : ℕ → MvPolynomial (Fin n) ℂ), (∀ i, Q i ≠ 0) →
      ∃ c : Fin n → ℂ, ∀ i, MvPolynomial.eval c (Q i) ≠ 0
  | 0, Q, hQ => by
    refine ⟨Fin.elim0, fun i h => hQ i ?_⟩
    rw [MvPolynomial.eq_C_of_isEmpty (Q i)] at h ⊢
    rw [MvPolynomial.eval_C] at h
    rw [h, map_zero]
  | n + 1, Q, hQ => by
    let P : ℕ → Polynomial (MvPolynomial (Fin n) ℂ) :=
      fun i => MvPolynomial.finSuccEquiv ℂ n (Q i)
    have hP : ∀ i, P i ≠ 0 := fun i h =>
      hQ i ((MvPolynomial.finSuccEquiv ℂ n).injective (h.trans (map_zero _).symm))
    obtain ⟨c', hc'⟩ := exists_eval_ne_zero_of_countable n (fun i => (P i).leadingCoeff)
      fun i => Polynomial.leadingCoeff_ne_zero.2 (hP i)
    let p : ℕ → Polynomial ℂ := fun i => Polynomial.map (MvPolynomial.eval c') (P i)
    have hp : ∀ i, p i ≠ 0 := fun i h => by
      have := congrArg (fun r => Polynomial.coeff r (P i).natDegree) h
      simp only [p, Polynomial.coeff_map, Polynomial.coeff_zero] at this
      exact hc' i this
    have hcount : (⋃ i, {z : ℂ | (p i).IsRoot z}).Countable :=
      Set.countable_iUnion fun i => (Polynomial.finite_setOfPred_isRoot (hp i)).countable
    obtain ⟨z, hz⟩ : ∃ z, z ∉ ⋃ i, {z : ℂ | (p i).IsRoot z} := by
      by_contra h
      push Not at h
      exact not_countable_complex (hcount.mono fun z _ => h z)
    refine ⟨Fin.cons z c', fun i h => hz (Set.mem_iUnion.2 ⟨i, ?_⟩)⟩
    rw [MvPolynomial.eval_eq_eval_mv_eval'] at h
    exact h

/-- A subset of `ℂⁿ` is **Zariski constructible**: a finite union of sets `V(I) ∖ V(J)`. -/
def IsZariskiConstructible {n : ℕ} (S : Set (Fin n → ℂ)) : Prop :=
  ∃ (k : ℕ) (I J : Fin k → Set (MvPolynomial (Fin n) ℂ)),
    S = ⋃ j, {c | (∀ f ∈ I j, MvPolynomial.eval c f = 0) ∧ ∃ g ∈ J j, MvPolynomial.eval c g ≠ 0}

/-- **A constructible set that misses a very generic point misses a generic one.** If a
constructible `S ⊆ ℂⁿ` avoids the complement of countably many hypersurfaces, it lies in one
hypersurface. -/
theorem exists_poly_of_constructible {n : ℕ} {S : Set (Fin n → ℂ)}
    (hS : IsZariskiConstructible S) (Q : ℕ → MvPolynomial (Fin n) ℂ) (hQ : ∀ i, Q i ≠ 0)
    (hdisj : ∀ c, (∀ i, MvPolynomial.eval c (Q i) ≠ 0) → c ∉ S) :
    ∃ F : MvPolynomial (Fin n) ℂ, F ≠ 0 ∧ ∀ c, MvPolynomial.eval c F ≠ 0 → c ∉ S := by
  classical
  obtain ⟨k, I, J, rfl⟩ := hS
  let f : Fin k → MvPolynomial (Fin n) ℂ := fun j =>
    if h : ∃ f ∈ I j, f ≠ 0 then h.choose else 1
  have hf : ∀ j, f j ≠ 0 := fun j => by
    by_cases h : ∃ f ∈ I j, f ≠ 0
    · simpa [f, h] using h.choose_spec.2
    · simp [f, h]
  refine ⟨∏ j, f j, Finset.prod_ne_zero_iff.2 fun j _ => hf j, fun c hc hcS => ?_⟩
  obtain ⟨j, hI, g, hg, hgc⟩ := Set.mem_iUnion.1 hcS
  rw [map_prod] at hc
  have hcj := (Finset.prod_ne_zero_iff.1 hc) j (Finset.mem_univ j)
  by_cases h : ∃ f ∈ I j, f ≠ 0
  · have hfj : f j = h.choose := by simp [f, h]
    exact hcj (by rw [hfj]; exact hI _ h.choose_spec.1)
  · push Not at h
    have hg0 : g ≠ 0 := fun h0 => hgc (by rw [h0, map_zero])
    obtain ⟨c', hc'⟩ := exists_eval_ne_zero_of_countable n (fun i => g * Q i)
      fun i => mul_ne_zero hg0 (hQ i)
    have hc'' : ∀ i, MvPolynomial.eval c' (Q i) ≠ 0 := fun i h0 =>
      hc' i (by rw [map_mul, h0, mul_zero])
    refine hdisj c' hc'' (Set.mem_iUnion.2 ⟨j, fun f hf => ?_, g, hg, fun h0 => ?_⟩)
    · rw [h f hf, map_zero]
    · exact hc' 0 (by rw [map_mul, h0, zero_mul])

variable (X : Over (Spec (.of ℂ))) (L : X.left.Modules) (n : ℕ)

/-- A property of sections of `L` holds **very generically**: there are a coordinate basis `b`
of `H⁰(X, L)` and countably many nonzero polynomials `Qᵢ` such that the property holds at
`∑ cᵢ bᵢ` whenever `Qᵢ(c) ≠ 0` for every `i` (outside countably many hypersurfaces). -/
def VeryGenerically (P : Γ(L, ⊤) → Prop) : Prop :=
  ∃ (b : Fin n → Γ(L, ⊤)) (Q : ℕ → MvPolynomial (Fin n) ℂ),
    GenericAlg.IsCoordBasis b ∧ (∀ i, Q i ≠ 0) ∧
    ∀ c : Fin n → ℂ, (∀ i, MvPolynomial.eval c (Q i) ≠ 0) → P (GenericAlg.comb b c)

/-- **(C) The locus `hom(E, Q) ≥ 2` is constructible.** In the coordinates of every basis of
`H⁰(X, L)`, the set of `c` such that `C_{∑ cᵢ bᵢ}` is smooth of genus `n + 1` and carries a
base-point-free pencil of degree `n` with `hom(E, Q) ≠ 1` is Zariski constructible. -/
def HomLocusConstructible : Prop :=
  ∀ b : Fin n → Γ(L, ⊤), GenericAlg.IsCoordBasis b →
    IsZariskiConstructible {c : Fin n → ℂ |
      IsSmoothCurveOfGenus X L (GenericAlg.comb b c) (n + 1) ∧
        ¬ HomIsOneAt X L n (GenericAlg.comb b c)}

end Genericity

section Defs

variable (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ)

/-- The `ℂ`-point `(a, l)` of `X × 𝔸¹` lies in the set `Z` of points of `X × 𝔸¹`. -/
def PtIn (Z : Set (PencilFamily.fam X)) (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (l : ℂ) : Prop :=
  (PencilIncidence.incPt a l).base (IsLocalRing.closedPoint ℂ) ∈ Z

/-- **The dual curve, pulled back to `X`**: the `ℂ`-points `x` with `φ_L(x) ≠ 0` and
`h⁰(C, B ⊗ (P_x|_C)^∨) ≠ 0`, `B = 𝒪_C(K - D) = A^∨ ⊗ K_C`, `P_x = t_x^* L ⊗ L⁻¹`. Its image
under `φ_L` is `D_B ∖ {0}` up to `x ↦ -x` (paper, Prop. `prop:fm`, Remark `rem:eigen`). It
depends on `(C, A)` only. -/
def dualCurve (t : Γ(L, ⊤)) [Smooth (curveOf X L t)]
    [IsCurve ℂ (curveOf X L t)]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ) :
    Set (𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :=
  {x | KL.phi X L x ≠ 0 ∧ Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t)
    ((Stacks.Duality.LocallyFreeTwist.twist _
      (dualSheaf ((Scheme.Modules.pullback (curveι L t)).obj (fibreBundle L x)))).obj
        (lineBundle L t (K - D))) 0) ≠ 0}

/-- **An eigenvalue correspondence for `(C_t, D)`**: a closed set `Z ⊂ X × 𝔸¹` whose `ℂ`-points
have the shape that the incidence `{(x, l) : Hom(P_x, ker(φ - l q)) ≠ 0}` of a second
homomorphism `φ ∉ ℂ q` has (paper, Remark `rem:eigen` and Lemma `lem:gonal`): every fibre `Z_l`
is finite and lies over one pair `±c` of classes, `Z` is invariant under `K(L)` and, away from
`2`-torsion, under `x ↦ -x`; its projection to `X` (off `φ_L = 0`) is the dual curve, and its
projection to `𝔸¹` is infinite (the eigenvalue is not constant). The definition mentions neither
`E_{C,A}`, nor `Q`, nor a homomorphism: only the curve `C_t`, the divisor `D` and `X`. -/
structure EigenCorrespondence (t : Γ(L, ⊤)) [Smooth (curveOf X L t)]
    [IsCurve ℂ (curveOf X L t)]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (Z : Set (PencilFamily.fam X)) : Prop where
  isClosed : IsClosed Z
  fibre_pm : ∀ l : ℂ, ∃ c, ∀ y, PtIn X Z y l → KL.phi X L y = c ∨ KL.phi X L y = -c
  fibre_finite : ∀ l : ℂ, {y | PtIn X Z y l}.Finite
  mul_kernel : ∀ (y k : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (l : ℂ), k ∈ KL.kernelSet X L →
    PtIn X Z y l → PtIn X Z (y * k) l
  inv : ∀ (y : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (l : ℂ), PtIn X Z y l →
    2 • KL.phi X L y ≠ 0 → PtIn X Z y⁻¹ l
  fst_image : Prod.fst '' {p : (𝟙_ (Over (Spec (.of ℂ))) ⟶ X) × ℂ |
    KL.phi X L p.1 ≠ 0 ∧ PtIn X Z p.1 p.2} = dualCurve X L t D K
  snd_image_infinite : (Prod.snd '' {p : (𝟙_ (Over (Spec (.of ℂ))) ⟶ X) × ℂ |
    KL.phi X L p.1 ≠ 0 ∧ PtIn X Z p.1 p.2}).Infinite

/-- **(G0) at `t`**: for every base-point-free pencil `D` of degree `n` on `C_t`, the dual curve
is infinite. -/
def DualCurveInfiniteAt (t : Γ(L, ⊤)) : Prop :=
  ∀ [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ),
    IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
    h0 (curveOf X L t) D = 2 → divDeg D = n →
    (KL.phi X L '' dualCurve X L t D K).Infinite

/-- **(G) at `t`**: no base-point-free pencil `D` of degree `n` on `C_t` has an eigenvalue
correspondence. -/
def NoEigenCorrespondenceAt (t : Γ(L, ⊤)) : Prop :=
  ∀ [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ),
    IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
    h0 (curveOf X L t) D = 2 → divDeg D = n →
    ∀ Z : Set (PencilFamily.fam X), ¬ EigenCorrespondence X L t D K Z

/-- **(G0) The dual curve is infinite**, on every smooth curve of `|L|` (paper, Lemma `lem:G` and
Prop. `prop:fm` (1): `D_B` is the support of the Fourier–Mukai transform `Q̂`, an integral curve
of class `Ĥ`). -/
def GlobalDualCurveInfinite : Prop :=
  ∀ t : Γ(L, ⊤), IsSmoothCurveOfGenus X L t (n + 1) → DualCurveInfiniteAt X L n t

/-- **(G) No eigenvalue correspondence, very generically** (paper, Remark `rem:eigen` (3) and
Lemma `lem:gonal`, then Theorem `thm:T2`, or Theorem `thm:hrk` for `r = 1`): outside countably
many hypersurfaces of `|L|`, no base-point-free pencil of degree `n` on a smooth `C_t` has an
eigenvalue correspondence. -/
def GlobalNoEigenCorrespondence : Prop :=
  VeryGenerically X L n (fun t => IsSmoothCurveOfGenus X L t (n + 1) →
    NoEigenCorrespondenceAt X L n t)

end Defs

section Proofs

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- **A second homomorphism gives an eigenvalue correspondence.** For a base-point-free pencil
`D` on `C_t` with infinite dual curve, the canonical sequence `0 → 𝒪_X^m → E → Q → 0` and
`φ : E → Q` not a multiple of `q`, the incidence `Z` of `PencilIncidence.isClosed_incidence_lmE`
is an `EigenCorrespondence`: (F1)–(F5) of `PencilIncidenceFibres`. -/
theorem eigenCorrespondence_of_not_mem_span (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    (h2 : h0 (curveOf X L t) D = 2) (hinf : (KL.phi X L '' dualCurve X L t D K).Infinite)
    {m : ℕ} (j : trivialSheaf X.left m ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact) (hq : q ≠ 0)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hφ : ∀ c : ℂ, φ ≠ c • q) :
    ∃ Z, EigenCorrespondence X L t D K Z := by
  obtain ⟨Z, hZ, hmem⟩ :=
    isClosed_inZ hdim hamp n hn hh0 hNS t D K hKc s hD hs q φ hq hφ
  have key : ∀ a l, PtIn X Z a l ↔ InZ L φ q a l := hmem
  have hset : {p : (𝟙_ (Over (Spec (.of ℂ))) ⟶ X) × ℂ | KL.phi X L p.1 ≠ 0 ∧ PtIn X Z p.1 p.2} =
      {p | KL.phi X L p.1 ≠ 0 ∧ InZ L φ q p.1 p.2} := by
    ext p
    exact and_congr_right fun _ => key p.1 p.2
  have hcurve : {x | KL.phi X L x ≠ 0 ∧ ∃ u : fibreBundle L x ⟶ lmE _ s, u ≠ 0} =
      dualCurve X L t D K :=
    (fst_image_inZ_eq hdim hamp n hn hh0 hNS t D K s hD hs j q w hS φ).symm.trans
      (fst_image_inZ_eq_curve hdim hamp n hn hh0 hNS t D K hKc s hD hs j q w hS φ)
  refine ⟨Z, ⟨hZ, fun l => ?_, fun l => ?_, fun y k l hk hy => ?_, fun y l hy h2y => ?_, ?_, ?_⟩⟩
  · obtain ⟨c, hc⟩ := exists_inZ_fibre_subset hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 q φ hφ l
    exact ⟨c, fun y hy => hc ((key y l).1 hy)⟩
  · refine (finite_inZ_fibre hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 q φ hφ l).1.subset ?_
    exact fun y hy => (key y l).1 hy
  · exact (key _ l).2 (inZ_mul_of_mem_kernelSet L φ q hk ((key y l).1 hy))
  · exact (key _ l).2
      (inZ_inv hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 q φ hφ ((key y l).1 hy) h2y)
  · rw [hset]
    exact fst_image_inZ_eq_curve hdim hamp n hn hh0 hNS t D K hKc s hD hs j q w hS φ
  · rw [hset]
    exact infinite_snd_image_inZ hdim hamp n hn hh0 hNS t D K hKc s hD hs j q w hS φ hφ
      (by rwa [hcurve])

/-- **`HomIsOneAt` from (G0) and (G) at `t`.** If some `φ : E → Q` were not a multiple of the
canonical `q`, `eigenCorrespondence_of_not_mem_span` would produce an eigenvalue correspondence;
so `Hom(E, Q) = ℂ q`, and `homTwist = dim Hom(E, Q) = 1` (`homTwist_eq_finrank_hom`). -/
theorem homIsOneAt_of (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) (hG0 : DualCurveInfiniteAt X L n t) (hG : NoEigenCorrespondenceAt X L n t) :
    HomIsOneAt X L n t := by
  intro _ _ _ _ D K hKc hD h2 hdeg s hs
  obtain ⟨m, j, q, w, hS, hq, -⟩ :=
    KernelsChiZero.exists_canonical_pencil hdim hamp n hn hh0 hNS t D K hKc s hD hs
  have hall : ∀ φ : lmE _ s ⟶ pushedLineBundle L t (K - D), ∃ c : ℂ, c • q = φ := by
    intro φ
    by_contra hc
    obtain ⟨Z, hZ⟩ := eigenCorrespondence_of_not_mem_span hdim hamp n hn hh0 hNS t D K hKc s hD
      hs h2 (hG0 D K hKc hD h2 hdeg) j q w hS hq φ fun c h => hc ⟨c, h.symm⟩
    exact hG D K hKc hD h2 hdeg Z hZ
  rw [homTwist_eq_finrank_hom hdim t D K s hs, KernelsPicZero.finrank_hom_linearOverBase]
  exact (finrank_eq_one_iff_of_nonzero' q hq).2 hall

/-- **`hom(E, Q) = 1` on the generic curve, from (G0), (G) and (C).** (G0) and (G) give it
outside countably many hypersurfaces (`homIsOneAt_of`); (C) turns this into a single
hypersurface (`exists_poly_of_constructible`). -/
theorem homIsOneAt_generic_of (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (hG0 : GlobalDualCurveInfinite X L n) (hG : GlobalNoEigenCorrespondence X L n)
    (hC : HomLocusConstructible X L n) :
    Generically X L n (fun t => IsSmoothCurveOfGenus X L t (n + 1) → HomIsOneAt X L n t) := by
  obtain ⟨b, Q, hb, hQ, hbad⟩ := hG
  obtain ⟨F, hF, hFc⟩ := exists_poly_of_constructible (hC b hb) Q hQ fun c hc hcS =>
    hcS.2 (homIsOneAt_of hdim hamp n hn hh0 hNS _ (hG0 _ hcS.1) (hbad c hc hcS.1))
  refine (GenericAlg.generically_iff _).2 ⟨b, F, hb, hF, fun c hc hsm => ?_⟩
  by_contra h
  exact hFc c hc ⟨hsm, h⟩

/-- **The Petri property for pencils in every degree on the generic curve, from (G0), (G) and
(C)** (`PencilChiZero.petri_of_homIsOne_generic`). -/
theorem petri_pencils_degree_gMinusOne_of (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (hG0 : GlobalDualCurveInfinite X L n) (hG : GlobalNoEigenCorrespondence X L n)
    (hC : HomLocusConstructible X L n) :
    Generically X L n (fun t =>
      IsSmoothCurveOfGenus X L t (n + 1) ∧ ∀ d : ℕ, PetriCondition' (curveOf X L t) 1 d) :=
  petri_of_homIsOne_generic hdim hamp hn hh0 hNS
    (homIsOneAt_generic_of hdim hamp n hn hh0 hNS hG0 hG hC)

end Proofs

end AbelianPetri.DegreeGMinusOne
