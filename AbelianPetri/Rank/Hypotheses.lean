/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Rank.Reduction
import AbelianPetri.Rigidity.AssemblyRigidity
import AbelianPetri.Spectral.GaloisData
import AbelianPetri.Rank.PointDefinable

/-!
# Gonal components of the incidence, and the two named hypotheses (H_KLM), (H_U)

Definitions for the higher-rank programme at degree `g - 1` (`h⁰(A) = r + 1`, `deg A = n`,
`g = n + 1`), item W1d of the plan. Paper: `paper/degree-g-1.pdf`, §on higher rank: Prop.
`prop:fm`, Lemma `lem:gonal`, Lemma `lem:U`, Thm `thm:hrk`. Nothing deep is proved here: the
file fixes the statements that later files prove (`NoGonalSecondHomAt`) or assume (`HypKLM`,
`HypU`).

Notation. `Z = {(a, l) : Hom(P_a, ker(φ - l q)) ≠ 0} ⊂ X × 𝔸¹` is the incidence of a second
homomorphism `φ : E → Q`, `φ ∉ ℂ q` (`PencilIncidenceFibres.InZ`); `φ_L = KL.phi X L`;
`D_B ⊂ X̂` is the dual curve of `B = K - D` (on `X`: `DegreeGMinusOne.dualCurve`, the points
`a` with `φ_L(a) ≠ 0` and `h⁰(B ⊗ P_a^∨) ≠ 0`); `Ĥ` is the class of `D_B` (Prop. `prop:fm`).
"Dimension" is transcendence degree over the field `k₁` of a `Spectral.GaloisData`.

## Definitions

* `fibreClasses X L Z₀ l = φ_L(Z₀_l)`: the classes in the fibre of `Z₀` over `l`.
* `IsGonal X L k Z₀`: `Z₀ ⊂ X × 𝔸¹` is a gonal curve of degree `k` with poles over `K(L)`:
  finite fibres, dominant over `𝔸¹`, `k` classes (none of them `0`) over all but finitely many
  `l`, only finitely many classes over two different `l` (so `l` is a rational function on the
  class curve, not a correspondence), and its closure at `l = ∞` (the set `Zinf` in the
  coordinate `u = 1 / l`) meets `u = 0` only over `K(L) = ker φ_L`.
* `OrbitFinite G y x`: the point `x` of `X` (typically non-closed: the generic point of a curve)
  has a finite orbit under the `σ ∈ Aut(ℂ/k₁)` fixing `y₁, …, y_m`, acting by `G.Θ σ`; i.e.
  `x` is defined over a finite extension of `k₁(y)`.
* `HypU X L n`, `HypKLM X L n`: the two hypotheses below.
* `NoGonalSecondHomAt X L n r k t`: no base-point-free `g^r_n` on `C_t` has a second
  homomorphism `φ` with an integral component `Z₀` of its incidence that is `IsGonal k` and has
  two different `X`-coordinates. This is the target the later files prove (unconditionally for
  `k = 1`, from (H_U) for `k = 2`, from (H_KLM) and (H_U) for `k ≥ 3`); it is not assumed.

## (H_KLM): what it says, and what it follows from

`HypKLM X L n`: for every `GaloisData G`, every `k ≥ 3`, every smooth `C_t ∈ |L|`
(`t = ∑ cᵢ bᵢ`) with a base-point-free `A = 𝒪(D)` of degree `n`, `h⁰(A) = r + 1`, and every
integral `Z₀ ⊂ X × 𝔸¹` that is `IsGonal k` and whose generic point maps into the closure of the
dual curve of `B = K - D`: the point `genPt Z₀` of `X` is defined, up to finite ambiguity, over
`k₁(y₁, …, y_{2k-4})` for some complex numbers `yᵢ`. In words: the zero-sum `k`-gonal dual
curves with poles over the origin move in a family of dimension `≤ 2k - 4`.

Derivation, for `X`, `L`, `n` as in the final theorem (`dim X = 2`, `L` ample, `h⁰(L) = n`,
`NS(X) = ℤ c₁(L)`; then every smooth `C_t` has genus `n + 1`, so `deg A = g - 1`):

1. **Prop. `prop:fm`** (FM transform, proved in the paper from Mukai): `D_B` is an integral curve
   on `X̂` whose class `Ĥ` generates `NS(X̂) = ℤ Ĥ`. `genPt Z₀` is not a closed point (a
   vertical `Z₀` has one class per fibre, and `k ≥ 3`), so it is the generic point of a curve
   `Γ ⊂ φ_L⁻¹(D_B)` with `φ_L(Γ) = D_B`.
2. **The argument of Lemma `lem:gonal`** (the paper's proof, not its statement, which is about
   the `l` of a `φ`): by `birational` the eigenvalue `l` is a rational function on `D_B`, of
   degree `k` on the normalization by `degree`; by `infty` (and properness of `φ_L`) its poles lie
   over `0 ∈ X̂`; so the sum of the fibres, a morphism `ℙ¹ → X̂`, is constant, equal to `0` at
   `∞`: `(D_B, |l|)` is a zero-sum `g¹_k` on a curve of class `Ĥ`, a point of `𝒫_k`.
3. **[KLM, Thm 5.3]** (Knutsen–Lelli-Chiesa–Mongardi, ineq. (15)), applied on `X̂` to `Ĥ`
   (not a sum of non-trivial effective classes since `NS(X̂) = ℤ Ĥ`; no genericity of the surface
   is needed), after stratifying by geometric genus, and to the translates of `𝒫_k` (finite
   fibres: a translation is fixed up to `k`-torsion by the sum of a fibre): `dim 𝒫_k + 2 ≤ 2k - 2`,
   so `dim 𝒫_k ≤ 2k - 4` (as the referee corrects Thm `thm:hrk`, §1 of the report).
4. **Descent to `k₁`.** `𝒫_k` is defined intrinsically by `(X, L)`, so over a finite extension
   `k₂` of `k₁` over which `(X, L)` has a model (field of moduli; any two semilinear actions with
   `(Θ σ)^* L ≅ L` that respect the group law differ by the finite group `Aut(X, L)`). The point
   `[D_B]` of a `k₂`-variety of dimension `≤ 2k - 4` is algebraic over `k₂(y)` for `2k - 4`
   numbers `y`, so `Γ` has finitely many conjugates, and the `G`-orbit of `genPt Z₀` under
   `Aut(ℂ/k₁(y))` is finite.

What it is **not**: it is not KLM's statement (which is about an arbitrary reduced family of
irreducible curves of a fixed geometric genus with a `g¹_k`); it is its consequence for the
curves `D_B` through `0` carrying a `g¹_k` whose polar divisor lies over `0`, through Prop.
`prop:fm` and the proof of Lemma `lem:gonal`. It is weaker than KLM in that respect, and it does
not restrict `k ≤ r + 1` (KLM holds for every `k`). It uses neither Lemma `lem:U` nor [AIK].

## (H_U): what it says, and what it follows from

`HypU X L n`: for every coordinate basis `b` of `H⁰(L)`, every `GaloisData G` for `b`, every
non-closed point `x` of `X` with `OrbitFinite G y x`, and every smooth `C_t`, `t = ∑ cᵢ bᵢ`, of
genus `n + 1` with a base-point-free `A = 𝒪(D)` of degree `n`, `h⁰(A) = r + 1 ≥ 2`, whose dual
curve has `x` in its closure: the ratios `cᵢ / cⱼ` are algebraic over `k₁(y, y')` for some
`n - 2r` further numbers `y'`. In words: the curves of `|L|` carrying such an `A` with a given
dual curve form a family of projective dimension `≤ n - 2r`.

Derivation (same `X`, `L`, `n`; `s = r + 1`):

1. **Lemma `lem:U`** (proved in the paper from **Bezrukavnikov's dimension formula** for affine
   Springer fibres [KL, Be], with Teissier's lemma and Milnor's formula; refereed but not checked
   by anyone else, and not in the literature): on an integral curve `D` on a smooth surface, the
   rank-one torsion-free sheaves whose fibre at a point of multiplicity `≥ s` has dimension
   `≥ s` form a set of codimension `≥ s(s-1)/2` in the compactified Jacobian. Used only in the
   weakened form `codim ≥ 2s - 3` (`s(s-1)/2 ≥ 2s - 3` for every `s`, strict from `s = 4`).
2. **The dimension of the compactified Jacobian** `J̄(D) = p_a(D) = g` for the integral planar
   curve `D = D_B` (Altman–Iarrobino–Kleiman), used inside the globalization step of Lemma
   `lem:U` (`J̄` of the partial normalization).
3. **Prop. `prop:fm`**: `x` non-closed in the closure of the dual curve determines
   `D_B = φ_L(closure x)`; the pairs `(C, A)` with this `D_B` inject (`M ≅ M̂`) into the sheaves
   `Q̂` on `D_B` with `dim Q̂ ⊗ k(0) = h⁰(B) = r + 1 ≤ mult_0 D_B`; so they form a set of
   dimension `≤ g - (2s - 3) = n - 2r + 2`.
4. **Translations**: that set is invariant under translating `(C, A)` by `X` (`D_B` does not
   move), and a translate stays in `|L|` only by `K(L)`, finite; so the curves `C_t ∈ |L|` form a
   set of projective dimension `≤ n - 2r`. As `b` is a basis, `c ↦ [∑ cᵢ bᵢ]` identifies it with
   a subset of `ℙ^{n-1}`.
5. **Descent**: that subset is stable under the finite-index subgroup of `Aut(ℂ/k₁(y))` fixing
   `x` (`G.Θ σ` transports `(C_{σ c}, A^σ)` to `(C_c, A)`, by `map_support`), so the
   `k₁(y)`-locus of `c` has dimension `≤ n - 2r`. Truncated subtraction is harmless: Clifford
   gives `2r ≤ n` for every `A` of the premises.

What it is **not**: it is not weaker than Lemma `lem:U` in its inputs, only in the codimension
(`2s - 3` instead of `s(s-1)/2`): it uses Lemma `lem:U` **plus** Prop. `prop:fm` **plus** the
AIK dimension of `J̄`. The case `k = 2` uses only its weakest instance (`codim ≥ 1`, `s = 2`
on paper; here: the ratios have transcendence degree `≤ n - 2` over `k₁(y)`).

## Deviation from the plan: `IsCoordBasis b` in (H_U)

The plan's `HypU` quantified over every `b : Fin n → Γ(L)`. That statement is **false** for
`n ≥ 3`: take `b = (b₁, …, b₁)` with `C₀ = Z(b₁)` smooth of genus `n + 1` carrying a
base-point-free `g¹_n` (a general curve of genus `≥ 4` has one), `x` the generic point of a
component of its dual curve and `y` with `OrbitFinite G y x`; every `c` with `∑ cᵢ ≠ 0` gives
`C₀` again, and a `c` with algebraically independent entries over `k₁(y)` has ratios of
transcendence degree `n - 1 > n - 2r`. With `b` a coordinate basis the map `c ↦ C_c` is the
projective coordinate chart and the derivation above applies. `HypKLM` needs no such clause (its
conclusion does not involve `c`).

## Not vacuous, not stronger than the cited results

* **Neither is vacuous.** For both, the premises are met by every actual `(C_t, A)` with infinite
  dual curve (and, for (H_KLM), by every component `Z₀` produced from a `φ ∉ ℂ q` by the later
  file W2b); `OrbitFinite G y x` is met for some `y` by every `x` (later file W1f, for `G` from
  `exists_galoisData_model`). The conclusions are real restrictions when `k₁` is countable: the
  generic `c` of `ℂⁿ` has `n - 1` algebraically independent ratios
  (`GenericOver.exists_nonvanishing_ratios_independent`), more than `n - 2r`; and a curve of `X`
  through a point of transcendence degree `2` has no `OrbitFinite` over `0` numbers.
* **Not stronger than the cited results**, provided the derivations above, for `X`, `L`, `n` with
  the hypotheses of the final theorem. Both are stated for an arbitrary `GaloisData G`; step 4 of
  (H_KLM) and step 5 of (H_U) say why an arbitrary `G` is enough (an arbitrary `G` differs from
  the twist of a model by the finite group `Aut(X, L)`). This reduction to a model is a paper
  argument (field of moduli of a polarized abelian surface), not formalized.
* **Doubt to record.** (H_KLM) is asked for every `Z₀` with `IsGonal k` meeting the dual curve,
  not only for components of a `φ`-incidence. The derivation uses of `Z₀` only the clauses of
  `IsGonal`, which is why `birational` and `infty` are fields. If a later file needs (H_KLM) for
  sets whose `l` is not birational on `D_B`, the derivation no longer applies (a correspondence
  of bidegree `(e, k)` gives the class `eĤ`, not primitive).

## Proved here (sanity lemmas)

* `OrbitFinite.mono`, `OrbitFinite.append_left`, `OrbitFinite.append_right`: more fixed numbers,
  smaller orbit; `OrbitFinite.of_fixed`: a point fixed by every `Θ σ` fixing `y`.
* `IsGonal.one_le`: `k ≥ 1`; `IsGonal.k_le`: `k ≤ N` when every fibre is carried by `N` classes
  (for the incidence of `φ`, `N = r + 1`, `PencilIncidenceFibres.classes_inZ_fibre`);
  `IsGonal.eq`: `k` is determined by `Z₀`; `IsGonal.exists_ne`: for `k ≥ 2` two points of one
  fibre with different classes, hence different `X`-coordinates (the second clause of
  `NoGonalSecondHomAt`).

## Not proved here

* That (H_KLM) and (H_U) are true: they stand for [KLM, Thm 5.3] and for Lemma `lem:U`
  (Bezrukavnikov's formula); the derivations above are on paper only.
* That a `φ ∉ ℂ q` produces an `IsGonal k` component with `1 ≤ k ≤ r + 1` (W2b), zero-sum for
  `k = 2` (W2c), and `OrbitFinite` for every point (W1f).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory TopologicalSpace
  Stacks.Zeta
open scoped CategoryTheory.MonObj

namespace AbelianPetri.Rank

open PencilFamily DegreeGMinusOne IncidenceScheme KLVanish PencilIncidenceFibres PencilChiZero

attribute [local instance] AlgebraicGeometry.modulesLinear

section Gonal

variable (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- The classes `φ_L(a)` of the points `a` of `Z₀` over `l`. -/
def fibreClasses (Z₀ : Closeds (fam X)) (l : ℂ) : Set (Stacks.Picard.ofScheme X.left) :=
  KL.phi X L '' {a | PtIn X Z₀ a l}

/-- **A gonal curve of degree `k` in `X × 𝔸¹`, with poles over `K(L)`.** Finite fibres,
dominant over `𝔸¹`, `k` classes (none of them `0`) over all but finitely many `l`, finitely many
classes over two different `l` (so `l` is a rational function on the class curve), and the
closure at `l = ∞` (`Zinf`, in the coordinate `u = 1 / l`) meets `u = 0` only over `K(L)`. -/
structure IsGonal (k : ℕ) (Z₀ : Closeds (fam X)) : Prop where
  fibre_finite : ∀ l : ℂ, {a | PtIn X Z₀ a l}.Finite
  dominant : {l : ℂ | ∃ a, PtIn X Z₀ a l}.Infinite
  degree : ∀ᶠ l in Filter.cofinite,
    (fibreClasses X L Z₀ l).ncard = k ∧ (0 : Stacks.Picard.ofScheme X.left) ∉ fibreClasses X L Z₀ l
  birational : {c | ∃ l l' : ℂ, l ≠ l' ∧ c ∈ fibreClasses X L Z₀ l ∧
    c ∈ fibreClasses X L Z₀ l'}.Finite
  infty : ∃ Zinf : Closeds (fam X), (∀ a (u : ℂ), u ≠ 0 → (PtIn X Zinf a u ↔ PtIn X Z₀ a u⁻¹)) ∧
    ∀ a, PtIn X Zinf a 0 → a ∈ KL.kernelSet X L

end Gonal

section Orbit

variable {X : Over (Spec (.of ℂ))} [GrpObj X] {L : X.left.Modules} {n : ℕ}
  {b : Fin n → Γ(L, ⊤)}

/-- **`x` is defined over a finite extension of `k₁(y)`**: its orbit under the `σ ∈ Aut(ℂ/k₁)`
fixing `y₁, …, y_m`, acting by `G.Θ σ`, is finite. -/
def OrbitFinite (G : Spectral.GaloisData X L b) {m : ℕ} (y : Fin m → ℂ) (x : X.left) : Prop :=
  {x' | ∃ σ : G.Gal, (∀ i, σ (y i) = y i) ∧ G.Θ σ x = x'}.Finite

end Orbit

section Hyp

variable (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ)

/-- **(H_U): the curves of `|L|` with a given dual curve, on the side of `X`.** For a
coordinate basis `b` of `H⁰(L)`, Galois data `G` for `b`, a non-closed point `x` of `X` defined
over a finite extension of `k₁(y)`, and a smooth `C_t`, `t = ∑ cᵢ bᵢ`, of genus `n + 1`
carrying a base-point-free `A = 𝒪(D)` of degree `n` with `h⁰(A) = r + 1 ≥ 2` whose dual curve
has `x` in its closure: the ratios `cᵢ / cⱼ` are algebraic over `k₁(y, y')` for `n - 2r`
further numbers `y'`. It follows from Lemma `lem:U` (Bezrukavnikov's dimension formula),
weakened to codimension `2s - 3`, **plus** Prop. `prop:fm` **plus** the AIK dimension of the
compactified Jacobian; see the module docstring. -/
def HypU : Prop :=
  ∀ (b : Fin n → Γ(L, ⊤)), GenericAlg.IsCoordBasis b →
  ∀ (G : Spectral.GaloisData X L b), PointDefinable.HasModel G →
  ∀ {m : ℕ} (y : Fin m → ℂ) (x : X.left),
    Rigidity.IsNonRationalPoint X x → OrbitFinite G y x →
  ∀ (c : Fin n → ℂ) (r : ℕ), 1 ≤ r →
    IsSmoothCurveOfGenus X L (GenericAlg.comb b c) (n + 1) →
  ∀ [IsProper (curveOf X L (GenericAlg.comb b c))] [Smooth (curveOf X L (GenericAlg.comb b c))]
    [IsCurve ℂ (curveOf X L (GenericAlg.comb b c))]
    [IsLocallyNoetherian
      (Stacks.RegularSectionSequence.zeroScheme X.left L (GenericAlg.comb b c)).subscheme]
    (D K : ClosedPoint
      (Stacks.RegularSectionSequence.zeroScheme X.left L (GenericAlg.comb b c)).subscheme →₀ ℤ),
    IsCanonicalDivisor (curveOf X L (GenericAlg.comb b c)) K →
    IsBasePointFree (curveOf X L (GenericAlg.comb b c)) D →
    h0 (curveOf X L (GenericAlg.comb b c)) D = r + 1 → divDeg D = n →
    x ∈ closure (KLVanish.pointOf X '' dualCurve X L (GenericAlg.comb b c) D K) →
    ∃ y' : Fin (n - 2 * r) → ℂ, ∀ i j, c j ≠ 0 →
      IsAlgebraic (IntermediateField.adjoin G.k₁ (Set.range (Fin.append y y'))) (c i / c j)

/-- **(H_KLM): zero-sum `k`-gonal dual curves move in dimension `≤ 2k - 4`, on the side of
`X`.** For Galois data `G`, `k ≥ 3`, a smooth `C_t`, `t = ∑ cᵢ bᵢ`, with a base-point-free
`A = 𝒪(D)` of degree `n`, `h⁰(A) = r + 1`, and an integral `Z₀ ⊂ X × 𝔸¹` that is `IsGonal k`
with generic point over the closure of the dual curve: `genPt Z₀` is defined over a finite
extension of `k₁(y)` for `2k - 4` numbers `y`. It follows from [KLM, Thm 5.3] **plus** Prop.
`prop:fm` (`D_B` integral of primitive class `Ĥ`) **plus** the proof of Lemma `lem:gonal`
(poles over `0` give zero-sum); see the module docstring. -/
def HypKLM : Prop :=
  ∀ (b : Fin n → Γ(L, ⊤)) (G : Spectral.GaloisData X L b), PointDefinable.HasModel G →
  ∀ (k : ℕ), 3 ≤ k →
  ∀ (c : Fin n → ℂ) (r : ℕ),
  ∀ [IsProper (curveOf X L (GenericAlg.comb b c))] [Smooth (curveOf X L (GenericAlg.comb b c))]
    [IsCurve ℂ (curveOf X L (GenericAlg.comb b c))]
    [IsLocallyNoetherian
      (Stacks.RegularSectionSequence.zeroScheme X.left L (GenericAlg.comb b c)).subscheme]
    (D K : ClosedPoint
      (Stacks.RegularSectionSequence.zeroScheme X.left L (GenericAlg.comb b c)).subscheme →₀ ℤ),
    IsCanonicalDivisor (curveOf X L (GenericAlg.comb b c)) K →
    IsBasePointFree (curveOf X L (GenericAlg.comb b c)) D →
    h0 (curveOf X L (GenericAlg.comb b c)) D = r + 1 → divDeg D = n →
  ∀ (Z₀ : Closeds (fam X)) [IsIntegral (redSub Z₀)], IsGonal X L k Z₀ →
    Rigidity.genPt X Z₀ ∈
      closure (KLVanish.pointOf X '' dualCurve X L (GenericAlg.comb b c) D K) →
    ∃ y : Fin (2 * k - 4) → ℂ, OrbitFinite G y (Rigidity.genPt X Z₀)

/-- **No gonal second homomorphism of degree `k` at `t`**: no base-point-free `g^r_n` on `C_t`
has a second homomorphism `φ ∉ ℂ q` whose incidence has an integral component `Z₀` with
`IsGonal k` and two different `X`-coordinates. The target of the later files; not assumed. -/
def NoGonalSecondHomAt (r k : ℕ) (t : Γ(L, ⊤)) : Prop :=
  ∀ [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ),
    IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
    h0 (curveOf X L t) D = r + 1 → divDeg D = n →
    ∀ (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections), IsLMData L t D s →
    ∀ {m : ℕ} (j : trivialSheaf X.left m ⟶ lmE _ s)
      (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0),
      (ShortComplex.mk j q w).ShortExact → q ≠ 0 →
    ∀ φ : lmE _ s ⟶ pushedLineBundle L t (K - D), (∀ c : ℂ, φ ≠ c • q) →
    ∀ Z : Set (fam X), (∀ a l, PtIn X Z a l ↔ InZ L φ q a l) →
    ∀ (Z₀ : Closeds (fam X)) [IsIntegral (redSub Z₀)], (Z₀ : Set (fam X)) ⊆ Z →
      ¬ (IsGonal X L k Z₀ ∧ ∃ a a' l l', PtIn X Z₀ a l ∧ PtIn X Z₀ a' l' ∧ a ≠ a')

end Hyp

/-! ### Sanity lemmas -/

namespace OrbitFinite

variable {X : Over (Spec (.of ℂ))} [GrpObj X] {L : X.left.Modules} {n : ℕ}
  {b : Fin n → Γ(L, ⊤)} {G : Spectral.GaloisData X L b} {x : X.left}

/-- More fixed numbers, smaller orbit. -/
theorem mono {m m' : ℕ} {y : Fin m → ℂ} {y' : Fin m' → ℂ} (h : Set.range y ⊆ Set.range y')
    (hx : OrbitFinite G y x) : OrbitFinite G y' x := by
  refine hx.subset ?_
  rintro x' ⟨σ, hσ, rfl⟩
  refine ⟨σ, fun i => ?_, rfl⟩
  obtain ⟨j, hj⟩ := h ⟨i, rfl⟩
  rw [← hj, hσ j]

theorem append_left {m m' : ℕ} {y : Fin m → ℂ} (z : Fin m' → ℂ) (hx : OrbitFinite G y x) :
    OrbitFinite G (Fin.append y z) x :=
  hx.mono fun _ ⟨i, hi⟩ => ⟨Fin.castAdd m' i, by rw [Fin.append_left, hi]⟩

theorem append_right {m m' : ℕ} (y : Fin m → ℂ) {z : Fin m' → ℂ} (hx : OrbitFinite G z x) :
    OrbitFinite G (Fin.append y z) x :=
  hx.mono fun _ ⟨i, hi⟩ => ⟨Fin.natAdd m i, by rw [Fin.append_right, hi]⟩

/-- A point fixed by every `Θ σ` with `σ` fixing `y` has a finite orbit. -/
theorem of_fixed {m : ℕ} {y : Fin m → ℂ}
    (h : ∀ σ : G.Gal, (∀ i, σ (y i) = y i) → G.Θ σ x = x) : OrbitFinite G y x := by
  refine (Set.finite_singleton x).subset ?_
  rintro x' ⟨σ, hσ, rfl⟩
  exact h σ hσ

end OrbitFinite

namespace IsGonal

variable {X : Over (Spec (.of ℂ))} [GrpObj X] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L] {k : ℕ} {Z₀ : Closeds (fam X)}

theorem fibreClasses_finite (h : IsGonal X L k Z₀) (l : ℂ) :
    (fibreClasses X L Z₀ l).Finite :=
  (h.fibre_finite l).image _

/-- Some `l` has a nonempty fibre and exactly `k` classes. -/
theorem exists_good (h : IsGonal X L k Z₀) :
    ∃ l, (∃ a, PtIn X Z₀ a l) ∧ (fibreClasses X L Z₀ l).ncard = k := by
  have hfin := Filter.eventually_cofinite.1 h.degree
  obtain ⟨l, hl, hl'⟩ := (h.dominant.sdiff hfin).nonempty
  exact ⟨l, hl, (not_not.1 hl').1⟩

/-- **`k ≥ 1`.** -/
theorem one_le (h : IsGonal X L k Z₀) : 1 ≤ k := by
  obtain ⟨l, ⟨a, ha⟩, hk⟩ := h.exists_good
  rw [← hk]
  exact (Set.ncard_pos (h.fibreClasses_finite l)).2 ⟨_, a, ha, rfl⟩

/-- **`k` is at most the number of classes carrying a fibre**: for the incidence of a `φ` with
`h⁰(A) = r + 1`, `N = r + 1`. -/
theorem k_le (h : IsGonal X L k Z₀) {N : ℕ}
    (hN : ∀ l : ℂ, ∃ S : Finset (Stacks.Picard.ofScheme X.left), S.card ≤ N ∧
      ∀ a, PtIn X Z₀ a l → KL.phi X L a ∈ S) : k ≤ N := by
  obtain ⟨l, -, hk⟩ := h.exists_good
  obtain ⟨S, hS, hmem⟩ := hN l
  rw [← hk]
  calc (fibreClasses X L Z₀ l).ncard ≤ (S : Set (Stacks.Picard.ofScheme X.left)).ncard :=
        Set.ncard_le_ncard (by rintro _ ⟨a, ha, rfl⟩; exact hmem a ha) S.finite_toSet
    _ = S.card := Set.ncard_coe_finset S
    _ ≤ N := hS

/-- **`k` is determined by `Z₀`.** -/
theorem eq {k' : ℕ} (h : IsGonal X L k Z₀) (h' : IsGonal X L k' Z₀) : k = k' := by
  obtain ⟨l, hl⟩ := (h.degree.and h'.degree).exists
  exact hl.1.1.symm.trans hl.2.1

/-- **For `k ≥ 2`, a fibre with two different classes**, hence two different `X`-coordinates
(the second clause of `NoGonalSecondHomAt`). -/
theorem exists_ne (h : IsGonal X L k Z₀) (hk : 2 ≤ k) :
    ∃ a a' l, PtIn X Z₀ a l ∧ PtIn X Z₀ a' l ∧ KL.phi X L a ≠ KL.phi X L a' := by
  obtain ⟨l, -, hl⟩ := h.exists_good
  obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨a', ha', rfl⟩, hne⟩ :=
    (Set.one_lt_ncard (h.fibreClasses_finite l)).1 (by omega)
  exact ⟨a, a', l, ha, ha', hne⟩

theorem exists_ne_pt (h : IsGonal X L k Z₀) (hk : 2 ≤ k) :
    ∃ a a' l l', PtIn X Z₀ a l ∧ PtIn X Z₀ a' l' ∧ a ≠ a' := by
  obtain ⟨a, a', l, ha, ha', hne⟩ := h.exists_ne hk
  exact ⟨a, a', l, l, ha, ha', fun h => hne (h ▸ rfl)⟩

end IsGonal

end AbelianPetri.Rank
