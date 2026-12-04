/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import Mordell.AbelianVariety.PicZero
import StacksFrontier.AlgebraicGeometry.Curves.ZetaFunction.LinearSystem
import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.Basic
import StacksFrontier.AlgebraicGeometry.RegularSectionSequence.Basic
import StacksFrontier.AlgebraicGeometry.Ample.Defs
import AbelianPetri.Numerics

/-!
# The statement of the thesis

M. Paris, *La proprietà di Petri per curve su superfici abeliane* (Roma, 2000), Teorema p. 1.

## Curves

A smooth projective curve is `f : C ⟶ Spec Ω` with `[IsProper f] [Smooth f] [IsCurve Ω f]`
(the setting of `Stacks.Zeta`). A line bundle `A` is given by a divisor `D` on closed points,
and `H⁰(C, A)` by the Riemann–Roch space `L(D) ⊆ ℂ(C)` (`Stacks.Zeta.rrSpace`;
`Stacks.Zeta.finrank_rrSpace` identifies its dimension with `h⁰` of the class of `D`).
The Petri map `μ₀ : H⁰(A) ⊗ H⁰(K_C ⊗ A^∨) → H⁰(K_C)` is then multiplication of rational
functions `L(D) ⊗ L(K - D) → L(K)` for a canonical divisor `K`.

A canonical divisor is characterised numerically: `deg K = 2g - 2` and `h⁰(K) = g`. On a
smooth projective curve these determine the canonical class (by Riemann–Roch a divisor of
degree `2g - 2` with `h⁰ ≥ g` has `h⁰(K_C - K) ≥ 1` in degree `0`, so `K ~ K_C`); proving
that the dualizing sheaf `Stacks.Duality.dualizingSheafOverField` has such a divisor is part
of the work, not of the statement.

## The surface

`X` is an abelian surface over `ℂ`: an abelian variety (`IsAbelianVariety`, Stacks) of
dimension `2`. The polarisation is an ample invertible module `L` with `h⁰(X, L) = n ≥ 2`,
and `NS(X) = ℤ c₁(L)` is written `Pic X = ℤ [L] + Pic⁰ X` with Mordell's `Faltings.picZero`.
Since `L` then generates `NS(X)` it is primitive, so the polarisation has type `(1, n)`
(`χ(L) = L²/2 = n` and `L` has no higher cohomology).

The curves of `|L|` are the zero schemes of the global sections `t` of `L`
(`Stacks.RegularSectionSequence.zeroScheme`). *Generic* means: for every `t` outside a proper
Zariski-closed subset of `H⁰(X, L)`, written as the nonvanishing of a nonzero polynomial in
the coordinates of a basis.
-/

open AlgebraicGeometry CategoryTheory TensorProduct Stacks.Zeta

universe u

namespace AbelianPetri

/-! ### Curves -/

section Curve

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {C : Scheme.{u}} (f : C ⟶ Spec (.of Ω))

/-- A smooth projective curve over `Ω`, in the form `Stacks.Zeta` works with. -/
def IsSmoothProjectiveCurve : Prop :=
  IsProper f ∧ Smooth f ∧ IsCurve Ω f ∧ IsLocallyNoetherian C

variable [IsProper f] [Smooth f] [IsCurve Ω f] [IsLocallyNoetherian C]

/-- The degree of a divisor on closed points. Over an algebraically closed field every closed
point has residue degree one. -/
def divDeg (D : ClosedPoint C →₀ ℤ) : ℤ := D.sum fun _ m => m

/-- `h⁰(C, 𝒪_C(D)) = dim L(D)`. -/
noncomputable def h0 (D : ClosedPoint C →₀ ℤ) : ℕ :=
  letI := Stacks.Zeta.ffAlg f
  Module.finrank Ω (Stacks.Zeta.rrSpace f D)

/-- `K` is a canonical divisor: `deg K = 2g - 2` and `h⁰(K) = g`. -/
def IsCanonicalDivisor (K : ClosedPoint C →₀ ℤ) : Prop :=
  divDeg K = 2 * (genus f : ℤ) - 2 ∧ h0 f K = genus f

/-- **The Petri map** `μ₀(C, A) : H⁰(A) ⊗ H⁰(K_C ⊗ A^∨) → H⁰(K_C)`, for `A = 𝒪_C(D)` and
`K_C = 𝒪_C(K)`: multiplication `L(D) ⊗ L(K - D) → ℂ(C)` (it lands in `L(K)`). -/
noncomputable def petriMap (D K : ClosedPoint C →₀ ℤ) :
    letI := Stacks.Zeta.ffAlg f
    Stacks.Zeta.rrSpace f D ⊗[Ω] Stacks.Zeta.rrSpace f (K - D) →ₗ[Ω] C.functionField :=
  letI := Stacks.Zeta.ffAlg f
  TensorProduct.lift ((LinearMap.mul Ω C.functionField).compl₁₂
    (Stacks.Zeta.rrSpace f D).subtype (Stacks.Zeta.rrSpace f (K - D)).subtype)

/-- **Brill–Noether non-existence** in dimension `r` and degree `d`: no line bundle `A` with
`h⁰(C, A) = r + 1` and `deg A = d`. -/
def NoLineBundle (r d : ℕ) : Prop :=
  ∀ D : ClosedPoint C →₀ ℤ, divDeg D = d → h0 f D ≠ r + 1

/-- **The Petri condition** in dimension `r` and degree `d`: `μ₀(C, A)` is injective for every
line bundle `A` with `h⁰(C, A) = r + 1` and `deg A = d`. -/
def PetriCondition (r d : ℕ) : Prop :=
  ∀ D K : ClosedPoint C →₀ ℤ, IsCanonicalDivisor f K → divDeg D = d → h0 f D = r + 1 →
    Function.Injective (petriMap f D K)

end Curve

/-- `NoLineBundle` for a curve that is known to be smooth and projective by a proof rather
than by instances. -/
def NoLineBundle' {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {C : Scheme.{u}}
    (f : C ⟶ Spec (.of Ω)) (r d : ℕ) : Prop :=
  ∀ [IsProper f] [Smooth f] [IsCurve Ω f] [IsLocallyNoetherian C], NoLineBundle f r d

/-- `PetriCondition` for a curve that is known to be smooth and projective by a proof. -/
def PetriCondition' {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {C : Scheme.{u}}
    (f : C ⟶ Spec (.of Ω)) (r d : ℕ) : Prop :=
  ∀ [IsProper f] [Smooth f] [IsCurve Ω f] [IsLocallyNoetherian C], PetriCondition f r d

/-! ### The surface and its linear system -/

section Surface

variable (X : Over (Spec (.of ℂ))) (L : X.left.Modules)

/-- The ring map `ℂ → Γ(X, 𝒪_X)`, through which `ℂ` acts on sections. -/
noncomputable def scalars : ℂ →+* Γ(X.left, ⊤) :=
  ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ X.hom.appTop).hom

/-- The curve `C_t ∈ |L|` cut out by a section `t`, with its map to `Spec ℂ`. -/
noncomputable def curveOf (t : Γ(L, ⊤)) :
    (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme ⟶ Spec (.of ℂ) :=
  (Stacks.RegularSectionSequence.zeroScheme X.left L t).subschemeι ≫ X.hom

/-- `C_t` is a smooth projective curve of genus `g`. -/
def IsSmoothCurveOfGenus (t : Γ(L, ⊤)) (g : ℕ) : Prop :=
  IsSmoothProjectiveCurve (curveOf X L t) ∧ genus (curveOf X L t) = g

/-- A property of sections of `L` holds **generically**: there are a basis `b` of `H⁰(X, L)`
over `ℂ` and a nonzero polynomial `Q` such that the property holds at `∑ cᵢ bᵢ` whenever
`Q(c) ≠ 0`. -/
def Generically (n : ℕ) (P : Γ(L, ⊤) → Prop) : Prop :=
  ∃ (b : Fin n → Γ(L, ⊤)) (Q : MvPolynomial (Fin n) ℂ),
    (∀ t : Γ(L, ⊤), ∃ c : Fin n → ℂ, t = ∑ i, scalars X (c i) • b i) ∧
    (∀ c : Fin n → ℂ, ∑ i, scalars X (c i) • b i = 0 → c = 0) ∧
    Q ≠ 0 ∧
    ∀ c : Fin n → ℂ, MvPolynomial.eval c Q ≠ 0 → P (∑ i, scalars X (c i) • b i)

end Surface

/-- **Teorema** (p. 1). Let `X` be a complex abelian surface with an ample line bundle `L`,
`h⁰(X, L) = n ≥ 2`, such that `NS(X) = ℤ c₁(L)` (so the polarisation has type `(1, n)` and
every smooth `C ∈ |L|` has genus `g = n + 1`). Then

1. on every smooth `C ∈ |L|` (the zero scheme of a *nonzero* section: the zero section cuts
   out all of `X`, which is smooth but not a curve), if `ρ(g, r, d) < -r(r + 2)` there is no line
   bundle `A` with
   `h⁰(C, A) = r + 1` and `deg A = d` (Corollario 2.2);
2. on the generic `C ∈ |L|`, which is smooth, for `d ≠ g - 1` the Petri map `μ₀(C, A)` is
   injective for every line bundle `A` with `h⁰(C, A) = r + 1` and `deg A = d`
   (Proposizione 3.2, with the reduction to base-point-free `A` of p. 8).

As written here this is the thesis's claim, with one difference of form: for `ρ < 0` the thesis
also says no such `A` exists; here that clause is not stated separately (Petri injectivity gives
`ρ ≥ 0` through Riemann–Roch once a canonical divisor exists). The gaps the formalization found in
the thesis's proof (the case `d > g - 1`, base-point reductions landing in degree `g - 1`) are
closed in `docs/formalized.md`. -/
def MainTheorem : Prop :=
  ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
    topologicalKrullDim X.left = 2 →
  ∀ (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L],
    Scheme.Modules.IsAmple X.left L →
  ∀ n : ℕ, 2 ≤ n → Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n →
    (∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
      c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
        (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
        Faltings.picZero ℂ X) →
    -- 1. every smooth curve of `|L|`
    (∀ t : Γ(L, ⊤), t ≠ 0 → Smooth (curveOf X L t) →
      IsSmoothCurveOfGenus X L t (n + 1) ∧
      ∀ r d : ℕ, 1 ≤ r → rho (n + 1) r d < -(r * (r + 2)) →
        NoLineBundle' (curveOf X L t) r d) ∧
    -- 2. the generic curve of `|L|`
    Generically X L n (fun t =>
      IsSmoothCurveOfGenus X L t (n + 1) ∧
      ∀ r d : ℕ, 1 ≤ r → d ≠ n → PetriCondition' (curveOf X L t) r d)

end AbelianPetri
