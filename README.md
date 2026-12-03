# AbelianPetri

A Lean 4 formalization of M. Paris, *La proprietà di Petri per curve su
superfici abeliane*, PhD thesis, Sapienza Università di Roma, 2000 (advisor
G. Pareschi).

**Theorem.** Let X be a complex abelian surface with NS(X) = ℤ·c₁(H), of type
(1, n) with n ≥ 2, so every smooth C ∈ |H| has genus g = n + 1. Then
1. on every smooth C ∈ |H| there is no g^r_d with ρ(g, r, d) < −r(r + 2)
   (Cor. 2.2);
2. on the generic C ∈ |H|, for d ≠ g − 1, the Petri map
   H⁰(A) ⊗ H⁰(K_C ⊗ A^∨) → H⁰(K_C) is injective for every A with
   h⁰(A) = r + 1 and deg A = d (Prop. 3.2).

## Status

The theorem is **proved**, with no hypothesis left.

| | |
|---|---|
| statement | `AbelianPetri.MainTheorem` ([`AbelianPetri/Statement.lean`](AbelianPetri/Statement.lean)); `MainTheoremFull` adds the clause "no such A exists when ρ < 0" to part 2 |
| proof | `AbelianPetri.mainTheorem : MainTheorem`, `mainTheoremFull : MainTheoremFull` ([`AbelianPetri/Petri/MainProof.lean`](AbelianPetri/Petri/MainProof.lean)) |
| axioms | `propext`, `Classical.choice`, `Quot.sound`; no `sorry` |
| cited results | proved here as well, none assumed: Pareschi's Prop 1.8, Bogomolov's inequality, Bertini, the facts on K(L), the Brill–Noether strata in the relative Picard scheme |
| content addresses | [`registry/`](registry/): the theorem is recorded by [CA](https://github.com/proofinity-it/CA) as *proved* |

## What is formalized

**Part 1 (chapter 2).** For A base point free on a smooth C ∈ |H|, the
Lazarsfeld–Mukai sheaf E_{C,A} is μ_H-stable (Prop 2.1), and Bogomolov's
inequality for it gives ρ ≥ −r(r + 2). Bogomolov's inequality is proved for
μ_H-semistable sheaves on the surface through Riemann–Roch for End F, without
ch₂.

**Part 2 (chapter 3).** Every degree d ≠ g − 1 reduces to a base-point-free A
with deg A < g − 1 (remove base points; for d > g − 1 pass to K_C ⊗ A^∨). For
such A the canonical sequence 0 → 𝒪_X^h → E_{C,A} → i_*(A^∨ ⊗ K_C) → 0 is
built, and hom(E_{C,A}, i_*(A^∨ ⊗ K_C)) = 1 (Prop 3.15, Cor 3.16): a second
homomorphism would give a non-split extension, which contains a stable one
violating Bogomolov. This replaces the thesis's route through Mukai's theorem
on homogeneous bundles.

**The infinitesimal criterion (chapter 1).** Lemma 1.10 identifies
dim ker δ(C, A) + 1 with that hom. Corollario 1.9 turns it into injectivity of
the Petri map on the generic curve. Its inputs are all proved: the Brill–Noether
strata over |H| in a relative Picard atlas with a Poincaré family, on which
base-point freeness is open and Petri failure closed; generic smoothness in
characteristic 0; h⁰ over ℂ[ε] for a family with constant h⁰ (Grauert to first
order); and Pareschi's Prop 1.8 for the two families of first-order deformations
of C, the linear ones V(t + εs) and the translations.

**The linear system (p. 1 of the thesis).** The generic C ∈ |H| is smooth:
K(H) is finite and reduced of order h⁰(H)² (Mumford's argument on X × X), it
acts freely on the base points, and the base locus has length at most
H² = 2n, so there are no base points for n ≥ 3 and four simple ones for
n = 2; Bertini in characteristic 0, also with simple base points, concludes.

**Classical results.** The algebraic geometry proved along the way is listed,
with Lean names, exact hypotheses and the gaps with the textbook forms, in the
[wiki catalogue](../../wiki/Catalogue): surfaces, abelian varieties, curves,
families.

## How the Lean statement reads

- "C ∈ |H|" is the zero scheme of a *nonzero* section t of L; "smooth" is
  smoothness of that scheme over ℂ.
- "NS(X) = ℤ·c₁(H)" is stated as Pic X = ℤ[L] + Pic⁰ X.
- "Generic" means: for some basis of H⁰(L) and a nonzero polynomial Q, the
  property holds for every section whose coordinates do not annihilate Q.
- Part 2 is for d ≠ g − 1, as in the thesis.
- Two points of the thesis's proof are settled differently, and a few slips
  are noted: [docs/thesis-notes.md](docs/thesis-notes.md).

## Documentation

| document | content |
|---|---|
| [docs/status.md](docs/status.md) | what is proved, statement by statement, with the Lean names |
| [docs/files.md](docs/files.md) | every file: what it proves |
| [docs/thesis-notes.md](docs/thesis-notes.md) | points of the thesis the formalization settles or isolates, and slips |
| [wiki](../../wiki) | the argument from the theorem down, each statement typeset beside its Lean text |
| [wiki: Catalogue](../../wiki/Catalogue) | the classical algebraic geometry proved along the way |
| [docs/ca.md](docs/ca.md) | the CA registry: content addresses and statuses |
| [docs/building.md](docs/building.md) | requirements, build, checking the axioms, the registry |

## Dependencies

Pinned in `lakefile.toml`; all public.

| library | repository | commit | used for |
|---|---|---|---|
| Lean 4 | [leanprover/lean4](https://github.com/leanprover/lean4) | `v4.35.0` | toolchain |
| Mathlib | [leanprover-community/mathlib4](https://github.com/leanprover-community/mathlib4) | [`56a00585`](https://github.com/leanprover-community/mathlib4/commit/56a005855ea17e0b0958f73ec801ae140b0a1679) | algebra, schemes, sheaves of modules |
| Stacks | [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks) | [`c496df0d`](https://github.com/AxiomMath/Stacks/commit/c496df0d9beea9deaeabcea8492605f9a0a2313b) | Stacks Project results (`StacksFrontier`): coherent cohomology, Euler characteristics, divisors, Picard groups, curves and Riemann–Roch, numerical intersections, reflexive sheaves |
| MMP | [AxiomMath/MMP](https://github.com/AxiomMath/MMP) | [`1f9ade36`](https://github.com/AxiomMath/MMP/commit/1f9ade367087ec711a2ce1382bad279a5a0284c3) | Kodaira vanishing, smoothness criteria, Hodge symmetry in degree one for surfaces |
| CA | [proofinity-it/CA](https://github.com/proofinity-it/CA) | [`v0.4.1`](https://github.com/proofinity-it/CA/tree/v0.4.1) | content addresses of the published declarations (`registry/`) |
| Mordell | [AxiomMath/Mordell](https://github.com/AxiomMath/Mordell) | [`82a30cb7`](https://github.com/AxiomMath/Mordell/commit/82a30cb7857f6e3cfdb1be91f5533c0ccb57d493) | Riemann–Roch on surfaces, Pic⁰ of an abelian variety |

Stacks, MMP and Mordell require the same Mathlib and Stacks commits, so Lake
resolves a single copy of each.

## Building

    lake exe cache get
    lake build

Details, memory needs and the axiom check: [docs/building.md](docs/building.md).
