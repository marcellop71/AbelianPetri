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

| | |
|---|---|
| statement | `AbelianPetri.MainTheorem` (`AbelianPetri/Statement.lean`) |
| status | **proved**: `AbelianPetri.mainTheorem : MainTheorem` and `mainTheoremFull : MainTheoremFull` (with the ρ < 0 clause of part 2), in `AbelianPetri/Petri/MainProof.lean`, with no hypothesis left. `#print axioms` shows only `propext`, `Classical.choice`, `Quot.sound`; there is no `sorry`. The cited results are proved as well: Pareschi's Prop 1.8, K(L) reduced of order h⁰(L)², the Brill–Noether strata over \|L\| with base-point freeness open and Petri failure closed on them, Bertini in characteristic 0, generic smoothness, Bogomolov's inequality, Prop 3.15 and the canonical sequence of chapter 3. The [wiki catalogue](../../wiki/Catalogue) lists the classical results proved along the way |
| axioms | `propext`, `Classical.choice`, `Quot.sound`; no `sorry` |
| named statements | none left. Earlier reductions and the statements they went through are kept in the source and the registry (status *open* there means: a `Prop` that was a waypoint and is not proved as stated, not something the theorem rests on) |
| content addresses | [`registry/`](registry/): the theorem is recorded by [CA](https://github.com/proofinity-it/CA) as *proved* |

A named statement is a `Prop` with a reference to the thesis. It enters as a
hypothesis, not an axiom, so the hypothesis list is exactly what the theorem
still rests on.

## Documentation

| document | content |
|---|---|
| [docs/status.md](docs/status.md) | the 14 named statements, what each needs, and the 2026-12-03 correction |
| [docs/files.md](docs/files.md) | every file: what it proves and from what |
| [docs/thesis-notes.md](docs/thesis-notes.md) | points of the thesis the formalization settles or isolates, and slips |
| [wiki: Catalogue](../../wiki/Catalogue) | the classical algebraic geometry proved along the way (surfaces, abelian varieties, curves, families), with Lean names, hypotheses and gaps |
| [docs/ca.md](docs/ca.md) | the CA registry: content addresses, open points, statuses |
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
