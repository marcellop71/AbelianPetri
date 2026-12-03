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
| current reduction | `AbelianPetri.mainTheorem_of_55`: the theorem from 4 named statements: the class of the cokernel of the canonical sequence (it is proved to live on the curve), and chapter 1 in three pieces (|L| base-point-free for n ≥ 3 and smooth members for n = 2, Bertini itself being proved in characteristic 0, the Sard step of Cor 1.9, Pareschi's Prop 1.8). Proved along the way: Prop 2.1, the stable extensions of 3.15, Bogomolov's inequality (through Riemann–Roch for End F, without ch₂), Prop 3.15 and hom = 1 without Mukai's theorem, Lemma 1.10, and N_C ≅ ω_C for the curves |
| axioms | `propext`, `Classical.choice`, `Quot.sound`; no `sorry` |
| named statements | 1 construction on the curve (CokernelClass: the injective map 𝒪^h → E has cokernel i_*N, proved; N is invertible with N ≅ A^∨ ⊗ L\|_C), the input to Bertini (BertiniInput: \|L\| base-point-free for n ≥ 3; smooth members despite the 4 base points for n = 2), the family half of Cor 1.9 (SardStep: needs relative Brill–Noether loci), Pareschi's Prop 1.8 (Pareschi18Normal: a first-order deformation computation, paired with H¹(𝒪_C) by Serre duality on the curve) |
| content addresses | [`registry/`](registry/): the theorem is recorded by [CA](https://github.com/proofinity-it/CA) as *conditional* on 4 open points |

A named statement is a `Prop` with a reference to the thesis. It enters as a
hypothesis, not an axiom, so the hypothesis list is exactly what the theorem
still rests on.

## Documentation

| document | content |
|---|---|
| [docs/status.md](docs/status.md) | the 14 named statements, what each needs, and the 2026-12-03 correction |
| [docs/files.md](docs/files.md) | every file: what it proves and from what |
| [docs/thesis-notes.md](docs/thesis-notes.md) | points of the thesis the formalization settles or isolates, and slips |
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
