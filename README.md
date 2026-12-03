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
| current reduction | `AbelianPetri.mainTheorem_of_openPoints`: the theorem from 3 named statements: for the base locus of \|L\| (its points closed and its multiplicities summing to at most L² = 2n, both proved), for K(L) that it is reduced (the Leray inequality χ(μ^*L ⊗ pr₂^*L^∨) ≤ \|K(L)\| (Leray itself is proved, with its edge map ℂ-linear; a nontrivial bundle in Pic⁰ has no cohomology, Hⁿ(X × X, M) = 0 for n ≠ 2, and R^q pr₁_*M = 0 for q ≠ 2 once its support is finite; cohomology and base change along pr₁, top-degree base change and the support of R²pr₁_*M are proved; K(L) is closed and finite (a curve in it would have C² = 0 against NS(X) = ℤL; the seesaw on Y × Y); K(L) is reduced once a non-reduced stalk gives a non-constant first-order point along which R² has length 2: such a point has trivial Mumford bundle (Serre duality on X[ε]) and T₀K(L) = 0)), from which a count gives no base points for n ≥ 3 and simple ones for n = 2; and in chapter 1 the Brill–Noether strata over \|L\| in the relative Picard scheme with a Poincaré family,, and Pareschi's computation on the linear deformations V(t + εs) (proved flat) and the translations of C, with the translations independent modulo H⁰(L)\|_C. Proved along the way: the thesis's ρ < 0 clause of part 2 from the Petri clause (`MainTheoremFull`: a canonical divisor exists, Riemann–Roch with Serre duality), h⁰ ≥ 2m over ℂ[ε] for a proper flat family with h⁰ = m on every fibre over a reduced base (Grauert, through a matrix computing H⁰ after every base change), the canonical sequence 0 → 𝒪^h → E_{C,A} → i_*(A^∨ ⊗ K_C) → 0 of chapter 3, Prop 2.1, the stable extensions of 3.15, Bogomolov's inequality (through Riemann–Roch for End F, without ch₂), Prop 3.15 and hom = 1 without Mukai's theorem, Lemma 1.10, Bertini in characteristic 0 (also with simple base points), generic smoothness, K(L) = ker φ_L with φ_L additive (theorem of the square), Künneth for χ on X × X (by Leray along pr₂, flat base change and the projection formula), the base points of \|L\| are closed (no fixed component), two members with no common component, sections with the same zero scheme differ by a unit, every deformation of C inside \|L\| is V(t + εu), 0 → A → A_ε → A → 0, the universal curve along c + εu is V(t + εu), lengths on a 0-dimensional subscheme sum to χ, length one at a base point means a simple base point, the Koszul identity χ(𝒪_{C₁∩C₂}) = L·L, h⁰(D) ≤ deg D + 1, flat base change for H⁰ on C × Spec ℂ[ε], H⁰(L)\|_C of codimension ≤ 2 in H⁰(N_C), N_C ≅ ω_C |
| axioms | `propext`, `Classical.choice`, `Quot.sound`; no `sorry` |
| named statements | DualPointOfNonReduced (a non-reduced stalk of R² on K(L) gives a non-constant ℂ[ε]-point along which R² has length 2; with it K(L) is reduced, which gives \|K(L)\| ≥ χ(L)² by Leray along pr₁); PetriClosedOnStratum (on each Brill–Noether stratum over \|L\| the failure of the Petri map is a minor condition; the relative Picard atlas with a Poincaré family and base-point freeness being open are proved), Pareschi18Vanishing (Pareschi's computation for the normal sections of translations; their independence is proved from T₀K(L) = 0) |
| content addresses | [`registry/`](registry/): the theorem is recorded by [CA](https://github.com/proofinity-it/CA) as *conditional* on 3 open points |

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
