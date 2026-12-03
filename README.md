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

In Lean ([`AbelianPetri/Statement.lean`](AbelianPetri/Statement.lean),
[`AbelianPetri/Petri/MainProof.lean`](AbelianPetri/Petri/MainProof.lean)):

```lean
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

theorem mainTheorem : MainTheorem
```

How the Lean statement reads:

- "C ∈ |H|" is the zero scheme of a *nonzero* section t of L; "smooth" is
  smoothness of that scheme over ℂ.
- "NS(X) = ℤ·c₁(H)" is stated as Pic X = ℤ[L] + Pic⁰ X.
- "Generic" means: for some basis of H⁰(L) and a nonzero polynomial Q, the
  property holds for every section whose coordinates do not annihilate Q.
- Part 2 is for d ≠ g − 1, as in the thesis: `d ≠ n`, since g = n + 1.
- A line bundle on the curve is given by a divisor D; `NoLineBundle' C r d` says no D has
  h⁰(D) = r + 1 and deg D = d, and `PetriCondition' C r d` that the Petri map is injective for
  every such D (and every canonical divisor K). `rho g r d` is ρ(g, r, d) = g − (r + 1)(g − d + r).
- Two points of the thesis's proof are settled differently, and a few slips
  are noted: [docs/formalized.md](docs/formalized.md).

## Status

The theorem is **proved**, with no hypothesis left.

| | |
|---|---|
| statement | `AbelianPetri.MainTheorem` ([`AbelianPetri/Statement.lean`](AbelianPetri/Statement.lean)); `MainTheoremFull` adds the clause "no such A exists when ρ < 0" to part 2 |
| proof | `AbelianPetri.mainTheorem : MainTheorem`, `mainTheoremFull : MainTheoremFull` ([`AbelianPetri/Petri/MainProof.lean`](AbelianPetri/Petri/MainProof.lean)) |
| axioms | `propext`, `Classical.choice`, `Quot.sound`; no `sorry` |
| cited results | proved here as well, none assumed: Pareschi's Prop 1.8, Bogomolov's inequality, Bertini, the facts on K(L), the Brill–Noether strata in the relative Picard scheme |
| content addresses | [`registry/`](registry/): the theorem is recorded by [CA](https://github.com/proofinity-it/CA) as *proved* |

[Catalogue](../../wiki/Catalogue): classical algebraic geometry proved along the way (surfaces, abelian
varieties, curves, families), each result with its Lean name, hypotheses and gaps.

## Documentation

| document | content |
|---|---|
| [wiki](../../wiki) | the argument from the theorem down, each statement typeset beside its Lean text |
| [wiki: Catalogue](../../wiki/Catalogue) | classical algebraic geometry proved along the way: surfaces, abelian varieties, curves, families, each result with its Lean name, hypotheses and gaps |
| [docs/building.md](docs/building.md) | requirements, build, checking the axioms, the registry |
| [docs/ca.md](docs/ca.md) | the CA registry: content addresses and statuses |
| [docs/formalized.md](docs/formalized.md) | what the formalization found in the thesis (gaps, steps settled differently, slips), and what is formalized, by part of the thesis |
| [docs/status.md](docs/status.md) | what is proved, statement by statement, with the Lean names |
| [docs/files.md](docs/files.md) | every file: what it proves |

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

## License

Apache License 2.0, see [LICENSE](LICENSE). Copyright (c) 2026 Marcello Paris.
