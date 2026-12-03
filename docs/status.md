# Status

`AbelianPetri.MainTheorem : Prop` (`Statement.lean`) states the theorem.
`AbelianPetri.mainTheorem_of_42` proves it from 10 named statements about the
surface, collected in `SurfaceBackground42` (`HomCountProof.lean`); of the original 14,
`LMGeneration`, `ChiStructureZero`, `ImageOnCurve` and `HomCount` are proved, and `LMStableE` is reduced to
`LMStability`, the μ_H-stability of E alone (`lmStableE_of`: its invariants are proved). A named statement is a `Prop` with a
thesis reference. It enters as a hypothesis, not an axiom, so the hypothesis list
is exactly what the theorem still rests on. `#print axioms` shows only `propext`,
`Classical.choice` and `Quot.sound`. There is no `sorry`.

## The named statements

| statement | content | thesis | kind |
|---|---|---|---|
| `DegreeDivisible` | c₁(F)·H ∈ 2χ(H)ℤ, i.e. NS(X) = ℤH | hypothesis | standard |
| `FlatInTrivial` | a subsheaf of 𝒪^m with c₁·H = 0 lies in some 𝒪^k, k = its rank | | standard |
| `CanonicalMap` | the canonical map E → i_*(A^∨ ⊗ K_C) | §3 | construction |
| `BogomolovSemistable` | λ ≥ 0 for μ_H-semistable sheaves | p. 14 | big theorem |
| `MukaiKernelHomogeneous` | ker φ is homogeneous | Mukai 4.6, 4.14 | big theorem |
| `LMStability` | E_{C,A} is μ_H-stable (replaces `LMStableE`, whose invariants rk E = h⁰(A), c₁(E)·H = 2χ(L), χ(E) = n − deg A are proved: `lmStableE_of`) | Prop 2.1 | **thesis** |
| `Prop314` | ker φ is unipotent | Prop 3.14 | **thesis** |
| `ExtensionStable` | non-split extensions of E by 𝒪_X are stable | Prop 3.15 | **thesis**, see [thesis-notes.md](thesis-notes.md) |
| `Prop315` | the rest of 3.15, given `ExtensionStable` | Prop 3.15 | **thesis** |
| `InfinitesimalCriterion` | hom = 1 on every curve ⇒ Petri on the generic one | Prop 1.8 [Pareschi], Cor 1.9, Lemma 1.10 | **thesis** (1.8 cited) |


## Proved named statements

| statement | content | thesis | proof |
|---|---|---|---|
| `LMGeneration` | a base-point-free A on C: h⁰(A) > 0, a basis of H⁰ makes 𝒪_X^h → i_*A onto, H⁰(E^∨) = 0 | Costruzione p. 8 | `lmGeneration` (`CurveGeneration.lean`, `EvalEpi.lean`, `LMGenerationProof.lean`), 2026-12-03 |
| `ChiStructureZero` | χ(𝒪_X) = 0 | | `chiStructureZero` (`StructureChi.lean`: χ(𝒪) = 2 − h¹(𝒪), h¹(𝒪) ≤ h⁰(Ω¹) = 2; `HodgeSymmetry.lean`: h⁰(Ω¹) ≤ h¹(𝒪) on a smooth projective surface, from MMP's degree-one Hodge decomposition: the classes W of holomorphic forms and their conjugates meet in 0, so 2h⁰(Ω¹) ≤ b₁ = h⁰(Ω¹) + h¹(𝒪)), 2026-12-03 |
| `ImageOnCurve` | the image of φ : E → i_*(A^∨ ⊗ K_C) is i_*(A^∨ ⊗ K_C(−P)), P ≥ 0; φ onto if deg P = 0 | Prop 3.1 | `imageOnCurve` (`ImageOnCurveProof.lean`: the coimage is i_*G, G ⊆ B invertible of class D' − P), 2026-12-03 |
| `HomCount` | hom(E, i_*(A^∨ ⊗ K_C)) = dim End(E) = 1 | §3 | `homCount` (`HomCountProof.lean`: homTwist = dim Hom(E, i_*B) through the twist and pullback–pushforward adjunctions, E^∨ reflexive; a finite-dimensional ℂ-algebra whose nonzero elements are units is ℂ), 2026-12-03 |
| `LMStableE`, invariants | rk E = h⁰(A), c₁(E)·H = 2χ(L), χ(E) = n − deg A | Prop 2.1 | `lmStableE_of` from `LMStability` (`LMDualFree.lean`: E^∨ is a vector bundle; `BundleDuality.lean`, `DegDual.lean`: dualising keeps rk and χ and negates c₁·H), 2026-12-03 |

## Correction (2026-12-03)

 Until commit `c31cadf`, part 1 of `MainTheorem` and
`Adjunction` quantified over every section `t` with `C_t` smooth, including `t = 0`,
whose zero scheme is all of X: smooth, but of dimension 2, not a curve. Both were
therefore false on every abelian surface, and every `mainTheorem_of_*` before the
fix rested on an unsatisfiable hypothesis. The thesis means `C ∈ |L|`, i.e.
`t ≠ 0`; the statements now say so and `ZeroSection.lean` proves the failure of
the old form. The other named statements were checked for degenerate cases of
the same kind (zero sections, empty or zero sheaves, `h⁰ = 1`, `m = 0`); none
was found.
