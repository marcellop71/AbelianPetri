# Status

`AbelianPetri.MainTheorem : Prop` (`Statement.lean`) states the theorem.
`AbelianPetri.mainTheorem_of_openPoints` proves it from 4 named statements: one general one
(`Sard.H0TwoTermComplex`) and 3 statements about `(X, L, n)` (`OpenPoints.lean`; `mainTheorem_of_64`
in `PareschiExplicit.lean` with `BasePointsClosed`, now proved). Of
the original 14 every one is proved or no longer needed except `CanonicalMap` (now
`TwistFamily`: the cokernel is proved to be `i_*N` with `N` invertible of the right degree,
what is left is a family of maps `N → i^*L` satisfying the relation of `E^∨`) and `InfinitesimalCriterion` (chapter 1: Lemma 1.10,
Bertini in characteristic 0, generic smoothness and `N_C ≅ ω_C` are proved; what is left is
three facts about the base locus of `|L|`, the Brill–Noether pieces with their tangent data, linear deformations, flat base change for `H⁰`, and Pareschi's
computation). A named statement is a `Prop` with a
thesis reference. It enters as a hypothesis, not an axiom, so the hypothesis list
is exactly what the theorem still rests on. `#print axioms` shows only `propext`,
`Classical.choice` and `Quot.sound`. There is no `sorry`.

## The named statements

| statement | content | thesis | kind |
|---|---|---|---|
| `KL.ChiKernelLe` | χ(M) ≤ \|K(L)\| for M = μ^*L ⊗ pr₂^*L^∨ (Leray along pr₁: R^i pr₁_*M lives on K(L), only for i = 2, length one at each point). With `ChiProduct`, the proved shear invariance (`KL.shearChi`) and χ(L^∨) = χ(L) it gives \|K(L)\| ≥ χ(L)² = n² (`openKLOrderChiLower_of_kunneth_le`), hence `KLTranslations` | p. 1 | Leray along pr₁ with ℂ-linear edge map (proved, `KL.lerayEdgeLinear`, `KLEdge.lean`) reduces it to Rᵠpr₁_*M = 0 for q ≠ 2 (`MumfordVanish`), its support K(L) (`MumfordRTwoSuppDim`), length ≤ 1 (`MumfordRTwoH0Le`); coherence is proved (Stacks 02O5), `openKLOrderChiLower_of_edge'` ; global vanishing on X × X and Pic⁰ vanishing proved (`KLVanish.lean`), base change along pr₁ proved (`KLBaseChange.lean`); top-degree base change proved (`MumfordStalks.lean`); left: K(L) finite and reduced (`openKLChiKernelLe_of_reduced`) |
| `OpenBNStratumPoincare` | for each stratum (r, d), the reduced W^r_d / Petri stratum in the relative Picard scheme of the smooth curves of \|L\|, on an étale cover carrying a Poincaré family 𝒜, every failing pair (c, D) a point with 𝒜\|_{C_c} ≅ 𝒪(D). The covering clause and the lifting of directions are proved (`openBNStratumFamily_of`, `extendsAtLeastAt_of_family`) | Cor 1.9 | relative Picard scheme; Stacks has it for one curve over a field |
| `Sard.H0TwoTermComplex` | near a point of a proper flat family over a reduced affine base A, a matrix d over A with h⁰ of each ℂ-fibre = dim ker d(φ) and h⁰ over a ℂ[ε]-point = dim ker (D₀ + εD₁). With `kernelDimDualNumbers` (proved: Nullstellensatz, minors) it gives h⁰ ≥ 2m over ℂ[ε] (`grauertDualNumbers_of_twoTerm`) | Cor 1.9 | EGA III 7: from `H0BaseChangeComplex` (`SardH0BaseChange.lean`), itself from the Čech model over the cover pulled back (`CechH0Model`) and the local finite free model of a flat perfect complex (`FlatPerfectH0Model`) |
| `OpenPareschi18Split` | Prop 1.8 on two families: for some map nT from tangent vectors of X to H⁰(N_C), a Costruzione with δ and α : N_C ≅ ω_C such that A extends along V(t + εs) ⇒ ν(s\|_C) kills im δ, and along the translation by ξ ⇒ ν(nT ξ) kills im δ (`Pareschi18Vanishing`); and the nT ξ span 2 dimensions modulo H⁰(L)\|_C (`TranslationsIndependentFor`). `restrictionCodim` (proved: the cokernel of H⁰(L) → H⁰(N_C) embeds in H¹(𝒪_X)) then gives spanning (`pareschi18Explicit_of_split`). The two families are built: V(t + εs) flat over ℂ[ε] (Stacks 062Y), c ↦ c + εξ | Prop 1.8 [Pareschi] | a Čech computation; nT = the derivative of t along ξ, dφ_L |

### No longer needed

| statement | why |
|---|---|
| `MukaiKernelHomogeneous`, `Prop314` | hom = 1 is proved without them (`P315.homIsOne_of_canonicalSequence`, `Prop315Proof.lean`) |
| `Prop315` | proved from `CanonicalSequence` and `BogomolovSemistable` (`P315.prop315_of_canonicalSequence`) |
| `CanonicalMap`, `CanonicalQuotientOnCurve` | `CanonicalSequence` gives the canonical map (`canonicalMap_of_canonicalSequence`); the reduction through a map on the curve (`CanonicalMapProof.lean`) stays as a proved alternative |

## Proved named statements

| statement | content | thesis | proof |
|---|---|---|---|
| `LMGeneration` | a base-point-free A on C: h⁰(A) > 0, a basis of H⁰ makes 𝒪_X^h → i_*A onto, H⁰(E^∨) = 0 | Costruzione p. 8 | `lmGeneration` (`CurveGeneration.lean`, `EvalEpi.lean`, `LMGenerationProof.lean`), 2026-12-03 |
| `ChiStructureZero` | χ(𝒪_X) = 0 | | `chiStructureZero` (`StructureChi.lean`: χ(𝒪) = 2 − h¹(𝒪), h¹(𝒪) ≤ h⁰(Ω¹) = 2; `HodgeSymmetry.lean`: h⁰(Ω¹) ≤ h¹(𝒪) on a smooth projective surface, from MMP's degree-one Hodge decomposition: the classes W of holomorphic forms and their conjugates meet in 0, so 2h⁰(Ω¹) ≤ b₁ = h⁰(Ω¹) + h¹(𝒪)), 2026-12-03 |
| `ImageOnCurve` | the image of φ : E → i_*(A^∨ ⊗ K_C) is i_*(A^∨ ⊗ K_C(−P)), P ≥ 0; φ onto if deg P = 0 | Prop 3.1 | `imageOnCurve` (`ImageOnCurveProof.lean`: the coimage is i_*G, G ⊆ B invertible of class D' − P), 2026-12-03 |
| `HomCount` | hom(E, i_*(A^∨ ⊗ K_C)) = dim End(E) = 1 | §3 | `homCount` (`HomCountProof.lean`: homTwist = dim Hom(E, i_*B) through the twist and pullback–pushforward adjunctions, E^∨ reflexive; a finite-dimensional ℂ-algebra whose nonzero elements are units is ℂ), 2026-12-03 |
| `FlatInTrivial` | a subsheaf of 𝒪^m with c₁·H = 0 lies in some 𝒪^k, k = its rank | standard | `flatInTrivial` (`FlatInTrivialProof.lean`: induction on m, Hartogs extension at depth-2 points, Stacks 0E9I), 2026-12-03 |
| `DegreeDivisible` | c₁(F)·H ∈ 2χ(H)ℤ, from Pic = ℤH + Pic⁰ | hypothesis | `degreeDivisible` (`DegreeDivisibleProof.lean`: Pic⁰ is numerically trivial by the theorem of the cube, (H·H) = 2χ(H), integral curves are Cartier, Stacks 0BEN and 01YG), 2026-12-03 |
| `ExtensionStable` | non-split extensions of E by 𝒪_X are 𝒪^k ⊕ stable | Prop 3.15 | `extensionStable` (`MinimalExtension.lean`, `ExtensionStableProof.lean`: split off the trivial part, a minimal extension is stable; see [thesis-notes.md](thesis-notes.md)), 2026-12-03 |
| `LMStableE` | E_{C,A} is μ_H-stable | Prop 2.1 | `lmStability_of` (`LMStabilityProof.lean`: E^∨ stable for every LM data by the argument of `lazarsfeldMukaiStable_of`; the dual of a μ_H-stable vector bundle is μ_H-stable, `isMuStable_dualSheaf`), 2026-12-03 |
| `ChiEndFormula` | χ(End F) = 2rχ(F) − (c₁·H)²/H² for F μ_H-stable locally free | | `chiEndFormula` (`ChiEndProof.lean`: c₁(F) = c₁(det F) tested on every coherent sheaf by dévissage, Riemann–Roch on curves, NS = ℤH; no ch₂), 2026-12-03 |
| Lemma 1.10 | dim ker δ(C, A) + 1 = hom | Lemma 1.10 | `Costruzione.finrank_ker_delta_add` (`Lemma110.lean`); `InfinitesimalCriterion` from `SmoothGenerically`, `SardStep`, `Pareschi18` (`InfinitesimalProof.lean`), 2026-12-03 |
| `NormalIsCanonical` | N_C = i^*L ≅ ω_C on every smooth C ∈ \|L\| | Prop 1.8 | `InfBN.normalIsCanonical` (`CanonicalNormal.lean`: adjunction, K_X ≅ 𝒪_X, Ω_C ≅ ω_C), 2026-12-03 |
| `BasePointsClosed` | the base points of \|L\| are closed points | p. 1 | `basePointsClosed_of` (`BasePointsClosed.lean`: each member has one curve component, as L·W > 0 is divisible by 2χ(L) = L²; a member through a closed point off the closure of a non-closed base point), 2026-12-03 |
| `LengthBoundProof.ZeroDimLength` | on a 0-dimensional subscheme the lengths are ≥ 1 on the support and sum to at most χ(𝒪_Z) | p. 1 | `ZeroDim.zeroDimLength_of` (Stacks' components formula for χ in dimension 0), 2026-12-03 |
| `LengthBoundProof.LocalLengthOne` | at length one the local equations f₁, f₂ generate the maximal ideal | p. 1 | `LocalLength.localLengthOne_of` (stalk of a sum of ideal sheaves), 2026-12-03 |
| `Sard.ZeroSchemeClosedFibre` | V(a + εw) a deformation of C_t ⇒ V(a) = C_t | Cor 1.9 | `Sard.zeroSchemeClosedFibre` (`SardUniversal.lean`), 2026-12-03 |
| `Sard.SameZeroSchemeUnit` | sections with the same zero scheme differ by a unit (integral scheme) | Cor 1.9 | `Sard.sameZeroSchemeUnit` (glued from trivializing affines), 2026-12-03 |
| `Koszul.CurveCut` | on C₁ = Z(s₁): (L · C₁) = χ(𝒪_{C₁ ∩ C₂}); hence the Koszul identity and `BaseLengthBound` | p. 1 | `openCurveCut` (`CurveCut.lean`: s₂\|_{C₁} regular, as the stalks of X are UFDs (Stacks 0AG0) of dimension 2; Z(s₂\|_{C₁}) = C₁ ∩ C₂; 0BEU on C₁), 2026-12-03 |
| `CanonicalMap` (`TwistFamily`, `StalkTwistRelation`) | the canonical sequence 0 → 𝒪_X^h → E_{C,A} → i_*(A^∨ ⊗ K_C) → 0 | p. 8, §3 | `openTwistFamily` (`StalkTwist.lean`: stalks of M ⊗ N⁻¹ and of i_*, a morphism zero on stalks is zero; `TwistFamilyProof.lean`, `CokernelTwist.lean`), 2026-12-03 |
| `KL.ChiProduct` | Künneth for χ: χ(pr₁^*L ⊗ pr₂^*L^∨) = χ(L)·χ(L^∨) | p. 1 | `openKLChiProduct` (`KLLeray.lean`: Leray along pr₂ with the row at q = 0, flat base change, the projection formula, ample vanishing), 2026-12-03 |
| `Sard.EpsSequence` | 0 → A → A_ε → A → 0 on a first-order deformation | Cor 1.9 | `Sard.epsSequence` (`SardFamily.lean`: ker ε = εM on a flat ℂ[ε]-module), 2026-12-03 |
| `UniversalCurveBaseChange` | the universal curve along c + εu is V(t + εu) | Cor 1.9 | `openUniversalCurveBaseChange` (zero schemes commute with pullback), 2026-12-03 |
| `Sard.TrivialH0` | on C × Spec ℂ[ε] every line bundle extends with all its sections | Cor 1.9 | `Sard.trivialH0` (`SardBaseChange.lean`: Γ(Z, p^*F) = ℂ[ε] ⊗ Γ(C, F), Stacks 02KH), 2026-12-03 |
| `Sard.DegreeBound` | h⁰(D) ≥ 1 ⇒ h⁰(D) ≤ deg D + 1 on a smooth projective curve | | `Sard.Deg.degreeBound` (`SardDegree.lean`: L(D − P) has codimension ≤ 1, L(D) = 0 for deg D < 0), 2026-12-03 |
| `Sard.LineBundleH0` | h⁰(C, lineBundle D) = h⁰(D) | | `Sard.lineBundleH0` (`SardLineBundle.lean`: H⁰(𝒪(D)) ≅ L(D)), 2026-12-03 |
| `Sard.ExistsSmoothPiece` | generic smoothness in characteristic 0, at a ℂ-point | Cor 1.9 | `Sard.existsSmoothPiece` (`SardStrata.lean`: on rings, minimal primes, formal smoothness of the fraction field, Nullstellensatz), 2026-12-03 |
| `BogomolovSemistable` | λ ≥ 0 for μ_H-semistable sheaves | p. 14 | `bogomolovSemistable_of_chiEndFormula` with `chiEndFormula` (`BogomolovProof.lean`: Jordan–Hölder by saturation, `F^∨∨` of a stable F is a stable vector bundle with λ no larger, h⁰(End F) = h²(End F) = 1 by simplicity and Serre duality, h¹(End F) ≥ h¹(𝒪) = 2 by the trace splitting 𝒪 → End F → 𝒪, so λ = (h¹(End F) − 2)/2 ≥ 0), 2026-12-03 |
| `Prop315` | every φ : E → i_*(A^∨ ⊗ K_C) is a multiple of the canonical map, hence hom = 1 | Prop 3.15, Cor 3.16 | `P315.prop315_of_canonicalSequence`, `P315.homIsOne_of_canonicalSequence` from `CanonicalSequence` and `BogomolovSemistable` (`Prop315Proof.lean`: pull the canonical map back along φ; a split extension makes φ a scalar multiple, a non-split one contains a stable minimal extension with λ lower by mχ(E), and Bogomolov ends the descent; see [thesis-notes.md](thesis-notes.md)), 2026-12-03 |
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

## Corrections

- 2026-12-03: `Prop314` and `Prop315` quantified over every divisor `K` on the curve; the
  thesis's arguments use `K` canonical (Ext¹(i_*(A^∨⊗K_C), 𝒪) = H⁰(A)), and for `K` = canonical
  + a torsion class of Pic⁰ restricted to C the kernels may be homogeneous without being
  unipotent. Both now assume `IsCanonicalDivisor K`, which their only consumer
  (`homFromHomogeneousKernels_of`) already has. This weakens two hypotheses: nothing proved is
  lost.
