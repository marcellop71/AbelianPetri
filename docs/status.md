# Status

`AbelianPetri.MainTheorem : Prop` (`Statement.lean`) states the theorem; `MainTheoremFull`
(`CanonicalExists.lean`) adds the thesis's `ρ < 0` clause to part 2 and follows from it
(`mainTheoremFull_of_mainTheorem`). `AbelianPetri.mainTheorem : MainTheorem` and
`mainTheoremFull : MainTheoremFull` (`Petri/MainProof.lean`) prove them with no hypothesis left.
`#print axioms` shows only `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`.

The proof is organised around named statements: a `Prop` with a thesis reference, proved by a
theorem of its own. The tables give each statement, its content and the proof.

## Chapter 1 and the linear system

| statement | content and proof |
|---|---|
| `OpenPetriClosedOnStratum` (Cor 1.9: on each Brill–Noether stratum over \|L\| the failure of the Petri map is a minor condition) | `openPetriClosedOnStratum` (`Petri/*.lean`): H⁰ of a proper flat family as the kernel of a matrix natural in the base; multiplication of sections as a matrix in kernel coordinates, compatible with base change (`Sard.KernelMul.kernelMulModelHolds'`, through the comparison f^*(A ⊗ B) ≅ f^*A ⊗ f^*B along a composite); the complementary family 𝒜^∨ ⊗ pr_X^*L with class K_C − A on every curve; the assembly by minors |
| `OpenKLStalkReduced` (K(L) reduced, p. 1) | `openKLStalkReduced` (`KLFirstOrder.lean`, `KLReduced.lean`, `KLDualTop.lean`): a non-reduced stalk gives a non-constant ℂ[ε]-point along which R² has length 2; its Mumford bundle is trivial (Serre duality on X[ε]), so dφ_L kills its tangent vector, and T₀K(L) = 0 |
| `OpenPareschi18Split` (Prop 1.8) | `openPareschi18Split` (`Pareschi/*.lean`): the vanishing clauses along V(t + εs) and along the translations, and the independence of the translations |

## Statements of chapters 1 to 3

| statement | content | thesis | proof |
|---|---|---|---|
| `LMGeneration` | a base-point-free A on C: h⁰(A) > 0, a basis of H⁰ makes 𝒪_X^h → i_*A onto, H⁰(E^∨) = 0 | Costruzione p. 8 | `lmGeneration` (`CurveGeneration.lean`, `EvalEpi.lean`, `LMGenerationProof.lean`) |
| `ChiStructureZero` | χ(𝒪_X) = 0 | | `chiStructureZero` (`StructureChi.lean`: χ(𝒪) = 2 − h¹(𝒪), h¹(𝒪) ≤ h⁰(Ω¹) = 2; `HodgeSymmetry.lean`: h⁰(Ω¹) ≤ h¹(𝒪) on a smooth projective surface, from MMP's degree-one Hodge decomposition: the classes W of holomorphic forms and their conjugates meet in 0, so 2h⁰(Ω¹) ≤ b₁ = h⁰(Ω¹) + h¹(𝒪)) |
| `ImageOnCurve` | the image of φ : E → i_*(A^∨ ⊗ K_C) is i_*(A^∨ ⊗ K_C(−P)), P ≥ 0; φ onto if deg P = 0 | Prop 3.1 | `imageOnCurve` (`ImageOnCurveProof.lean`: the coimage is i_*G, G ⊆ B invertible of class D' − P) |
| `HomCount` | hom(E, i_*(A^∨ ⊗ K_C)) = dim End(E) = 1 | §3 | `homCount` (`HomCountProof.lean`: homTwist = dim Hom(E, i_*B) through the twist and pullback–pushforward adjunctions, E^∨ reflexive; a finite-dimensional ℂ-algebra whose nonzero elements are units is ℂ) |
| `FlatInTrivial` | a subsheaf of 𝒪^m with c₁·H = 0 lies in some 𝒪^k, k = its rank | standard | `flatInTrivial` (`FlatInTrivialProof.lean`: induction on m, Hartogs extension at depth-2 points, Stacks 0E9I) |
| `DegreeDivisible` | c₁(F)·H ∈ 2χ(H)ℤ, from Pic = ℤH + Pic⁰ | hypothesis | `degreeDivisible` (`DegreeDivisibleProof.lean`: Pic⁰ is numerically trivial by the theorem of the cube, (H·H) = 2χ(H), integral curves are Cartier, Stacks 0BEN and 01YG) |
| `ExtensionStable` | non-split extensions of E by 𝒪_X are 𝒪^k ⊕ stable | Prop 3.15 | `extensionStable` (`MinimalExtension.lean`, `ExtensionStableProof.lean`: split off the trivial part, a minimal extension is stable; see [thesis-notes.md](thesis-notes.md)) |
| `LMStableE` | E_{C,A} is μ_H-stable | Prop 2.1 | `lmStability_of` (`LMStabilityProof.lean`: E^∨ stable for every LM data by the argument of `lazarsfeldMukaiStable_of`; the dual of a μ_H-stable vector bundle is μ_H-stable, `isMuStable_dualSheaf`) |
| `ChiEndFormula` | χ(End F) = 2rχ(F) − (c₁·H)²/H² for F μ_H-stable locally free | | `chiEndFormula` (`ChiEndProof.lean`: c₁(F) = c₁(det F) tested on every coherent sheaf by dévissage, Riemann–Roch on curves, NS = ℤH; no ch₂) |
| Lemma 1.10 | dim ker δ(C, A) + 1 = hom | Lemma 1.10 | `Costruzione.finrank_ker_delta_add` (`Lemma110.lean`); `InfinitesimalCriterion` from `SmoothGenerically`, `SardStep`, `Pareschi18` (`InfinitesimalProof.lean`) |
| `NormalIsCanonical` | N_C = i^*L ≅ ω_C on every smooth C ∈ \|L\| | Prop 1.8 | `InfBN.normalIsCanonical` (`CanonicalNormal.lean`: adjunction, K_X ≅ 𝒪_X, Ω_C ≅ ω_C) |
| `BasePointsClosed` | the base points of \|L\| are closed points | p. 1 | `basePointsClosed_of` (`BasePointsClosed.lean`: each member has one curve component, as L·W > 0 is divisible by 2χ(L) = L²; a member through a closed point off the closure of a non-closed base point) |
| `LengthBoundProof.ZeroDimLength` | on a 0-dimensional subscheme the lengths are ≥ 1 on the support and sum to at most χ(𝒪_Z) | p. 1 | `ZeroDim.zeroDimLength_of` (Stacks' components formula for χ in dimension 0) |
| `LengthBoundProof.LocalLengthOne` | at length one the local equations f₁, f₂ generate the maximal ideal | p. 1 | `LocalLength.localLengthOne_of` (stalk of a sum of ideal sheaves) |
| `Sard.ZeroSchemeClosedFibre` | V(a + εw) a deformation of C_t ⇒ V(a) = C_t | Cor 1.9 | `Sard.zeroSchemeClosedFibre` (`SardUniversal.lean`) |
| `Sard.SameZeroSchemeUnit` | sections with the same zero scheme differ by a unit (integral scheme) | Cor 1.9 | `Sard.sameZeroSchemeUnit` (glued from trivializing affines) |
| `Koszul.CurveCut` | on C₁ = Z(s₁): (L · C₁) = χ(𝒪_{C₁ ∩ C₂}); hence the Koszul identity and `BaseLengthBound` | p. 1 | `openCurveCut` (`CurveCut.lean`: s₂\|_{C₁} regular, as the stalks of X are UFDs (Stacks 0AG0) of dimension 2; Z(s₂\|_{C₁}) = C₁ ∩ C₂; 0BEU on C₁) |
| `CanonicalMap` (`TwistFamily`, `StalkTwistRelation`) | the canonical sequence 0 → 𝒪_X^h → E_{C,A} → i_*(A^∨ ⊗ K_C) → 0 | p. 8, §3 | `openTwistFamily` (`StalkTwist.lean`: stalks of M ⊗ N⁻¹ and of i_*, a morphism zero on stalks is zero; `TwistFamilyProof.lean`, `CokernelTwist.lean`) |
| `KL.ChiProduct` | Künneth for χ: χ(pr₁^*L ⊗ pr₂^*L^∨) = χ(L)·χ(L^∨) | p. 1 | `openKLChiProduct` (`KLLeray.lean`: Leray along pr₂ with the row at q = 0, flat base change, the projection formula, ample vanishing) |
| `Sard.EpsSequence` | 0 → A → A_ε → A → 0 on a first-order deformation | Cor 1.9 | `Sard.epsSequence` (`SardFamily.lean`: ker ε = εM on a flat ℂ[ε]-module) |
| `UniversalCurveBaseChange` | the universal curve along c + εu is V(t + εu) | Cor 1.9 | `openUniversalCurveBaseChange` (zero schemes commute with pullback) |
| `Sard.GrauertDualNumbers` (`H0TwoTermComplex`) | h⁰ constant on the fibres of a proper flat family over a reduced base ⇒ h⁰ ≥ 2m over ℂ[ε]-points | Cor 1.9 | `h0TwoTermComplex` (`SardH0Proof.lean`: Stacks' kernel model of H⁰ under every base change; `SardGrauert.lean`: constant rank to first order) |
| `KL.ChiKernelLe` (up to reducedness) | K(L) finite (`openKLFinite`: the seesaw's local half `seesawOpen`, no curve in K(L)), closed, cohomology and base change along pr₁, global vanishing, Künneth | p. 1 | `KLSeesaw.lean`, `KLFinite.lean`, `KLClosed.lean`, `KLBaseChange.lean`, `MumfordStalks.lean` |
| `Sard.TrivialH0` | on C × Spec ℂ[ε] every line bundle extends with all its sections | Cor 1.9 | `Sard.trivialH0` (`SardBaseChange.lean`: Γ(Z, p^*F) = ℂ[ε] ⊗ Γ(C, F), Stacks 02KH) |
| `Sard.DegreeBound` | h⁰(D) ≥ 1 ⇒ h⁰(D) ≤ deg D + 1 on a smooth projective curve | | `Sard.Deg.degreeBound` (`SardDegree.lean`: L(D − P) has codimension ≤ 1, L(D) = 0 for deg D < 0) |
| `Sard.LineBundleH0` | h⁰(C, lineBundle D) = h⁰(D) | | `Sard.lineBundleH0` (`SardLineBundle.lean`: H⁰(𝒪(D)) ≅ L(D)) |
| `Sard.ExistsSmoothPiece` | generic smoothness in characteristic 0, at a ℂ-point | Cor 1.9 | `Sard.existsSmoothPiece` (`SardStrata.lean`: on rings, minimal primes, formal smoothness of the fraction field, Nullstellensatz) |
| `BogomolovSemistable` | λ ≥ 0 for μ_H-semistable sheaves | p. 14 | `bogomolovSemistable_of_chiEndFormula` with `chiEndFormula` (`BogomolovProof.lean`: Jordan–Hölder by saturation, `F^∨∨` of a stable F is a stable vector bundle with λ no larger, h⁰(End F) = h²(End F) = 1 by simplicity and Serre duality, h¹(End F) ≥ h¹(𝒪) = 2 by the trace splitting 𝒪 → End F → 𝒪, so λ = (h¹(End F) − 2)/2 ≥ 0) |
| `Prop315` | every φ : E → i_*(A^∨ ⊗ K_C) is a multiple of the canonical map, hence hom = 1 | Prop 3.15, Cor 3.16 | `P315.prop315_of_canonicalSequence`, `P315.homIsOne_of_canonicalSequence` from `CanonicalSequence` and `BogomolovSemistable` (`Prop315Proof.lean`: pull the canonical map back along φ; a split extension makes φ a scalar multiple, a non-split one contains a stable minimal extension with λ lower by mχ(E), and Bogomolov ends the descent; see [thesis-notes.md](thesis-notes.md)) |
| `LMStableE`, invariants | rk E = h⁰(A), c₁(E)·H = 2χ(L), χ(E) = n − deg A | Prop 2.1 | `lmStableE_of` from `LMStability` (`LMDualFree.lean`: E^∨ is a vector bundle; `BundleDuality.lean`, `DegDual.lean`: dualising keeps rk and χ and negates c₁·H) |

## Where a statement had to be made precise

- **Curves of `|L|` are zero schemes of nonzero sections.** Part 1 of `MainTheorem` and
  `Adjunction` quantify over `t ≠ 0`: the zero section cuts out all of X, which is smooth but not
  a curve (`ZeroSection.lean` proves that the form without `t ≠ 0` fails).
- **Prop 3.14 and Prop 3.15 are about a canonical divisor.** The thesis's arguments use K canonical
  (Ext¹(i_*(A^∨ ⊗ K_C), 𝒪) = H⁰(A)); for K canonical plus a torsion class of Pic⁰ restricted to C
  the kernels may be homogeneous without being unipotent. Both statements assume
  `IsCanonicalDivisor K`.
- **A line bundle on X[ε] with R² of length 2 is trivial** needs X connected: it fails on
  A × ℤ/2. It is proved for abelian surfaces (`KL.dualTopTrivial`).
- The named statements were checked for degenerate cases of the same kind (zero sections, empty
  or zero sheaves, `h⁰ = 1`, `m = 0`).

## Statements not on the proof's path

The source keeps earlier reductions of the theorem (`mainTheorem_of_*`) and the statements they
went through. Some were bypassed or replaced by narrower ones and are not proved as stated; the
CA registry lists these as *open*. `mainTheorem` reaches none of them.

| statement | why it is not needed |
|---|---|
| `MukaiKernelHomogeneous`, `Prop314` | hom = 1 is proved without them (`P315.homIsOne_of_canonicalSequence`, `Prop315Proof.lean`) |
| `Prop315` | proved from `CanonicalSequence` and `BogomolovSemistable` (`P315.prop315_of_canonicalSequence`) |
| `CanonicalMap`, `CanonicalQuotientOnCurve` | `CanonicalSequence` gives the canonical map (`canonicalMap_of_canonicalSequence`); the reduction through a map on the curve (`CanonicalMapProof.lean`) stays as a proved alternative |
| `Pareschi18`, `Pareschi18Explicit`, `Pareschi18Normal`, `Pareschi18NormalSpan` | earlier forms of Prop 1.8; the proof goes through `Pareschi18Split` (`openPareschi18Split`) |
| `BNStratumFamily`, `ExistsBNFamily`, `ExistsBNPieces`, `ExistsPiecesWithTangents`, `PiecesUniversal`, `PiecesWithTangentBounds`, `SardStep`, `LinearIsDirection`, `TrivialExtends` | earlier forms of the Brill–Noether strata and their tangent data; the proof goes through `BNStratumPoincare` (`openBNStratumPoincare`) |
| `KLChiKernel`, `KLChiKernelLe`, `KLOrderChi`, `KLOrderChiLower`, `KLTranslations` | earlier forms of the count \|K(L)\| ≥ χ(L)²; the proof goes through `KLStalkReduced` (`openKLStalkReduced`) |
