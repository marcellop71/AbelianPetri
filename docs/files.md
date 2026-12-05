# Files

The Lean files are in `AbelianPetri/`, grouped here by the part of the thesis they serve. Every
file is fully proved. "X from Y" means the theorem of that file takes the statements Y as
hypotheses; each such Y is proved in the file named for it, and
[`Petri/MainProof.lean`](../AbelianPetri/Petri/MainProof.lean) puts everything together. The
statements, with their content, are listed in [status.md](status.md).

## The statement

| file | content |
|---|---|
| `Numerics.lean` | the arithmetic of chapters 1 and 2. Remark 1.5, the numerical parts of Cor 2.2, Prop 2.3, Cor 2.4 and Prop 2.6, the symmetry A ↦ K_C ⊗ A^∨. |
| `Statement.lean` | `MainTheorem`. Curves are `f : C ⟶ Spec Ω` with `IsProper`, `Smooth`, `IsCurve` (the setting of `Stacks.Zeta`); a line bundle is a divisor D on closed points; H⁰ is the Riemann–Roch space L(D) in the function field; the Petri map is multiplication L(D) ⊗ L(K − D) → ℂ(C); a canonical divisor has deg K = 2g − 2 and h⁰(K) = g. The surface is `IsAbelianVariety ℂ X` of dimension 2 with L ample, h⁰(L) = n ≥ 2 and Pic X = ℤ[L] + Pic⁰ X. The curves of \|L\| are zero schemes of sections; *generic* means off the zero set of a nonzero polynomial in the coordinates of a basis of H⁰(X, L). |
| `Sanity.lean` | **Tests of the definitions**, for readers reviewing the statement: 99 theorems saying that the definitions of `Statement.lean` behave as a geometer expects (ρ and its monotonicity, degree and h⁰ of divisors, Riemann–Roch in the form of the statement, the Petri condition in the trivial cases, *generic* is nonempty and closed under intersection) and consequences of the main theorem in recognisable form (no g^r_d in the classical sense with h⁰ ≥ r + 1, no hyperelliptic or trigonal smooth member). Only `PencilAllDegrees.lean` imports it (for two degree lemmas); [paper/guide.pdf](../paper/guide.pdf) lists them. |
| `PencilAllDegrees.lean` | **Pencils in the excluded degree, conditionally.** The base-point-free pencil trick in the divisor language of the statement (`petriMap_injective_of_basePointFree_pencil` and its converse), the definition `NoThetaPencil` (a divisor `D` with `2D ∼ K` has `h⁰(D) ≤ 1`), and `petri_pencils_all_degrees : ClaimT → …`: the Petri property for pencils in **every** degree on the generic curve, *given* `ClaimT`, the statement that the generic curve has no theta-characteristic with two sections. `ClaimT` is a hypothesis: it is argued on paper in [paper/degree-g-1.pdf](../paper/degree-g-1.pdf) and is not proved in Lean. The converse `h0_eq_zero_of_petriCondition_pencil` shows the hypothesis is exactly what pencils need. |
| `KernelsChiZero.lean` | **Kernels of E → Q when χ(E) = 0**, the first steps of the second argument for pencils in degree g − 1 ([paper/degree-g-1.pdf](../paper/degree-g-1.pdf), §7). Proved: for every nonzero φ : E → Q, ker φ is μ_H-semistable of rank h⁰(A) with c₁·H = 0 and χ = 0 (`kernel_invariants`, no hypothesis on the degree), and the same along the pencil aφ + bq (`pencil_kernel`, `exists_canonical_pencil`); a nontrivial P ∈ Pic⁰ with a nonzero map P → E gives a section of B ⊗ P⁻¹ on C (`h0_twist_pos_of_hom_picZero`); a φ that kills the trivial subsheaf is a multiple of q (`eq_smul_of_comp_eq_zero`). Not proved here: that such a kernel is an extension of two elements of Pic⁰, and that it has no sections; see the module docstring. |
| `KernelsEigen.lean` | **The eigenvalue step** of the same argument. For a nontrivial P ∈ Pic⁰, composition with q is an isomorphism Hom(P, E) → Hom(P, Q) (`bijective_rightComp_of_picZero`); so for every φ : E → Q and every nonzero P → E there is a scalar l with a nonzero map P → ker(φ − l·q) (`exists_eigen`), unique when Hom(P, E) has dimension one (`existsUnique_eigen_of_finrank_eq_one`). No hypothesis on the degree. Not proved: that l is a function on the dual curve. |
| `KernelsPicZero.lean` | **The dual curve point by point, and two classes per kernel.** For P ∈ Pic⁰ nontrivial, dim Hom(P, E) = h⁰(C, B ⊗ P⁻¹) (`finrank_hom_eq_h0`), so P maps nontrivially into E exactly when P⁻¹ lies on the dual curve (`exists_hom_ne_zero_iff`); when that h⁰ is 1, P embeds in ker(φ − l·q) for a unique l (`existsUnique_eigen_of_h0_eq_one`). A μ_H-semistable rank-2 sheaf with c₁·H = 0 receiving nonzero maps from two distinct classes of Pic⁰ is their direct sum when χ = 0 (`mono_biprod_desc`, `isIso_biprod_desc`), so it receives maps from at most two classes (`cls_eq_or_eq_of_hom_ne_zero`, and for the kernels of the pencil `cls_eq_or_eq_of_pencil`). Also: the two ℂ-linear structures on sheaf Hom sets are equal (`linearOverBase_eq_modulesLinear`); Hartogs extension into an invertible sheaf (`exists_extend_invertible`). Not proved: that l is a function on the dual curve, and the steps after it (note, Remark `rem:eigen`). |
| `KernelsDet.lean` | **Determinants of the kernels.** An elementary modification F of E along C with c₁·H = 0, if locally free, has trivial determinant (`nonempty_det_iso_unit`, from Stacks 0B3T applied to it and to the canonical sequence). For pencils (h⁰(A) = 2): every P ∈ Pic⁰ mapping nontrivially into a kernel of the pencil makes it an extension 0 → P → K → P⁻¹ → 0 (`exists_shortExact_invL_of_pencil`), and a second class in the same kernel is P⁻¹ (`cls_eq_neg_of_pencil`). Not proved: that the kernel of E → Q is locally free when h⁰(A) > 2 (the rank-2 case is proved in the file). |
| `KernelsSymmetry.lean` | **The dual curve is symmetric, point by point.** Assume φ : E → Q is not a multiple of q. For P ∈ Pic⁰ not of order two inside a kernel of the pencil, the extension 0 → P → K → P⁻¹ → 0 splits, because H¹(P²) = 0: K ≅ P ⊕ P⁻¹ (`exists_section_of_pencil`). Hence P⁻¹ maps into E too (`exists_invL_hom_ne_zero`), and on the curve h⁰(C, B ⊗ P⁻¹) ≠ 0 implies h⁰(C, B ⊗ P) ≠ 0 (`h0_invL_ne_zero`); two classes with the same eigenvalue are equal or inverse (`eq_or_eq_neg_of_eigen_eq`). Not proved: that the eigenvalue is a regular function on the dual curve; classes of order two are excluded. |
| `PicZeroFamily.lean` | **φ_L is onto Pic⁰** (Mumford, *Abelian Varieties* §8, Thm 1): every class of `Faltings.picZero` is t_a^*L ⊗ L⁻¹ for a point a (`exists_phi_eq`, `exists_phi_eq_of_mem`). So X itself, through the Mumford bundle, is a family containing every line bundle of Pic⁰; this is the first step towards the eigenvalue as a regular function on the dual curve. Along the way: Künneth for pr₁^*L ⊗ pr₂^*N with any invertible N (`hi_prodTens`), the same for μ^*L ⊗ pr₂^*N (`hi_family`), and vanishing-form cohomology and base change along pr₁ for any invertible sheaf (`not_mem_supp_RPush_of_fibre`, `hi_eq_zero_of_fibres`). |
| `KernelsHigherRank.lean` | **Classes of Pic⁰ in a kernel, every rank** ([paper/degree-g-1.pdf](../paper/degree-g-1.pdf), §9). In a μ_H-semistable sheaf of degree 0, nonzero maps from pairwise distinct classes of Pic⁰ give an injection of their direct sum (`mono_dsumDesc`), so there are at most rank-many (`card_le_rank`); with χ = 0 and as many classes as the rank it is an isomorphism (`isIso_dsumDesc`), and with trivial determinant the classes sum to zero (`sum_cls_eq_zero`); an extension of a direct sum of classes by a different class splits (`exists_section_of_iso_dsum`). Applied to the kernels of E → Q for any h⁰(A) (`mono_dsumDesc_kernel`, `isIso_dsumDesc_kernel`, `sum_cls_eq_zero_kernel`, the last assuming the kernel locally free). Not proved: that every kernel is filtered by classes of Pic⁰, and the eigenvalue argument in higher rank. |
| `PencilFamily.lean` | **The kernels of the pencil as one family.** On X × 𝔸¹, Ψ = p^*φ − T·p^*q (`pencilFamily`) is onto when every φ − l·q is (`epi_pencilFamily`, by Jacobson and Stacks 056J), its kernel is flat over 𝔸¹ and of finite presentation (`isFlatOver_kernel_pencilFamily`, `isFinitePresentation_kernel_pencilFamily`), and its fibre over l is ker(φ − l·q) (`kerFibreIso`); all four for the Lazarsfeld–Mukai data in `pencilFamily_lmE`. First step towards the eigenvalue as a regular function on the dual curve (paper, Remark `rem:eigen`); not done: the incidence family twisted by the Mumford bundle, and closedness of the incidence. |
| `PencilIncidence.lean` | **The incidence is closed.** The kernel family of `PencilFamily.lean`, pulled back to X × X × 𝔸¹ and twisted by the dual of the Mumford bundle, is flat and of finite presentation over X × 𝔸¹ (`isFlatOver_incFamily`; tensoring with a finite locally free module preserves flatness over a base, `isFlatOver_tens`); its fibre over (x, l) is ker(φ − l·q) ⊗ P_x^∨ (`incFibreIso`), with h⁰ ≥ 1 exactly when P_x = t_x^*L ⊗ L⁻¹ maps nontrivially into ker(φ − l·q) (`one_le_fibreBetti_iff`). By Stacks 0BDN the set of such (x, l) is closed (`isClosed_incidence`, and `isClosed_incidence_lmE` for the Lazarsfeld–Mukai data). Not proved: h⁰ equal to dim Hom (only ≥ 1 ⇔ ≠ 0), non-closed points, and the passage from the closed incidence to a g¹_k on the dual curve (paper, Lemma `lem:gonal`). |
| `PencilIncidenceDim.lean` | **h⁰ of the incidence family is dim Hom**: at a ℂ-point (x, l) the degree-0 fibre Betti number of the incidence family equals dim_ℂ Hom(P_x, ker(φ − l·q)) (`fibreBetti_eq_finrank`, `fibreBetti_eq_finrank_lmE`); the rank of cohomology over a field does not change along an isomorphism of base fields (`finrank_cohomologyOverField_comp`). Completes the identification left as an inequality in `PencilIncidence.lean`. |
| `PencilIncidenceFibres.lean` | **The ℂ-points of the incidence.** For pencils, the fibre of Z over each l lies in φ_L⁻¹{c, −c} and has at most 2·\|K(L)\| points (`exists_inZ_fibre_subset`, `finite_inZ_fibre`); in any rank the fibre is finite and carries at most h⁰(A) classes (`classes_inZ_fibre`). Z is invariant under K(L) and, away from 2-torsion, under x ↦ −x (`inZ_mul_of_mem_kernelSet`, `inZ_inv`); its projection to X is φ_L⁻¹ of the nontrivial part of the dual curve (`fst_image_inZ_eq_curve`); if the dual curve is infinite, the eigenvalue takes infinitely many values (`infinite_snd_image_inZ`). All on ℂ-points; the passage to a g¹_k on the dual curve (dimension of Z, Lüroth) is not done. |
| `DegreeGMinusOne.lean` | **Pencils in degree g − 1 from three named global hypotheses** (`petri_pencils_degree_gMinusOne_of`): the generic curve satisfies Petri for pencils in every degree if (G0) the dual curve of every pencil of degree g − 1 is infinite (`GlobalDualCurveInfinite`; paper Lemma `lem:G`, Prop. `prop:fm`), (G) outside countably many hypersurfaces of the family of curves no closed set Z ⊂ X × 𝔸¹ has the shape of an eigenvalue correspondence (`GlobalNoEigenCorrespondence`, `EigenCorrespondence`; paper Remark `rem:eigen`, Theorems `thm:T2`, `thm:hrk`), and (C) the locus where hom(E, Q) ≥ 2 is constructible (`HomLocusConstructible`). Proved: a second homomorphism produces an `EigenCorrespondence` (`eigenCorrespondence_of_not_mem_span`, from the kernels and incidence files), hence `homIsOneAt_of`; countably many nonzero polynomials have a common non-root (`exists_eval_ne_zero_of_countable`), so (G) and (C) give the generic statement. (G) and (G0) do not mention E, Q, Hom or Petri. |
| `PencilChiZero.lean` | **Pencils of degree g − 1 from hom(E, Q) = 1**, conditionally. `exists_not_extendsWithSections` (proved, any degree): hom(E, Q) = 1 and a non-injective Petri map give a linear or translation deformation along which A does not extend with its sections. `sardStepPencil` (proved): the thesis's Sard argument for the stratum (1, n), localized to an open set of curves. `petri_of_homIsOne_generic`: if hom(E, Q) = 1 for the base-point-free pencils of degree n on the generic curve (`HomIsOneAt`), then the generic curve satisfies Petri for pencils in every degree. `HomIsOneAt` is the only hypothesis, and it is open mathematics. |
| `Sheaves.lean` | `hi`, `chi`, `rk` (Stacks 0HAF), `degH` = c₁·H, defined as χ(L ⊗ F) − χ(F) − rk(F)·χ(L) (Riemann–Roch on an abelian surface), `slope`, `IsMuStable`, `IsMuSemistable`, Mukai's `lam`, `lmDual` = E^∨_{C,A} = ker(ℂ^h ⊗ 𝒪_X → i_*A), `pushedLineBundle` = i_*𝒪_C(D). |
| `ZeroSection.lean` | why part 1 and `Adjunction` say `t ≠ 0`. The zero section cuts out all of X, smooth but not a curve; without `t ≠ 0` both statements are false on every abelian surface (`not_isSmoothCurveOfGenus_zero`). |

## Curves

| file | content |
|---|---|
| `Curves.lean` | the reductions of the Petri condition. Every d ≠ g − 1 comes down to a base-point-free A with h⁰ ≥ 2 and deg A < g − 1 (remove base points; for d > g − 1 pass to K − A first). |
| `RRFinite.lean` | dim L(D) < ∞. |
| `BasePoints.lean` | removing base points keeps L(D). |
| `CurveGeneration.lean` | first step of `LMGeneration`, proved: for D base point free on a smooth projective curve, every stalk of 𝒪_C(D) is generated by the germ of one global section (`exists_section_span_germ_eq_top`; at a closed point the section with the least order allowed there, at the generic point any nonzero one). |
| `CanonicalExists.lean` | **A canonical divisor exists** (`exists_isCanonicalDivisor`, from ω_C), Riemann–Roch with Serre duality (`h0_sub_h0_canonical`), Petri ⇒ ρ ≥ 0 (`rho_nonneg_of_petri`); `MainTheoremFull` (both clauses of part 2) from `MainTheorem`. |
| `SardDegree.lean` | **h⁰(D) ≤ deg D + 1** (`Sard.Deg.degreeBound`). |
| `SardLineBundle.lean` | **h⁰ of the line bundle of D is h⁰(D)** (`Sard.lineBundleH0`, through H⁰(𝒪(D)) ≅ L(D)). |

## The abelian surface

| file | content |
|---|---|
| `AbelianSurface.lean` | the abelian surface X as the smooth projective surface the library theorems ask for (Riemann–Roch, Serre duality, Kodaira vanishing). Proved: X is smooth (Cartier, Stacks 047N), smooth of relative dimension 2, projective given an ample L, and K_X = ⋀²Ω_X ≅ 𝒪_X (`canonical_iso_unit`: Ω_X is free, Stacks 047I, of rank 2). |
| `SurfaceDuality.lean` | `CurveDegree` from `ChiStructureZero`. Proved: χ(L⁻¹) = χ(L) (`chi_invL`: Serre duality on the surface with K_X ≅ 𝒪_X), a section cutting out a curve is nonzero hence regular, and from 0 → 𝒪_X → L → L\|_C → 0 and 0 → L⁻¹ → 𝒪_X → 𝒪_C → 0 (Stacks 0C6K), χ(L\|_C) − χ(𝒪_C) = 2χ(L) − 2χ(𝒪_X) (`curveDegree_of`). |
| `Kodaira.lean` | χ(H) = n proved. Hⁱ(X, L) = 0 for i > 0 and L ample (`finrank_cohomology_eq_zero_of_pos`: Serre duality, K_X ≅ 𝒪_X, L⁻¹ ≅ L^∨, and MMP's Kodaira vanishing), so χ(L) = h⁰(L) (`chi_eq_h0`). |
| `StructureChi.lean` | `ChiStructureZero` reduced to `H1StructureTwo` (h¹(𝒪_X) ≥ 2): h⁰(𝒪_X) = 1 (`hi_unit_zero`), Serre duality for 𝒪_X with K_X ≅ 𝒪_X and 𝒪_X⁻¹ ≅ 𝒪_X (`hi_unit_duality`, `hi_unit_two`), so χ(𝒪_X) = 2 − h¹(𝒪_X) (`chi_unit_eq`); h^i(𝒪^m) = m h^i(𝒪) (`hi_trivialSheaf`), h⁰(Ω¹_X) = 2, h¹(𝒪_X) ≤ 2 by MMP's Hodge symmetry in degree one (`hi_unit_one_le_two`), so χ(𝒪_X) ≥ 0 and `chiStructureZero_iff`. |
| `HodgeSymmetry.lean` | **`ChiStructureZero` proved.** h⁰(Ω¹) ≤ h¹(𝒪) on a smooth projective surface over ℂ (`finrank_differentials_le_finrank_unit_one_of_surface`), from MMP's degree-one Hodge decomposition (private lemmas, reached with `open private`): the de Rham classes W of holomorphic one-forms have dim W ≥ h⁰(Ω¹) and W ∩ W̄ = 0, so 2h⁰(Ω¹) ≤ b₁ = h⁰(Ω¹) + h¹(𝒪). Hence h¹(𝒪_X) = 2 and χ(𝒪_X) = 0 on the abelian surface (`h1StructureTwo`, `hi_unit_one_eq_two`, `chiStructureZero`). |
| `BundleDuality.lean` | Serre duality for vector bundles on X: h^i(F) = h^{2−i}(F^∨) (`finrank_dual_eq`, from Stacks' perfect Serre pairing with ω_X ≅ ⋀²Ω_X ≅ 𝒪_X), so χ(F^∨) = χ(F) (`chi_dual_eq`). The dual of a coherent sheaf is a vector bundle (`isFiniteLocallyFree_dualSheaf`: coherent and reflexive, Stacks 0B3N); in particular E_{C,A} is one (`isFiniteLocallyFree_lmE`). |
| `DegDual.lean` | rk F^∨ = rk F (`rk_dual`), c₁(F^∨)·H = −c₁(F)·H (`degH_dual`) for vector bundles: χ(W⊗L) + χ(W⊗L⁻¹) − 2χ(W) = 2 rk(W) χ(L) by tensoring the two sequences of C = Z(t) with W, Stacks 0AYX on C and the projection formula; `lmE_invariants`. |
| `CurveGenus.lean` | `Adjunction` proved from `ChiStructureZero`. A smooth C = Z(t), t ≠ 0, is connected (Stacks 0FD9, depth ≥ 2 on the smooth surface), hence integral, of dimension 1, and χ(𝒪_C) = χ(𝒪_X) − χ(L⁻¹) = −n = 1 − g. |
| `CanonicalNormal.lean` | **N_C ≅ ω_C** (`InfBN.normalIsCanonical`): K_X trivial, adjunction (MMP), Ω_C ≅ ω_C (Stacks). |
| `DegreeDivisibleProof.lean` | **`DegreeDivisible` is proved** (`degreeDivisible`): the intersection form on Pic X, Pic⁰ numerically trivial (theorem of the cube, deg [2] = 16), (H·H) = 2χ(H), integral curves Cartier (factorial stalks), rank-0 sheaves by 0BEN, dévissage 01YG. |
| `TorsionDegree.lean` | **`TorsionDegreeNonneg` proved** (a coherent sheaf of rank 0 has c₁·H ≥ 0, for L ample). Its support is a proper closed subset of the surface; in dimension 0, c₁·H = 0; in dimension 1, c₁·H = Σ m_Z (L·Z) over the curves Z of the support (Stacks 0BEN), and (L·Z) > 0 for L ample (Stacks 0BEV). |
| `PushedDegree.lean` | `PushedDegree` from `CurveDegree`. Proved: for A of rank 1 on a closed curve Z ⊂ X, c₁(i_*A)·H = deg(L\|_Z) (`degH_pushforward_rankOne`: projection formula, χ(i_*A) = χ(Z, A), and Stacks 0AYX). |
| `Trivial.lean` | `TrivialDegreeZero` from `ChiStructureZero`. Proved: χ and c₁·H are invariant under isomorphism, c₁(𝒪_X)·H = −χ(𝒪_X), 𝒪^{k+1} ≅ 𝒪 ⊞ 𝒪^k. |
| `TrivialSemistable.lean` | **`TrivialSemistable` proved** from `TorsionDegreeNonneg` and `ChiStructureZero`. Proved: a rank-0 subsheaf of 𝒪_X is 0 (`unitTorsionFree`), a subsheaf of 𝒪_X has c₁·H ≤ 0. |
| `MonoEnd.lean` | `MonoEndIsIso` proved. A coherent Q with χ(Q ⊗ L^m) = 0 for every twist is zero (`isZero_of_chi_twist_eq_zero`: the d-th mixed difference of the Euler polynomial, d = dim Supp Q, is Σ m_Z (L^d·Z) > 0 by Stacks 0BEN and 0BEV); the cokernel of an injective endomorphism is such a Q. |
| `StableSimple.lean` | `StableIsSimple` from `MonoEndIsIso`. Proved: a nonzero endomorphism of a μ_H-stable sheaf is injective (`mono_of_isMuStable`, the slope argument), using that a rank-0 subsheaf of a torsion-free sheaf is 0 (`isZero_of_mono_torsionFree`). |

## Chapter 2: the Lazarsfeld–Mukai sheaf, Bogomolov, part 1

| file | content |
|---|---|
| `NoLineBundle.lean` | part 1 from Prop 2.1 and Bogomolov (`part1_of`). |
| `LMKernel.lean` | `LMConstruction` proved from `LMGeneration`. E^∨ is torsion free inside 𝒪_X^h; additivity on 0 → E^∨ → 𝒪_X^h → i_*A → 0 gives rk = h, c₁·H = −2n, χ = n − deg A. |
| `EvalEpi.lean` | second step of `LMGeneration`, proved: h⁰(A) > 0 (`h0_pos_of_isBasePointFree`); H⁰(C, A) has a basis of h⁰(D) sections (`exists_sections_basis`, through the coordinate map into L(D)); the evaluation map of that basis is onto i_*A (`exists_epi_evalMap`: stalks of i_*A are zero off C and equal A_z at i(z); Stacks 01AN). |
| `LMGenerationProof.lean` | `LMGeneration` proved (`lmGeneration`). A global section of E^∨ is a u : 𝒪_X → 𝒪_X^h with u ≫ ev = 0; its coordinates in Γ(𝒪_X) = ℂ, through the biproduct decomposition of 𝒪_X^h, give a relation among the basis of H⁰(A), so they vanish (`eq_zero_of_comp_freeHom`, `subsingleton_sections_lmDual`). |
| `LMDualFree.lean` | **E^∨_{C,A} is a vector bundle** (`isFiniteLocallyFree_lmDual`): off C its stalk is 𝒪^h; at x ∈ C, (i_*A)_x ≅ 𝒪_{X,x}/(f) and ker(R^h ↠ R/(f)) ≅ R^h over a local ring (`LMDualAlgebra.nonempty_ker_linearEquiv_of_surjective`, explicit coordinates); coherent with free stalks is locally free (Stacks 05P2). `lmDual_invariants` (rank h, c₁·H = −2n, χ = n − deg A for any surjective evaluation), `chi_lmE`. |
| `LMStability.lean` | Prop 2.1 from `LMConstruction`, `DegreeDivisible`, χ(H) = n and `LMNoFlatSubsheaf` (a nonzero subsheaf of E^∨ has c₁·H < 0). The argument is the dual of the thesis's and avoids homogeneous sheaves. |
| `LMStable.lean` | `LMStability` (Prop 2.1, stability only) and `lmStableE_of`: `LMStableE` from it, the invariants being proved. |
| `LMStabilityProof.lean` | **`LMStability` from `DegreeDivisible` and `FlatInTrivial`** (`lmStability_of`): the dual of a μ_H-stable vector bundle is μ_H-stable (`isMuStable_dualSheaf`), E^∨ is μ_H-stable for every LM data (`isMuStable_lmDual`); rk F^∨ = rk F for coherent F. |
| `NoFlat.lean` | `LMNoFlatSubsheaf` from `TrivialSemistable`, `FlatInTrivial`, `KernelToCurve` and `SameRankSubsheaf`. Proved here: `h0Detects` (h⁰(F) = 0 means no nonzero 𝒪^k → F, on X proper). |
| `FlatInTrivialProof.lean` | **`FlatInTrivial` is proved** (`flatInTrivial`): a degree-0 subsheaf of 𝒪^m lies, after an automorphism of 𝒪^m, in 𝒪^k with k its rank (`flatInTrivial_strong`, induction on m); base case `hartogsUnit` (an ideal of degree 0 is cosupported at points of depth 2, Stacks 0E9I). |
| `SameRank.lean` | `SameRankSubsheaf` from `TorsionDegreeNonneg`. Proved: χ is additive (Stacks 08AA), L ⊗ − is exact and keeps coherence, cokernels of coherent sheaves are coherent (01BY), rank is additive (0HAI, `rankAdditive`), so c₁·H is additive (`degH_add_of_shortExact`). |
| `KernelCurve.lean` | `KernelToCurve` from `TrivialDegreeZero` and `CurveSubsheaf`, through 0 → ker φ → 𝒪^k → coim φ → 0. Proved: 𝒪^k is coherent of rank k, i_*A is coherent (02O5). |
| `CurveSheaf.lean` | `CurveSubsheaf` from `PushedDegree` and `CurveQuotientDegree`. Proved: `PushedRankZero` (the generic point is off C because dim C = 1 < 2, and i_*A has no sections off C). |
| `CurveQuotient.lean` | `CurveQuotientDegree` from `CurveQuotientZeroDim`. Proved: a coherent sheaf of rank 0 with zero-dimensional support has c₁·H = 0 (`degH_eq_zero_of_supp`, χ(L ⊗ F) = χ(F) by Stacks 0AYT (5)). |
| `CurveQuotientZero.lean` | `CurveQuotientZeroDim` proved. At the generic point of C the stalk of i_*A is a line over the function field and a nonzero Q ⊆ i_*A fills it (A is torsion free), so the cokernel's support is a proper closed subset of C, of dimension ≤ 0. |
| `ChiEndProof.lean` | **Riemann–Roch for End F without ch₂** (`chiEndFormula`): `ChiEndCore.detCore` (c₁(F) = c₁(det F) against every coherent G, dévissage 01YH, Riemann–Roch on curves). Bogomolov is proved. |
| `BogomolovProof.lean` | **Bogomolov from Riemann–Roch for End F** (`bogomolovSemistable_of_chiEndFormula`): saturation, Jordan–Hölder (`Bogo.semistableDevissage`), reflexive hulls (`Bogo.stableReflexiveReduction`: F^∨∨/F has 0-dimensional support), cohomology of End F (`EndCoh.endCohomology`: trace splitting via a local dual basis, idempotent matrices of trace 0). |

## Chapter 3: one homomorphism to the curve, part 2

| file | content |
|---|---|
| `GenericPetri.lean` | part 2 from `InfinitesimalCriterion` and `HomIsOne` (hom(E_{C,A}, i_*(A^∨ ⊗ K_C)) = 1, computed as h⁰(C, 𝒪_C(K − D) ⊗ i^*E^∨)). |
| `Stability.lean`, `LMBundleMaps.lean` | the Lemma on p. 20 (a kernel of E → i_*L is semistable) and **Prop 3.1** (every nonzero φ is onto). |
| `ImageOnCurveProof.lean` | **`ImageOnCurve` proved** (`imageOnCurve`): the coimage of φ is i_*G (Stacks 08KS), a nonzero coherent subsheaf of a line bundle on a smooth curve is invertible of class D' − P with P ≥ 0, and a mono between isomorphic invertible modules on a proper integral curve is an iso. |
| `Homogeneous.lean` | translations, `IsHomogeneous`, **Prop 3.3**, and `HomIsOne` derived. |
| `HomFromKernels.lean` | the rest of `HomIsOne` from `CanonicalMap`, `Prop314`, `ExtensionStable`, `Prop315`, `StableIsSimple` and `HomCount`. |
| `HomCountProof.lean` | **`HomCount` proved** (`homCount`). H⁰(C, B ⊗ (i^*E)^∨) ≃ Hom_X(E, i_*B) for E a vector bundle (`h0TwistLinearEquiv`), i^*(E^∨) ≅ (i^*E)^∨, E^∨ reflexive so E^∨ ≅ (E)^∨; dim Hom(E, i_*B) = 1 (`finrank_hom_eq_one`). |
| `ElementaryModification.lean` | `ElementaryKernel` proved from `LMStableE`. Additivity on 0 → ker φ → E → i_*A' → 0 with rk(i_*A') = 0, c₁(i_*A')·H = 2χ(L) and χ(i_*A') = deg A' + 1 − g (Riemann–Roch on C, `chi_pushedLineBundle`); ker φ is torsion free as a subsheaf of E. |
| `MinimalExtension.lean` | A minimal extension of a μ_H-stable E (c₁·H = H²) by 𝒪^m is μ_H-stable (`ExtMin.minimalExtensionStable`); saturation, `TrivialSaturated` (Hartogs), `flatInTrivial_split`. |
| `ExtensionStableProof.lean` | **`ExtensionStable` is proved** (`extensionStable`): `ExtSplit.extSplitOff` splits an extension by 𝒪^m into 𝒪^k ⊞ a minimal extension. |
| `Prop315Proof.lean` | **Prop 3.15 and hom = 1 without Mukai** (`P315.tower`: a map from a stable T with c₁·H = H², χ > 0 to S is a multiple of an epi T → S with trivial kernel, by descent on λ with Bogomolov; `prop315_of_canonicalSequence`, `homIsOne_of_canonicalSequence`). `CanonicalSequence`. |
| `CanonicalSequenceProof.lean` | `CanonicalSequence` from `CokernelOnCurve` (`CanSeq.canonicalSequence_of_cokernelOnCurve`): ι : 𝒪^h → E dual to E^∨ ⊂ 𝒪^h is mono (`mono_lmIota`), χ(coker ι) = n − deg A. |
| `CanonicalMapProof.lean` | `CanonicalMap` from `CanonicalQuotientOnCurve` and `BogomolovSemistable` (`canonicalMap_of_quotient`): a numerically canonical K on C ∈ \|L\| has the class of L\|_C (`divisorClass_canonical_eq_restriction`, Serre duality on C), a nonzero E → i_*𝒪_C(K−D) is onto (`prop_3_1`); `mulSectionLift` (t· factors through E^∨). |
| `CokernelImage.lean` | coker(𝒪^h → E) is i_*N (`CanSeq.cokernel_lmIota_mem_essImage`, stalkwise: `essImage_of_germ`, `exists_stalkLift`, `exists_mulSection_ideal`); `CokernelOnCurve` from `CokernelClass`. |
| `CokernelInvertible.lean` | N with i_*N ≅ coker ι is invertible (`CanSeq.isInvertible_of_pushforward_iso_cokernel`; `exists_cokernel_transpose`: Ext¹(R/(f), R) ≅ R/(f)); `CokernelClass` from `CokernelClassInv`. |
| `CokernelPairing.lean` | deg N = deg K − deg D (`invertibleCurveDegree_of_cokernel`); `CokernelClassInv` from a nonzero pairing (`cokernelClassInv_of_pairing`, Stacks 0B40). |
| `CokernelTwist.lean` | The class of N through a twist by N⁻¹ (`CanSeq.cokernelClassInv_of_twistMap`, `exists_ne_zero_of_comp_kernel`, `twistSection`, `twistFamilyMap`, `twistMap_of_family`); `TwistFamily`. |
| `TwistFamilyProof.lean` | `TwistFamily` from `StalkTwistRelation` (`CanSeq.TwistFam.twistFamily_of_stalkTwistRelation`): the φ_k built, coker σ^∨ ≅ i_*i^*L, some φ_k ≠ 0, the relation on stalks. |
| `StalkTwist.lean` | **`StalkTwistRelation`** (`CanSeq.TwistFam.stalkTwistRelation`): stalks of tensor products and of i_*, zero on stalks ⇒ zero; **`twistFamily`**: the canonical sequence on every abelian surface. |

## The linear system: base locus and Bertini

| file | content |
|---|---|
| `BasePointsClosed.lean` | **The base points of \|L\| are closed** (`basePointsClosed_of`): one curve component per member (`topDim_eq`), purity, a member through any closed point. |
| `BaseLocusCount.lean` | `BaseLocus` by counting (`baseLocus_of`): no common zero ⇒ generated, `SimpleAt`, closed simple base points ⇒ `ChartSimpleBasePoints`; `BasePointsClosed`, `BaseLengthBound`, `KLTranslations`. |
| `LengthBound.lean` | `BaseLengthBound` from `KoszulIdentity`, `ZeroDimLength`, `LengthOneSimple` (from `LocalLengthOne`, `lengthOneSimple_of`) and `TwoMembers` (proved, `twoMembers_of`). |
| `ZeroDim.lean` | **Lengths on a 0-dimensional subscheme** (`zeroDimLength_of`). |
| `LocalLength.lean` | **Length one: the local equations generate the maximal ideal** (`localLengthOne_of`). |
| `Koszul.lean` | `KoszulIdentity` from `CurveCut` (`koszulIdentity_of`); L·L = (L·C₁) (`selfIntersection_eq_curve`). |
| `CurveCut.lean` | **The Koszul identity on the curve** (`CurveCutProof.curveCut_of`): regularity of s₂\|_{C₁} (UFD stalks), the cut as an effective Cartier divisor on C₁, 0BEU. |
| `SimpleBasePoints.lean` | **Bertini with simple base points** (`SimpleBertini`: regularity of the universal member at base points by the m² test, `forGeneral_smooth_of_simpleBasePoints`); `bertiniInput_of`, `BaseLocus`. |
| `CharZeroBertini.lean` | **Bertini in characteristic 0** for a base-point-free system, no immersion hypothesis (`CharZeroBertini.forGeneral_smooth_of_charZero`); generic conditions on \|L\| (`GenericAlg`); `genericSmoothCurve_of_generates`; `BertiniInput`. |

## The linear system: K(L)

| file | content |
|---|---|
| `KLPhi.lean` | K(L) = ker φ_L, φ_L additive (`KL.phi_mul`, theorem of the square). |
| `KLGroup.lean` | K(L) on the base locus (`KL.kernelSet`, `mapsTo_commonZeroSet`, `translate_injective_of_isClosed`, `klTranslations_of`); `OrderChiLower`, `OrderChi`. |
| `KLRiemannRoch.lean` | \|K(L)\| from Mumford's argument: `mumfordBundle`, `productBundle`, the shear (`KL.shearChi`, proved), `ChiProduct`, `ChiKernel`, `ChiKernelLe`. |
| `KLLeray.lean` | **Künneth for χ** (`KL.chiProduct_holds`) by Leray along pr₂; Leray with the row at q = 0, coherence of R²pr₁_*M (02O5), acyclicity of R²pr₁_*M; `LerayEdgeLinear`, `MumfordVanish`, `MumfordRTwoSuppDim`, `MumfordRTwoH0Le`. |
| `KLEdge.lean` | **The Leray edge isomorphism as modules** (`KL.edgeModuleIso`, `KL.cohomologyOverFieldEdgeIso`), hence **`LerayEdgeLinear`** (`KL.lerayEdgeLinear`). |
| `KLMumford.lean` | **`MumfordVanish` from `GlobalVanishM` and `RqSuppFinite`** (`KL.mumfordVanish_of_global`): acyclicity on a zero-dimensional support, the linear edge, a coherent module with zero-dimensional support and no sections is zero. |
| `KLVanish.lean` | **A nontrivial P ∈ Pic⁰ has no cohomology** (`KLVanish.hi_eq_zero`), **Hⁿ(X × X, M) = 0 for n ≠ 2** (`KLVanish.globalVanishM`), cohomology and base change in vanishing form over an affine Noetherian base (`KLVanish.CBC.exists_away_isZero`), `MumfordBaseChange`, `KLFinite`, `rqSuppFinite`. |
| `KLBaseChange.lean` | **Cohomology and base change along pr₁** (`KLBaseChange.mumfordBaseChange`: flat base change of the perfect R pr₁_*M, derived Nakayama), Rᵠpr₁_*M = 0 for q ≥ 3, the support of R²pr₁_*M is K(L) given zero-dimensional support. |
| `MumfordStalks.lean` | **Top-degree base change** (`KL.mumfordTopBaseChange`, Stacks 0EX3(c)), every point of K(L) in the support of R²pr₁_*M, cyclic stalks; h⁰(R²) ≤ \|K(L)\| from `MumfordRTwoStalkReduced`. Chart lemmas `KL.Chart`. |
| `KLClosed.lean` | **K(L) is closed** (`KLBaseChange.klClosed`: the ℂ-points of supp R²pr₁_*M). |
| `KLSeesaw.lean` | **The seesaw, local half** (`KLSeesaw.seesawOpen`): Stacks' kernel model of H⁰, the matrix vanishes at every ℂ-point hence on a reduced base, the constant section trivialises. Hence K(L) finite (`openKLFinite`). |
| `KLFinite.lean` | **K(L) finite** from the seesaw: 𝒪 not ample, no ample N with N ⊗ (−1)^*N trivial, an ample module is not homogeneous given `SeesawOpen`; an irreducible curve in K(L) has C² = 0 (`openKLCurveIsotropic`: curves are zero sets of sections, disjoint translates). |
| `KLOrigin.lean` | **T₀K(L) = 0** (`openTangentKernelZeroPic`): a chart model of the kernel functor at the origin (`OriginModel`, kernel model of H⁰ for the Mumford family, cut down to 0 since K(L) is finite) gives a finite group scheme; Cartier (Stacks 047N) makes it reduced. |
| `KLDualTop.lean` | **A line bundle on X[ε] with R² of length 2 is trivial** on an abelian surface (`KL.dualTopTrivial`): length over ℂ[ε] = dimension, Leray, top-degree Serre duality with ω_X ≅ 𝒪_X, the ε-sequence, five lemma. |
| `KLReduced.lean` | **K(L) is reduced, from its first-order points** (`openKLStalkReduced_of_dualPoint`): a non-constant ℂ[ε]-point along which R² has length 2 would have trivial Mumford bundle, so dφ_L kills its tangent vector, and T₀K(L) = 0. The main theorem on its 3 open points. |
| `KLFirstOrder.lean` | **A non-reduced stalk of K(L) gives a first-order point** (`openDualPointOfNonReduced`): the Artinian stalk onto ℂ[ε] (Nakayama), the ℂ[ε]-point through Spec of the stalk, length 2 of Γ(b^*R²) (Stacks 0098). With `KLReduced.lean`, **K(L) is reduced** (`openKLStalkReduced`). The main theorem on its one open point (`mainTheorem_of_petriClosed`). |

## Chapter 1: the infinitesimal criterion

| file | content |
|---|---|
| `Lemma110.lean` | **Lemma 1.10** (`Costruzione`, `Costruzione.delta` = δ(C, A), `finrank_ker_delta_add`, `delta_injective_iff`); `Corollary19`, `infinitesimalCriterion_of_corollary19`. |
| `InfinitesimalProof.lean` | Chapter 1, family side (`InfBN`): embedded first-order deformations, `ExtendsWithSections`, the named statements `SmoothGenerically`, `SardStep`, `Pareschi18`; `corollary19_of`, `infinitesimalCriterion_of`. `mainTheorem_of_51`. |
| `SardDecomposition.lean` | The Sard step over \|L\| alone (`Sard`): linear and trivial deformations, `SardStepFor`, `liftAtSmoothPoint` (proved), `BNFamily`, `ExistsSmoothPiece`, `TrivialExtends`, `Pareschi18NormalSpan`, `corollary19_of_decomposed`. |
| `SardStrata.lean` | **Generic smoothness at a point** (`Sard.existsSmoothPiece`); `TrivialExtends` from `LineBundleH0` and `TrivialH0`; the Sard step by strata (`ExistsBNPieces`, `DegreeBound`, `sardLinear_of_pieces`, `corollary19_of_round2`). |
| `SardBN.lean` | The Brill–Noether pieces reduced (`Sard.existsBNPieces_of`): `LinearDirection`, `dualPt`, `LinearIsDirection`, `PieceWithTangents`. |

## Chapter 1: families and the Brill–Noether strata

| file | content |
|---|---|
| `SardFamily.lean` | **The universal curve along c + εu** (`Sard.universalCurveBaseChange`), **0 → A → A_ε → A → 0** (`Sard.epsSequence`); `GrauertDualNumbers`, `ExistsBNStratumFamily`, `existsPiecesUniversal_of`. |
| `SardUniversal.lean` | **Same zero scheme ⇒ unit multiple** (`Sard.sameZeroSchemeUnit`), **closed fibre of V(a + εw)** (`Sard.zeroSchemeClosedFibre`); `h0EpsUpperBound_of` (`EpsSequence`); the universal curve over 𝔸ⁿ (`univCurve`), `UniversalCurveBaseChange`, `ExistsPiecesUniversal`, `existsPiecesWithTangentBounds_of_universal`. |
| `SardBaseChange.lean` | **Flat base change of H⁰ along ℂ → ℂ[ε]** (`Sard.sectionsDualBaseChange`), **`Sard.trivialH0`**; `linearIsDirection_of` (`ZeroSchemeClosedFibre`, `SameZeroSchemeUnit`), `existsPiecesWithTangents_of` (`H0EpsUpperBound`, `ExistsPiecesWithTangentBounds`). |
| `SardH0BaseChange.lean` | `H0TwoTermComplex` from `H0BaseChangeComplex` (a finite free complex computing H⁰ after any base change), itself from `CechH0Model` and `FlatPerfectH0Model`. |
| `SardH0Proof.lean` | **`Sard.h0BaseChangeComplex`**: near a point, a matrix whose kernel is H⁰ after every base change (Stacks' `exists_away_kernelModel` read on an affine open). |
| `SardGrauert.lean` | **Constant rank over a reduced base is constant to first order** (`Sard.kernelDimDualNumbers`); h⁰(G) = 2h⁰ of the closed fibre over ℂ[ε] when sections extend; `GrauertDualNumbers` from `H0TwoTermComplex` or `SectionsExtendDualNumbers`; `BNStratumPoincare` and the covering clause. |
| `BNStrata.lean` | The Brill–Noether strata over \|L\|: **the relative Picard atlas** (`openPicardAtlas`: the Hilbert scheme of degree d + 2n divisors of the universal curve over the smooth locus `openSmoothLocus`, twisted by L⁻¹), the h⁰ ≥ r+1 locus determinantal (`Sard.h0Locus_determinantal`), `fibreH0EqH0`, `lineBundleDivisorInvariant`; `OpenBNStratumPoincare` from `OpenBPFOpenOnStratum` and `OpenPetriClosedOnStratum` (`openBNStratumPoincare_of_split`). |
| `BPFOpen.lean` | **Base-point freeness is open on the Brill–Noether strata** (`openBPFOpenOnStratum`): base point free ⇔ every point is in the non-vanishing locus of a section; in a proper flat family this is open on h⁰ = r + 1 (`CutG.fibreNV_locally_open`). The kernel model of H⁰ on a chart, natural in the base (`FreeModel`). |
| `Petri/*.lean` (12 files) | **Petri failure is a minor condition on the Brill–Noether strata** (`openPetriClosedOnStratum`): the local matrix model and its patching (`StratumLocal`, `PetriModel`, `PetriSplit`), the pairing by bases (`PetriPairing`, `PetriRank`), the assembly (`PetriAssemble`, `PetriGeneral`), multiplication commutes with pullback (`PullMulComp`), multiplication in kernel coordinates (`KernelMul`), the complementary family (`Complement`). **`MainProof.lean`: `mainTheorem : MainTheorem`, `mainTheoremFull`.**. |

## Chapter 1: Pareschi's Proposition 1.8

| file | content |
|---|---|
| `NormalSections.lean` | Prop 1.8 on normal sections (`InfBN`): ω_C, N_C = i^*L, ν = Serre duality ∘ H⁰(α) (`nu_separates`), `Pareschi18Normal`, `pareschi18_of_normal`. |
| `PareschiExplicit.lean` | The two families of deformations: `linearDeform` (V(t + εs), `linearZero_flat`, `linearDeformFibre`), `translationDeform` (`isIso_shear`), `deformPW`; `Pareschi18Explicit`, `pareschi18For_of_explicit`, `corollary19_of_explicit`, `normalSpanning_of` (`RestrictionCodim`, `TranslationsIndependent`). `mainTheorem_of_64`. |
| `PareschiSplit.lean` | **H⁰(L)\|_C has codimension ≤ 2 in H⁰(N_C)** (`InfBN.restrictionCodim`); `Pareschi18Vanishing`, `TranslationsIndependentFor`, `pareschi18Explicit_of_split`. |
| `TranslationNormal.lean` | Translations of C and their normal sections (`InfBN`): T₀X of dimension 2, the first-order translation and its normal section `nTrans`, linear in ξ up to the two-parameter decomposition (`nTransSMul`, `twoParamTrans`, `nTransAdd_of_decomp`); two embedded first-order deformations with the same normal section are equal (`ENU.embeddedNormalUnique`); `openPareschi18Split_of_decomp`. |
| `TwoParam.lean` | **The two-parameter decomposition** over ℂ[ε₁, ε₂] (`TPD.twoParamDecomp`, flatness by the equational criterion), hence **normal sections of translations are additive** (`TPD.nTransAdd`). |
| `Pareschi/*.lean` (35 files) | **Pareschi's Prop 1.8** (`openPareschi18Vanishing`, `openPareschi18Split`): the Costruzione, δ and ν, Lemma 1.6, the ε-sequences on C[ε], the projection formula, the splitting of the restriction along V(t + εs) (`LinearSplit`) and along the translations (`TwistProof.translationTwist`, `TransEps`), the covers and lifts. `Vanishing.lean` ends with the main theorem on its 2 open points. |

## The theorem

`Petri/MainProof.lean` (in the row of `Petri/*.lean` above) states `mainTheorem : MainTheorem` and `mainTheoremFull`. The files of earlier reductions, `mainTheorem_of_*`, remain in the source; each proves the theorem from the statements still to be proved at that stage.

| file | content |
|---|---|
| `MainReduction.lean` | `OpenPareschi18Split` from its vanishing clauses (`openPareschi18Split_of_vanishing`), `OpenBNStratumPoincare` from Petri failure on the strata (`openBNStratumPoincare_of_petri`), and the theorem from the three statements proved last (`mainTheorem_of_openPoints_klStalk`). |

## Publication

| file | content |
|---|---|
| `OpenPoints.lean` | each named statement closed over the setting of `MainTheorem` (`OnEverySetting`: every complex abelian surface, L ample with h⁰(L) = n ≥ 2 and Pic X = ℤ[L] + Pic⁰ X), one `Prop` each (`OpenChiStructureZero`, …), with the theorems that prove them or derive one from another, and the reductions `mainTheorem_of_openPoints_*`. |
| `Registry.lean` (repository root, library `AbelianPetriRegistry`) | the CA annotations: the theorem, the results and the reductions as `@[publish]`, the closed statements as `@[open_point]`; `#ca_registry "registry/"` writes the registry during `lake build`. |

