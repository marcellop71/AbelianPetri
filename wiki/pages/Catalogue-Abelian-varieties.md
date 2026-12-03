# Catalogue: abelian varieties

Almost everything here is about a complex abelian **surface**. In Lean that is `X` with
`[GrpObj X] [IsAbelianVariety ℂ X]` and `topologicalKrullDim X.left = 2`. A few results hold on
an abelian variety of any dimension, and the entry says so. *Setting form* means the hypotheses of
the thesis: $L$ ample, $h^0(L) = n \ge 2$, $\operatorname{Pic} X = \mathbb Z[L] + \operatorname{Pic}^0 X$
(see the [index](Catalogue)). $\operatorname{Pic}^0 X$ is `Faltings.picZero ℂ X`.

---

## The structure sheaf

For a complex abelian surface,

$$
h^1(X, \mathcal O_X) = 2, \qquad \chi(\mathcal O_X) = 0 .
$$

These come in four pieces, each proved:

| Statement | Lean | File |
|---|---|---|
| $\chi(\mathcal O_X) = 2 - h^1(\mathcal O_X)$ | `AbelianPetri.chi_unit_eq` | `AbelianPetri/StructureChi.lean` |
| $h^1(\mathcal O_X) \le 2$ | `AbelianPetri.hi_unit_one_le_two` | `AbelianPetri/StructureChi.lean` |
| $h^1(\mathcal O_X) \ge 2$ (`H1StructureTwo X`) | `AbelianPetri.h1StructureTwo` | `AbelianPetri/HodgeSymmetry.lean` |
| $\chi(\mathcal O_X) = 0$ (`ChiStructureZero X`) | `AbelianPetri.chiStructureZero` | `AbelianPetri/HodgeSymmetry.lean` |

- **Hypotheses in Lean:** an abelian surface over $\mathbb C$ that carries an ample invertible
  `L`. The ample bundle is used to make $X$ projective.
- **Proof idea (docstrings):**
  - $h^0(\mathcal O_X) = 1$.
  - Serre duality with $K_X \cong \mathcal O_X$ gives $h^2(\mathcal O_X) = 1$ and
    $h^i(\mathcal O_X) = 0$ for $i \ge 3$.
  - $\Omega^1_X \cong \mathcal O_X^2$ gives $h^0(\Omega^1_X) = 2$.
  - Hodge symmetry in degree one (MMP) gives both inequalities. See
    [Surfaces](Catalogue-Surfaces#hodge-symmetry-in-degree-one-lower-half).

---

## Kodaira vanishing, in the form $\chi(L) = h^0(L)$

For $L$ ample on a complex abelian surface, $\chi(L) = h^0(L)$.

- **Lean:** `AbelianPetri.chi_eq_h0`, `AbelianPetri/Kodaira.lean`. Status: proved.
- **Hypotheses in Lean:** an abelian surface over $\mathbb C$, `L` invertible and ample.
- **Gap:** the vanishing $H^i(X, L) = 0$ for $i > 0$ is proved in the same file
  (`finrank_cohomology_eq_zero_of_pos`), but it is not published in the registry. Only
  `chi_eq_h0` carries a registry status.
- **Rests on:** Serre duality with $K_X \cong \mathcal O_X$ and Kodaira vanishing for
  $L^\vee$ from MMP
  (`MMP.Mori.subsingleton_derivedCohomologyOverField_dualSheaf_of_isAmple_complex`).

## Serre duality for vector bundles

For $F$ locally free of finite rank on a complex abelian surface,

$$
h^i(X, F) = h^{2-i}(X, F^\vee), \qquad \chi(F^\vee) = \chi(F).
$$

- **Lean:** `AbelianPetri.finrank_dual_eq` and `AbelianPetri.chi_dual_eq`,
  `AbelianPetri/BundleDuality.lean`. Status: both proved.
- **Hypotheses in Lean:** an abelian surface with an ample invertible `L` (used for
  projectivity), and `F` with `IsFiniteLocallyFree F`. The first is stated for every
  $i \in \mathbb Z$, with both sides $0$ outside $[0, 2]$.

---

## The theorem of the square

For $\mathbb C$-points $a, b$ of an abelian variety $X$ and $L$ invertible, with
$\varphi_L(a) = [t_a^*L] - [L] \in \operatorname{Pic} X$,

$$
\varphi_L(a + b) = \varphi_L(a) + \varphi_L(b).
$$

- **Lean:** `AbelianPetri.KL.phi_mul`, `AbelianPetri/KLPhi.lean`; $\varphi_L$ is
  `AbelianPetri.KL.phi`. Status: proved.
- **Hypotheses in Lean:** `[GrpObj X] [IsAbelianVariety ℂ X]` and `L` invertible. **Any
  dimension** is allowed. The group law on points is the product of $\mathbb C$-points of the
  group object.
- **Rests on:** Stacks' theorem of the cube (`Stacks.Cube.hasTheoremOfTheCube`).

## The seesaw, local half

Let $Y$ be an abelian variety over $\mathbb C$ and $Q$ an invertible sheaf on
$Y \times Y$, trivial on every fibre $Y \times \{y\}$ over a $\mathbb C$-point. Then every
point of $Y$ has an open neighbourhood $U$ with $Q|_{\mathrm{pr}_2^{-1}U}$ trivial.

- **Lean:** statement `AbelianPetri.KL.SeesawOpen`, proved by `AbelianPetri.seesawOpen`
  (`AbelianPetri/OpenPoints.lean`). The proof is `AbelianPetri.KLSeesaw.seesawOpen` in
  `AbelianPetri/KLSeesaw.lean`. Status: proved.
- **Hypotheses in Lean:** any dimension. **Gap:** it is stated only for $Y \times Y \to Y$
  with $Y$ an abelian variety. The classical seesaw (Mumford §5 Cor. 6, Hartshorne III.12.9)
  allows any complete variety times any variety.
- **Rests on:** Mumford §5 Cor. 6 and Hartshorne III.12.9, as cited in the docstring. The proof
  uses Stacks' degree-0 kernel model
  (`Stacks.AlgebraicGeometry.ProperFlatGlobalSections.exists_away_kernelModel`) and
  `Cube.isClosed_setOf_isTrivial_fiber`.

---

## $K(L)$ is finite and closed

Let $K(L) = \{a : t_a^*L \cong L\}$, the $\mathbb C$-points (`AbelianPetri.KL.kernelSet`).
For $L$ ample, $K(L)$ is finite, and it is the set of closed points of a closed subset of
$X$.

- **Lean:**
  - statement `AbelianPetri.OpenKLFinite`, proved by `AbelianPetri.openKLFinite`;
  - statement `AbelianPetri.OpenKLClosed`, proved by `AbelianPetri.openKLClosed`.

  Both are in `AbelianPetri/OpenPoints.lean`; the definitions are in `KLVanish.lean` and
  `KLFinite.lean`. Status: both proved.
- **Hypotheses in Lean:** setting form, so the Néron–Severi hypothesis is included.
- **Gap:** the textbook result (Mumford §6, Application 1) needs only $L$ ample. Here
  $\mathrm{NS} = \mathbb Z L$ is used to exclude a curve $C \subseteq K(L)$ with
  $C^2 = 0$ (`openKLCurveIsotropic`).
- **Rests on:** Mumford, *Abelian Varieties*, §6 Application 1 and §8 (iv). Closedness reads
  $K(L)$ as the support of $R^2\mathrm{pr}_{1*}M$, $M = \mu^*L\otimes\mathrm{pr}_2^*L^\vee$.

## Line bundles on $X[\varepsilon]$ with $R^2$ of length 2

For a complex abelian surface $X$ and an invertible $P$ on $X \times \operatorname{Spec}\mathbb C[\varepsilon]$
whose $R^2q_*P$ has length 2 over $\mathbb C[\varepsilon]$, $P$ is trivial.

- **Lean:** `AbelianPetri.KL.dualTopTrivial` (the statement `KL.DualTopTrivial X`),
  `AbelianPetri/KLDualTop.lean`. Status: proved.
- **Hypotheses in Lean:** an abelian surface over $\mathbb C$ (no ample bundle needed).
- **Gap:** the statement needs $X$ connected: on $A \times (\mathbb Z/2)$ a bundle trivial on the
  closed fibre with nonzero deformation class on both components has $R^2$ of length $1 + 1$.
- **Proof idea:** length over $\mathbb C[\varepsilon]$ is dimension over $\mathbb C$; Leray over
  $\operatorname{Spec}\mathbb C[\varepsilon]$ gives $h^2(X, p_*P) = 2$; top-degree Serre duality with
  $\omega_X \cong \mathcal O_X$ gives $\dim \operatorname{Hom}(p_*P, \mathcal O_X) = 2$; with
  $\dim\operatorname{End}\mathcal O_X \le 1$ and $0 \to P_0 \to P \to P_0 \to 0$ there is a section
  restricting to an isomorphism on the closed fibre, and the five lemma concludes.

---

## $T_0K(L) = 0$ ($K(L)$ is reduced at the origin)

A tangent vector $\xi$ at the origin of $X$ with
$\operatorname{shear}_\xi^*\,p^*L \cong p^*L$ on $X[\varepsilon]$ is zero.

- **Lean:** `AbelianPetri.openTangentKernelZeroPic : OnEverySetting (… InfBN.TangentKernelZeroPic L)`,
  `AbelianPetri/KLOrigin.lean`. Status: proved.
- **Hypotheses in Lean:** setting form. The statement is `dPhiPic L ξ = 0 → ξ = 0`, where
  `dPhiPic` is $\varphi_L$ over $\mathbb C[\varepsilon]$ with values in $\operatorname{Pic}(X[\varepsilon])$.
- **Rests on:** Cartier's theorem (group schemes in characteristic $0$ are reduced), applied
  to a finite chart model of $K(L)$ at the origin.

---

## Künneth for $\chi$, and the shear

On $X \times X$, with $M = \mu^*L \otimes \mathrm{pr}_2^*L^\vee$,

$$
\chi(M) = \chi(\mathrm{pr}_1^*L\otimes\mathrm{pr}_2^*L^\vee), \qquad
\chi(\mathrm{pr}_1^*L\otimes\mathrm{pr}_2^*L^\vee) = \chi(L)\,\chi(L^\vee).
$$

- **Lean:**
  - shear invariance: statement `AbelianPetri.KL.ShearChi X L`, proved by
    `AbelianPetri.KL.shearChi`, `AbelianPetri/KLRiemannRoch.lean`;
  - Künneth: statement `AbelianPetri.OpenKLChiProduct` (setting form of `KL.ChiProduct`), proved
    by `AbelianPetri.openKLChiProduct`, `AbelianPetri/OpenPoints.lean`.

  Status: both proved.
- **Hypotheses in Lean:**
  - `shearChi` takes only `[GrpObj X]` and any module `L`. As everywhere, $h^i$ is `finrank`,
    which Lean sets to $0$ on an infinite-dimensional space, so the identity carries content
    only when the cohomology is finite.
  - The Künneth statement is published in setting form. Its proof (`KL.chiProduct_holds`, not
    published separately) uses only $\dim X = 2$ and $L$ ample.
- **Rests on:** Leray along $\mathrm{pr}_2$, flat base change, and the projection formula for a
  locally free sheaf (docstring of `AbelianPetri/KLLeray.lean`).

## Mumford's vanishing

1. A nontrivial $P \in \operatorname{Pic}^0(X)$ has $H^i(X, P) = 0$ for all $i$
   (Mumford §8 (vii)).
2. $H^n(X\times X, \mu^*L\otimes\mathrm{pr}_2^*L^\vee) = 0$ for $n \ne 2$.
3. In the top degree, cohomology commutes with base change along $\mathrm{pr}_1$:
   $\dim R^2\mathrm{pr}_{1*}M \otimes \kappa(a) \le h^2(M|_{\{a\}\times X})$.

- **Lean:**
  1. `AbelianPetri.KLVanish.hi_eq_zero`, `AbelianPetri/KLVanish.lean`;
  2. statement `AbelianPetri.OpenKLGlobalVanishM`, proved by `AbelianPetri.openKLGlobalVanishM`,
     `AbelianPetri/OpenPoints.lean`;
  3. statement `AbelianPetri.KL.MumfordTopBaseChange X L`, proved by
     `AbelianPetri.KL.mumfordTopBaseChange`, `AbelianPetri/MumfordStalks.lean`.

  Status: all proved.
- **Hypotheses in Lean:**
  1. An abelian surface, $L$ ample, and $\operatorname{Pic} X = \mathbb Z[L]+\operatorname{Pic}^0 X$.
     **Gap:** Mumford's statement needs no Néron–Severi hypothesis.
  2. Setting form.
  3. An abelian surface and $L$ invertible; no ampleness.
- **Rests on:** Stacks 0EX3 (c) and 0098 (item 3); Stacks 07VK and 0BDK (the base change used
  for vanishing).

---

## Riemann–Roch for $\operatorname{End} F$

For $F$ a $\mu_H$-stable vector bundle of rank $r$ on a complex abelian surface with
$\mathrm{NS}(X) = \mathbb Z H$,

$$
\chi(\operatorname{End} F) = 2r\,\chi(F) - c_1(F)^2 .
$$

- **Lean:** statement `AbelianPetri.Bogo.ChiEndFormula X L`, proved by
  `AbelianPetri.chiEndFormula` (`AbelianPetri/ChiEndProof.lean`). The setting form is
  `AbelianPetri.openChiEndFormula`. Status: proved.
- **Hypotheses in Lean:** $L$ ample, $h^0(L) = n \ge 2$, and
  $\operatorname{Pic} X = \mathbb Z[L]+\operatorname{Pic}^0 X$.
- **Gap:** $c_1(F)^2$ is written as $(c_1(F)\cdot H)^2/(2\chi(L))$, its value when
  $\mathrm{NS} = \mathbb Z H$ (with $H^2 = 2\chi(L)$). No $\mathrm{ch}_2$ is used.
- **Rests on:** dévissage (Stacks 01YH), the projection formula, and Riemann–Roch on curves
  (Stacks 0AYV, 0DJ5). The identity proved on the way, $c_1(F) = c_1(\det F)$ tested against
  every coherent sheaf, is `AbelianPetri.ChiEndCore.detCore` (proved; integral proper surface
  over $\mathbb C$).

## Cohomology of $\operatorname{End} F$

For $F$ a $\mu_H$-stable vector bundle on a complex abelian surface with $L$ ample,

$$
h^0(\operatorname{End}F) = h^2(\operatorname{End}F) = 1,\qquad h^1(\operatorname{End}F)\ge 2 .
$$

- **Lean:** statement `AbelianPetri.EndCoh.EndCohomology' X L`, proved by
  `AbelianPetri.EndCoh.endCohomology`, `AbelianPetri/BogomolovProof.lean`. Status: proved.
- **Hypotheses in Lean:** `X.left` integral, an abelian surface, $L$ ample. No Néron–Severi
  hypothesis.

## Bogomolov's inequality

For $F$ $\mu_H$-semistable on a complex abelian surface with $\mathrm{NS}(X) = \mathbb Z H$,

$$
\lambda(F) = \tfrac12 c_1(F)^2 - \operatorname{rk}(F)\,\chi(F) \ge 0 ,
$$

that is, $\Delta(F) = 2rc_2 - (r-1)c_1^2 \ge 0$, since $\chi(F) = \tfrac12 c_1^2 - c_2$ on an
abelian surface.

- **Lean:**
  - statement `AbelianPetri.OpenBogomolovSemistable` (setting form of `BogomolovSemistable X L`),
    proved by `AbelianPetri.openBogomolovSemistable`, `AbelianPetri/OpenPoints.lean`;
  - the reduction from stable to semistable (Jordan–Hölder) is
    `AbelianPetri.Bogo.bogomolovSemistable_of_bogomolov`, `AbelianPetri/BogomolovProof.lean`.

  Status: both proved.
- **Hypotheses in Lean:** setting form.
- **Gap:**
  - $\lambda$ is `lam`, written with $c_1^2 = (c_1\cdot H)^2/H^2$. It is Mukai's $\lambda$
    only under $\mathrm{NS}=\mathbb Z H$, which the setting assumes.
  - The general Bogomolov inequality is not stated.
  - The proof goes through $\chi(\operatorname{End} F)$ and $h^1(\operatorname{End}F) \ge 2$
    (the two previous entries) and the reduction to bundles on [Surfaces](Catalogue-Surfaces).

## The dual of a stable bundle is stable

If $F$ is a $\mu_H$-stable vector bundle on a complex abelian surface, so is $F^\vee$.

- **Lean:** `AbelianPetri.isMuStable_dualSheaf`, `AbelianPetri/LMStabilityProof.lean`. Status:
  proved.
- **Hypotheses in Lean:** $L$ ample, with a nonzero section `t` (used to have a curve in
  $|L|$). No Néron–Severi hypothesis.

## Degrees are multiples of $H^2$ when $\mathrm{NS} = \mathbb Z H$

If $\operatorname{Pic} X = \mathbb Z[L] + \operatorname{Pic}^0 X$, then $2\chi(L) = H^2$
divides $c_1(G)\cdot H$ for every coherent $G$.

- **Lean:** statement `AbelianPetri.DegreeDivisible X L` (`AbelianPetri/Stability.lean`), proved
  by `AbelianPetri.degreeDivisible`, `AbelianPetri/DegreeDivisibleProof.lean`. Status: proved.
- **Hypotheses in Lean:** $L$ ample, $h^0(L) = n \ge 2$, and the Pic hypothesis.
- **Rests on:** the intersection form on $\operatorname{Pic}$ (Stacks `picardIntersection`)
  vanishing on $\operatorname{Pic}^0$ by the theorem of the cube, Stacks 0BEN, and dévissage
  (Stacks 01YG).

---

## Curves in $|L|$

Let $X$ be a complex abelian surface, $L$ ample with $h^0(L) = n$, and
$C = C_t = Z(t)$ for a section $t \ne 0$.

**Adjunction: genus.** If $C_t$ is smooth, it is a smooth projective curve of genus
$n + 1$.
- **Lean:** statement `AbelianPetri.Adjunction X L n` (`AbelianPetri/NoLineBundle.lean`), proved
  by `AbelianPetri.adjunction_of`, `AbelianPetri/CurveGenus.lean`. Status: proved.
- **Hypotheses in Lean:** `ChiStructureZero X` and $\chi(L) = n$. Both are proved above
  (`chiStructureZero`, `chi_eq_h0`).
- **Rests on:** Stacks 0FD9 (the zero scheme of a regular section of an ample bundle is
  connected); $\chi(\mathcal O_C) = 1-g$.

**Adjunction: $N_C \cong \omega_C$.** For every smooth $C_t$, $N_C = L|_C \cong \omega_C$.
- **Lean:** statement `AbelianPetri.InfBN.NormalIsCanonical X L` (`AbelianPetri/NormalSections.lean`),
  proved by `AbelianPetri.InfBN.normalIsCanonical`, `AbelianPetri/CanonicalNormal.lean`. Status:
  proved.
- **Hypotheses in Lean:** an abelian surface and $L$ invertible; no ampleness.
- **Rests on:** MMP's adjunction $i^*(\Omega^2_X\otimes L) \cong \Omega^1_C$,
  $\Omega^2_X\cong\mathcal O_X$, and Stacks' $\Omega^1_C \cong \omega_C$ on a smooth curve.

**The canonical class of $C$ is $L|_C$.** For $K$ a canonical divisor on a smooth $C_t$,
$\mathcal O_C(K) \cong L|_C$ in $\operatorname{Pic} C$.
- **Lean:** `AbelianPetri.divisorClass_canonical_eq_restriction`,
  `AbelianPetri/CanonicalMapProof.lean`. Status: proved.
- **Gap:** *canonical divisor* is numeric in Lean (`IsCanonicalDivisor`:
  $\deg K = 2g-2$ and $h^0(K) = g$). The theorem shows such a $K$ has the class of $L|_C$.

**Restriction of sections.** The cokernel of $H^0(X, L) \to H^0(C, N_C)$ has dimension at most
$2$; it embeds in $H^1(X,\mathcal O_X)$.
- **Lean:** statement `AbelianPetri.InfBN.RestrictionCodim L t`, proved by
  `AbelianPetri.InfBN.restrictionCodim`, `AbelianPetri/PareschiSplit.lean`. Status: proved.
- **Hypotheses in Lean:** $L$ ample and `[IsCurve ℂ (curveOf X L t)]`.

**Normal sections separate $H^1(\mathcal O_C)$.** Given $\alpha : N_C \cong \omega_C$, Serre
duality gives $\nu : H^0(N_C) \to H^1(C,\mathcal O_C)^\vee$, and for every
$\eta \ne 0$ some $u$ has $\nu(u)(\eta) \ne 0$.
- **Lean:** `AbelianPetri.InfBN.nu_separates`, `AbelianPetri/NormalSections.lean`. Status:
  proved.
- **Hypotheses in Lean:** $C_t$ a smooth projective curve and an isomorphism $\alpha$. No
  group structure is used.

**Bertini for $|L|$.** If $|L|$ is base-point free, the generic $C_t$ is a smooth
projective curve of genus $n+1$.
- **Lean:** `AbelianPetri.GenericAlg.genericSmoothCurve_of_generates`,
  `AbelianPetri/CharZeroBertini.lean`. Status: proved.
- **Hypotheses in Lean:** $n \ge 1$, $h^0(L) = n$, and base-point freeness
  (`(sectionsFamily X L).Generates`). *Generic* is `Generically` (see the [index](Catalogue)).

**Base points are closed.** The base points of $|L|$ are closed points: $|L|$ has no fixed
component.
- **Lean:** statement `AbelianPetri.OpenBasePointsClosed`, proved by
  `AbelianPetri.openBasePointsClosed`, `AbelianPetri/OpenPoints.lean`. Status: proved.
- **Hypotheses in Lean:** setting form.
