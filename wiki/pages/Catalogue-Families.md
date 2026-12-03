# Catalogue: families, base change, Picard

Results about families of schemes and sheaves: cohomology and base change for $H^0$,
first-order deformations over $\mathbb C[\varepsilon]$, generic smoothness, and the families
over the linear system $|L|$ (smooth locus, relative Picard atlas, Brill–Noether strata). See
the [index](Catalogue) for conventions. The seesaw is on
[Abelian varieties](Catalogue-Abelian-varieties).

---

## $H^0$ of a proper flat family is the kernel of a matrix

Let $q : P \to S$ be proper and flat over a locally noetherian $S$, and $F$ invertible on
$P$. Near every point of $S$ there are an affine open $\mathrm{Spec}A \subseteq S$
and a matrix $d : A^a \to A^b$ such that, for every ring map $A \to B$,

$$
H^0(P_B, F_B) \;\cong\; \ker\big(d\otimes_A B\big) \quad\text{as } B\text{-modules}.
$$

- **Lean:** statement `AbelianPetri.Sard.H0BaseChangeComplex` (`AbelianPetri/SardH0BaseChange.lean`),
  proved by `AbelianPetri.Sard.h0BaseChangeComplex`, `AbelianPetri/SardH0Proof.lean`. Status:
  proved.
- **Hypotheses in Lean:** `[IsLocallyNoetherian S]`, `[IsProper q] [Flat q]`,
  `F` with `[Stacks.Ample.IsInvertibleModule P F]`.
- **Gap:** the textbook statement (EGA III 7.7.5, Mumford §5) allows any coherent $F$ flat over
  $S$. Here $F$ is invertible on $P$, which is flat over $S$ because $q$ is.
- **Rests on:** Stacks' degree-0 kernel model,
  `Stacks.AlgebraicGeometry.ProperFlatGlobalSections.exists_away_kernelModel`. EGA III 7.7.5 and
  Mumford §5 are cited in the docstring.

**A variant over a reduced base, with a $\mathbb C[\varepsilon]$-point.** For $W$ reduced
and locally of finite type over $\mathbb C$, $q : P \to W$ proper flat, $\mathcal A$
invertible, and $\xi' : \mathrm{Spec}\mathbb C[\varepsilon] \to W$: there is an affine
reduced chart of finite type and a matrix $d$ whose kernel computes $h^0$ at every
$\mathbb C$-point of the chart and at $\xi'$.
- **Lean:** statement `AbelianPetri.Sard.H0TwoTermComplex` (`AbelianPetri/SardGrauert.lean`),
  proved by `AbelianPetri.h0TwoTermComplex`, `AbelianPetri/OpenPoints.lean`. Status: proved.
- **Rests on:** Stacks 0B91 and 07VK, as cited in the docstring.

## Grauert to first order

Let $A$ be a reduced $\mathbb C$-algebra of finite type and $d$ a matrix over $A$ whose
kernel has dimension $m$ at every $\mathbb C$-point. Then at every
$\mathbb C[\varepsilon]$-point $\psi$ the kernel of $d\otimes_\psi\mathbb C[\varepsilon]$
has $\mathbb C$-dimension $2m$. Constant rank over a reduced base is constant to first order.

- **Lean:** statement `AbelianPetri.Sard.KernelDimDualNumbers`, proved by
  `AbelianPetri.Sard.kernelDimDualNumbers`, both in `AbelianPetri/SardGrauert.lean`. Status:
  proved.
- **Hypotheses in Lean:** `[IsReduced A] [Algebra.FiniteType ℂ A]`. This is pure algebra.
- **Proof idea (docstring):**
  - The $(a-m+1)$-minors vanish at every $\mathbb C$-point, hence in $A$, by the
    Nullstellensatz ($A$ reduced).
  - Writing $d = D_0 + \varepsilon D_1$, this gives $D_1(\ker D_0) \subseteq \mathrm{im}D_0$.
- **Classical reading:** combined with the previous entry, $h^0$ constant on the
  $\mathbb C$-fibres of a proper flat family over a reduced base gives $h^0 = 2m$ over every
  $\mathbb C[\varepsilon]$-point. This is Grauert's theorem, to first order.

## Flat base change for $H^0$ along $\mathbb C \to \mathbb C[\varepsilon]$

For $C$ quasi-compact and quasi-separated over $\mathbb C$, $F$ quasi-coherent, and
$C[\varepsilon] = C\times\mathrm{Spec}\mathbb C[\varepsilon]$ (any pullback square),

$$
\mathbb C[\varepsilon]\otimes_{\mathbb C} H^0(C, F) \;\xrightarrow{\ \sim\ }\; H^0(C[\varepsilon], F_{C[\varepsilon]}),
\qquad b\otimes a \mapsto b\cdot p^*a .
$$

In particular, for $C$ proper and $F$ invertible, $h^0(C[\varepsilon], F) = 2h^0(C, F)$.

- **Lean:** `AbelianPetri.Sard.sectionsDualBaseChange`, `AbelianPetri/SardBaseChange.lean`; and
  statement `AbelianPetri.Sard.TrivialH0`, proved by `AbelianPetri.trivialH0_proved`,
  `AbelianPetri/OpenPoints.lean`. Status: both proved.
- **Rests on:** Stacks 02KH (degree 0).

---

## Generic smoothness, pointwise

Let $W$ be of finite type over $\mathbb C$ with $p : W \to \mathbb A^m$, and suppose the
images of the $\mathbb C$-points of $W$ are Zariski dense in $\mathbb C^m$. Then there are a
scheme $V$ with a map $V \to W$ (in the proof a locally closed piece) and a $\mathbb C$-point $v$ of $V$ at which
$V \to \mathbb A^m$ is smooth.

- **Lean:** statement `AbelianPetri.Sard.ExistsSmoothPiece` (`AbelianPetri/SardDecomposition.lean`),
  proved by `AbelianPetri.existsSmoothPiece_proved`, `AbelianPetri/OpenPoints.lean`. Status:
  proved.
- **Hypotheses in Lean:** `s : W ⟶ Spec ℂ` locally of finite type and quasi-compact, and
  `PointsDense s p` (no nonzero polynomial vanishes on the image of the $\mathbb C$-points).
- **Gap:**
  - The conclusion is pointwise: one smooth $\mathbb C$-point of some piece. It is not the
    full statement that the smooth locus is dense.
  - $V \to W$ is any morphism with $V \to \mathbb A^m$ locally of finite presentation.

## Infinitesimal lifting at a smooth point

If $q : V \to Y$ is locally of finite presentation and the $\mathbb C$-point $v$ lies in
the smooth locus of $q$, every first-order deformation
$\mathrm{Spec}\mathbb C[\varepsilon] \to Y$ of $q(v)$ lifts to one of $v$.

- **Lean:** statement `AbelianPetri.Sard.LiftAtSmoothPoint`, proved by
  `AbelianPetri.Sard.liftAtSmoothPoint`, both in `AbelianPetri/SardDecomposition.lean`. Status:
  proved.

---

## Base-point freeness is open in families

Let $q : P \to S$ be proper and flat over a locally noetherian $S$, and $F$ invertible on
$P$. Among the $\mathbb C$-points of $S$ with $h^0(P_s, F_s) = r+1$, those at which every
point of the fibre carries a non-vanishing section of $F_s$ form an open set.

- **Lean:** `AbelianPetri.Sard.CutG.fibreNV_locally_open`, `AbelianPetri/BPFOpen.lean`. Status:
  proved.
- **Hypotheses in Lean:** as stated. `FibreNV q F w` is *every fibre point lies in the
  non-vanishing locus of a global section*. The statement gives, around each such point $w$, an
  open $V$ in which every $\mathbb C$-point with $h^0 = r+1$ has the property.
- **Proof idea (docstring):**
  - On a chart of the kernel model of $H^0$, the frames of the free kernel span every fibre's
    sections.
  - The locus where all frames vanish is closed, and its image under the proper map is closed.
- **Consequence on the Brill–Noether strata of $|L|$:** on each stratum $h^0 = r+1$ of the
  relative Picard atlas (next entries) the base-point-free points are those off a closed set:
  statement `AbelianPetri.Sard.BPFClosedCut`, proved by `AbelianPetri.Sard.bpfClosedCut`,
  `AbelianPetri/BPFOpen.lean`. The setting form `AbelianPetri.OpenBPFOpenOnStratum` (proved by
  `AbelianPetri.openBPFOpenOnStratum`) records the weaker chart form used downstream: on each
  affine chart these points are a finite union of sets $V(I_k) \cap D(g_k)$. Status: proved.

---

## The smooth locus of a linear system

Let $X$ be a complex abelian surface and $L$ ample with $h^0(L) = n$, with a basis
$b$ of $H^0(L)$ and the universal curve $\mathcal C = V(\sum x_ib_i) \subseteq X\times\mathbb A^n$.
There is an open $U\subseteq\mathbb A^n$ with these properties:
- $\mathcal C|_U \to U$ is smooth of relative dimension one;
- its fibres have finite sets of points in an affine open;
- the $\mathbb C$-points of $U$ are exactly the $c$ for which $C_{\sum c_ib_i}$ is a
  smooth projective curve of genus $n+1$.

- **Lean:** statement `AbelianPetri.OpenSmoothLocus` (setting form of `Sard.ExistsSmoothLocus`,
  structure `Sard.SmoothLocus`), proved by `AbelianPetri.openSmoothLocus`,
  `AbelianPetri/BNStrata.lean`. Status: proved.
- **Hypotheses in Lean:** setting form.
- **Gap:** it is stated for the linear system $|L|$ on the abelian surface only. $U$ is the
  complement of the image of the non-smooth locus of the proper map.

## A relative Picard atlas with a Poincaré family

Over the smooth members of $|L|$, for each degree $d < n$, there is a scheme $W$ of finite
type over $\mathbb C$ with these properties:
- $p : W \to \mathbb A^n$ makes the pulled-back universal curve proper and flat over $W$;
- an invertible sheaf $\mathcal A$ on it restricts, at each $\mathbb C$-point of $W$, to a
  line bundle of degree $d$ on a smooth curve of genus $n+1$;
- every pair (smooth $C_t$, line bundle of degree $d$ on it) occurs.

That is, an atlas of the relative $\mathrm{Pic}^d$ with a Poincaré family.

- **Lean:** statement `AbelianPetri.OpenPicardAtlas` (setting form of `Sard.ExistsPicardAtlas`,
  structure `Sard.PicardAtlas`), proved by `AbelianPetri.openPicardAtlas`,
  `AbelianPetri/BNStrata.lean`. Status: proved.
- **Hypotheses in Lean:** setting form.
- **Gap:** this is an atlas *onto the $\mathbb C$-points*: every divisor of degree $d$ on a smooth
  member is the fibre of the family at some $\mathbb C$-point. Nothing is said about uniqueness
  or étaleness, and it does not
  prove representability of the relative Picard functor. The docstring notes that Stacks has
  $\mathrm{Pic}$ of a curve over a field and the Picard functor of a morphism as an fppf
  sheaf, but not its representability over a base, nor a Poincaré family étale-locally.

---

## First-order deformations of a curve in a surface

Let $X$ be a scheme over $\mathbb C$ with $L$ invertible, $C = Z(t)$, and
$X[\varepsilon] = X\times\mathrm{Spec}\mathbb C[\varepsilon]$. An embedded first-order
deformation (`EmbeddedFirstOrder X L t`) is a closed $Z \subseteq X[\varepsilon]$, flat over
$\mathbb C[\varepsilon]$, with closed fibre $C$.

| Statement | Lean | Status |
|---|---|---|
| $V(t+\varepsilon s)$ is flat over $\mathbb C[\varepsilon]$ ($X$ integral, flat and of finite presentation over $\mathbb C$, $t\ne0$) | `AbelianPetri.InfBN.linearZero_flat`, `PareschiExplicit.lean` | proved |
| for $A_\varepsilon$ invertible on $Z$ ($j : C \to Z$ the closed fibre): there is a short exact sequence $0\to j_*j^*A_\varepsilon\to A_\varepsilon\to j_*j^*A_\varepsilon\to0$ (the docstring takes multiplication by $\varepsilon$; the statement fixes the three terms, not the maps) | statement `AbelianPetri.Sard.EpsSequence`, proved by `AbelianPetri.Sard.epsSequence`, `SardFamily.lean` | proved |
| if $V(a+\varepsilon w)$ is a deformation of $C_t$, then $V(a) = C_t$ | statement `AbelianPetri.Sard.ZeroSchemeClosedFibre`, proved by `AbelianPetri.Sard.zeroSchemeClosedFibre`, `SardUniversal.lean` | proved |
| two sections of an invertible sheaf on an integral scheme with the same zero scheme differ by a unit | statement `AbelianPetri.Sard.SameZeroSchemeUnit`, proved by `AbelianPetri.Sard.sameZeroSchemeUnit`, `SardUniversal.lean` | proved |
| on a group scheme $X$ locally of finite type: a first-order deformation of $C$ is determined by its normal section (the translate by a tangent vector, if its normal section is a restriction, is some $V(t+\varepsilon s)$) | statement `AbelianPetri.InfBN.EmbeddedNormalUnique L`, proved by `AbelianPetri.InfBN.ENU.embeddedNormalUnique`, `TranslationNormal.lean` | proved |
| the universal curve over $\mathbb A^n$ pulled back along $c+\varepsilon u$ is $V(t+\varepsilon u)$ | statement `AbelianPetri.OpenUniversalCurveBaseChange`, proved by `AbelianPetri.openUniversalCurveBaseChange`, `OpenPoints.lean` | proved (setting form) |

- **Gap in the fifth row:** the classical statement is
  $H^0(N_C) = T_{[C]}\mathrm{Hilb}(X)$. Lean proves only the uniqueness used for
  translates of $C$.

---

## Leray, $\mathbb C$-linearly

Let $f : Y \to Z$ and $g : Z \to \mathrm{Spec}\mathbb C$. If
$H^p(Z, R^qf_*F) = 0$ for all $p > 0$, then $h^n(Y, F) = h^0(Z, R^nf_*F)$ as
$\mathbb C$-dimensions.

- **Lean:** statement `AbelianPetri.KL.LerayEdgeLinear` (`AbelianPetri/KLLeray.lean`), proved by
  `AbelianPetri.KL.lerayEdgeLinear`, `AbelianPetri/KLEdge.lean`. Status: proved.
- **Hypotheses in Lean:** arbitrary schemes and a module `F`. Dimensions are `finrank`, so the
  statement carries content only when the spaces are finite-dimensional.
- **Rests on:** Stacks 01F4 (2). Stacks proves the edge isomorphism of abelian groups; this entry
  adds its $\mathbb C$-linearity.

## Sheaves killed by an ideal are direct images

If $i : Z \to X$ is a closed immersion and the germs of every function vanishing on $Z$ act
by $0$ on the stalks of $Q$, then $Q \cong i_*N$ for some $N$.

- **Lean:** `AbelianPetri.CanSeq.essImage_of_germ`, `AbelianPetri/CokernelImage.lean`. Status:
  proved.
- **Rests on:** Stacks 08KS, read on stalks.

## A local Ext computation

Over a local ring $R$, let $0 \to K \to P \to R/(f) \to 0$ be exact, with $P$ projective
and $f$ a nonzerodivisor. Then the transpose $P^\vee \to K^\vee$ has cokernel $R/(f)$:
there is a surjection $K^\vee \to R/(f)$ whose kernel is the image of $P^\vee$. This is
$\mathrm{Ext}^1(R/(f), R) \cong R/(f)$ read on a presentation.

- **Lean:** `AbelianPetri.CanSeq.exists_cokernel_transpose`, `AbelianPetri/CokernelInvertible.lean`.
  Status: proved.
