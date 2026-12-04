## What a machine-checked proof guarantees, and what it does not

A proof assistant such as Lean checks a proof the way a referee would like to: every step is
reduced to the rules of a small logical core (the *kernel*), and nothing is accepted on trust.
For the theorem of this repository the kernel has checked the whole argument, including every
result the thesis cites from the literature, down to the axioms of the system. So a reviewer does
**not** need to check the proof: neither the 48,000 lines of this repository nor the libraries it
uses.

What the kernel cannot check is that the theorem *says* what we mean. The statement is written
with definitions (abelian variety, ample, genus, $h^0$, the Petri map, generic…) and the kernel
only guarantees: *with these definitions, the statement holds*. If a definition were subtly
different from the notion a geometer has in mind, the theorem would be a true statement about
something else. It could even be true for a trivial reason, for instance if its hypotheses could
never be satisfied.

So the review that only a mathematician can do is small and precise: **read the statement and
the definitions it is written with, and agree that they are the intended ones.** This guide is
meant to make that possible without knowing Lean. It shows the statement and each definition
with its mathematical reading; it says what evidence there is, inside Lean, that each definition
behaves as it should; and it lists, as numbered questions, the points where a problem could
still hide.

| | checked by | needs a human? |
|---|---|---|
| every step of the proof | the Lean kernel | no |
| the results cited from the literature (Bogomolov, Bertini, Pareschi's Prop. 1.8, …) | proved in Lean as well | no |
| lemmas of the libraries (Mathlib, Stacks, Mordell, MMP) | the Lean kernel | no |
| absence of hidden assumptions | the list of axioms (§\ref{sec:trust}) | no |
| the **statement** of the theorem | nobody | **yes** |
| the **definitions** the statement uses | nobody (tests in §\ref{sec:tests}) | **yes** |
| that the statement is the theorem of the thesis | nobody | **yes** (the author) |

## The theorem

In classical terms (thesis, Teorema p. 1): let $X$ be a complex abelian surface with
$\mathrm{NS}(X) = \mathbb Z\,c_1(H)$, $H$ of type $(1,n)$, $n \ge 2$; every smooth $C \in |H|$
has genus $g = n+1$. Then

1. on every smooth $C \in |H|$ there is no $g^r_d$ with $\rho(g,r,d) < -r(r+2)$;
2. on the generic $C \in |H|$, for $d \ne g-1$, the Petri map
   $\mu_0 : H^0(A)\otimes H^0(K_C\otimes A^\vee) \to H^0(K_C)$ is injective for every line bundle
   $A$ with $h^0(A) = r+1$ and $\deg A = d$.

The Lean statement, in full:

@lean AbelianPetri.MainTheorem

@lean AbelianPetri.mainTheorem

Read line by line:

| Lean | reading |
|---|---|
| `X : Over (Spec (.of ℂ))`, `[GrpObj X]`, `[IsAbelianVariety ℂ X]` | $X$ is a scheme over $\mathbb C$ with a group structure, and is an abelian variety |
| `topologicalKrullDim X.left = 2` | $\dim X = 2$ |
| `L : X.left.Modules`, `[IsInvertibleModule X.left L]`, `IsAmple X.left L` | $L$ is an ample invertible sheaf on $X$ |
| `2 ≤ n`, `finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n` | $h^0(X,L) = n \ge 2$ |
| `∀ c, ∃ m, c - m • [L] ∈ picZero ℂ X` | $\mathrm{Pic}\,X = \mathbb Z[L] + \mathrm{Pic}^0 X$ |
| `∀ t : Γ(L, ⊤), t ≠ 0 → Smooth (curveOf X L t) → …` | for every nonzero section $t$ whose zero scheme $C_t$ is smooth |
| `IsSmoothCurveOfGenus X L t (n + 1)` | $C_t$ is a smooth projective integral curve of genus $n+1$ |
| `1 ≤ r → rho (n+1) r d < -(r*(r+2)) → NoLineBundle' (curveOf X L t) r d` | for $r \ge 1$ and $\rho < -r(r+2)$: no line bundle of degree $d$ on $C_t$ has $h^0 = r+1$ |
| `Generically X L n (fun t => …)` | for $t$ in a nonempty Zariski open subset of $H^0(X,L)$ |
| `1 ≤ r → d ≠ n → PetriCondition' (curveOf X L t) r d` | for $r\ge1$, $d \ne g-1$: $\mu_0$ is injective for every line bundle of degree $d$ with $h^0 = r+1$ |

A second form, `MainTheoremFull`, adds to part 2 the clause of the thesis "if $\rho < 0$ no such
$A$ exists"; it is proved from the first (`mainTheoremFull`).

## How much there is to read

A program walked through everything the statement of `MainTheorem` depends on, stopping at
theorems (which need no reading). Outside Mathlib and the core of Lean, the statement rests on
**99 constants**:

| library | constants | what they are |
|---|---|---|
| this repository | 15 | the 14 definitions of `AbelianPetri/Statement.lean` and `rho` (all shown below) |
| Stacks (AxiomMath) | 83 | abelian variety, variety, curve, genus, cohomology over a field, ample, invertible, the Picard group and pull-back of classes, the Riemann–Roch space $L(D)$, the zero scheme of a section; the rest is the tensor product of sheaves of modules they are built on |
| Mordell (AxiomMath) | 1 | `Faltings.picZero` |
| MMP (AxiomMath) | 0 | used in the proof only, not in the statement |

The remaining 4,400 constants are Mathlib's and Lean's (schemes, sheaves of modules, derived
functors, smooth and proper morphisms, dimension, tensor products, polynomials, the complex
numbers). Mathlib is the community library, with a public review process; this guide takes its
definitions as given.

The proof, by contrast, uses about 38,800 modules. None of them needs reading.

**A naming trap.** Several definitions of the Stacks library live in Mathlib's namespace:
`AlgebraicGeometry.IsAbelianVariety`, `AlgebraicGeometry.IsCurve`, `AlgebraicGeometry.genus`,
`AlgebraicGeometry.cohomologyOverField`, `Scheme.Modules.IsAmple`. The name does not tell which
library a definition comes from; the links below do.

## The hypotheses, one by one

Each hypothesis is shown with its Lean text, its reading, the evidence in Lean that it behaves as
the classical notion, and what is left to a human.

### A group scheme over ℂ

`X : Over (Spec (.of ℂ))` is a scheme `X.left` with a morphism `X.hom` to $\mathrm{Spec}\,\mathbb C$.
`[GrpObj X]` is a group object in that category: a multiplication $X \times X \to X$, a unit and
an inverse, with the group axioms. The product is the fibre product over
$\mathrm{Spec}\,\mathbb C$: `GrpObj` requires the category's product to be the categorical one,
and for schemes over a base Mathlib provides exactly one such structure, by fibre products. No
other reading is available to Lean.

- **Evidence:** the same structure is the one `Faltings.picZero` uses for $\mu$, $\mathrm{pr}_1$,
  $\mathrm{pr}_2$.
- **Note:** the group structure is *data*. The theorem is proved for every group structure on
  $X$ making it an abelian variety (as usual, it is determined by the origin).

### Abelian variety

@lib Stacks StacksFrontier/AlgebraicGeometry/GroupScheme/OverField/AbelianVariety.lean 65

@lib Stacks StacksFrontier/AlgebraicGeometry/Variety/Defs/Basic.lean 56

@lib Stacks StacksFrontier/AlgebraicGeometry/Variety/Defs/Basic.lean 47

So: a group scheme over $k$ that is integral, separated, of finite type, proper and
geometrically integral. Smoothness, commutativity and projectivity are not part of the
definition.

- **Evidence:** they are theorems of the Stacks library:
  `AlgebraicGeometry.smooth_of_isAbelianVariety`,
  `AlgebraicGeometry.isCommMonObj_of_isProper_of_geometricallyIntegral`,
  `AlgebraicGeometry.isProjective_of_isAbelianVariety`. The library also proves the equivalence
  of the usual variants of the definition (Stacks Tag 0H2U).
- **Verdict:** standard.

### Dimension two

`topologicalKrullDim X.left = 2`: the Krull dimension of the underlying topological space (the
supremum of the lengths of chains of irreducible closed subsets). It takes values in
$\{-\infty\} \cup \mathbb N \cup \{\infty\}$, so the equation "$= 2$" excludes the degenerate
values.

- **Evidence:** `AlgebraicGeometry.topologicalKrullDim_eq_trdeg_residueField` (it is the
  transcendence degree of the function field).
- **Verdict:** standard.

### An ample invertible sheaf

`L : X.left.Modules` is a sheaf of $\mathcal O_X$-modules.

@lib Stacks StacksFrontier/AlgebraicGeometry/AmpleWire/Basic.lean 202

@lib Stacks StacksFrontier/AlgebraicGeometry/Ample/Defs.lean 91

Invertible means: tensoring with $L$ is an equivalence of categories (Stacks Tag 01CS). Ample
means: $X$ is quasi-compact and every point lies in an *affine* open $X_s$, the non-vanishing
locus of a section $s$ of some $L^{\otimes n}$, $n \ge 1$ (Stacks Tag 01PS, EGA II 4.5.3).

- **Evidence:** invertible is equivalent to locally free of rank one
  (`Stacks.SheafOfModules.Scheme.isInvertible_iff_isFiniteLocallyFreeOfRank_one`). For ample: an
  ample sheaf has positive degree on curves (`AlgebraicGeometry.intersectionNumber_pos`,
  Tag 0BEV); in this repository, for $L$ ample on the abelian surface, $H^i(X,L) = 0$ for $i>0$
  and $\chi(L) = h^0(L)$ (`AbelianPetri.finrank_cohomology_eq_zero_of_pos`,
  `AbelianPetri.chi_eq_h0`).
- **Verdict:** standard, in the form of EGA and the Stacks project and not of Hartshorne II.7
  (some power is very ample). The two agree on a scheme of finite type over a field; no single
  Lean theorem states that equivalence.

### $h^0(X, L) = n$

@lib Stacks StacksFrontier/AlgebraicGeometry/Variety/EulerChar/Cohomology.lean 51

`cohomologyOverField ℂ X.hom L i` is the $i$-th right derived functor of global sections on
sheaves of $\mathcal O_X$-modules, made a $\mathbb C$-vector space through
$\mathbb C \to \Gamma(X, \mathcal O_X)$. `Module.finrank` is the dimension; Lean gives it the
value $0$ on an infinite-dimensional space, which the hypothesis $n \ge 2$ excludes.

- **Evidence:** in degree $0$ it is the space of global sections
  (`AlgebraicGeometry.cohomologyOverFieldZeroLinearIso`). This matters: the hypothesis counts
  $h^0$ through derived functors, while the sections $t$ of the conclusions are elements of
  `Γ(L, ⊤)`; the two are identified by this theorem, not by definition.
- **Verdict:** standard.

> **Question 1.** The thesis says "$H$ of type $(1,n)$". The Lean statement says instead
> $h^0(L) = n$, together with the Néron–Severi hypothesis below. On an abelian surface
> $h^0(L) = \chi(L) = (L\cdot L)/2$ for $L$ ample, and a generator of $\mathrm{NS}$ is primitive,
> so its type is $(1, n)$. Do you agree that the two formulations describe the same surfaces?

### The Néron–Severi hypothesis

@lib Mordell Mordell/AbelianVariety/PicZero.lean 45

`Stacks.Picard.ofScheme X` is the group of isomorphism classes of invertible sheaves under
tensor product, written additively; `picardClass … L` is the class of $L$. The hypothesis reads:
every class $c$ can be written $c = m[L] + c_0$ with $m \in \mathbb Z$ and
$c_0 \in \mathrm{Pic}^0$, where

$$
\mathrm{Pic}^0 X := \{\, c : \mu^*c = \mathrm{pr}_1^*c + \mathrm{pr}_2^*c \,\}.
$$

- **Evidence for the Picard group:** two invertible sheaves have the same class if and only if
  they are isomorphic, and the class of a tensor product is the sum
  (`picardClass_eq_iff`, `picardClass_tensorSheaf`, Stacks).
- **Evidence for $\mathrm{Pic}^0$**, proved in this repository: it contains every
  $t_a^*L - L$ (`AbelianPetri.KLVanish.phi_mem_picZero`); its classes are numerically trivial
  (`AbelianPetri.DegDiv.β_picZero_right`); a nontrivial class in it has no cohomology
  (`AbelianPetri.KLVanish.hi_eq_zero`).
- **Not proved in Lean:** that this subgroup is the group of classes algebraically equivalent
  to zero. That is classical (Mumford, *Abelian Varieties*, §8: on an abelian variety a class is
  algebraically equivalent to zero exactly when it is translation invariant, exactly when
  $\mu^*c = \mathrm{pr}_1^*c + \mathrm{pr}_2^*c$).

> **Question 2.** Is $\{c : \mu^*c = \mathrm{pr}_1^*c + \mathrm{pr}_2^*c\}$ an acceptable
> definition of $\mathrm{Pic}^0$ of an abelian variety, so that
> "$\mathrm{Pic}\,X = \mathbb Z[L] + \mathrm{Pic}^0X$" is "$\mathrm{NS}(X) = \mathbb Z\,c_1(L)$"?
> If this subgroup were smaller than the classical $\mathrm{Pic}^0$, the hypothesis would be
> stronger than intended.

> **Question 3 (non-vacuity).** No abelian surface satisfying these hypotheses is exhibited in
> Lean, here or in the libraries: the theorem is a statement about *every* such surface and
> would say nothing if there were none. Classically they exist for every $n$ (a general
> $(1,n)$-polarized abelian surface has Picard number one). Do you agree that such a surface
> satisfies each of the formal hypotheses above, as they are written?

## The conclusions, one by one

### The curves of $|L|$

@lean AbelianPetri.curveOf

@lib Stacks StacksFrontier/AlgebraicGeometry/RegularSectionSequence/Basic.lean 262

`zeroScheme X L t` is the closed subscheme of zeros of $t$ with its natural structure, possibly
non-reduced: on an open $U$ its ideal is generated by the $\varphi(t|_U)$,
$\varphi : L|_U \to \mathcal O_U$. `curveOf X L t` is this subscheme with its map to
$\mathrm{Spec}\,\mathbb C$.

@lean AbelianPetri.IsSmoothProjectiveCurve

@lean AbelianPetri.IsSmoothCurveOfGenus

@lib Stacks StacksFrontier/AlgebraicGeometry/Variety/Curve/Defs.lean 44

@lib Stacks StacksFrontier/AlgebraicGeometry/Curves/GenusCurve/Basic.lean 57

So $C_t$ "is a smooth curve of genus $g$" means: proper and smooth over $\mathbb C$ (Mathlib's
smooth morphisms), integral, separated, of finite type, of dimension one, with
$\dim H^1(C_t, \mathcal O) = g$. "Projective" is expressed by "proper", which is equivalent for
curves.

- **Evidence:** proportional sections give the same scheme, and conversely
  (`AbelianPetri.Sard.zeroScheme_unit_smul`); the zero section gives all of $X$, which is not a
  curve (`AbelianPetri.not_isSmoothCurveOfGenus_zero`); the genus defined this way satisfies
  Riemann–Roch and $\deg K = 2g-2$ (`Stacks.Zeta.h0_sub_h1`, and §\ref{sec:tests}).
- **Verdict:** standard.

> **Question 4.** Part 1 assumes only that $t \ne 0$ and that the zero scheme of $t$ is smooth
> over $\mathbb C$, and it *concludes* that $C_t$ is non-empty, integral (hence connected), of
> dimension one and of genus $n+1$, before saying anything about line bundles. So the theorem
> includes "every smooth member of $|L|$ is connected of genus $n+1$". Is that the intended
> content of "every smooth $C \in |H|$ has genus $g = n+1$"?

### Line bundles on a curve, as divisors

On a curve the statement does not quantify over invertible sheaves $A$ but over divisors $D$ on
closed points, with $A = \mathcal O_C(D)$:

@lean AbelianPetri.divDeg

@lean AbelianPetri.h0

@lib Stacks StacksFrontier/AlgebraicGeometry/Curves/ZetaFunction/RiemannRochSpace.lean 65

A divisor is a finitely supported function from closed points to $\mathbb Z$; `divDeg` is the
sum of its values (closed points have residue field $\mathbb C$); `rrSpace f D` is the
Riemann–Roch space $L(D) = \{\varphi \in \mathbb C(C) : \varphi = 0 \text{ or } \mathrm{div}\,\varphi + D \ge 0\}$;
`h0 f D` is its dimension.

- **Evidence that nothing is lost:** every invertible sheaf on the curve is $\mathcal O_C(D)$
  for some $D$ (`Stacks.Zeta.exists_divisorClass_eq`); $\dim L(D)$ is $h^0$ of the sheaf
  (`Stacks.Zeta.finrank_rrSpace`); the degree of the sheaf is `divDeg D`
  (`Stacks.Zeta.picardDegree_divisorClass`); $L(D)$ is finite-dimensional, so `h0` is never the
  degenerate value.
- **Verdict:** standard. "For every divisor $D$" is "for every line bundle $A$".

### No $g^r_d$

@lean AbelianPetri.NoLineBundle

@lean AbelianPetri.NoLineBundle'

`NoLineBundle f r d` says: no divisor of degree $d$ has $h^0$ **equal to** $r+1$. The primed
form is the same statement for a curve whose properness and smoothness are known by a proof (in
the theorem they are supplied by `IsSmoothCurveOfGenus`, which stands next to it).

A $g^r_d$ exists when some line bundle of degree $d$ has $h^0 \ge r+1$, so the classical
statement is the one with "at least". Under the hypothesis of part 1 the two agree: the
inequality $\rho(g,r,d) < -r(r+2)$ is equivalent to $(r+1)d < r(g-1)$, and if it holds for $r$
it holds for every $r' \ge r$. This is proved in Lean, and the classical form is a stated
corollary of the theorem:

@lean AbelianPetri.Sanity.rho_lt_mono

@lean AbelianPetri.Sanity.no_grd_classical

> **Question 5.** Is "$r \ge 1$, $d \ge 0$, $\rho(n+1, r, d) < -r(r+2)$ implies that no line
> bundle of degree $d$ on $C$ has $h^0 \ge r+1$" the statement of Corollario 2.2 of the thesis?

### The canonical divisor and the Petri map

@lean AbelianPetri.IsCanonicalDivisor

@lean AbelianPetri.petriMap

@lean AbelianPetri.PetriCondition

A canonical divisor is characterised numerically: $\deg K = 2g-2$ and $h^0(K) = g$. The Petri
map is multiplication of rational functions $L(D) \otimes_{\mathbb C} L(K-D) \to \mathbb C(C)$.
The Petri condition says it is injective for every $D$ of degree $d$ with $h^0(D) = r+1$ and
every canonical $K$.

- **Evidence that the numerical $K$ is the canonical class:** a divisor with these two
  properties is linearly equivalent to a divisor of the dualizing sheaf
  (`AbelianPetri.Sard.exists_eq_add_divOf_of_isCanonicalDivisor`), and one exists
  (`AbelianPetri.exists_isCanonicalDivisor`). Injectivity does not depend on the choice of $K$
  (`AbelianPetri.Sard.petriMap_injective_iff_of_isCanonicalDivisor`): quantifying over all
  canonical $K$ is neither stronger nor weaker than the statement for one.
- **Evidence that this is $\mu_0$:** the image lies in $L(K)$, and injectivity of this map is
  equivalent to injectivity of
  $\Gamma(\mathcal O(D)) \otimes \Gamma(\mathcal O(K-D)) \to \Gamma(\mathcal O(D)\otimes\mathcal O(K-D))$
  (`AbelianPetri.Sard.petriMap_injective_iff_tensorPairing`).
- **The condition has content:** if a divisor of degree $d$ with $h^0 = r+1$ exists and
  $\rho(g,r,d) < 0$, the Petri condition fails (`Sanity.not_petriCondition_of_rho_neg`).
- **Verdict:** standard. The identification with $\mu_0(C, A)$ for an abstract sheaf $A$ goes
  through $A \cong \mathcal O_C(D)$.

> **Question 6.** Part 2 is stated for $r \ge 1$ and $d \ne n$, that is $d \ne g-1$ since
> $g = n+1$. Are these the ranges of Proposizione 3.2 of the thesis? (For $r = 0$ the condition
> is always true: `Sanity.petriCondition_zero`.)

### Generic

@lean AbelianPetri.Generically

`b` is a basis of $H^0(X,L)$ (it spans and is independent), $Q$ a nonzero polynomial in $n$
variables, and the property holds at $\sum c_i b_i$ whenever $Q(c) \ne 0$: on the complement of
a hypersurface of $H^0(X,L) \cong \mathbb C^n$.

- **Evidence**, all in `Sanity`: such a set contains a nonzero section
  (`generically_exists_ne_zero`); two generic properties hold together on a generic set
  (`generically_and`); a property and its negation are not both generic
  (`not_generically_and_not`); the notion does not depend on the basis
  (`generically_any_basis`).
- **Verdict:** standard: "on a non-empty Zariski open subset of $H^0(L)$". The open set is not
  required to be a cone; the properties in the theorem depend only on the zero scheme of $t$, so
  nothing is lost in passing to $|L| = \mathbb P(H^0(L))$.

> **Question 7.** In part 2 one open set serves all $r \ge 1$ and all $d \ne g-1$ at once, and
> on it the curve is also smooth of genus $n+1$. Is this the meaning of "the generic
> $C \in |H|$" in the thesis?

## Tests the definitions pass

\label{sec:tests}

A wrong definition usually betrays itself by failing an obvious property, or by satisfying an
absurd one. The file `AbelianPetri/Sanity.lean` proves 99 such properties, with the same
guarantees as the theorem (no axiom beyond the three standard ones). A reviewer can judge the
list without reading Lean: *if these hold, are the definitions the intended ones?*

**The Brill–Noether number.** $\rho(g,r,d) = (r+1)(d-r) - rg$; it is invariant under
$(r, d) \mapsto (g-d+r-1,\, 2g-2-d)$; $\rho(g, 0, d) = d$; $\rho(4,1,3) = 0$,
$\rho(3,1,2) = -1$; $\rho < -r(r+2) \iff (r+1)d < r(g-1)$.

**Divisors and $h^0$ on a smooth projective curve.** The degree is additive, a point has degree
$1$, a principal divisor has degree $0$. $h^0(0) = 1$; $h^0(D) = 0$ if $\deg D < 0$;
$h^0(D) \le \deg D + 1$ if $h^0(D) \ge 1$; $h^0$ is monotone in $D$ and invariant under linear
equivalence; $h^0(D) \ge \deg D + 1 - g$, with equality for $\deg D \ge 2g-1$.

**Canonical divisors.** One exists; any two are linearly equivalent; Riemann–Roch
$h^0(D) - h^0(K-D) = \deg D + 1 - g$.

@lean AbelianPetri.Sanity.riemann_roch

**The predicates are not trivially true.** "No line bundle of degree $0$ with $h^0 = 1$" is
false; so is "no line bundle of degree $2g-2$ with $h^0 = g$" for $g \ge 1$. The Petri map sends
$a \otimes b$ to $ab$, is nonzero when both spaces are, and is injective when $h^0(D) = 1$.

**The surface.** Under the hypotheses of the theorem, taken verbatim: $X$ is smooth and
projective, $K_X$ is trivial, $h^i(\mathcal O_X) = 1, 2, 1$, $\chi(\mathcal O_X) = 0$,
$H^i(X, L) = 0$ for $i > 0$, $\chi(L) = n$, and $\chi(L|_C) - \chi(\mathcal O_C) = 2n$, that is
$L\cdot L = 2n$.

**Consequences of the theorem a geometer recognises.** Under the hypotheses:

- a smooth member of $|L|$ exists, and every smooth member has genus $n+1$;
- on every smooth member, a line bundle $A$ with $h^0(A) = r+1 \ge 2$ has
  $(r+1)\deg A \ge r\,n$;
- so no smooth member has a $g^1_d$ with $2d < n$: none is hyperelliptic for $n \ge 5$, none is
  trigonal for $n \ge 7$;
- there is a curve in $|L|$, smooth of genus $n+1$, on which the Petri map is injective for
  every line bundle of degree $\ne g-1$ with $h^0 \ge 2$, and on which a $g^r_d$ with
  $d \ne g-1$ exists only if $\rho(g,r,d) \ge 0$.

@lean AbelianPetri.Sanity.not_hyperelliptic_not_trigonal

@lean AbelianPetri.Sanity.exists_petri_curve

> **Question 8.** Are these consequences correct, and are they what the theorem of the thesis
> should imply? A consequence that looks wrong would point to a definition that is wrong.

## What does not need review, and why

\label{sec:trust}

**The proof.** Lean reports which axioms a theorem depends on, through everything it uses. For
`mainTheorem` and `mainTheoremFull` they are

`propext`, `Classical.choice`, `Quot.sound`

the three axioms of ordinary classical mathematics in Lean. An unfinished proof (`sorry`), a
computation trusted without proof, or an assumption introduced in any library would appear in
this list as an extra axiom. In the whole environment the theorem lives in (about 1.48 million
constants in 38,800 modules) no library declares an axiom at all.

**The statement cannot be bent by local conventions.** The two files that state the theorem
(`Statement.lean`, `Numerics.lean`) declare no notation, no instance and no option; they only
open namespaces. Implicit variables are disabled for the whole project. The statement has no
universe parameter: everything is in the lowest universe, where $\mathbb C$ lives.

**Reproducibility.** The versions of Lean and of the four libraries are pinned by commit and the
build is one command (`docs/building.md`).

@@INDEPENDENT@@

**What has not been done.** The build has been run on one machine, where two of the libraries
are shared with another project; a build from a fresh clone on another machine has not been
done. The definitions of the Stacks and Mordell libraries shown in this guide were read; the
other constants of those libraries the statement rests on (mostly the tensor product of sheaves
of modules) were not read one by one by a person.

## How this audit was done

The formalization was written by AI agents (Anthropic's Claude) directed by the author, and the
audit behind this guide was carried out the same way: separate agents unfolded the hypotheses
and the conclusions down to Mathlib, looked for theorems tying each definition to its classical
meaning, tried to find trivial ways in which the statement could hold, and proved the tests of
§\ref{sec:tests}. Everything they claimed about Lean was checked by Lean. Their *reading* of the
mathematics is precisely what has not been checked by a mathematician, and is what the eight
questions ask.

**The questions, collected.**

1. Is "$h^0(L) = n$ with $\mathrm{NS} = \mathbb Z[L]$" the same as "type $(1,n)$ with
   $\mathrm{NS} = \mathbb Z\,c_1(H)$"?
2. Is $\{c : \mu^*c = \mathrm{pr}_1^*c + \mathrm{pr}_2^*c\}$ the group $\mathrm{Pic}^0$?
3. Do the classical surfaces satisfy the formal hypotheses (non-vacuity)?
4. Is it intended that part 1 concludes connectedness and the genus of every smooth member?
5. Is the "no $g^r_d$" statement that of Corollario 2.2?
6. Are $r \ge 1$ and $d \ne g-1$ the ranges of Proposizione 3.2?
7. Is "generic" (one open set of $H^0(L)$ for all $r$, $d$) the meaning of the thesis?
8. Are the listed consequences of the theorem correct?

A further question is for the author alone: whether the theorem stated here is the theorem of
the thesis. The differences found between the thesis's proof and the formal one are described
in `docs/formalized.md`.
