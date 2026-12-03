# Catalogue: surfaces

Results on a proper surface over $\mathbb C$ that do not need a group law. Results specific to
the abelian surface are on [Abelian varieties](Catalogue-Abelian-varieties). Conventions
(`hi`, `chi`, `rk`, `degH`, `IsMuStable`) are explained on the [index](Catalogue).

---

## Hodge symmetry in degree one, lower half

For a smooth projective surface $X$ over $\mathbb C$,

$$
h^0(X, \Omega^1_X) \le h^1(X, \mathcal O_X).
$$

- **Lean:** `AbelianPetri.finrank_differentials_le_finrank_unit_one_of_surface`,
  `AbelianPetri/HodgeSymmetry.lean`. Status: proved.
- **Hypotheses in Lean:** `X : Scheme` over `Spec ℂ` with
  `[IsProjectiveVariety ℂ (X ↘ Spec ℂ)]` and `[SmoothOfRelativeDimension 2 (X ↘ Spec ℂ)]`.
  $\Omega^1$ is `Scheme.Hom.relativeDifferentials`.
- **Gap:** none in the statement. The proof is analytic: in the MMP library, the de Rham
  classes of holomorphic 1-forms span $W \subseteq H^1(X^{an};\mathbb C)$ with
  $W \cap \overline W = 0$, so $2h^0(\Omega^1) \le b_1 = h^0(\Omega^1) + h^1(\mathcal O)$.
  It reaches `private` MMP lemmas through `open private`.
- **Rests on:** MMP, `MMP.AlgebraicGeometry.Analytic.DegreeOneHodgeDecomposition`.

---

## Injective endomorphisms of coherent sheaves are isomorphisms

On a proper surface $X$ over $\mathbb C$ with an ample line bundle, every injective
endomorphism of a coherent sheaf is an isomorphism.

- **Lean:** statement `AbelianPetri.MonoEndIsIso X` (`AbelianPetri/StableSimple.lean`), proved by
  `AbelianPetri.monoEndIsIso`, `AbelianPetri/MonoEnd.lean`. Status: proved.
- **Hypotheses in Lean:** `[IsProper X.hom]`, `topologicalKrullDim X.left = 2`, `L` invertible
  and ample. No smoothness or integrality is assumed.
- **Proof idea (docstring):** the cokernel $Q$ has $\chi(Q\otimes L^{m}) = 0$ for every twist.
  Writing $\chi$ of twists through the top-dimensional components of $\mathrm{Supp}\,Q$
  forces $Q = 0$.
- **Rests on:** Stacks 0BEN (Euler characteristic of twists through the top-dimensional
  components), 0BEV (positivity of $L^d\cdot Z$ for $L$ ample).

## μ-stable sheaves are simple

A nonzero endomorphism of a $\mu_H$-stable sheaf is an isomorphism.

- **Lean:** statement `AbelianPetri.StableIsSimple X L` (`AbelianPetri/HomFromKernels.lean`),
  proved by `AbelianPetri.stableIsSimple_of`, `AbelianPetri/StableSimple.lean`. Status: proved.
- **Hypotheses in Lean:** `X.left` integral and locally noetherian, `X.hom` proper, `L`
  invertible, and the hypothesis `MonoEndIsIso X`. The previous entry proves that hypothesis on
  a proper surface with $L$ ample.

---

## Rank-zero sheaves have non-negative degree

A coherent sheaf $Q$ of rank $0$ on a proper surface has

$$
c_1(Q)\cdot H \ge 0 \qquad (H\ \text{ample}).
$$

- **Lean:** statement `AbelianPetri.TorsionDegreeNonneg X L` (`AbelianPetri/SameRank.lean`),
  proved by `AbelianPetri.torsionDegreeNonneg`, `AbelianPetri/TorsionDegree.lean`. Status:
  proved.
- **Hypotheses in Lean:** `X.left` integral and locally noetherian, `X.hom` proper,
  `topologicalKrullDim X.left = 2`, `L` invertible and ample.
- **Gap:** $c_1\cdot H$ is `degH`, defined by $\chi(Q\otimes L) - \chi(Q) - \mathrm{rk}(Q)\chi(L)$.
  For rank $0$ this is $c_1(Q)\cdot H$ on any surface.
- **Rests on:** Stacks 0AYT (5) (support of dimension $\le 0$), 0BEN (the one-dimensional
  components with multiplicities), 0BEV ($L\cdot Z > 0$).

---

## Degree-zero subsheaves of a trivial sheaf

On a normal proper surface with $\chi(\mathcal O_X)=0$, a coherent subsheaf
$G \subseteq \mathcal O_X^{m}$ with $c_1(G)\cdot H = 0$ factors through a map
$\mathcal O_X^{k} \to \mathcal O_X^{m}$ with $k = \mathrm{rk}\,G$ (injective, since the ranks agree; injectivity is not part of the Lean statement).

- **Lean:** statement `AbelianPetri.FlatInTrivial X L` (`AbelianPetri/NoFlat.lean`), proved by
  `AbelianPetri.flatInTrivial`, `AbelianPetri/FlatInTrivialProof.lean`. Status: proved.
- **Hypotheses in Lean:** `X.left` integral, normal and locally noetherian, `X.hom` proper,
  `topologicalKrullDim X.left = 2`, `L` ample, and `ChiStructureZero X` ($\chi(\mathcal O_X) = 0$)
  as a hypothesis. On an abelian surface that hypothesis is proved
  ([Abelian varieties](Catalogue-Abelian-varieties)).
- **Gap:** the textbook statement is about $c_1(G)\cdot H = 0$. In Lean the degree is `degH`,
  which equals $c_1\cdot H$ under $\chi(\mathcal O_X) = 0$.

## A Hartogs-type extension

On the same surface, for a coherent ideal $I \subseteq \mathcal O_X$ of rank $1$ with
$c_1(I)\cdot H = 0$, every map $I \to \mathcal O_X$ extends to $\mathcal O_X$.

- **Lean:** statement `AbelianPetri.HartogsUnit X L`, proved by `AbelianPetri.hartogsUnit`, both
  in `AbelianPetri/FlatInTrivialProof.lean`. Status: proved.
- **Hypotheses in Lean:** as in the previous entry, including `ChiStructureZero X`.

---

## Stable sheaves: reduction to vector bundles

On a smooth proper surface, for $F$ $\mu_H$-stable, there is a locally free $\mu_H$-stable
$F'$ with $\lambda(F') \le \lambda(F)$. The docstrings take $F' = F^{\vee\vee}$.

- **Lean:** statement `AbelianPetri.Bogo.StableReflexiveReduction X L`, proved by
  `AbelianPetri.Bogo.stableReflexiveReduction`, `AbelianPetri/BogomolovProof.lean`. Status:
  proved.
- **Hypotheses in Lean:** `X.left` integral, `X.hom` proper and smooth,
  `topologicalKrullDim X.left = 2`, `L` invertible. No ampleness is assumed.
- **Gap:** $\lambda$ is `lam`, Mukai's $\lambda$ only when $\mathrm{NS} = \mathbb Z H$
  (see the [index](Catalogue)). The statement holds as written for `lam`.
- **Gap:** the Lean statement records no relation between $F'$ and $F$ (neither
  $F' = F^{\vee\vee}$ nor equal rank, though the proof constructs $F^{\vee\vee}$). As stated it
  serves the proof of Bogomolov's inequality here and is too weak to be reused elsewhere.

---

## Bertini in characteristic 0, base-point-free systems

A general member of a base-point-free linear system on a smooth quasi-compact scheme over a field
of characteristic $0$ is smooth. No immersion hypothesis is needed.

- **Lean:** `AbelianPetri.CharZeroBertini.forGeneral_smooth_of_charZero`,
  `AbelianPetri/CharZeroBertini.lean`. Status: proved.
- **Hypotheses in Lean:** `D : Stacks.Bertini.FamilyDivisors`, a finite-dimensional space $V$
  of sections of a line bundle on $X$ over a field $k$. The other hypotheses are
  `[Smooth D.toBase]`, `[CharZero D.k]`, `[CompactSpace D.X]` and `D.Generates`. `D.Generates`
  says the germs of the sections in $V$ generate every stalk of $L$, i.e. the system has no
  base points (hypothesis (2) of Stacks 0FD6).
- ***General*** is Stacks' `ForGeneral`: there is a nonempty open $U$ of the affine space of
  coefficients such that, for every field $K \supseteq k$ and every $a \in K^{\dim V}$ whose
  parameter point lies in $U$, the member $\sum a_i b_i$ over $K$ is smooth over $K$.
- **Rests on:** Stacks 0G47 (the standing situation `FamilyDivisors`) and 0FD6.

## Bertini in characteristic 0, simple base points

The same conclusion holds for a linear system whose base points are closed and simple, that is,
each lies on some member that is smooth there.

- **Lean:** `AbelianPetri.SimpleBertini.forGeneral_smooth_of_simpleBasePoints`,
  `AbelianPetri/SimpleBasePoints.lean`. Status: proved.
- **Hypotheses in Lean:** as above, with `[IsAlgClosed D.k]` added and `D.Generates` replaced by
  `ChartSimpleBasePoints D`. On every trivializing chart, the common zeros of the chart equations
  are maximal ideals, and at each one some chart equation is not in $\mathfrak m^2$.

## Maps preserving a line bundle preserve its base locus

If $f : X \to X$ satisfies $f^*L \cong L$ and $V$ is all of $H^0(L)$, then $f$ maps the
base locus of $|V|$ into itself.

- **Lean:** `AbelianPetri.KL.mapsTo_commonZeroSet`, `AbelianPetri/KLGroup.lean`. Status: proved.
- **Hypotheses in Lean:** `D : Stacks.Bertini.FamilyDivisors` with `D.ψ` surjective (every
  section is in the system). No further hypotheses.

---

## Intersection numbers of two members of $|L|$

For $C_1 = Z(s_1)$ with $s_1 \ne 0$,

$$
L\cdot L = (L|_{C_1}\cdot C_1),
$$

and, when $C_1 \cap C_2$ is a finite set of closed points,

$$
(L|_{C_1}\cdot C_1) = \chi(\mathcal O_{C_1\cap C_2}).
$$

- **Lean:**
  - `AbelianPetri.Koszul.selfIntersection_eq_curve`, `AbelianPetri/Koszul.lean`;
  - statement `AbelianPetri.OpenCurveCut` (setting form of `Koszul.CurveCut`), proved by
    `AbelianPetri.openCurveCut`, `AbelianPetri/OpenPoints.lean`.

  Status: both proved.
- **Hypotheses in Lean:** both are stated on the abelian surface. The first takes
  `[GrpObj X] [IsAbelianVariety ℂ X]`, $\dim \le 2$ and `L` invertible. The second is in
  setting form (Néron–Severi hypothesis included). Intersection numbers are Stacks'
  `intersectionNumber`.
- **Gap:** the arguments are general (Stacks 0BEU twice) but are stated only where they are
  used.
- **Rests on:** Stacks 0BEU.

## Lengths on a zero-dimensional subscheme

On a closed subscheme $Z$ whose points are all closed, the local lengths are $\ge 1$ on the
support and add up to at most $\chi(\mathcal O_Z)$. At a point where two members of $|L|$
meet with length one, their local equations generate the maximal ideal of the local ring
(provided the two members meet in closed points only).

- **Lean:**
  - statement `AbelianPetri.OpenZeroDimLength` (setting form of `LengthBoundProof.ZeroDimLength`),
    proved by `AbelianPetri.openZeroDimLength`;
  - statement `AbelianPetri.OpenLocalLengthOne`, proved by `AbelianPetri.openLocalLengthOne`.

  Both are in `AbelianPetri/OpenPoints.lean`; the definitions are in
  `AbelianPetri/LengthBound.lean`. Status: both proved.
- **Hypotheses in Lean:** setting form (abelian surface, Néron–Severi hypothesis). The first
  statement does not use $L$.
