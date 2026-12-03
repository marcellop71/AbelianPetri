# Results

The results the proof is made of, by part of the thesis. Classical statements with their exact
Lean hypotheses are in the [Catalogue](Catalogue).

## The abelian surface

::: Lemma | r-chih0 | χ(L) = h⁰(L) | chi_eq_h0
For $L$ ample, $H^i(X, L) = 0$ for $i > 0$, so $\chi(L) = h^0(L)$: Serre duality,
$K_X \cong \mathcal{O}_X$ and Kodaira vanishing.
:::

::: Lemma | r-chi | The Euler characteristic of the structure sheaf | chi_unit_eq hi_unit_one_le_two chiStructureZero_iff
$\chi(\mathcal{O}_X) = 2 - h^1(\mathcal{O}_X)$ and $h^1(\mathcal{O}_X) \le 2$; so $\chi(\mathcal{O}_X) = 0$ if and
only if $h^1(\mathcal{O}_X) \ge 2$.

$h^0(\mathcal{O}_X) = 1$ ($X$ is integral and proper over $\mathbb{C}$). Serre duality with
$K_X \cong \mathcal{O}_X$ and $\mathcal{O}_X^{-1} \cong \mathcal{O}_X$ gives
$h^i(\mathcal{O}_X) = h^{2-i}(\mathcal{O}_X)$, hence $h^2(\mathcal{O}_X) = 1$ and
$h^i(\mathcal{O}_X) = 0$ for $i \ge 3$. Hodge symmetry in degree one (MMP) bounds
$h^1(\mathcal{O}_X) \le h^0(\Omega^1_X)$, and $\Omega^1_X \cong \mathcal{O}_X^2$ gives
$h^0(\Omega^1_X) = 2$.
:::

::: Theorem | chi | The Euler characteristic of the structure sheaf | ChiStructureZero chiStructureZero finrank_differentials_le_finrank_unit_one_of_surface
$h^1(\mathcal{O}_X) = 2$ and $\chi(\mathcal{O}_X) = 0$.

By [above](Results#r-chi) it is enough that $h^1(\mathcal{O}_X) \ge h^0(\Omega^1_X)$, which holds on
every smooth projective surface: the de Rham classes of holomorphic one-forms span
$W \subseteq H^1(X^{an}; \mathbb{C})$ with $\dim W \ge h^0(\Omega^1_X)$ and
$W \cap \overline{W} = 0$ (MMP, degree-one Hodge decomposition), so
$2h^0(\Omega^1_X) \le b_1 = h^0(\Omega^1_X) + h^1(\mathcal{O}_X)$.
:::

::: Lemma | r-adj | Adjunction | Adjunction adjunction_of
Every smooth $C_t$, $t \ne 0$, is a connected curve of genus $n+1$: connected by Stacks 0FD9,
hence integral of dimension one, and

$$\chi(\mathcal{O}_C) = \chi(\mathcal{O}_X) - \chi(L^{-1}) = -n = 1 - g.$$
:::

::: Lemma | r-curvedeg | Degree on the curve | CurveDegree curveDegree_of
$\chi(L|_C) - \chi(\mathcal{O}_C) = 2\chi(L)$, from $\chi(L^{-1}) = \chi(L)$ (Serre duality) and the
sequences

$$0 \to \mathcal{O}_X \to L \to L|_C \to 0, \qquad 0 \to L^{-1} \to \mathcal{O}_X \to \mathcal{O}_C \to 0.$$
:::

::: Lemma | r-bundle | Serre duality for vector bundles | finrank_dual_eq chi_dual_eq isFiniteLocallyFree_lmE
For a vector bundle $F$ on $X$: $h^i(F) = h^{2-i}(F^\vee)$, so $\chi(F^\vee) = \chi(F)$. The dual of a
coherent sheaf on $X$ is a vector bundle; in particular $E_{C,A} = (E^\vee_{C,A})^\vee$ is one.

The perfect Serre pairing $H^{2-i}(\omega_X \otimes F^\vee) \times H^i(F) \to \mathbb{C}$ (Stacks) and
$\omega_X \cong \bigwedge^2 \Omega_X \cong \mathcal{O}_X$. A dual of a coherent sheaf is coherent and
reflexive, and on a regular surface reflexive coherent sheaves are locally free (Stacks 0B3N).
:::

::: Theorem | div | Degrees are divisible | DegreeDivisible degreeDivisible
If $\mathrm{Pic}\,X = \mathbb{Z}H + \mathrm{Pic}^0 X$, then $c_1(F) \cdot H \in 2\chi(H)\,\mathbb{Z}$ for every
coherent $F$.

Classes in $\mathrm{Pic}^0$ are numerically trivial (theorem of the cube: $[2]^*p = 2p$,
$[-1]^*p = -p$, $\deg [2] = 16$), and $H \cdot H = 2\chi(H)$ since $\chi(\mathcal{O}_X) = 0$. An
integral curve is a Cartier divisor (the local rings are factorial), a sheaf of rank $0$ has
$c_1 \cdot H = \sum m_Z (H \cdot Z)$, and dévissage reduces every coherent sheaf to these.
:::

::: Lemma | r-torsion | Torsion sheaves have non-negative degree | TorsionDegreeNonneg torsionDegreeNonneg
A coherent sheaf of rank $0$ has $c_1 \cdot H \ge 0$: on a support of dimension one,
$c_1 \cdot H = \sum_Z m_Z (L \cdot Z)$ (Stacks 0BEN) and $L \cdot Z > 0$ (Stacks 0BEV).
:::

::: Lemma | r-monoend | Injective endomorphisms | MonoEndIsIso monoEndIsIso
An injective endomorphism of a coherent sheaf on $X$ is an isomorphism: its cokernel $Q$ has
$\chi(Q \otimes L^m) = 0$ for every $m$, and such a $Q$ is zero.
:::

::: Lemma | r-simple | Stable sheaves are simple | StableIsSimple stableIsSimple_of
A nonzero endomorphism of a $\mu_H$-stable sheaf is an isomorphism.
:::

::: Lemma | r-trivial | Trivial sheaves are semistable | TrivialSemistable trivialSemistable_of
A subsheaf of $\mathcal{O}_X^m$ has $c_1 \cdot H \le 0$.
:::

::: Theorem | flat | Flat subsheaves of trivial sheaves | FlatInTrivial flatInTrivial hartogsUnit
A subsheaf $G \subseteq \mathcal{O}_X^m$ with $c_1(G) \cdot H = 0$ lies in a trivial subsheaf
$\mathcal{O}_X^k \subseteq \mathcal{O}_X^m$ with $k = \operatorname{rk} G$.

By induction on $m$ along the first coordinate: the kernel and the image of the projection both
have degree $0$, since $\mathcal{O}_X^m$ is semistable. The base case is a Hartogs statement: an
ideal $I \subseteq \mathcal{O}_X$ of degree $0$ has $\mathcal{O}_X / I$ supported on finitely many
points, where $X$ has depth $2$, so every map $I \to \mathcal{O}_X$ extends to $\mathcal{O}_X$.
:::

## Curves

::: Lemma | r-gen | A base-point-free divisor generates its line bundle | exists_section_span_germ_eq_top
For $D$ base point free on a smooth projective curve $C$, every stalk of $\mathcal{O}_C(D)$ is
generated by the germ of one global section. At a closed point $x$ this is the section with the
least order allowed at $x$; at the generic point, any nonzero section.
:::

::: Lemma | r-evalepi | The evaluation map is onto | exists_epi_evalMap
For $A = \mathcal{O}_C(D)$ base point free on a smooth $C \in |L|$, $h = h^0(A) > 0$, and the
sections of a basis of $H^0(C, A)$ define a surjection $\mathcal{O}_X^h \to i_*A$.

Off $C$ the stalks of $i_*A$ are zero; at $i(z)$ the stalk is $A_z$, generated by one global section
([above](Results#r-gen)), which is a combination of the basis. $\dim H^0(C, A) = \dim L(D)$ through
the coordinate of a meromorphic section.
:::

::: Lemma | r-quot | Quotients on the curve | CurveQuotientZeroDim curveQuotientZeroDim
The quotient of $i_*A$ by a nonzero subsheaf has support of dimension $\le 0$.
:::

::: Lemma | r-basecase | Reduction to the base case | petri_of_base_case
On a curve of genus $n+1$, if the Petri map is injective for every base-point-free $D$ with
$h^0(D) \ge 2$ and $\deg D < n$, it is injective for every $A$ with $h^0(A) = r + 1$ and degree
$d \ne g - 1$.
:::

## Chapter 2: the Lazarsfeld–Mukai sheaf and Bogomolov

::: Theorem | gen | Global generation by a basis (Costruzione, p. 8) | LMGeneration lmGeneration
For $A = \mathcal{O}_C(D)$ base point free on a smooth $C \in |L|$: $h = h^0(A) > 0$, and a basis
of $H^0(C, A)$ gives a surjection $\mathcal{O}_X^h \to i_*A$ whose kernel $E^\vee_{C,A}$ has
$H^0(E^\vee_{C,A}) = 0$.

Surjectivity is [above](Results#r-evalepi). A global section of $E^\vee_{C,A}$ is a map
$u : \mathcal{O}_X \to \mathcal{O}_X^h$ killed by the evaluation; its coordinates lie in
$H^0(\mathcal{O}_X) = \mathbb{C}$ and give a linear relation among the basis, so they are zero.
:::

::: Theorem | lmstab | Prop. 2.1: $E$ is stable | LMStability lmStability_of isMuStable_dualSheaf
$E_{C,A}$ is $\mu_H$-stable.

$E^\vee_{C,A}$ is stable: a subsheaf $G$ with $c_1(G) \cdot H \ge 0$ would be flat (degrees are [divisible](#div)) and, by the
result [above](#flat), give global sections of $E^\vee$, which has none. The dual of a stable vector
bundle $F$ is stable: for $G \subseteq F^\vee$ of rank $0 < r < \operatorname{rk} F$ the map
$F \to G^\vee$ has image $Q$ of rank $r$ and kernel $K$, and
$c_1(G) \cdot H \le -c_1(Q) \cdot H = c_1(K) \cdot H - c_1(F) \cdot H$ with $\mu(K) < \mu(F)$.
:::

::: Lemma | lminv | The invariants of $E$ (Prop. 2.1) | lmStableE_of lmDual_invariants isFiniteLocallyFree_lmDual degH_dual
$E^\vee_{C,A}$ is a vector bundle, of rank $h^0(A)$, with $c_1 \cdot H = -2n$ and $\chi = n - \deg A$;
so $E_{C,A}$ has rank $h^0(A)$, $c_1 \cdot H = 2n = 2\chi(L)$ and $\chi = n - \deg A$.

At a point of $C$ with local equation $f$, $E^\vee$ is the kernel of a surjection
$R^h \to R/(f)$, which is free of rank $h$ after a change of coordinates; off $C$ it is $R^h$.
Dualising a vector bundle keeps rank and $\chi$ (Serre duality, $K_X \cong \mathcal{O}_X$) and
negates $c_1 \cdot H$: tensoring the sequences of $C$ with $W$ gives
$\chi(W \otimes L) + \chi(W \otimes L^{-1}) - 2\chi(W) = 2\operatorname{rk}(W)\chi(L)$.
:::

::: Theorem | chiend | Riemann–Roch for $\mathrm{End}\,F$ | ChiEndFormula chiEndFormula detCore
For a $\mu_H$-stable vector bundle $F$ of rank $r$:
$\chi(F^\vee \otimes F) = 2r\chi(F) - (c_1(F) \cdot H)^2 / H^2$.

Without $\mathrm{ch}_2$: the defect $T(E, G) = \chi(E \otimes G) - \operatorname{rk} E\,\chi(G) -
\operatorname{rk} G\,\chi(E)$ satisfies $T(F, G) = T(\det F, G)$ for every coherent $G$, by
dévissage of $G$ down to curves and points, where it is Riemann–Roch on a curve. Hence
$T(F^\vee, F) = T(\det F, \det F^\vee) = -(c_1(F) \cdot H)^2 / H^2$ since $\mathrm{NS}(X) = \mathbb{Z}H$.
:::

::: Theorem | bog | Bogomolov's inequality | BogomolovSemistable bogomolovSemistable_of_chiEndFormula endCohomology
By [Riemann–Roch for $\mathrm{End}\,F$](#chiend), $\lambda(F) \ge 0$ for every
$\mu_H$-semistable $F$.

A semistable sheaf has a filtration by saturated subsheaves with stable quotients of the same
slope, and $\lambda / \operatorname{rk}$ adds up along it; for a stable $F$, $F^{\vee\vee}$ is a stable
vector bundle with $F^{\vee\vee}/F$ of finite support, so $\lambda(F^{\vee\vee}) \le \lambda(F)$. For a
stable vector bundle $h^0(\mathrm{End}\,F) = 1$ ($F$ is simple), $h^2(\mathrm{End}\,F) = 1$ (Serre
duality) and $h^1(\mathrm{End}\,F) \ge h^1(\mathcal{O}_X) = 2$, since the trace splits
$\mathcal{O}_X \to \mathrm{End}\,F \to \mathcal{O}_X$. Hence $\lambda = (h^1(\mathrm{End}\,F) - 2)/2 \ge 0$.
:::

## Chapter 3: one homomorphism to the curve

::: Theorem | image | The image on the curve (Prop. 3.1) | ImageOnCurve imageOnCurve
For a nonzero $\varphi : E \to i_*B$, $B = \mathcal{O}_C(K - D)$, the image of $\varphi$ is
$i_*B(-P)$ for an effective $P$, and $\varphi$ is onto when $\deg P = 0$.

The coimage of $\varphi$ is coherent and killed by the ideal of $C$, so it is $i_*G$ with
$G \subseteq B$ ($i_*$ is fully faithful). A nonzero coherent subsheaf of a line bundle on a smooth
curve is invertible: its stalks are nonzero submodules of free rank-one modules over discrete
valuation rings or the function field. Comparing meromorphic sections, its class is that of
$K - D - P$ with $P \ge 0$. If $\deg P = 0$ then $P = 0$, and a mono between isomorphic line
bundles on a proper integral curve is an isomorphism.
:::

::: Theorem | count | Counting homomorphisms (§3) | HomCount homCount h0TwistLinearEquiv finrank_hom_eq_one
If every nonzero $\varphi : E \to i_*B$ factors through $\mathrm{can}$ and every nonzero
endomorphism of $E$ is invertible, then $h^0(C, B \otimes i^*E^\vee) = 1$.

$E$ and $E^\vee$ are vector bundles and $E^\vee$ is the dual of $E$, so
$H^0(C, B \otimes i^*E^\vee) \cong \mathrm{Hom}_C(i^*E, B) \cong \mathrm{Hom}_X(E, i_*B)$.
Composition with $\mathrm{can}$ identifies $\mathrm{End}(E)$ with $\mathrm{Hom}(E, i_*B)$, and a
finite-dimensional $\mathbb{C}$-algebra whose nonzero elements are units is $\mathbb{C}$.
:::

::: Theorem | cs | The canonical sequence | CanonicalSequence canonicalSequence_of_cokernelOnCurve mono_lmIota cokernel_lmIota_mem_essImage isInvertible_of_pushforward_iso_cokernel cokernelClassInv_of_pairing cokernelClassInv_of_twistMap twistFamily_of_stalkTwistRelation stalkTwistRelation twistFamily
Given the [cokernel on the curve](Named-statements#cs), the canonical map is onto with kernel
$H^0(A)^\vee \otimes \mathcal{O}_X$.

The dual $\iota$ of $E^\vee \subset H^0(A) \otimes \mathcal{O}_X$ is injective: multiplication by
$t$ kills $i_*A$, so every stalk of $\mathcal{O}_X^h$ has a nonzero multiple in $E^\vee$. The
same stalkwise lift shows that $t$ kills the cokernel, so the cokernel is $i_*N$ for a sheaf $N$
on $C$. Stalkwise the cokernel is $\mathcal{O}_X/(f)$ ($\mathrm{Ext}^1(R/(f), R) \cong R/(f)$), so
$N$ is a line bundle. Its
cokernel has $\chi = n - \deg A = \chi(A^\vee \otimes K_C)$, and a line bundle $N$ with
$N \otimes A \cong L|_C$ is $A^\vee \otimes K_C$ because $L|_C \cong K_C$ (the canonical class is
that of $L|_C$, [above](#can)).
:::

::: Theorem | ext | Prop. 3.15: stable extensions | ExtensionStable extensionStable
A non-split extension $0 \to \mathcal{O}_X^m \to F \to E_{C,A} \to 0$ is
$F \cong \mathcal{O}_X^k \oplus F''$ with $k < m$ and $F''$ $\mu_H$-stable.

The thesis cites Prop. 2.3, whose induction needs distinct summands
([notes](Notes-on-the-thesis#stable-extensions)). Instead: split off one $\mathcal{O}_X$ at a time
(a nonzero endomorphism of $\mathcal{O}_X$ is invertible) until the extension is minimal, i.e. no
quotient $\mathcal{O}^m \to \mathcal{O}^j$ extends to $F$. For a minimal one and a saturated
$G \subseteq F$, the slopes leave only the case where $G \cap \mathcal{O}^m$ has degree $0$ and $G$
maps onto $E$ up to rank; then $G \cap \mathcal{O}^m$ lies in a trivial summand
$\mathcal{O}^k \subseteq \mathcal{O}^m$, the complement maps isomorphically onto $F/G$ (Hartogs), and
$F \to F/G$ extends a quotient of $\mathcal{O}^m$, against minimality.
:::

::: Theorem | p315 | Prop. 3.15: every map is a multiple of the canonical one | Prop315 prop315_of_canonicalSequence homIsOne_of_canonicalSequence
Given the [canonical sequence](#cs) and [Bogomolov's
inequality](#bog), every $\varphi \colon E_{C,A} \to i_*(A^\vee \otimes K_C)$ is a
multiple of the canonical map, so $\hom(E_{C,A}, i_*(A^\vee \otimes K_C)) = 1$.

Let $T$ be $\mu_H$-stable with $c_1(T) \cdot H = H^2$ and $\chi(T) > 0$, $a \colon T \to S$ onto with
kernel $\mathcal{O}_X^m$, and $b \colon T \to S$. Pulling $a$ back along $b$ gives an extension of
$T$ by $\mathcal{O}_X^m$. If it splits, $b = e \circ a$ for an endomorphism $e$ of $T$, a scalar
since $T$ is simple. If not, it contains a minimal extension $T'$ of $T$ by
$\mathcal{O}_X^{m'}$, $m' \ge 1$, which is stable ([above](#ext)) with
$\lambda(T') = \lambda(T) - m'\chi(T)$; apply the same to the two maps $T' \to T$. Bogomolov's
$\lambda \ge 0$ ends the descent. The thesis's route through Mukai's homogeneous kernels and
Prop. 3.14 is not needed. With simple closed base points the universal member is still regular there (some
$s_i \notin \mathfrak{m}^2$), and the same argument goes through.
:::

## The linear system

::: Theorem | bert | Bertini in characteristic 0 and the base locus | forGeneral_smooth_of_charZero genericSmoothCurve_of_generates forGeneral_smooth_of_simpleBasePoints baseLocus_of basePointsClosed_of twoMembers_of lengthOneSimple_of zeroDimLength_of localLengthOne_of curveCut_of
If $|L|$ has no base points, the generic $C \in |L|$ is a smooth curve of genus $n + 1$.

The universal member $\sum x_i s_i = 0$ over the parameter space is smooth over $X$ where the
$s_i$ generate, hence regular; its generic fibre over the parameters is regular, so smooth in
characteristic 0, and smoothness spreads out to a nonempty open set. No embedding by $|L|$ is
needed.

The base locus of $|L|$: its points are closed (every member has one curve component), two members
without common component meet in a scheme of length $L \cdot L = 2n$ (the Koszul identity), lengths
are at least 1 and length one means a simple base point. With simple base points the universal
member is still regular there, and the same argument gives a smooth generic member.
:::

::: Theorem | kl | The group $K(L)$ | phi_mul shearChi chiProduct_holds lerayEdgeLinear mumfordVanish_of_global hi_eq_zero globalVanishM mumfordBaseChange mumfordTopBaseChange openKLCurveIsotropic openKLClosed seesawOpen openKLFinite openTangentKernelZeroPic dualTopTrivial openKLStalkReduced_of_dualPoint openDualPointOfNonReduced openKLStalkReduced klTranslations_of
$K(L) = \{a : t_a^*L \cong L\}$ is the kernel of the additive map
$\varphi_L(a) = [t_a^*L] - [L]$ (theorem of the square). It is closed, finite, reduced, of order at
least $\chi(L)^2$, and its translations preserve the base locus of $|L|$ and act freely on it.

Mumford's argument on $X \times X$ with $M = \mu^*L \otimes \mathrm{pr}_2^*L^\vee$: the shear carries
$\mathrm{pr}_1^*L \otimes \mathrm{pr}_2^*L^\vee$ to $M$, Künneth gives $\chi(M) = \chi(L)\chi(L^\vee)$,
a nontrivial class of $\mathrm{Pic}^0$ has no cohomology, so $R^i\mathrm{pr}_{1*}M = 0$ for $i \ne 2$
and $R^2$ is supported on $K(L)$ (cohomology and base change along $\mathrm{pr}_1$). Finiteness:
the seesaw on $Y \times Y$ (local half) and no curve in $K(L)$, since such a curve would have
$C^2 = 0$ against $\mathrm{NS}(X) = \mathbb{Z}L$. Reducedness: $T_0K(L) = 0$ (Cartier, through a
finite group scheme at the origin); a non-reduced stalk of $R^2$ would give a non-constant
$\mathbb{C}[\varepsilon]$-point along which the Mumford bundle is trivial (a line bundle on
$X[\varepsilon]$ with $R^2$ of length 2 is trivial, by top-degree Serre duality).
:::

## Chapter 1

::: Theorem | l110 | Lemma 1.10 and the infinitesimal criterion | Costruzione.finrank_ker_delta_add infinitesimalCriterion_of_corollary19 corollary19_of_round2 epsSequence universalCurveBaseChange kernelDimDualNumbers Sard.h0BaseChangeComplex sameZeroSchemeUnit zeroSchemeClosedFibre trivialH0 sectionsDualBaseChange restrictionCodim linearZero_flat pareschi18For_of_explicit degreeBound lineBundleH0 nu_separates normalIsCanonical liftAtSmoothPoint existsSmoothPiece
$\dim \ker \delta(C, A) + 1 = \hom(E_{C,A}, i_*(A^\vee \otimes K_C))$, so $\delta(C, A)$ is injective
exactly when the hom is one-dimensional. With the statements of [chapter 1](Named-statements), Petri holds on the generic curve when the hom is $1$ on every curve.

The construction of p. 11 is a short exact sequence on $C$ whose long exact sequence starts
$0 \to H^0(\mathcal{O}_C) \to \mathrm{Hom}(E|_C, A^\vee \otimes K_C) \to \ker \mu_0
\xrightarrow{\delta} H^1(\mathcal{O}_C)$. If Petri failed on a dense set, the Sard step gives a
failing $(C, A)$ along every deformation of which $A$ extends, while a $w \ne 0$ in $\ker \mu_0$
has $\delta w \ne 0$, and Prop. 1.8 gives a deformation along which $A$ does not extend; the pairing with
$H^1(\mathcal{O}_C)$ is Serre duality on $C$, through $N_C \cong K_C$ (adjunction, $K_X$
trivial: proved).
:::

::: Theorem | sard | The Brill–Noether strata over $L$ | openSmoothLocus openPicardAtlas fibreH0EqH0 openBPFOpenOnStratum fibreNV_locally_open kernelMulModelHolds' openPetriClosedOnStratum
Over the smooth locus of $|L|$ (open) the relative Picard atlas is the Hilbert scheme of divisors of
degree $d + 2n$ of the universal curve, twisted by $L^{-1}$, with a Poincaré family whose fibre at
$(c, D)$ is $\mathcal{O}_{C_c}(D)$ and whose $h^0$ on each fibre is $h^0(D)$. On each stratum
$h^0 = r + 1$, base-point freeness is open and the failure of the Petri map is cut out by minors.

$H^0$ of a proper flat family is the kernel of a matrix natural in the base. Base-point freeness:
the frames of the free kernel span every fibre, and their common zeros have closed image under the
proper map. Petri: multiplication of sections is a matrix in kernel coordinates, compatible with
base change (through $f^*(A \otimes B) \cong f^*A \otimes f^*B$ along a composite), and the
complementary family $\mathcal{A}^\vee \otimes \mathrm{pr}_X^*L$ has class $K_C - A$ on every curve.
:::

::: Theorem | par18 | Prop. 1.8 [Pareschi] | openPareschi18Vanishing openPareschi18Split nTransAdd
For $C = V(t)$ smooth and the two families of first-order deformations of $C$ in $X$, the linear
ones $V(t + \varepsilon s)$ with normal section $s|_C$ and the translations by a tangent vector
$\xi$ with normal section $n_T(\xi)$: if $A$ extends with all its sections along the deformation
with normal section $u$, then $\nu(u)$ vanishes on the image of $\delta(C, A)$; and the
$n_T(\xi)$ are independent modulo $H^0(L)|_C$, which has codimension at most 2 in $H^0(N_C)$.

The restriction of $A$ to the first-order curve splits: $\varepsilon$-sequences on $C[\varepsilon]$,
the projection formula, and a translation twists the restriction by $\varepsilon$ times its normal
section. Independence: $n_T$ is linear (a two-parameter decomposition over
$\mathbb{C}[\varepsilon_1, \varepsilon_2]$) and $T_0K(L) = 0$.
:::

