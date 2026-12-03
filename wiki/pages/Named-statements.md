# The named statements

These three propositions are what the theorem still rests on. Everything else is proved:
among other things [Prop. 2.1](Results#lmstab), [stable extensions](Results#ext),
[Bogomolov's inequality](Results#bog), [Prop. 3.15](Results#p315), whose new proof makes
Mukai's theorem and Prop. 3.14 unnecessary, and [Lemma 1.10](Results#l110). Each is stated in
Lean for given $(X, L, n)$; closed over the setting of the theorem it is a single proposition,
published as a CA open point (`OpenPoints.lean`).

## A construction on the curve

The canonical sequence $0 \to \mathcal{O}_X^h \to E_{C,A} \to i_*(A^\vee \otimes K_C) \to 0$ of
chapter 3 is [proved](Results#cs).

## Chapter 1

The infinitesimal criterion is proved from the statements below ([how](Results#l110)). The
family argument of Cor. 1.9 runs over $|L|$ alone: deformations of $C$ that translate it are
abstractly trivial, so $A$ extends along them for free.

The base locus of $|L|$ is [counted](Results#bert): if nonempty it has at most $L^2 = 2n$ points
with multiplicity and at least $|K(L)| = n^2$, so it is empty for $n \ge 3$ and consists of 4
simple points for $n = 2$; Bertini then gives a smooth generic $C \in |L|$. Its points are closed ([proved](Results#bert): every member has a single curve component,
since $L \cdot W > 0$ is divisible by $L^2 = 2n$ for every curve $W$). Two facts are used:

Two members $C_1$, $C_2$ with no common curve component exist ([proved](Results#bert)); with
$Z = C_1 \cap C_2$ and $\mu(x)$ the length of $\mathcal{O}_{Z,x}$, the lengths are at least 1 and sum
to at most $\chi(\mathcal{O}_Z)$, and length one makes $x$ a simple base point (both
[proved](Results#bert)). By the Koszul identity $\chi(\mathcal{O}_Z) = L \cdot L = 2n$, also
[proved](Results#bert), the multiplicities sum to at most $2n$.

$K(L) = \{a : t_a^* L \cong L\}$ is the kernel of the additive map $\varphi_L(a) = [t_a^*L] - [L]$,
and translations by it preserve the base locus and act freely on its points ([proved](Results#bert)).
Its order is at least $\chi(L)^2 = n^2$ by Mumford's argument on $X \times X$ with
$M = \mu^* L \otimes \mathrm{pr}_2^* L^\vee$: the shear $(x, y) \mapsto (x + y, y)$ carries
$\mathrm{pr}_1^* L \otimes \mathrm{pr}_2^* L^\vee$ to $M$ (proved), and Künneth $\chi(\mathrm{pr}_1^* L \otimes \mathrm{pr}_2^* L^\vee) = \chi(L)\chi(L^\vee)$ is
[proved](Results#bert) (Leray along the second factor). $R^i \mathrm{pr}_{1*} M$ vanishes for $i \ne 2$ and $R^2$ lives on
$K(L)$, which is closed and finite (all [proved](Results#bert)); $\chi(M) \le |K(L)|$ follows once
each stalk has length one. What is left:

The reducedness of $K(L)$ (the maximal ideal of $\mathcal{O}_{X,x}$ kills the stalk of
$R^2 \mathrm{pr}_{1*} M$ at each $x \in K(L)$) is [proved](Results#kl) from its first-order points:
along a non-constant $b : \operatorname{Spec} \mathbb{C}[\varepsilon] \to X$ through $x$ with
$R^2$ of length 2, the Mumford bundle is trivial (top-degree Serre duality on $X[\varepsilon]$ with
$\omega_X \cong \mathcal{O}_X$), so $d\varphi_L$ kills the tangent vector of $b$, and
$T_0 K(L) = 0$ (Cartier) makes $b$ constant. What is left:

::: Named statement | kl | First-order points of $K(L)$ | DualPointOfNonReduced
If the stalk of $R^2 \mathrm{pr}_{1*} M$ at $x \in K(L)$ is not killed by the maximal ideal, there is
a non-constant $\mathbb{C}[\varepsilon]$-point of $X$ through $x$ along which $R^2$ has length 2.
(The algebra, a surjection of the Artinian stalk onto $\mathbb{C}[\varepsilon]$ killing the
annihilator, is proved; the point of $X$ is what is left.)
:::

Over $\mathbb{A}^n = H^0(L)$ the universal curve $V(\sum x_i b_i) \subset X \times \mathbb{A}^n$ is
defined; restricted along $c + \varepsilon u$ it is $V(t + \varepsilon u)$, and a line bundle on a
first-order deformation fits in $0 \to A \to A_\varepsilon \to A \to 0$ (both [proved](Results#l110)).
Two statements give the Brill–Noether pieces:

::: Named statement | sard | Brill–Noether strata over $L$ (reduced) | ExistsBNStratumPoincare
For each $(r, d)$ the reduced stratum of $W^r_d$ where the Petri map fails, inside the relative
Picard scheme of the smooth curves of $|L|$, on an étale cover carrying a Poincaré family whose
restriction to each curve $C_c$ at a point $(c, D)$ is $\mathcal{O}(D)$.
:::

The relative Picard atlas is [proved](Results#sard) (the Hilbert scheme of divisors of degree
$d + 2n$ of the universal curve over the smooth locus, twisted by $L^{-1}$: on a curve of genus
$n + 1$ every class of degree $\ge g$ is effective), as are the $h^0$ of the family on each fibre
and the invariance under $\mathcal{O}(D) \cong \mathcal{O}(D')$. Base-point freeness is open on each stratum
([proved](Results#sard): the frames of the free sections span every fibre, and the common zeros of
the frames have closed image under the proper map). What is left:

::: Named statement | petri | Petri failure on the strata | PetriClosedOnStratum
On each stratum $h^0(A) = r + 1$, the points where the Petri map
$\mu_0 : H^0(A) \otimes H^0(K_C - A) \to H^0(K_C)$ fails to be injective are cut out by minors
on every affine chart.
:::

Grauert over $\mathbb{C}[\varepsilon]$ (constant $h^0$ on the fibres of a proper flat family over a
reduced base gives $h^0 \ge 2m$ at every $\mathbb{C}[\varepsilon]$-point) is
[proved](Results#l110).

Every section of $L$ over $X \times \operatorname{Spec}\mathbb{C}[\varepsilon]$ is
$a + \varepsilon w$ (flat base change, [proved](Results#l110)). Every deformation of $C_t$ inside $|L|$ is
of the form $V(t + \varepsilon u)$ ([proved](Results#l110): zero schemes commute with restriction to the closed
fibre, and two sections with the same zero scheme differ by a unit).

The independence of the translations modulo the restrictions is [proved](Results#l110): the normal
section of a translation is linear in the tangent vector, and $T_0K(L) = 0$ (Cartier, through a
finite group scheme at the origin). What is left is the vanishing:

::: Named statement | par | Prop. 1.8 [Pareschi] | Pareschi18Vanishing
Two families of first-order deformations of $C = V(t)$ in $X$ are built: $V(t + \varepsilon s)$
for $s \in H^0(L)$ (flat over $\mathbb{C}[\varepsilon]$ with closed fibre $C$), with normal
section $s|_C$, and the translation $c \mapsto c + \varepsilon\xi$ by a tangent vector $\xi$ of
$X$ at the origin. The restrictions $s|_C$ have codimension at most 2 in $H^0(N_C)$
([proved](Results#l110)). The statement: there is a normal map $n_T$ of the translations whose
images span 2 dimensions modulo the restrictions, and if $A$ extends with all its sections along
the deformation with normal section $u$, then $\nu(u)$ vanishes on the image of $\delta(C, A)$,
where $\nu \colon H^0(N_C) \cong H^0(K_C) \cong H^1(\mathcal{O}_C)^\vee$ is Serre duality.
:::
