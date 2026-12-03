# The linear system and the infinitesimal criterion

The statements of chapter 1 and of the first page of the thesis, all proved: the base locus of
$|L|$ and the group $K(L)$, the Brill–Noether strata over $|L|$, first-order deformations, and
Pareschi's Proposition 1.8. Other results are on [Results](Results): among them
[Prop. 2.1](Results#lmstab), [stable extensions](Results#ext),
[Bogomolov's inequality](Results#bog), [Prop. 3.15](Results#p315), whose new proof makes
Mukai's theorem and Prop. 3.14 unnecessary, and [Lemma 1.10](Results#l110). Each statement is
given in Lean for $(X, L, n)$; closed over the setting of the theorem it is a single proposition
(`OpenPoints.lean`).

## A construction on the curve

The canonical sequence $0 \to \mathcal{O}_X^h \to E_{C,A} \to i_*(A^\vee \otimes K_C) \to 0$ of
chapter 3 is [proved](Results#cs).

## The infinitesimal criterion

The infinitesimal criterion is proved from the statements below, each proved ([how](Results#l110)). The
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
and translations by it preserve the base locus and act freely on its points ([proved](Results#kl)).
Its order is at least $\chi(L)^2 = n^2$ by Mumford's argument on $X \times X$ with
$M = \mu^* L \otimes \mathrm{pr}_2^* L^\vee$: the shear $(x, y) \mapsto (x + y, y)$ carries
$\mathrm{pr}_1^* L \otimes \mathrm{pr}_2^* L^\vee$ to $M$ (proved), and Künneth $\chi(\mathrm{pr}_1^* L \otimes \mathrm{pr}_2^* L^\vee) = \chi(L)\chi(L^\vee)$ is
[proved](Results#kl) (Leray along the second factor). $R^i \mathrm{pr}_{1*} M$ vanishes for $i \ne 2$ and $R^2$ lives on
$K(L)$, which is closed and finite (all [proved](Results#kl)); $\chi(M) \le |K(L)|$ follows once
each stalk has length one:

The reducedness of $K(L)$ (the maximal ideal of $\mathcal{O}_{X,x}$ kills the stalk of
$R^2 \mathrm{pr}_{1*} M$ at each $x \in K(L)$) is [proved](Results#kl). If a stalk is not killed,
the Artinian stalk maps onto $\mathbb{C}[\varepsilon]$ killing the annihilator (Nakayama), which
gives a non-constant $b : \mathrm{Spec}\,\mathbb{C}[\varepsilon] \to X$ through $x$ along which
$R^2$ has length 2. Along such a point the Mumford bundle is trivial (top-degree Serre duality on
$X[\varepsilon]$ with $\omega_X \cong \mathcal{O}_X$), so $d\varphi_L$ kills the tangent vector of $b$,
and $T_0 K(L) = 0$ (Cartier) makes $b$ constant.

Over $\mathbb{A}^n = H^0(L)$ the universal curve $V(\sum x_i b_i) \subset X \times \mathbb{A}^n$ is
defined; restricted along $c + \varepsilon u$ it is $V(t + \varepsilon u)$, and a line bundle on a
first-order deformation fits in $0 \to A \to A_\varepsilon \to A \to 0$ (both [proved](Results#l110)).
The Brill–Noether strata:

::: Theorem | strata | Brill–Noether strata over $L$ (reduced) | ExistsBNStratumPoincare openBNStratumPoincare
For each $(r, d)$ the reduced stratum of $W^r_d$ where the Petri map fails, inside the relative
Picard scheme of the smooth curves of $|L|$, on an étale cover carrying a Poincaré family whose
restriction to each curve $C_c$ at a point $(c, D)$ is $\mathcal{O}(D)$.
:::

The relative Picard atlas is [proved](Results#sard) (the Hilbert scheme of divisors of degree
$d + 2n$ of the universal curve over the smooth locus, twisted by $L^{-1}$: on a curve of genus
$n + 1$ every class of degree $\ge g$ is effective), as are the $h^0$ of the family on each fibre
and the invariance under $\mathcal{O}(D) \cong \mathcal{O}(D')$. Base-point freeness is open on each stratum
([proved](Results#sard): the frames of the free sections span every fibre, and the common zeros of
the frames have closed image under the proper map).

The failure of the Petri map
$\mu_0 : H^0(A) \otimes H^0(K_C - A) \to H^0(K_C)$ is cut out by minors on every affine chart of
each stratum $h^0(A) = r + 1$ ([proved](Results#sard)): $H^0$ of the Poincaré family and of the
complementary family $\mathcal{A}^\vee \otimes \mathrm{pr}_X^* L$ are kernels of matrices natural in
the base, both free on the pieces where a minor is invertible, and multiplication of sections is a
matrix in these coordinates, compatible with base change.


Grauert over $\mathbb{C}[\varepsilon]$ (constant $h^0$ on the fibres of a proper flat family over a
reduced base gives $h^0 \ge 2m$ at every $\mathbb{C}[\varepsilon]$-point) is
[proved](Results#l110).

Every section of $L$ over $X \times \mathrm{Spec}\mathbb{C}[\varepsilon]$ is
$a + \varepsilon w$ (flat base change, [proved](Results#l110)). Every deformation of $C_t$ inside $|L|$ is
of the form $V(t + \varepsilon u)$ ([proved](Results#l110): zero schemes commute with restriction to the closed
fibre, and two sections with the same zero scheme differ by a unit).

Pareschi's Prop 1.8 is [proved](Results#par18). Along $V(t + \varepsilon s)$ and along the
translation $c \mapsto c + \varepsilon\xi$, if $A$ extends with all its sections then
$\nu(u)$ vanishes on the image of $\delta(C, A)$, where $u$ is the normal section and
$\nu \colon H^0(N_C) \cong H^0(K_C) \cong H^1(\mathcal{O}_C)^\vee$ is Serre duality: the restriction
of $A$ to the first-order curve splits ($\varepsilon$-sequences, the projection formula, the twist of
a translation by $\varepsilon$ times its normal section). The normal sections of the translations are
independent modulo $H^0(L)|_C$ ($T_0K(L) = 0$).

