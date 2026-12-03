# The named statements

These four propositions are what the theorem still rests on. Everything else is proved:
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
[proved](Results#bert) (Leray along the second factor). What is left:

::: Named statement | kl | Leray along the first factor | ChiKernelLe
$\chi(M) \le |K(L)|$: the higher direct images $R^i \mathrm{pr}_{1*} M$ live on $K(L)$, only for
$i = 2$, with length one at each point.
:::

Over $\mathbb{A}^n = H^0(L)$ the universal curve $V(\sum x_i b_i) \subset X \times \mathbb{A}^n$ is
defined; restricted along $c + \varepsilon u$ it is $V(t + \varepsilon u)$, and a line bundle on a
first-order deformation fits in $0 \to A \to A_\varepsilon \to A \to 0$ (both [proved](Results#l110)).
Two statements give the Brill–Noether pieces:

::: Named statement | sard | Brill–Noether strata over $L$ | ExistsBNStratumPoincare
For each $(r, d)$ the reduced stratum of $W^r_d$ where the Petri map fails, inside the relative
Picard scheme of the smooth curves of $|L|$, on an étale cover carrying a Poincaré family whose
restriction to each curve $C_c$ at a point $(c, D)$ is $\mathcal{O}(D)$.
:::

::: Named statement | heps | A two-term complex for $h^0$ | H0TwoTermComplex
Near a point of a proper flat family over a reduced affine base $\operatorname{Spec} A$ there is a
matrix $d$ over $A$ such that $h^0$ of each fibre is $\dim \ker d(\varphi)$, and over a
$\mathbb{C}[\varepsilon]$-point it is $\dim \ker (D_0 + \varepsilon D_1)$. That constant rank on
a reduced base stays constant to first order is [proved](Results#l110).
:::

Every section of $L$ over $X \times \operatorname{Spec}\mathbb{C}[\varepsilon]$ is
$a + \varepsilon w$ (flat base change, [proved](Results#l110)). Every deformation of $C_t$ inside $|L|$ is
of the form $V(t + \varepsilon u)$ ([proved](Results#l110): zero schemes commute with restriction to the closed
fibre, and two sections with the same zero scheme differ by a unit).

::: Named statement | par | Prop. 1.8 [Pareschi] | Pareschi18Split
Two families of first-order deformations of $C = V(t)$ in $X$ are built: $V(t + \varepsilon s)$
for $s \in H^0(L)$ (flat over $\mathbb{C}[\varepsilon]$ with closed fibre $C$), with normal
section $s|_C$, and the translation $c \mapsto c + \varepsilon\xi$ by a tangent vector $\xi$ of
$X$ at the origin. The restrictions $s|_C$ have codimension at most 2 in $H^0(N_C)$
([proved](Results#l110)). The statement: there is a normal map $n_T$ of the translations whose
images span 2 dimensions modulo the restrictions, and if $A$ extends with all its sections along
the deformation with normal section $u$, then $\nu(u)$ vanishes on the image of $\delta(C, A)$,
where $\nu \colon H^0(N_C) \cong H^0(K_C) \cong H^1(\mathcal{O}_C)^\vee$ is Serre duality.
:::
