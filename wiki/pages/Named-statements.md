# The named statements

These nine propositions are what the theorem still rests on. Everything else is proved:
among other things [Prop. 2.1](Results#lmstab), [stable extensions](Results#ext),
[Bogomolov's inequality](Results#bog), [Prop. 3.15](Results#p315), whose new proof makes
Mukai's theorem and Prop. 3.14 unnecessary, and [Lemma 1.10](Results#l110). Each is stated in
Lean for given $(X, L, n)$; closed over the setting of the theorem it is a single proposition,
published as a CA open point (`OpenPoints.lean`).

## A construction on the curve

::: Named statement | cs | The canonical sequence | StalkTwistRelation
For $K$ canonical, the map $\iota \colon H^0(A)^\vee \otimes \mathcal{O}_X \to E_{C,A}$ is
injective with cokernel $i_*N$, $N$ a line bundle on $C$ of degree $\deg K_C - \deg A$, and maps
$\varphi_k \colon N \to L|_C$, one for each section of $A$, not all zero, satisfy the relation of
$E^\vee$ on every stalk (all [proved](Results#cs)). The statement is general: for a closed
immersion $i$, $N$ invertible and maps $\varphi_k \colon N \to M$, a relation
$\sum_k v_k \varphi_k = 0$ that holds on stalks holds for the map
$\mathcal{O}^h \to i_*(M \otimes N^{-1})$. Then $A \cong L|_C \otimes N^{-1}$, so $N \cong
A^\vee \otimes K_C$ and $0 \to \mathcal{O}_X^h \to E_{C,A} \to i_*(A^\vee \otimes K_C) \to 0$ is exact.
:::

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
[proved](Results#bert)). Also $L \cdot L = L \cdot C_1$ (proved). What is left:

::: Named statement | len | The cut on a curve | CurveCut
On $C_1$: $L \cdot C_1 = \chi(\mathcal{O}_{C_1 \cap C_2})$, i.e. $s_2|_{C_1}$ cuts out $C_1 \cap C_2$ as an
effective Cartier divisor on $C_1$.
:::

$K(L) = \{a : t_a^* L \cong L\}$ is the kernel of the additive map $\varphi_L(a) = [t_a^*L] - [L]$,
and translations by it preserve the base locus and act freely on its points ([proved](Results#bert)).
Its order is at least $\chi(L)^2 = n^2$ by Mumford's argument on $X \times X$ with
$M = \mu^* L \otimes \mathrm{pr}_2^* L^\vee$: the shear $(x, y) \mapsto (x + y, y)$ carries
$\mathrm{pr}_1^* L \otimes \mathrm{pr}_2^* L^\vee$ to $M$ (proved), and two facts are used:

::: Named statement | kun | Künneth for χ | ChiProduct
$\chi(\mathrm{pr}_1^* L \otimes \mathrm{pr}_2^* L^\vee) = \chi(L)\,\chi(L^\vee)$ on $X \times X$.
:::

::: Named statement | kl | Leray along the first factor | ChiKernelLe
$\chi(M) \le |K(L)|$: the higher direct images $R^i \mathrm{pr}_{1*} M$ live on $K(L)$, only for
$i = 2$, with length one at each point.
:::

::: Named statement | sard | Brill–Noether pieces over $L$ | ExistsPiecesWithTangentBounds
In coordinates on $H^0(L)$, for each $(r, d)$ there is a scheme $W$ of finite type over
$\mathbb{A}^n$ (the relative $W^r_d$ over the curves of the linear system) whose points cover the
curves on which the Petri map fails with $h^0(A) = r + 1$, $\deg A = d$, such that at a point of
$W$, whenever a tangent direction $u$ of $\mathbb{A}^n$ lifts to $W$, $A$ has an invertible
extension $A_\varepsilon$ along $V(t + \varepsilon u)$ with $h^0(A_\varepsilon) \ge 2h^0(A)$.
:::

::: Named statement | heps | Sections over $\mathbb{C}[\varepsilon]$ | H0EpsUpperBound
For a line bundle $A_\varepsilon$ on $C \times \operatorname{Spec}\mathbb{C}[\varepsilon]$ (or
any first-order deformation) extending $A$, $h^0(A_\varepsilon) \le 2h^0(A)$. With the previous
statement, $A$ extends with all its sections.
:::

Every section of $L$ over $X \times \operatorname{Spec}\mathbb{C}[\varepsilon]$ is
$a + \varepsilon w$ (flat base change, [proved](Results#l110)). Two facts make every deformation of
$C_t$ inside $|L|$ of the form $V(t + \varepsilon u)$:

::: Named statement | lin | Closed fibre | ZeroSchemeClosedFibre
If $V(a + \varepsilon w)$ is a first-order deformation of $C_t$, then $V(a) = C_t$.
:::

::: Named statement | unit | Same zero scheme | SameZeroSchemeUnit
On an integral scheme, two sections of an invertible sheaf with the same zero scheme differ by a
unit.
:::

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
