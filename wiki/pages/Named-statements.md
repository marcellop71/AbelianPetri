# The named statements

These eight propositions are what the theorem still rests on. Everything else is proved:
among other things [Prop. 2.1](Results#lmstab), [stable extensions](Results#ext),
[Bogomolov's inequality](Results#bog), [Prop. 3.15](Results#p315), whose new proof makes
Mukai's theorem and Prop. 3.14 unnecessary, and [Lemma 1.10](Results#l110). Each is stated in
Lean for given $(X, L, n)$; closed over the setting of the theorem it is a single proposition,
published as a CA open point (`OpenPoints.lean`).

## A construction on the curve

::: Named statement | cs | The canonical sequence | TwistFamily
For $K$ canonical, the map $\iota \colon H^0(A)^\vee \otimes \mathcal{O}_X \to E_{C,A}$ dual to
$E^\vee \subset H^0(A) \otimes \mathcal{O}_X$ is injective, its cokernel is $i_*N$ for a line
bundle $N$ on $C$ of degree $\deg K_C - \deg A$ (all [proved](Results#cs)). The statement: there
are maps $\varphi_k \colon N \to L|_C$, one for each section $s_k$ of $A$, not all zero, such that
$\sum_k v_k \varphi_k = 0$ for every local section $v$ of $E^\vee$. Then $A \cong L|_C \otimes N^{-1}$
by equal degrees, so $N \cong A^\vee \otimes K_C$ and $0 \to \mathcal{O}_X^h \to E_{C,A} \to
i_*(A^\vee \otimes K_C) \to 0$ is exact (classically, $\mathcal{E}xt^1(i_*A, \mathcal{O}_X) \cong
i_*(A^\vee \otimes K_C)$, p. 8, §3).
:::

## Chapter 1

The infinitesimal criterion is proved from the statements below ([how](Results#l110)). The
family argument of Cor. 1.9 runs over $|L|$ alone: deformations of $C$ that translate it are
abstractly trivial, so $A$ extends along them for free.

The base locus of $|L|$ is [counted](Results#bert): if nonempty it has at most $L^2 = 2n$ points
with multiplicity and at least $|K(L)| = n^2$, so it is empty for $n \ge 3$ and consists of 4
simple points for $n = 2$; Bertini then gives a smooth generic $C \in |L|$. Its points are closed ([proved](Results#bert): every member has a single curve component,
since $L \cdot W > 0$ is divisible by $L^2 = 2n$ for every curve $W$). Two facts are used:

::: Named statement | len | Multiplicities | BaseLengthBound
At each base point the local intersection multiplicity of two general members is at least 1,
equal to 1 only where the members are smooth, and these multiplicities sum to at most
$C_1 \cdot C_2 = L^2 = 2n$.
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

::: Named statement | sard | Brill–Noether pieces over $L$ | ExistsPiecesWithTangents
In coordinates on $H^0(L)$, for each $(r, d)$ there is a scheme $W$ of finite type over
$\mathbb{A}^n$ (the relative $W^r_d$ over the curves of the linear system) whose points cover the
curves on which the Petri map fails with $h^0(A) = r + 1$, $\deg A = d$, such that at a point of
$W$, whenever a tangent direction $u$ of $\mathbb{A}^n$ lifts to $W$, the line bundle $A$ extends
with all its sections along $V(t + \varepsilon u)$.
:::

::: Named statement | lin | Deformations inside $L$ | LinearIsDirection
Every first-order deformation of $C_t \subset X$ cut out by a section of $L$ over
$X \times \operatorname{Spec} \mathbb{C}[\varepsilon]$ is $V(t + \varepsilon u)$ for some
$u \in H^0(L)$.
:::

::: Named statement | triv | Flat base change for $H^0$ | TrivialH0
On $C \times \operatorname{Spec} \mathbb{C}[\varepsilon]$, $C$ proper, $h^0$ of a line bundle pulled
back from $C$ is $2\,h^0$; so along a trivial deformation every line bundle extends with all
its sections.
:::

::: Named statement | par | Prop. 1.8 [Pareschi] | Pareschi18Explicit
Two families of first-order deformations of $C = V(t)$ in $X$ are built: $V(t + \varepsilon s)$
for $s \in H^0(L)$ (flat over $\mathbb{C}[\varepsilon]$ with closed fibre $C$, [proved](Results#l110)),
with normal section $s|_C$, and the translation $c \mapsto c + \varepsilon\xi$ by a tangent
vector $\xi$ of $X$ at the origin, with normal section $n_T(\xi)$. The statement: the $s|_C$ and
$n_T(\xi)$ span $H^0(N_C)$, and if $A$ extends with all its sections along the deformation with
normal section $u$, then $\nu(u)$ vanishes on the image of $\delta(C, A)$, where
$\nu \colon H^0(N_C) \cong H^0(K_C) \cong H^1(\mathcal{O}_C)^\vee$ is Serre duality. Since $\nu$ is
an isomorphism, a $w$ with $\delta(C, A)\,w \ne 0$ gives a deformation along which $A$ does not
extend.
:::
