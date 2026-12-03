# The named statements

These seven propositions are what the theorem still rests on. Everything else is proved:
among other things [Prop. 2.1](Results#lmstab), [stable extensions](Results#ext),
[Bogomolov's inequality](Results#bog), [Prop. 3.15](Results#p315), whose new proof makes
Mukai's theorem and Prop. 3.14 unnecessary, and [Lemma 1.10](Results#l110). Each is stated in
Lean for given $(X, L, n)$; closed over the setting of the theorem it is a single proposition,
published as a CA open point (`OpenPoints.lean`).

## A construction on the curve

::: Named statement | cs | The canonical sequence | CokernelPairing
For $K$ canonical, the map $\iota \colon H^0(A)^\vee \otimes \mathcal{O}_X \to E_{C,A}$ dual to
$E^\vee \subset H^0(A) \otimes \mathcal{O}_X$ is injective, its cokernel is $i_*N$ for a line
bundle $N$ on $C$ of degree $\deg K_C - \deg A$ (all [proved](Results#cs)). The statement: there
is a nonzero map $N \otimes A \to L|_C$. Equal degrees then make it an isomorphism, so
$N \cong A^\vee \otimes K_C$ and $0 \to \mathcal{O}_X^h \to E_{C,A} \to i_*(A^\vee \otimes K_C)
\to 0$ is exact (classically, $\mathcal{E}xt^1(i_*A, \mathcal{O}_X) \cong i_*(A^\vee \otimes K_C)$,
p. 8, §3).
:::

## Chapter 1

The infinitesimal criterion is proved from the statements below ([how](Results#l110)). The
family argument of Cor. 1.9 runs over $|L|$ alone: deformations of $C$ that translate it are
abstractly trivial, so $A$ extends along them for free.

::: Named statement | bert | The base locus | BaseLocus
For $n \ge 3$, $|L|$ has no base points; for $n = 2$, its base points are closed and simple
(some member is smooth at each). Bertini in characteristic 0 is [proved](Results#bert) for such
systems, so the generic $C \in |L|$ is smooth of genus $n + 1$. Classically: a $(1, n)$
polarisation with $n \ge 3$ has base points only along an elliptic curve $E$ with $E \cdot L = 1$,
excluded when $\mathrm{NS}(X) = \mathbb{Z}L$; for $n = 2$ the 4 base points are permuted freely by
$K(L) \cong (\mathbb{Z}/2)^2$ and $L^2 = 4$, so the members meet transversally there.
:::

::: Named statement | sard | Brill–Noether pieces over $L$ | ExistsBNPieces
In coordinates on $H^0(L)$, for each $(r, d)$ there is a scheme $W$ of finite type over
$\mathbb{A}^n$ (the relative $W^r_d$ over the curves of the linear system) whose points cover the
curves on which the Petri map fails with $h^0(A) = r + 1$, $\deg A = d$, such that at a point of
$W$ where every tangent direction of $\mathbb{A}^n$ lifts, the curve fails with a line bundle $A$
that extends with all its sections along every deformation $V(t + \varepsilon u)$.
:::

::: Named statement | deg | A degree bound | DegreeBound
On a smooth projective curve, $h^0(D) \ge 1$ implies $h^0(D) \le \deg D + 1$.
:::

::: Named statement | lb | Sections of $\mathcal{O}(D)$ | LineBundleH0
On $C \in |L|$ smooth, $h^0$ of the line bundle of a divisor $D$ is $\dim L(D)$.
:::

::: Named statement | triv | Flat base change for $H^0$ | TrivialH0
On $C \times \operatorname{Spec} \mathbb{C}[\varepsilon]$, $C$ proper, $h^0$ of a line bundle pulled
back from $C$ is $2\,h^0$; so along a trivial deformation every line bundle extends with all
its sections.
:::

::: Named statement | par | Prop. 1.8 [Pareschi] | Pareschi18NormalSpan
A normal section $u \in H^0(C, N_C)$, $N_C = L|_C \cong K_C$, gives a first-order deformation
$V(t + \varepsilon\tilde u)$ of $C$ in $X$. If $A$ extends along it with all its sections, then
$\nu(u)$ vanishes on the image of $\delta(C, A)$, where
$\nu \colon H^0(N_C) \cong H^0(K_C) \cong H^1(\mathcal{O}_C)^\vee$ is Serre duality. Since $\nu$ is
an isomorphism ([proved](Results#l110)), a $w$ with $\delta(C, A)\,w \ne 0$ gives a deformation
along which $A$ does not extend. The deformations used are $V(t + \varepsilon s)$, $s \in H^0(L)$,
and abstractly trivial ones (vector fields of $X$); together they span $H^0(N_C)$.
:::
