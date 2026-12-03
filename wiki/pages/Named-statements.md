# The named statements

These four propositions are what the theorem still rests on. Everything else is proved:
among other things [Prop. 2.1](Results#lmstab), [stable extensions](Results#ext),
[Bogomolov's inequality](Results#bog), [Prop. 3.15](Results#p315), whose new proof makes
Mukai's theorem and Prop. 3.14 unnecessary, and [Lemma 1.10](Results#l110). Each is stated in
Lean for given $(X, L, n)$; closed over the setting of the theorem it is a single proposition,
published as a CA open point (`OpenPoints.lean`).

## A construction on the curve

::: Named statement | cs | The canonical sequence | CokernelClass
For $K$ canonical, the map $\iota \colon H^0(A)^\vee \otimes \mathcal{O}_X \to E_{C,A}$ dual to
$E^\vee \subset H^0(A) \otimes \mathcal{O}_X$ is injective and its cokernel is $i_*N$ for a sheaf
$N$ on $C$ (both [proved](Results#cs)). The statement: $N$ is a line bundle with
$N \otimes A \cong L|_C$; classically $\mathcal{E}xt^1(i_*A, \mathcal{O}_X) \cong
i_*(A^\vee \otimes K_C)$ (p. 8, §3). Then
$0 \to \mathcal{O}_X^h \to E_{C,A} \to i_*(A^\vee \otimes K_C) \to 0$ is exact.
:::

## Chapter 1

The infinitesimal criterion is proved from three statements ([below](Results#l110)).

::: Named statement | bert | The linear system | BertiniInput
For $n \ge 3$, $|L|$ has no base points; for $n = 2$, the generic $C \in |L|$ is smooth (there
$|L|$ has 4 base points, at which the members meet transversally). Bertini in characteristic 0
for a base-point-free system is [proved](Results#bert), so for $n \ge 3$ the generic
$C \in |L|$ is smooth of genus $n + 1$.
:::

::: Named statement | sard | Cor. 1.9, the family half | SardStep
If the Petri map fails to be injective on a Zariski-dense set of curves $C \in |L|$, there is a
failing $(C, A)$ at which every first-order deformation of $C$ in $X$ carries $A$ along with all
its sections. (A smooth point of a component of $W^r_d$ dominating the curves; the deformations
include the translates of $C$, which $|L|$ alone does not reach.)
:::

::: Named statement | par | Prop. 1.8 [Pareschi] | Pareschi18Normal
A normal section $u \in H^0(C, N_C)$, $N_C = L|_C \cong K_C$, gives a first-order deformation
$V(t + \varepsilon\tilde u)$ of $C$ in $X$. If $A$ extends along it with all its sections, then
$\nu(u)$ vanishes on the image of $\delta(C, A)$, where
$\nu \colon H^0(N_C) \cong H^0(K_C) \cong H^1(\mathcal{O}_C)^\vee$ is Serre duality. Since $\nu$ is
an isomorphism ([proved](Results#l110)), a $w$ with $\delta(C, A)\,w \ne 0$ gives a deformation
along which $A$ does not extend.
:::
