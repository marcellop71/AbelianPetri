# The argument, from the theorem down

Part 1 is chapter 2 of the thesis, part 2 chapter 3. Each step names the statements it uses;
chapter 1 and the linear system are on [their own page](Named-statements), the general results on
[Results](Results).

## Part 1: no line bundles with negative Brill–Noether number

::: Theorem | part1 | Part 1, Cor. 2.2 | part1_of
Let $C \in |L|$ be smooth. Then $C$ has genus $n+1$, and for $r \ge 1$ there is no line bundle
$A$ on $C$ with $h^0(A) = r+1$ and $\deg A = d$ when $\rho(n+1, r, d) < -r(r+2)$.

Bogomolov's inequality for the stable Lazarsfeld–Mukai sheaf of $A$ gives $\rho \ge -r(r+2)$.
:::

::: Theorem | lmstab | Prop. 2.1, the Lazarsfeld–Mukai sheaf is stable | LazarsfeldMukaiStable lazarsfeldMukaiStable_of
For $A$ base point free on a smooth $C \in |L|$ there are $h = h^0(A)$ sections of $A$ for which
the evaluation $\mathcal{O}_X^{h} \to i_*A$ is surjective and its kernel $E^\vee_{C,A}$ is
$\mu_H$-stable, of rank $h$, with $c_1 \cdot H = -2n$ and $\chi = n - \deg A$.

The argument is the dual of the thesis's and avoids homogeneous sheaves.
:::

::: Theorem | lmkernel | The Lazarsfeld–Mukai kernel | LMConstruction lmConstruction_of
$E^\vee_{C,A}$ is coherent and torsion free, of rank $h = h^0(A)$, with $c_1 \cdot H = -2n$ and
$\chi = n - \deg A$.

Rank, $c_1 \cdot H$ and $\chi$ are additive on

$$0 \to E^\vee_{C,A} \to \mathcal{O}_X^h \to i_*A \to 0,$$

with $(h, 0, 0)$ on $\mathcal{O}_X^h$ and $(0, 2n, \deg A - n)$ on $i_*A$; $E^\vee_{C,A}$ is
torsion free as a subsheaf of $\mathcal{O}_X^h$.
:::

::: Lemma | noflat | No flat subsheaf | LMNoFlatSubsheaf lmNoFlatSubsheaf_of
A nonzero subsheaf of $E^\vee_{C,A}$ has $c_1 \cdot H < 0$.
:::

::: Lemma | bogomolov | Bogomolov for stable sheaves | Bogomolov bogomolov_of_semistable
$\lambda(F) \ge 0$ for $\mu_H$-stable $F$, from the semistable form.
:::

## Part 2: the Petri map on the generic curve

::: Theorem | part2 | Part 2, Prop. 3.2 | part2_of
If the Petri map is injective for every base-point-free $A$ with $h^0(A) \ge 2$ and
$\deg A < g - 1$ on the generic $C \in |L|$, then on the generic $C$ it is injective for every
$A$ of degree $d \ne g - 1$.

Remove base points; for $d > g - 1$ pass to $K_C \otimes A^\vee$ first (a symmetry the thesis
does not state).
:::

::: Theorem | genericpetri | The base case on the generic curve | GenericPetriBasePointFree genericPetri_of
On the generic $C \in |L|$ the Petri map is injective for every base-point-free $A$ with
$h^0(A) \ge 2$ and $\deg A < g - 1$, given that
$\hom(E_{C,A}, i_*(A^\vee \otimes K_C)) = 1$ on every smooth $C$.
:::

::: Theorem | homone | One homomorphism to the curve | HomIsOne homIsOne_of
On every smooth $C \in |L|$, for $A$ base point free with $h^0(A) \ge 2$ and $\deg A < g - 1$:
$\hom(E_{C,A}, i_*(A^\vee \otimes K_C)) = 1$.
:::

::: Proposition | prop31 | Prop. 3.1 | prop_3_1
Every nonzero $\varphi : E_{C,A} \to i_*(A^\vee \otimes K_C)$ is surjective.
:::

::: Proposition | prop33 | Prop. 3.3 | prop_3_3
The kernel of every nonzero $\varphi : E_{C,A} \to i_*(A^\vee \otimes K_C)$ is homogeneous.
:::

::: Proposition | homkernels | Homomorphisms from homogeneous kernels | HomFromHomogeneousKernels homFromHomogeneousKernels_of
If the kernels of the nonzero $\varphi$ are homogeneous, then
$\hom(E_{C,A}, i_*(A^\vee \otimes K_C)) = 1$.
:::

::: Lemma | elem | Elementary modification | ElementaryKernel elementaryKernel_of
The kernel of a surjection $E_{C,A} \to i_*A'$ is torsion free, of the rank of $E_{C,A}$, with
$c_1 \cdot H$ lowered by $2\chi(L)$ and $\chi$ by $\deg A' - n$.
:::
