# What is formalized

The proof of the theorem ([README](../README.md)), by part of the thesis. The statements with
their Lean names are in [status.md](status.md), the files in [files.md](files.md).

**Part 1 (chapter 2).** For A base point free on a smooth C ∈ |H|, the
Lazarsfeld–Mukai sheaf E_{C,A} is μ_H-stable (Prop 2.1), and Bogomolov's
inequality for it gives ρ ≥ −r(r + 2). Bogomolov's inequality is proved for
μ_H-semistable sheaves on the surface through Riemann–Roch for End F, without
ch₂.

**Part 2 (chapter 3).** Every degree d ≠ g − 1 reduces to a base-point-free A
with deg A < g − 1 (remove base points; for d > g − 1 pass to K_C ⊗ A^∨). For
such A the canonical sequence 0 → 𝒪_X^h → E_{C,A} → i_*(A^∨ ⊗ K_C) → 0 is
built, and hom(E_{C,A}, i_*(A^∨ ⊗ K_C)) = 1 (Prop 3.15, Cor 3.16): a second
homomorphism would give a non-split extension, which contains a stable one
violating Bogomolov. This replaces the thesis's route through Mukai's theorem
on homogeneous bundles.

**The infinitesimal criterion (chapter 1).** Lemma 1.10 identifies
dim ker δ(C, A) + 1 with that hom. Corollario 1.9 turns it into injectivity of
the Petri map on the generic curve. Its inputs are all proved: the Brill–Noether
strata over |H| in a relative Picard atlas with a Poincaré family, on which
base-point freeness is open and Petri failure closed; generic smoothness in
characteristic 0; h⁰ over ℂ[ε] for a family with constant h⁰ (Grauert to first
order); and Pareschi's Prop 1.8 for the two families of first-order deformations
of C, the linear ones V(t + εs) and the translations.

**The linear system (p. 1 of the thesis).** The generic C ∈ |H| is smooth:
K(H) is finite and reduced of order h⁰(H)² (Mumford's argument on X × X), it
acts freely on the base points, and the base locus has length at most
H² = 2n, so there are no base points for n ≥ 3 and four simple ones for
n = 2; Bertini in characteristic 0, also with simple base points, concludes.

**Classical results.** The algebraic geometry proved along the way is listed,
with Lean names, exact hypotheses and the gaps with the textbook forms, in the
[wiki catalogue](../../../wiki/Catalogue): surfaces, abelian varieties, curves,
families.
