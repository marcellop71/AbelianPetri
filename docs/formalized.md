# What is formalized

The proof of the theorem ([README](../README.md)), by part of the thesis, and what the
formalization found in the thesis on the way. The statements with their Lean names are in
[status.md](status.md), the files in [files.md](files.md).

## What the formalization found in the thesis

The theorem is true as the thesis states it, and the formal proof follows the thesis's strategy.
Writing every step in Lean showed, however, that the written proof does not cover everything it
claims, and that some steps do not work as written. In each case the formalization supplies an
argument, so the final proof has no gap. In short:

- **A range of degrees is not covered.** Prop 3.15 and Cor 3.16 assume χ(E) = (g − 1) − d > 0, so
  the thesis proves part 2 only for d < g − 1, while the theorem is stated for every d ≠ g − 1.
  The missing half follows from the symmetry A ↦ K_C ⊗ A^∨, which the thesis does not state.
- **The reduction to base-point-free A can leave the range.** Removing base points (Avvertenza,
  p. 8) lowers the degree and may land exactly on g − 1, where nothing is proved. Passing to
  K_C − A first avoids this.
- **A cited induction does not apply.** Prop 3.15 uses the stability of extensions of E by trivial
  bundles, citing the induction of Prop 2.3; that induction needs distinct classes of Pic⁰ and does
  not cover the case at hand. The stability is true and is proved here by a different argument.
- **Two steps in the tower of extensions of Prop 3.15 are not justified as written** (that E^(k)
  has no trivial summand, and the rank of E^(1)). The formalization proves hom = 1 by another
  route, which also makes Mukai's theorem on homogeneous bundles and Prop 3.14 unnecessary.
- **Statements that needed a hypothesis made explicit.** "C ∈ |L|" must exclude the zero section,
  whose zero scheme is all of X (smooth, but not a curve); Props 3.14 and 3.15 are about a
  *canonical* divisor K, and fail as stated for K canonical plus a torsion class of Pic⁰.
- **Cited results are proved, not assumed.** In particular Pareschi's Proposition 1.8 is proved
  here directly on the abelian surface, and the facts on K(L) and on the Brill–Noether strata in
  the relative Picard scheme, which the thesis uses as known, are proved in full.
- **Slips** in the text, listed below.

### In detail

- **Settled** (`Curves.lean`). Prop 3.15 and Cor 3.16 assume
  χ(E) = (g − 1) − d > 0, so only d < g − 1 is covered. The case d > g − 1
  follows by the symmetry A ↦ K_C ⊗ A^∨ (`rho_serre`, `lmCh2_serre`), which the
  thesis does not state. The base-point reduction (Avvertenza, p. 8) could land
  in degree g − 1; passing to K − A first avoids it.
- **Settled** (`ExtensionStable`, `ExtensionStableProof.lean`). Prop 3.15 cites the stability induction of
  Prop 2.3 for extensions by V ⊗ 𝒪_X. That induction uses distinct αᵢ ∈ Pic⁰
  (hom(N_{J′}, α_ī) = 0); with all αᵢ = 𝒪_X the stability needs its own
  argument. It is proved without 2.3: an extension of E by 𝒪^m is
  𝒪^k ⊕ F'' with F'' a minimal extension (`extSplitOff`), and a minimal
  extension is μ_H-stable (`minimalExtensionStable`, from the stability of E,
  NS = ℤH, c₁(E)·H = H² and a Hartogs extension in codimension 2). It needs L
  ample: for L = 𝒪 a non-split extension of 𝒪 by 𝒪 is not stable.
- **Settled differently** (Prop 3.15, `Prop315Proof.lean`). The
  thesis shows hom(E, i_*(A^∨ ⊗ K_C)) = 1 through Mukai (homogeneous kernels,
  4.6, 4.14) and 3.14 (unipotent kernels), then builds the tower E^(k) of
  extensions. Two points there are not justified as written: the claim that
  E^(k) has no trivial summand ("h = 0") assumes the kernel lies in E′, and
  rk E^(1) is rk E + h⁰(A) − 1, not rk E + 1 (harmless). The formalization
  avoids both and Mukai altogether: for any φ, pull the canonical map (onto,
  kernel 𝒪^h) back along φ; a split extension makes φ a scalar multiple of the
  canonical map (E is simple), a non-split one contains a minimal extension,
  stable (above), with λ lower by mχ(E) > 0, and Bogomolov bounds the descent.
  Ext¹(i_*(K − A), 𝒪) ≅ H⁰(A) is not needed.
- Slips: the proof of 3.11 cites "3.11"; Cor 2.2 lacks a minus sign
  (`sq_sub_one_eq`); in 3.11 "se si avesse c₁(ker ψ)" is missing "= 0".

Not in any of the libraries used (see the [README](../README.md#dependencies)): μ_H-stability, Bogomolov, c₂/ch₂ of bundles, the
Fourier–Mukai transform of an abelian variety, semi-homogeneous bundles, W^r_d,
the Petri map.

## The proof, by part of the thesis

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
