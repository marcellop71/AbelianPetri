# The thesis: points settled or isolated

- **Settled** (`Curves.lean`). Prop 3.15 and Cor 3.16 assume
  χ(E) = (g − 1) − d > 0, so only d < g − 1 is covered. The case d > g − 1
  follows by the symmetry A ↦ K_C ⊗ A^∨ (`rho_serre`, `lmCh2_serre`), which the
  thesis does not state. The base-point reduction (Avvertenza, p. 8) could land
  in degree g − 1; passing to K − A first avoids it.
- **Settled** (`ExtensionStable`, proved 2026-12-03 in `ExtensionStableProof.lean`). Prop 3.15 cites the stability induction of
  Prop 2.3 for extensions by V ⊗ 𝒪_X. That induction uses distinct αᵢ ∈ Pic⁰
  (hom(N_{J′}, α_ī) = 0); with all αᵢ = 𝒪_X the stability needs its own
  argument. It is now proved without 2.3: an extension of E by 𝒪^m is
  𝒪^k ⊕ F'' with F'' a minimal extension (`extSplitOff`), and a minimal
  extension is μ_H-stable (`minimalExtensionStable`, from the stability of E,
  NS = ℤH, c₁(E)·H = H² and a Hartogs extension in codimension 2). It needs L
  ample: for L = 𝒪 a non-split extension of 𝒪 by 𝒪 is not stable.
- **Settled differently** (Prop 3.15, `Prop315Proof.lean`, 2026-12-03). The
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
