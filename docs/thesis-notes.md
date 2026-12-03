# The thesis: points settled or isolated

- **Settled** (`Curves.lean`). Prop 3.15 and Cor 3.16 assume
  χ(E) = (g − 1) − d > 0, so only d < g − 1 is covered. The case d > g − 1
  follows by the symmetry A ↦ K_C ⊗ A^∨ (`rho_serre`, `lmCh2_serre`), which the
  thesis does not state. The base-point reduction (Avvertenza, p. 8) could land
  in degree g − 1; passing to K − A first avoids it.
- **Isolated** (`ExtensionStable`). Prop 3.15 cites the stability induction of
  Prop 2.3 for extensions by V ⊗ 𝒪_X. That induction uses distinct αᵢ ∈ Pic⁰
  (hom(N_{J′}, α_ī) = 0); with all αᵢ = 𝒪_X the stability needs its own
  argument. A direct sketch is in the docstring of `ExtensionStable`; it uses
  stability of E, NS = ℤH, c₁(E) = c₁(H) and Ext¹(𝒪_Z, 𝒪_X) = 0 for
  0-dimensional Z.
- Slips: the proof of 3.11 cites "3.11"; Cor 2.2 lacks a minus sign
  (`sq_sub_one_eq`); in 3.11 "se si avesse c₁(ker ψ)" is missing "= 0".

Not in any of the libraries used (see the [README](../README.md#dependencies)): μ_H-stability, Bogomolov, c₂/ch₂ of bundles, the
Fourier–Mukai transform of an abelian variety, semi-homogeneous bundles, W^r_d,
the Petri map.
