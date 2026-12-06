/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Rank.IncidenceRank
import AbelianPetri.Spectral.Normalise

/-!
# The incidence at `l = ∞`, and the eigenvalues over one point, in every rank

Item W1c of the plan for the case `k = 2` in every rank. Setting of `Rank/IncidenceRank.lean`:
`X` an abelian surface over `ℂ` with `NS(X) = ℤ[L]`, `h⁰(L) = n ≥ 2`, `C = C_t ∈ |L|` smooth,
`A = 𝒪_C(D)` base-point-free with `h⁰(A)` **arbitrary** (`= r + 1`), `E = E_{C,A}` (`lmE`),
`Q = i_*(A^∨ ⊗ K_C)`, the canonical sequence `0 → 𝒪_X^m → E → Q → 0` with quotient `q`, a
second homomorphism `φ ∉ ℂ q`, `P_a = t_a^* L ⊗ L⁻¹` (`fibreBundle`), and the incidence
`Z = {(a, l) : Hom(P_a, ker(φ - l q)) ≠ 0}` (`InZ L φ q`). Its chart at `l = ∞` is the incidence
of the swapped pencil, `Z^∞ = {(a, u) : Hom(P_a, ker(q - u φ)) ≠ 0}` (`InZ L q φ`).

## Proved here (no hypothesis `h⁰(A) = 2`)

* `eq_h0_of_shortExact`: in `0 → 𝒪_X^m → E → Q → 0`, `m = h⁰(A)` (ranks; the pencil case is
  `Spectral.NoSections.eq_two_of_shortExact`).
* **D4 in rank `r`** `exists_hom_kernel_q_ne_zero_iff_rank`: `Hom(P_a, ker q) ≠ 0 ↔ φ_L(a) = 0`.
  `⇒` as for pencils (`q_*` is injective on `Hom(P_a, E)` off `K(L)`); `⇐` because
  `ker q ≅ 𝒪_X^m` with `m = h⁰(A) ≥ 1`. The pencil proof went through `h⁰(E) = 2` and the
  infinitude of the dual curve; neither is used.
* **The chart at infinity.** `isClosed_inZInfty`: `Z^∞` is closed (`isClosed_inZ` for the pair
  `(q, φ)`, which is again a pencil with `q ∉ ℂ φ`); `inZInfty_iff_inZ_inv`: for `u ≠ 0`,
  `(a, u) ∈ Z^∞ ↔ (a, u⁻¹) ∈ Z`; `inZInfty_zero_iff`: `(a, 0) ∈ Z^∞ ↔ a ∈ K(L)`;
  `exists_closeds_inZ_inZInfty`: the two charts as `Closeds (fam X)` with these relations
  (the clause `infty` of the plan's `IsGonal`, for the whole incidence).
* **No vertical line off `K(L)`.** `finite_eigen_of_phi_ne_zero`: for `φ_L(a) ≠ 0` the set
  `{l | (a, l) ∈ Z}` is finite. It is contained in the eigenvalues of `q_*⁻¹ φ_*` on the finite
  dimensional `Hom(P_a, E)` (`KernelsEigen.bijective_rightComp_of_picZero`). Hence
  `mem_kernelSet_of_vertical` (`{a} × 𝔸¹ ⊆ Z ⇒ a ∈ K(L)`) and its form for a closed set,
  `mem_kernelSet_of_ptIn_vertical`.
* **Two eigenvalues give a second homomorphism.** `two_le_finrank_hom_of_inZ_ne`: if
  `φ_L(a) ≠ 0` and `(a, l), (a, l') ∈ Z` with `l ≠ l'`, then `dim Hom(P_a, E) ≥ 2`
  (eigenvectors for distinct eigenvalues are independent).
* **`birational`, given `A₂` finite.** `finite_twoEigen_classes_of_A2`: if the set `A₂` of
  points `a ∉ K(L)` with `dim Hom(P_a, E) ≥ 2` is contained in a finite set (the conclusion of
  `Spectral.Theta.exists_A2_finite_lmE`), then only finitely many classes `c` lie in two fibres
  `φ_L(Z_l)`, `φ_L(Z_{l'})`, `l ≠ l'`; also for any `Z₀ ⊆ Z` given on `ℂ`-points (a component).

## NOT proved here

* **`A₂` finite in rank `r`.** `Theta/A2Finite.exists_A2_finite_lmE` needs a section
  `u : P → 𝒯` of rank `0`, `deg_H 𝒯 ≤ 2n²`, with infinite `K(L)`-stable support of its image.
  For pencils that section comes from the normal forms `End(𝒦) = ℂ[l]⟨1, Y⟩`
  (`Spectral.NormaliseG1InputsA2.exists_A2_finite_pencil`, through `PencilEnd`), which are
  rank-`2` only. So `birational` for a component in rank `r` is proved here only from `A₂`
  finite, which stays a hypothesis. The numbers of `𝒯` in rank `r` are in `Rank/ThetaRank.lean`.
* That `K(L) × 𝔸¹ ⊄ Z`: in rank `r ≥ 2` it can fail on paper (a section of `𝒪^m ⊂ E` killed by
  `φ`, i.e. `ρ < m`), so only `{a} × 𝔸¹ ⊆ Z ⇒ a ∈ K(L)` is stated.
* Anything about components of `Z`, closures of `Z ∖ K(L) × 𝔸¹`, or `Z^∞` near `u = 0`
  beyond its fibre at `u = 0`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Stacks.Zeta
open scoped CategoryTheory.MonObj

namespace AbelianPetri.Rank

open Stacks.AlgebraicGeometry.ReflexiveModules KLVanish DegDiv ExceptionalCurveContraction
  PencilIncidenceFibres DegreeGMinusOne

attribute [local instance] AlgebraicGeometry.modulesLinear

/-- In a pencil with `q ≠ 0` and `φ ∉ ℂ q`, also `φ ≠ 0` and `q ∉ ℂ φ`: the swapped pencil
`(q, φ)` satisfies the same hypotheses. -/
theorem swap_not_mem_span {V : Type*} [AddCommGroup V] [Module ℂ V] {φ q : V} (hq : q ≠ 0)
    (hφ : ∀ c : ℂ, φ ≠ c • q) : φ ≠ 0 ∧ ∀ c : ℂ, q ≠ c • φ := by
  refine ⟨fun h => hφ 0 (by rw [h, zero_smul]), fun c h => ?_⟩
  by_cases hc : c = 0
  · exact hq (by rw [h, hc, zero_smul])
  · exact hφ c⁻¹ (by rw [h, smul_smul, inv_mul_cancel₀ hc, one_smul])

/-- `P ≅ U ↪ ∐_{Fin (k+1)} U` (the first summand) is not zero when `U` is not zero. -/
theorem comp_sigma_ι_ne_zero {C : Type*} [Category C] [HasZeroMorphisms C] {P U : C} {k : ℕ}
    [HasCoproduct (fun _ : Fin (k + 1) => U)] (e : P ≅ U) (hU : ¬ IsZero U) :
    e.hom ≫ Sigma.ι (fun _ : Fin (k + 1) => U) 0 ≠ 0 := by
  classical
  intro h
  refine hU ((IsZero.iff_id_eq_zero _).2 ?_)
  have h1 : 𝟙 U = e.inv ≫ (e.hom ≫ Sigma.ι (fun _ : Fin (k + 1) => U) 0) ≫
      Sigma.desc (fun i : Fin (k + 1) => if i = 0 then 𝟙 U else 0) := by
    simp
  rw [h1, h]
  simp

section Eigen

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- **The eigenvalues over a point off `K(L)` are finitely many.** For an exact
`0 → 𝒪_X^m → E → Q → 0` with `E` coherent, any `φ : E → Q` and `φ_L(a) ≠ 0`, the `l` with
`Hom(P_a, ker(φ - l q)) ≠ 0` are eigenvalues of `q_*⁻¹ φ_*` on `Hom(P_a, E)`. -/
theorem finite_eigen_of_phi_ne_zero (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    {E Q : X.left.Modules} (hE : E.IsCoherent) {m : ℕ} (j : trivialSheaf X.left m ⟶ E)
    (q : E ⟶ Q) (w : j ≫ q = 0) (hS : (ShortComplex.mk j q w).ShortExact) (φ : E ⟶ Q)
    {a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X} (ha : KL.phi X L a ≠ 0) :
    {l : ℂ | InZ L φ q a l}.Finite := by
  have : IsProper X.hom := inferInstance
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have := isInvertibleModule_fibreBundle L a
  have hP : (fibreBundle L a).IsCoherent :=
    Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible X.left _
  have : FiniteDimensional ℂ (fibreBundle L a ⟶ E) :=
    Deformation.Examples.finiteDimensional_hom_of_isCoherent_of_isProper X _ E hP hE
  let A : (fibreBundle L a ⟶ E) ≃ₗ[ℂ] (fibreBundle L a ⟶ Q) :=
    LinearEquiv.ofBijective (Linear.rightComp ℂ (fibreBundle L a) q)
      (KernelsEigen.bijective_rightComp_of_picZero hdim hamp hNS (fibreBundle L a)
        (by rw [cls_fibreBundle]; exact phi_mem_picZero L a) (by rw [cls_fibreBundle]; exact ha)
        j q w hS)
  let T : Module.End ℂ (fibreBundle L a ⟶ E) :=
    A.symm.toLinearMap ∘ₗ Linear.rightComp ℂ (fibreBundle L a) φ
  refine (Module.End.finite_hasEigenvalue T).subset fun l hl => ?_
  obtain ⟨u, hu⟩ := hl
  have hv : u ≫ kernel.ι (φ - l • q) ≠ 0 := fun h => hu ((cancel_mono _).1 (h.trans zero_comp.symm))
  have h1 : (u ≫ kernel.ι (φ - l • q)) ≫ φ = l • ((u ≫ kernel.ι (φ - l • q)) ≫ q) := by
    have h := kernel.condition (φ - l • q)
    rw [Preadditive.comp_sub, Linear.comp_smul, sub_eq_zero] at h
    rw [Category.assoc, Category.assoc, h, Linear.comp_smul]
  have hT : T (u ≫ kernel.ι (φ - l • q)) = l • (u ≫ kernel.ι (φ - l • q)) := by
    change A.symm ((u ≫ kernel.ι (φ - l • q)) ≫ φ) = _
    rw [h1]
    change A.symm (l • A (u ≫ kernel.ι (φ - l • q))) = _
    rw [map_smul, LinearEquiv.symm_apply_apply]
  exact Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.2 hT, hv⟩

/-- **Two eigenvalues over a point off `K(L)` give `dim Hom(P_a, E) ≥ 2`.** -/
theorem two_le_finrank_hom_of_inZ_ne (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    {E Q : X.left.Modules} (hE : E.IsCoherent) {m : ℕ} (j : trivialSheaf X.left m ⟶ E)
    (q : E ⟶ Q) (w : j ≫ q = 0) (hS : (ShortComplex.mk j q w).ShortExact) (φ : E ⟶ Q)
    {a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X} (ha : KL.phi X L a ≠ 0) {l l' : ℂ} (hl : InZ L φ q a l)
    (hl' : InZ L φ q a l') (hne : l ≠ l') :
    2 ≤ Module.finrank ℂ (fibreBundle L a ⟶ E) := by
  have : IsProper X.hom := inferInstance
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have := isInvertibleModule_fibreBundle L a
  have hP : (fibreBundle L a).IsCoherent :=
    Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible X.left _
  have : FiniteDimensional ℂ (fibreBundle L a ⟶ E) :=
    Deformation.Examples.finiteDimensional_hom_of_isCoherent_of_isProper X _ E hP hE
  let A : (fibreBundle L a ⟶ E) ≃ₗ[ℂ] (fibreBundle L a ⟶ Q) :=
    LinearEquiv.ofBijective (Linear.rightComp ℂ (fibreBundle L a) q)
      (KernelsEigen.bijective_rightComp_of_picZero hdim hamp hNS (fibreBundle L a)
        (by rw [cls_fibreBundle]; exact phi_mem_picZero L a) (by rw [cls_fibreBundle]; exact ha)
        j q w hS)
  let T : Module.End ℂ (fibreBundle L a ⟶ E) :=
    A.symm.toLinearMap ∘ₗ Linear.rightComp ℂ (fibreBundle L a) φ
  have key : ∀ ν : ℂ, InZ L φ q a ν → ∃ v, T.HasEigenvector ν v := by
    rintro ν ⟨u, hu⟩
    have hv : u ≫ kernel.ι (φ - ν • q) ≠ 0 :=
      fun h => hu ((cancel_mono _).1 (h.trans zero_comp.symm))
    have h1 : (u ≫ kernel.ι (φ - ν • q)) ≫ φ = ν • ((u ≫ kernel.ι (φ - ν • q)) ≫ q) := by
      have h := kernel.condition (φ - ν • q)
      rw [Preadditive.comp_sub, Linear.comp_smul, sub_eq_zero] at h
      rw [Category.assoc, Category.assoc, h, Linear.comp_smul]
    have hT : T (u ≫ kernel.ι (φ - ν • q)) = ν • (u ≫ kernel.ι (φ - ν • q)) := by
      change A.symm ((u ≫ kernel.ι (φ - ν • q)) ≫ φ) = _
      rw [h1]
      change A.symm (ν • A (u ≫ kernel.ι (φ - ν • q))) = _
      rw [map_smul, LinearEquiv.symm_apply_apply]
    exact ⟨_, Module.End.mem_eigenspace_iff.2 hT, hv⟩
  obtain ⟨v, hv⟩ := key l hl
  obtain ⟨v', hv'⟩ := key l' hl'
  have hli := T.eigenvectors_linearIndependent' ![l, l'] (by
      intro i k hik
      fin_cases i <;> fin_cases k <;> simp_all [eq_comm]) ![v, v'] (by
      intro i
      fin_cases i
      · exact hv
      · exact hv')
  simpa using hli.fintype_card_le_finrank

end Eigen

section LM

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- **`m = h⁰(A)`** in a sequence `0 → 𝒪_X^m → E → Q → 0`, any `h⁰(A)`: `E` has the quotient
`φ : E → Q` whose kernel has rank `h⁰(A)` (`KernelsChiZero.pencil_kernel`), and ranks are
additive (`Spectral.NoSections.eq_two_of_shortExact` without `h⁰(A) = 2`). -/
theorem eq_h0_of_shortExact (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    {m : ℕ} (j : trivialSheaf X.left m ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact) (hq : q ≠ 0)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hφ : ∀ c : ℂ, φ ≠ c • q) :
    m = h0 (curveOf X L t) D := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hE := KernelsEigen.isCoherent_lmE hdim hamp n hn hh0 hNS t D s hD hs
  have hQ : (pushedLineBundle L t (K - D)).IsCoherent := pushedCoherent X L t (K - D)
  have hO := trivialSheaf_isCoherent X.left m
  obtain ⟨hepi, -, hrk, -, -⟩ := KernelsChiZero.pencil_kernel hdim hamp n hn hh0 hNS t D K hKc s
    hD hs q φ hq hφ 1 0 (Or.inl one_ne_zero)
  have hK : (kernel ((1 : ℂ) • φ + (0 : ℂ) • q)).IsCoherent :=
    @SheafOfModules.kernel_isCoherent _ _ _ _ _ hE hQ _
  have hS' : (ShortComplex.mk (kernel.ι ((1 : ℂ) • φ + (0 : ℂ) • q)) _
      (kernel.condition _)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel _) inferInstance hepi
  have h1 := rankAdditive X _ hS hO hE hQ
  have h3 := rankAdditive X _ hS' hK hE hQ
  have h4 : rk X (lmE _ s) = m + rk X (pushedLineBundle L t (K - D)) :=
    h1.trans (by rw [rk_trivialSheaf])
  have h5 : rk X (lmE _ s) = h0 (curveOf X L t) D + rk X (pushedLineBundle L t (K - D)) :=
    h3.trans (congrArg (· + rk X (pushedLineBundle L t (K - D))) hrk)
  omega

/-- **D4 in rank `r`: `Hom(P_a, ker q) ≠ 0` iff `a ∈ K(L)`**, for `h⁰(A) ≥ 1` (any rank). Off
`K(L)`, `q_*` is injective on `Hom(P_a, E)`; over `K(L)`, `P_a ≅ 𝒪_X` and `ker q ≅ 𝒪_X^m` with
`m = h⁰(A) ≥ 1` (`eq_h0_of_shortExact`). -/
theorem exists_hom_kernel_q_ne_zero_iff_rank (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    (hpos : 0 < h0 (curveOf X L t) D)
    {m : ℕ} (j : trivialSheaf X.left m ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact) (hq : q ≠ 0)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hφ : ∀ c : ℂ, φ ≠ c • q)
    (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    (∃ u : fibreBundle L a ⟶ kernel q, u ≠ 0) ↔ KL.phi X L a = 0 := by
  have := isInvertibleModule_fibreBundle L a
  constructor
  · rintro ⟨u, hu⟩
    by_contra ha
    have hinj := (KernelsEigen.bijective_rightComp_of_picZero hdim hamp hNS (fibreBundle L a)
      (by rw [cls_fibreBundle]; exact phi_mem_picZero L a) (by rw [cls_fibreBundle]; exact ha)
      j q w hS).1
    have h0 : u ≫ kernel.ι q = 0 := hinj (by
      change (u ≫ kernel.ι q) ≫ q = (0 : fibreBundle L a ⟶ _) ≫ q
      rw [Category.assoc, kernel.condition, comp_zero, zero_comp])
    exact hu ((cancel_mono (kernel.ι q)).1 (h0.trans zero_comp.symm))
  · intro ha
    have hm := eq_h0_of_shortExact hdim hamp n hn hh0 hNS t D K hKc s hD hs j q w hS hq φ hφ
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    obtain ⟨e⟩ := KernelsDet.nonempty_iso_of_cls_eq (A := fibreBundle L a)
      (B := SheafOfModules.unit X.left.ringCatSheaf)
      (by rw [cls_fibreBundle, ha, KernelsDet.cls_unit])
    have := hS.mono_f
    let u₀ : fibreBundle L a ⟶ trivialSheaf X.left (k + 1) :=
      e.hom ≫ Sigma.ι (fun _ : Fin (k + 1) => structureModule X.left) 0
    have hu₀ : u₀ ≠ 0 := comp_sigma_ι_ne_zero e (ExtSplit.not_isZero_structureModule X)
    have hw : (u₀ ≫ j) ≫ q = 0 := by rw [Category.assoc, w, comp_zero]
    refine ⟨kernel.lift q (u₀ ≫ j) hw, fun h0 => hu₀ ?_⟩
    have h1 := kernel.lift_ι q (u₀ ≫ j) hw
    rw [h0, zero_comp] at h1
    exact (cancel_mono j).1 (h1.symm.trans zero_comp.symm)

/-- **The chart at infinity is closed**: `Z^∞ = {(a, u) : Hom(P_a, ker(q - u φ)) ≠ 0}` is closed
in `X × 𝔸¹` (`isClosed_inZ` for the swapped pencil `(q, φ)`; any `h⁰(A)`). -/
theorem isClosed_inZInfty (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    (q φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hq : q ≠ 0)
    (hφ : ∀ c : ℂ, φ ≠ c • q) :
    ∃ Zinf : Set (PencilFamily.fam X), IsClosed Zinf ∧
      ∀ (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (u : ℂ), PtIn X Zinf a u ↔ InZ L q φ a u := by
  obtain ⟨hφ0, hqφ⟩ := swap_not_mem_span hq hφ
  exact isClosed_inZ hdim hamp n hn hh0 hNS t D K hKc s hD hs φ q hφ0 hqφ

omit [IsAbelianVariety ℂ X] in
/-- **The two charts agree on `𝔾_m`**: for `u ≠ 0`, `(a, u) ∈ Z^∞ ↔ (a, u⁻¹) ∈ Z`
(`ker(q - u φ) = ker(φ - u⁻¹ q)`, `Spectral.Normalise.inZ_swap_iff`). -/
theorem inZInfty_iff_inZ_inv {E Q : X.left.Modules} (φ q : E ⟶ Q)
    (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) {u : ℂ} (hu : u ≠ 0) :
    InZ L q φ a u ↔ InZ L φ q a u⁻¹ :=
  Spectral.Normalise.inZ_swap_iff φ q a hu

/-- **The fibre of `Z^∞` at `u = 0` (`l = ∞`) is `K(L)`** (D4 in rank `r`). -/
theorem inZInfty_zero_iff (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    (hpos : 0 < h0 (curveOf X L t) D)
    {m : ℕ} (j : trivialSheaf X.left m ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact) (hq : q ≠ 0)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hφ : ∀ c : ℂ, φ ≠ c • q)
    (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    InZ L q φ a 0 ↔ a ∈ KL.kernelSet X L :=
  (Spectral.Normalise.exists_ne_zero_iff_of_iso
      (kernelIsoOfEq (by rw [zero_smul, sub_zero]))).trans
    ((exists_hom_kernel_q_ne_zero_iff_rank hdim hamp n hn hh0 hNS t D K hKc s hD hs hpos j q w
      hS hq φ hφ a).trans (KL.mem_kernelSet_iff X L a).symm)

/-- **The incidence and its chart at infinity, as closed sets**: closed `Z, Z^∞ ⊂ X × 𝔸¹` with
`Z = {Hom(P_a, ker(φ - l q)) ≠ 0}`, `Z^∞ = {Hom(P_a, ker(q - u φ)) ≠ 0}`, which agree under
`u = l⁻¹` on `𝔾_m`, and whose fibre at `u = 0` is `K(L)` (the clause `infty` of the plan's
`IsGonal`, for the whole incidence). Any `h⁰(A) ≥ 1`. -/
theorem exists_closeds_inZ_inZInfty (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    (hpos : 0 < h0 (curveOf X L t) D)
    {m : ℕ} (j : trivialSheaf X.left m ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact) (hq : q ≠ 0)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hφ : ∀ c : ℂ, φ ≠ c • q) :
    ∃ Z Zinf : TopologicalSpace.Closeds (PencilFamily.fam X),
      (∀ a l, PtIn X Z a l ↔ InZ L φ q a l) ∧ (∀ a u, PtIn X Zinf a u ↔ InZ L q φ a u) ∧
      (∀ a (u : ℂ), u ≠ 0 → (PtIn X Zinf a u ↔ PtIn X Z a u⁻¹)) ∧
      ∀ a, PtIn X Zinf a 0 ↔ a ∈ KL.kernelSet X L := by
  obtain ⟨Z, hZ, hmem⟩ := isClosed_inZ hdim hamp n hn hh0 hNS t D K hKc s hD hs q φ hq hφ
  obtain ⟨Zi, hZi, hmemi⟩ := isClosed_inZInfty hdim hamp n hn hh0 hNS t D K hKc s hD hs q φ hq hφ
  refine ⟨⟨Z, hZ⟩, ⟨Zi, hZi⟩, hmem, hmemi, fun a u hu => ?_, fun a => ?_⟩
  · exact (hmemi a u).trans ((inZInfty_iff_inZ_inv φ q a hu).trans (hmem a u⁻¹).symm)
  · exact (hmemi a 0).trans (inZInfty_zero_iff hdim hamp n hn hh0 hNS t D K hKc s hD hs hpos j q
      w hS hq φ hφ a)

/-- **No vertical line off `K(L)`**: if `(a, l) ∈ Z` for every `l`, then `a ∈ K(L)` (any
`h⁰(A)`; `finite_eigen_of_phi_ne_zero`). -/
theorem mem_kernelSet_of_vertical (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    {m : ℕ} (j : trivialSheaf X.left m ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact) (φ : lmE _ s ⟶ pushedLineBundle L t (K - D))
    {a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X} (h : ∀ l : ℂ, InZ L φ q a l) :
    a ∈ KL.kernelSet X L := by
  by_contra ha
  have ha' : KL.phi X L a ≠ 0 := fun h0 => ha ((KL.mem_kernelSet_iff X L a).2 h0)
  have hE := KernelsEigen.isCoherent_lmE hdim hamp n hn hh0 hNS t D s hD hs
  have hfin := finite_eigen_of_phi_ne_zero hdim hamp hNS hE j q w hS φ ha'
  have huniv : {l : ℂ | InZ L φ q a l} = Set.univ := Set.eq_univ_of_forall h
  rw [huniv] at hfin
  exact Set.infinite_univ hfin

/-- `mem_kernelSet_of_vertical` for a set given on `ℂ`-points as the incidence:
`{a} × 𝔸¹ ⊆ Z ⇒ a ∈ K(L)`. -/
theorem mem_kernelSet_of_ptIn_vertical (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    {m : ℕ} (j : trivialSheaf X.left m ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact) (φ : lmE _ s ⟶ pushedLineBundle L t (K - D))
    (Z : Set (PencilFamily.fam X)) (hZ : ∀ a l, PtIn X Z a l → InZ L φ q a l)
    {a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X} (h : ∀ l : ℂ, PtIn X Z a l) :
    a ∈ KL.kernelSet X L :=
  mem_kernelSet_of_vertical hdim hamp n hn hh0 hNS t D K s hD hs j q w hS φ fun l => hZ a l (h l)

/-- **`birational`, from `A₂` finite.** If every `a ∉ K(L)` with `dim Hom(P_a, E) ≥ 2` lies in a
finite set `A₂` (the conclusion of `Spectral.Theta.exists_A2_finite_lmE`), then for any
`Z₀ ⊆ Z` (on `ℂ`-points) only finitely many classes lie in two fibres `φ_L(Z₀,l)`,
`φ_L(Z₀,l')` with `l ≠ l'`: such a class is `0` or `φ_L(a)` with `a ∈ A₂`
(`two_le_finrank_hom_of_inZ_ne`). -/
theorem finite_twoEigen_classes_of_A2 (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    {m : ℕ} (j : trivialSheaf X.left m ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact) (φ : lmE _ s ⟶ pushedLineBundle L t (K - D))
    (hA2 : ∃ A₂ : Set (𝟙_ (Over (Spec (.of ℂ))) ⟶ X), A₂.Finite ∧
      ∀ a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X, KL.phi X L a ≠ 0 →
        2 ≤ Module.finrank ℂ (fibreBundle L a ⟶ lmE _ s) → a ∈ A₂)
    (Z₀ : Set (PencilFamily.fam X)) (hZ₀ : ∀ a l, PtIn X Z₀ a l → InZ L φ q a l) :
    {c : Stacks.Picard.ofScheme X.left | ∃ l l' : ℂ, l ≠ l' ∧
      c ∈ KL.phi X L '' {a | PtIn X Z₀ a l} ∧ c ∈ KL.phi X L '' {a | PtIn X Z₀ a l'}}.Finite := by
  obtain ⟨A₂, hfin, hA⟩ := hA2
  have hE := KernelsEigen.isCoherent_lmE hdim hamp n hn hh0 hNS t D s hD hs
  refine ((hfin.image (KL.phi X L)).insert 0).subset ?_
  rintro c ⟨l, l', hne, ⟨a, ha, rfl⟩, ⟨a', ha', hc⟩⟩
  by_cases h0 : KL.phi X L a = 0
  · exact Or.inl h0
  · refine Or.inr ⟨a, hA a h0 ?_, rfl⟩
    have hl : InZ L φ q a l := hZ₀ a l ha
    have hl' : InZ L φ q a l' := inZ_of_phi_eq L φ q hc.symm (hZ₀ a' l' ha')
    exact two_le_finrank_hom_of_inZ_ne hdim hamp hNS hE j q w hS φ h0 hl hl' hne

end LM

end AbelianPetri.Rank
