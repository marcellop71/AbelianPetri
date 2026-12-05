/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.KernelsSymmetry

/-!
# Line bundles of `Pic⁰` in the kernels, in higher rank

Part of the extension of the second proof (`paper/degree-g-1.pdf`, section on higher rank by
kernels) from pencils (`h⁰(A) = 2`) to `h⁰(A) = r + 1`. It generalizes the pointwise statements of
`KernelsPicZero.lean`, `KernelsDet.lean` and `KernelsSymmetry.lean` from two line bundles of
`Pic⁰(X)` to `k + 1` of them. Notation: `F` torsion free, μ_H-semistable, with `c₁(F) · H = 0`;
`P₀, …, P_k ∈ Pic⁰(X)`; `E = E_{C,A}`, `Q = i_* B`, `ψ : E → Q` nonzero.

Direct sums are iterated binary biproducts: `dsum k P = P 0 ⊕ ⋯ ⊕ P k` (`dsum (k + 1) P =
dsum k (P ∘ castSucc) ⊞ P (last)`), with `dsumDesc k P u = (u₀, …, u_k) : dsum k P → F`.

## Proved here

* (H1) `mono_dsumDesc`: if the `[Pᵢ]` are pairwise different and `uᵢ : Pᵢ → F` are nonzero,
  `(u₀, …, u_k)` is injective. Induction on `k`, step `mono_biprod_desc_of_vanish`: if
  `G ⊕ P_k → F` (with `G ↪ F`) had a kernel, its image `I` would have the rank of `G` and
  `c₁(I) · H ≤ 0` (`degH_le_zero_of_mono`), so `I / G` is supported at points and `P_k ↪ I / G`
  (`mono_comp_cokernel_of_vanish`, Hartogs against the summands: `eq_zero_of_dsum`).
* (H2) `card_le_rank`: then `k + 1 ≤ rk F`.
* (H3) `isIso_dsumDesc`: if `k + 1 = rk F` and `χ(F) = 0`, `(u₀, …, u_k)` is an isomorphism;
  `exists_cls_eq_of_hom_ne_zero`: every further `P' ∈ Pic⁰(X)` mapping nontrivially to `F` has
  the class of some `Pᵢ` (`hom_dsum_eq_zero`).
* (H4) `sum_cls_eq_zero`: if `F ≅ P₀ ⊕ ⋯ ⊕ P_k` and `⋀^{k+1} F ≅ 𝒪_X`, then `∑ [Pᵢ] = 0`
  (`cls_exteriorPower_of_iso_dsum`: `[det (P₀ ⊕ ⋯ ⊕ P_k)] = ∑ [Pᵢ]`, Stacks 0B38).
* (H5) `exists_section_of_iso_dsum`: an extension `0 → P → S₂ → Q₀ ⊕ ⋯ ⊕ Q_k → 0` with
  `P, Qᵢ ∈ Pic⁰(X)` and `[Qᵢ] ≠ [P]` splits (`exists_lift_of_cls_ne`: `Ext¹(Qᵢ, P) = 0`).
* (H6) For `ker ψ` (rank `h⁰(A)`, semistable, `c₁ · H = 0`, `χ = 0`:
  `KernelsChiZero.kernel_invariants`): `mono_dsumDesc_kernel` (at most `h⁰(A)` classes),
  `isIso_dsumDesc_kernel` (`h⁰(A)` classes give `ker ψ ≅ P₀ ⊕ ⋯ ⊕ P_k` and exhaust the classes
  mapping to it), `sum_cls_eq_zero_kernel` (then `∑ [Pᵢ] = 0`, if `ker ψ` is finite locally free).

## Not proved here

* (Since proved, in `KernelsLocallyFree.lean`: `sum_cls_eq_zero_kernel'`.)
* That `ker ψ` is finite locally free for `h⁰(A) > 2` (an elementary modification of a locally
  free sheaf along the curve): `sum_cls_eq_zero_kernel` keeps it as a hypothesis, as
  `KernelsDet.nonempty_det_kernel_iso_unit` does.
* The higher-rank analogue of `KernelsDet.exists_shortExact_picZero` (a kernel containing some
  `P ∈ Pic⁰` is filtered by line bundles of `Pic⁰`) and of the eigenvalue argument; (H5) is
  stated for a quotient that is already a direct sum.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Zeta

namespace AbelianPetri
namespace KernelsHigherRank

open Stacks.AlgebraicGeometry.ReflexiveModules KLVanish DegDiv ExceptionalCurveContraction

section Sum

variable {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]

/-- `P 0 ⊕ ⋯ ⊕ P k`, as an iterated binary biproduct: `dsum 0 P = P 0` and
`dsum (k + 1) P = dsum k (P ∘ castSucc) ⊕ P (last (k + 1))`. -/
noncomputable def dsum : (k : ℕ) → (Fin (k + 1) → C) → C
  | 0, P => P 0
  | k + 1, P => dsum k (fun i => P i.castSucc) ⊞ P (Fin.last (k + 1))

/-- The map `(u₀, …, u_k) : P 0 ⊕ ⋯ ⊕ P k → F`. -/
noncomputable def dsumDesc : (k : ℕ) → (P : Fin (k + 1) → C) → {F : C} → (∀ i, P i ⟶ F) →
    (dsum k P ⟶ F)
  | 0, _, _, u => u 0
  | k + 1, _, _, u => biprod.desc (dsumDesc k _ fun i => u i.castSucc) (u (Fin.last (k + 1)))

end Sum

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

/-- `P 0 ⊕ ⋯ ⊕ P k` for `P i ∈ Pic⁰(X)`: coherent, torsion free, of rank `k + 1`, with `c₁ · H = 0`
and `χ = 0` (`KernelsPicZero.biprod_invariants` for `k + 1` summands). -/
theorem dsum_invariants (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) (k : ℕ) :
    ∀ (P : Fin (k + 1) → X.left.Modules) [∀ i, Stacks.Ample.IsInvertibleModule X.left (P i)],
      (∀ i, cls (P i) ∈ Faltings.picZero ℂ X) →
      (dsum k P).IsCoherent ∧ IsTorsionFree (dsum k P) ∧ rk X (dsum k P) = k + 1 ∧
        degH X L (dsum k P) = 0 ∧ chi X (dsum k P) = 0 := by
  have : IsProper X.hom := inferInstance
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsIntegral X.left := inferInstance
  induction k with
  | zero =>
    intro P _ hp
    obtain ⟨hc, htf, hr⟩ := KernelsPicZero.invertible_basics (X := X) (P 0)
    exact ⟨hc, htf, hr, KernelsPicZero.degH_picZero hdim hamp hNS (P 0) (hp 0),
      KLVanish.chi_picZero hdim L hamp (P 0) (hp 0)⟩
  | succ k ih =>
    intro P _ hp
    obtain ⟨hc₁, htf₁, hr₁, hd₁, hχ₁⟩ := ih (fun i => P i.castSucc) (fun i => hp _)
    obtain ⟨hc₂, htf₂, hr₂⟩ := KernelsPicZero.invertible_basics (X := X) (P (Fin.last (k + 1)))
    have hS0 := (ShortComplex.Splitting.ofHasBinaryBiproduct (dsum k fun i => P i.castSucc)
      (P (Fin.last (k + 1)))).shortExact
    have hBc := ExtMin.isCoherent_of_shortExact hS0 hc₁ hc₂
    have hBr := rankAdditive X _ hS0 hc₁ hBc hc₂
    have hBd := degH_add_of_shortExact L hS0 hc₁ hBc hc₂ hBr
    have hBχ := chi_add_of_shortExact hS0 hc₁ hBc hc₂
    change rk X (dsum (k + 1) P) = rk X (dsum k fun i => P i.castSucc) +
      rk X (P (Fin.last (k + 1))) at hBr
    change degH X L (dsum (k + 1) P) = degH X L (dsum k fun i => P i.castSucc) +
      degH X L (P (Fin.last (k + 1))) at hBd
    change chi X (dsum (k + 1) P) = chi X (dsum k fun i => P i.castSucc) +
      chi X (P (Fin.last (k + 1))) at hBχ
    refine ⟨hBc, ExtMin.isTorsionFree_of_shortExact hS0 htf₁ htf₂, by omega, ?_, ?_⟩
    · rw [hBd, hd₁, KernelsPicZero.degH_picZero hdim hamp hNS _ (hp _), add_zero]
    · rw [hBχ, hχ₁, KLVanish.chi_picZero hdim L hamp _ (hp _), add_zero]


/-- **A subsheaf of a semistable sheaf of degree `0` has `c₁ · H ≤ 0`**: by semistability if its
rank is smaller, and because the quotient is torsion (`torsionDegreeNonneg`) if it is not. -/
theorem degH_le_zero_of_mono (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) {F : X.left.Modules} (hF : IsMuSemistable X L F)
    (hdeg : degH X L F = 0) {I : X.left.Modules} (ι : I ⟶ F) [Mono ι] (hIc : I.IsCoherent)
    (hpos : 0 < rk X I) : degH X L I ≤ 0 := by
  have : IsProper X.hom := inferInstance
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsIntegral X.left := inferInstance
  obtain ⟨hFc, -, -, hss⟩ := hF
  have hS : (ShortComplex.mk ι (cokernel.π ι) (cokernel.condition _)).ShortExact :=
    { exact := ShortComplex.exact_cokernel ι }
  have hCc : (cokernel ι).IsCoherent := @SheafOfModules.cokernel_isCoherent _ _ _ _ _ hIc hFc ι
  have hr := rankAdditive X _ hS hIc hFc hCc
  have hd := degH_add_of_shortExact L hS hIc hFc hCc hr
  change rk X F = rk X I + rk X (cokernel ι) at hr
  change degH X L F = degH X L I + degH X L (cokernel ι) at hd
  by_cases h0 : rk X (cokernel ι) = 0
  · have := torsionDegreeNonneg L hdim hamp _ hCc h0
    omega
  · have hslope := hss I ι ⟨inferInstance, hIc, hpos, by omega⟩
    unfold slope at hslope
    rw [hdeg] at hslope
    have hq : (0 : ℚ) < rk X I := by exact_mod_cast hpos
    have h1 : (degH X L I : ℚ) / rk X I ≤ 0 := by simpa using hslope
    have h2 := (div_le_iff₀ hq).1 h1
    rw [zero_mul] at h2
    exact_mod_cast h2

/-- **Maps into `Pic⁰` from a subsheaf of `P'` of codimension `2` vanish.** Let `j : J ↪ P'` with
cokernel supported in codimension `≥ 2`, and `P', P₀, …, P_k ∈ Pic⁰(X)` with `[P'] ≠ [Pᵢ]` for
all `i`. Then every `J → P₀ ⊕ ⋯ ⊕ P_k` is zero: each component extends to `P' → Pᵢ`
(`KernelsPicZero.exists_extend_invertible`), which is `0` (`hom_eq_zero_of_cls_ne`). -/
theorem eq_zero_of_dsum (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (P' : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P']
    (hp' : cls P' ∈ Faltings.picZero ℂ X) {J : X.left.Modules} (j : J ⟶ P') [Mono j]
    (h2 : ∀ x ∈ SheafOfModules.supp (cokernel j),
      (2 : WithBot ℕ∞) ≤ ringKrullDim (X.left.presheaf.stalk x)) (k : ℕ) :
    ∀ (P : Fin (k + 1) → X.left.Modules) [∀ i, Stacks.Ample.IsInvertibleModule X.left (P i)],
      (∀ i, cls (P i) ∈ Faltings.picZero ℂ X) → (∀ i, cls P' ≠ cls (P i)) →
      ∀ w : J ⟶ dsum k P, w = 0 := by
  have : IsProper X.hom := inferInstance
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : Smooth X.hom := smooth_hom X
  have : IsNormal X.left := isNormal_of_smooth_over_field X.hom
  have hc' := (KernelsPicZero.invertible_basics (X := X) P').1
  have base : ∀ (M : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left M],
      cls M ∈ Faltings.picZero ℂ X → cls P' ≠ cls M → ∀ w : J ⟶ M, w = 0 := by
    intro M _ hm hne w
    obtain ⟨ψ, hψ⟩ := KernelsPicZero.exists_extend_invertible hc' j h2 w
    rw [KernelsPicZero.hom_eq_zero_of_cls_ne hdim hamp hNS P' M hp' hm hne ψ, comp_zero] at hψ
    exact hψ.symm
  induction k with
  | zero =>
    intro P _ hp hne w
    exact base (P 0) (hp 0) (hne 0) w
  | succ k ih =>
    intro P _ hp hne w
    change J ⟶ dsum k (fun i => P i.castSucc) ⊞ P (Fin.last (k + 1)) at w
    change w = 0
    refine biprod.hom_ext _ _ ?_ ?_
    · rw [zero_comp]
      exact ih (fun i => P i.castSucc) (fun i => hp _) (fun i => hne _) _
    · rw [zero_comp]
      exact base _ (hp _) (hne _) _

/-- **Hartogs against a direct sum of `Pic⁰`.** Let `v₁ : G ↪ I` with cokernel `T` supported at
points, and `v₂ : P₂ ↪ I` with `P₂` invertible, such that every map to `G` from a subsheaf of `P₂`
of codimension `2` vanishes (`eq_zero_of_dsum`). Then `P₂ → T` is injective (as
`KernelsPicZero.mono_comp_cokernel_of_cls_ne`, where `G = P₁`). -/
theorem mono_comp_cokernel_of_vanish (hdim : topologicalKrullDim X.left = 2)
    {G I P₂ : X.left.Modules} (v₁ : G ⟶ I) (v₂ : P₂ ⟶ I) [Mono v₁] [Mono v₂]
    (hT : (cokernel v₁).IsCoherent)
    (hsupp : topologicalKrullDim (SheafOfModules.supp (cokernel v₁)) ≤ 0)
    (hvan : ∀ (J : X.left.Modules) (j : J ⟶ P₂) [Mono j],
      (∀ x ∈ SheafOfModules.supp (cokernel j),
        (2 : WithBot ℕ∞) ≤ ringKrullDim (X.left.presheaf.stalk x)) → ∀ w : J ⟶ G, w = 0) :
    Mono (v₂ ≫ cokernel.π v₁) := by
  have : IsProper X.hom := inferInstance
  have hS₁ : (ShortComplex.mk v₁ (cokernel.π v₁) (cokernel.condition _)).Exact :=
    ShortComplex.exact_cokernel v₁
  obtain ⟨w, hw⟩ : ∃ w : kernel (v₂ ≫ cokernel.π v₁) ⟶ G,
      w ≫ v₁ = kernel.ι (v₂ ≫ cokernel.π v₁) ≫ v₂ :=
    ⟨hS₁.lift _ (by rw [Category.assoc]; exact kernel.condition _), hS₁.lift_f _ _⟩
  obtain ⟨c, hc, -⟩ : ∃ c : Abelian.coimage (v₂ ≫ cokernel.π v₁) ⟶ cokernel v₁, Mono c ∧
      Abelian.coimage.π (v₂ ≫ cokernel.π v₁) ≫ c = v₂ ≫ cokernel.π v₁ :=
    ⟨_, inferInstance, Abelian.coimage_image_factorisation _⟩
  have hsub : SheafOfModules.supp (Abelian.coimage (v₂ ≫ cokernel.π v₁)) ⊆
      SheafOfModules.supp (cokernel v₁) :=
    @Bogo.supp_subset_of_mono _ _ _ c hc
  have hcl := Stacks.AlgebraicGeometry.DevissageNoetherian.isClosed_supp_of_isCoherent _ hT
  have hw0 := hvan _ (kernel.ι (v₂ ≫ cokernel.π v₁))
    (fun x hx => two_le_ringKrullDim_of_mem hdim hcl hsupp (hsub hx)) w
  apply Preadditive.mono_of_kernel_zero
  rw [← cancel_mono v₂, zero_comp, ← hw, hw0, zero_comp]

/-- **The inductive step of (H1).** Let `F` be μ_H-semistable with `c₁(F) · H = 0`, `g : G ↪ F`
with `G` coherent, torsion free, of positive rank and `c₁(G) · H = 0`, and `u : Q → F` nonzero with
`Q ∈ Pic⁰(X)` such that maps to `G` from subsheaves of `Q` of codimension `2` vanish. Then
`(g, u) : G ⊕ Q → F` is injective. -/
theorem mono_biprod_desc_of_vanish (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L)
    {F : X.left.Modules} (hF : IsMuSemistable X L F) (hdeg : degH X L F = 0)
    {G : X.left.Modules} (g : G ⟶ F) [Mono g] (hGc : G.IsCoherent) (hGtf : IsTorsionFree G)
    (hGr : 0 < rk X G) (hGd : degH X L G = 0) (Q : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left Q] (u : Q ⟶ F) (hu : u ≠ 0)
    (hvan : ∀ (J : X.left.Modules) (j : J ⟶ Q) [Mono j],
      (∀ x ∈ SheafOfModules.supp (cokernel j),
        (2 : WithBot ℕ∞) ≤ ringKrullDim (X.left.presheaf.stalk x)) → ∀ w : J ⟶ G, w = 0) :
    Mono (biprod.desc g u) := by
  have : IsProper X.hom := inferInstance
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsIntegral X.left := inferInstance
  have hF' := hF
  obtain ⟨hFc, hFtf, -, -⟩ := hF'
  obtain ⟨hQc, hQtf, hQr⟩ := KernelsPicZero.invertible_basics (X := X) Q
  have hS0 := (ShortComplex.Splitting.ofHasBinaryBiproduct G Q).shortExact
  have hBc : (G ⊞ Q).IsCoherent := ExtMin.isCoherent_of_shortExact hS0 hGc hQc
  have hBtf : IsTorsionFree (G ⊞ Q) := ExtMin.isTorsionFree_of_shortExact hS0 hGtf hQtf
  have hBr := rankAdditive X _ hS0 hGc hBc hQc
  change rk X (G ⊞ Q) = rk X G + rk X Q at hBr
  have hK : (kernel (biprod.desc g u)).IsCoherent :=
    @SheafOfModules.kernel_isCoherent _ _ _ _ _ hBc hFc _
  have hS : (ShortComplex.mk (kernel.ι (biprod.desc g u)) (Abelian.coimage.π (biprod.desc g u))
      (cokernel.condition _)).ShortExact :=
    { exact := ShortComplex.exact_cokernel (kernel.ι (biprod.desc g u)) }
  have hIc : (Abelian.coimage (biprod.desc g u)).IsCoherent :=
    @SheafOfModules.cokernel_isCoherent _ _ _ _ _ hK hBc _
  have hrk' := rankAdditive X _ hS hK hBc hIc
  change rk X (G ⊞ Q) = rk X (kernel (biprod.desc g u)) +
      rk X (Abelian.coimage (biprod.desc g u)) at hrk'
  by_cases hK0 : rk X (kernel (biprod.desc g u)) = 0
  · have hz := isZero_of_mono_torsionFree X hBtf (kernel.ι _) hK hK0
    exact Preadditive.mono_of_kernel_zero (hz.eq_of_src _ _)
  exfalso
  obtain ⟨ι, hι, hfac⟩ : ∃ ι : Abelian.coimage (biprod.desc g u) ⟶ F, Mono ι ∧
      Abelian.coimage.π (biprod.desc g u) ≫ ι = biprod.desc g u :=
    ⟨_, inferInstance, Abelian.coimage_image_factorisation _⟩
  -- `G` and `Q` inject into the image `I`
  obtain ⟨v₁, hv₁⟩ : ∃ v₁ : G ⟶ Abelian.coimage (biprod.desc g u), v₁ ≫ ι = g :=
    ⟨biprod.inl ≫ Abelian.coimage.π _, by rw [Category.assoc, hfac, biprod.inl_desc]⟩
  obtain ⟨v₂, hv₂⟩ : ∃ v₂ : Q ⟶ Abelian.coimage (biprod.desc g u), v₂ ≫ ι = u :=
    ⟨biprod.inr ≫ Abelian.coimage.π _, by rw [Category.assoc, hfac, biprod.inr_desc]⟩
  have hm₁ : Mono g := inferInstance
  have hm₂ : Mono u := KernelsPicZero.mono_of_ne_zero_of_rk_one hQc hQtf hQr hFc hFtf u hu
  rw [← hv₁] at hm₁
  rw [← hv₂] at hm₂
  have : Mono v₁ := mono_of_mono v₁ ι
  have : Mono v₂ := mono_of_mono v₂ ι
  -- the cokernel `T` of `v₁` has rank `0` and `c₁ · H = 0`: it is supported at points
  have hS₁ : (ShortComplex.mk v₁ (cokernel.π v₁) (cokernel.condition _)).ShortExact :=
    { exact := ShortComplex.exact_cokernel v₁ }
  have hTc : (cokernel v₁).IsCoherent :=
    @SheafOfModules.cokernel_isCoherent _ _ _ _ _ hGc hIc v₁
  have hrT := rankAdditive X _ hS₁ hGc hIc hTc
  change rk X (Abelian.coimage (biprod.desc g u)) = rk X G + rk X (cokernel v₁) at hrT
  have hrT0 : rk X (cokernel v₁) = 0 := by omega
  have hdT := degH_add_of_shortExact L hS₁ hGc hIc hTc hrT
  change degH X L (Abelian.coimage (biprod.desc g u)) =
    degH X L G + degH X L (cokernel v₁) at hdT
  have hdT0 : 0 ≤ degH X L (cokernel v₁) := torsionDegreeNonneg L hdim hamp _ hTc hrT0
  have hdI := degH_le_zero_of_mono hdim hamp hF hdeg ι hIc (by omega)
  have hsupp := topologicalKrullDim_supp_le_zero L hdim hamp hTc hrT0 (by omega)
  -- so `Q ↪ T`, which has rank `0`
  have := mono_comp_cokernel_of_vanish hdim v₁ v₂ hTc hsupp hvan
  have hS₂ : (ShortComplex.mk (v₂ ≫ cokernel.π v₁) (cokernel.π (v₂ ≫ cokernel.π v₁))
      (cokernel.condition _)).ShortExact :=
    { exact := ShortComplex.exact_cokernel _ }
  have hCc : (cokernel (v₂ ≫ cokernel.π v₁)).IsCoherent :=
    @SheafOfModules.cokernel_isCoherent _ _ _ _ _ hQc hTc _
  have h2 := rankAdditive X _ hS₂ hQc hTc hCc
  change rk X (cokernel v₁) = rk X Q + rk X (cokernel (v₂ ≫ cokernel.π v₁)) at h2
  omega

/-- **(H1) `P₀ ⊕ ⋯ ⊕ P_k → F` is injective.** Let `F` be μ_H-semistable with `c₁(F) · H = 0`, and
`P₀, …, P_k ∈ Pic⁰(X)` of pairwise different classes with nonzero `uᵢ : Pᵢ → F`. Then
`(u₀, …, u_k) : P₀ ⊕ ⋯ ⊕ P_k → F` is injective. Induction on `k`: with `G = P₀ ⊕ ⋯ ⊕ P_{k-1} ↪ F`,
if `G ⊕ P_k → F` had a kernel, its image `I` would have the rank of `G`, `c₁(I) · H ≤ 0`
(`degH_le_zero_of_mono`), so `I / G` is supported at points, and `P_k ↪ I / G`
(`mono_comp_cokernel_of_vanish`, `eq_zero_of_dsum`), a rank-`1` sheaf in a rank-`0` one. -/
theorem mono_dsumDesc (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    {F : X.left.Modules} (hF : IsMuSemistable X L F) (hdeg : degH X L F = 0) (k : ℕ) :
    ∀ (P : Fin (k + 1) → X.left.Modules) [∀ i, Stacks.Ample.IsInvertibleModule X.left (P i)],
      (∀ i, cls (P i) ∈ Faltings.picZero ℂ X) → Function.Injective (fun i => cls (P i)) →
      ∀ (u : ∀ i, P i ⟶ F), (∀ i, u i ≠ 0) → Mono (dsumDesc k P u) := by
  have : IsProper X.hom := inferInstance
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsIntegral X.left := inferInstance
  obtain ⟨hFc, hFtf, hFr, hss⟩ := hF
  induction k with
  | zero =>
    intro P _ hp _ u hu
    obtain ⟨hc, htf, hr⟩ := KernelsPicZero.invertible_basics (X := X) (P 0)
    exact KernelsPicZero.mono_of_ne_zero_of_rk_one hc htf hr hFc hFtf (u 0) (hu 0)
  | succ k ih =>
    intro P _ hp hinj u hu
    have hg : Mono (dsumDesc k (fun i => P i.castSucc) fun i => u i.castSucc) :=
      ih (fun i => P i.castSucc) (fun i => hp _) (hinj.comp (Fin.castSucc_injective _))
        (fun i => u i.castSucc) (fun i => hu _)
    obtain ⟨hGc, hGtf, hGr, hGd, -⟩ :=
      dsum_invariants hdim hamp hNS k (fun i => P i.castSucc) (fun i => hp _)
    exact mono_biprod_desc_of_vanish hdim hamp ⟨hFc, hFtf, hFr, hss⟩ hdeg _ hGc hGtf
      (by rw [hGr]; omega) hGd _ _ (hu _) fun J j _ h2 w =>
        eq_zero_of_dsum hdim hamp hNS _ (hp _) j h2 k _ (fun i => hp _)
          (fun i h => (Fin.castSucc_lt_last i).ne' (hinj h)) w


/-- **(H2) At most `rk F` classes.** Under the hypotheses of `mono_dsumDesc`, `k + 1 ≤ rk F`: at
most `rk F` pairwise different classes of `Pic⁰(X)` map nontrivially to `F`. -/
theorem card_le_rank (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    {F : X.left.Modules} (hF : IsMuSemistable X L F) (hdeg : degH X L F = 0) (k : ℕ)
    (P : Fin (k + 1) → X.left.Modules) [∀ i, Stacks.Ample.IsInvertibleModule X.left (P i)]
    (hp : ∀ i, cls (P i) ∈ Faltings.picZero ℂ X) (hinj : Function.Injective (fun i => cls (P i)))
    (u : ∀ i, P i ⟶ F) (hu : ∀ i, u i ≠ 0) : k + 1 ≤ rk X F := by
  have : IsIntegral X.left := inferInstance
  have := mono_dsumDesc hdim hamp hNS hF hdeg k P hp hinj u hu
  obtain ⟨hBc, -, hBr, -, -⟩ := dsum_invariants hdim hamp hNS k P hp
  have hFc := hF.1
  have hS : (ShortComplex.mk (dsumDesc k P u) (cokernel.π (dsumDesc k P u))
      (cokernel.condition _)).ShortExact :=
    { exact := ShortComplex.exact_cokernel _ }
  have hCc : (cokernel (dsumDesc k P u)).IsCoherent :=
    @SheafOfModules.cokernel_isCoherent _ _ _ _ _ hBc hFc _
  have hr := rankAdditive X _ hS hBc hFc hCc
  change rk X F = rk X (dsum k P) + rk X (cokernel (dsumDesc k P u)) at hr
  omega

/-- **(H3) `F ≅ P₀ ⊕ ⋯ ⊕ P_k`.** Under the hypotheses of `mono_dsumDesc`, if moreover
`rk F = k + 1` and `χ(F) = 0`, the map `(u₀, …, u_k)` is an isomorphism: its cokernel has rank
`0`, `c₁ · H = 0` and `χ = 0` (`KernelsPicZero.isZero_of_rk_degH_chi`). -/
theorem isIso_dsumDesc (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    {F : X.left.Modules} (hF : IsMuSemistable X L F) (hdeg : degH X L F = 0)
    (hchi : chi X F = 0) (k : ℕ) (hrk : rk X F = k + 1)
    (P : Fin (k + 1) → X.left.Modules) [∀ i, Stacks.Ample.IsInvertibleModule X.left (P i)]
    (hp : ∀ i, cls (P i) ∈ Faltings.picZero ℂ X) (hinj : Function.Injective (fun i => cls (P i)))
    (u : ∀ i, P i ⟶ F) (hu : ∀ i, u i ≠ 0) : IsIso (dsumDesc k P u) := by
  have : IsProper X.hom := inferInstance
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsIntegral X.left := inferInstance
  have := mono_dsumDesc hdim hamp hNS hF hdeg k P hp hinj u hu
  obtain ⟨hBc, -, hBr, hBd, hBχ⟩ := dsum_invariants hdim hamp hNS k P hp
  have hFc := hF.1
  have hS : (ShortComplex.mk (dsumDesc k P u) (cokernel.π (dsumDesc k P u))
      (cokernel.condition _)).ShortExact :=
    { exact := ShortComplex.exact_cokernel _ }
  have hCc : (cokernel (dsumDesc k P u)).IsCoherent :=
    @SheafOfModules.cokernel_isCoherent _ _ _ _ _ hBc hFc _
  have hr := rankAdditive X _ hS hBc hFc hCc
  have hd := degH_add_of_shortExact L hS hBc hFc hCc hr
  have hχ := chi_add_of_shortExact hS hBc hFc hCc
  change rk X F = rk X (dsum k P) + rk X (cokernel (dsumDesc k P u)) at hr
  change degH X L F = degH X L (dsum k P) + degH X L (cokernel (dsumDesc k P u)) at hd
  change chi X F = chi X (dsum k P) + chi X (cokernel (dsumDesc k P u)) at hχ
  have hZ := KernelsPicZero.isZero_of_rk_degH_chi hdim hamp hCc (by omega) (by omega) (by omega)
  have : Epi (dsumDesc k P u) := Preadditive.epi_of_isZero_cokernel _ hZ
  exact isIso_of_mono_of_epi _

omit [GrpObj X] [IsAbelianVariety ℂ X] in
/-- `P₀ ⊕ ⋯ ⊕ P_k` is finite locally free of rank `k + 1` for invertible `Pᵢ`. -/
theorem dsum_isFiniteLocallyFreeOfRank (k : ℕ) :
    ∀ (P : Fin (k + 1) → X.left.Modules) [∀ i, Stacks.Ample.IsInvertibleModule X.left (P i)],
      SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} (dsum k P) (k + 1) := by
  induction k with
  | zero =>
    intro P _
    exact KernelsDet.ofRank_one (P 0)
  | succ k ih =>
    intro P _
    exact Stacks.Chow.GenuineChern.isFiniteLocallyFreeOfRank_of_shortExact _
      (ShortComplex.Splitting.ofHasBinaryBiproduct (dsum k fun i => P i.castSucc)
        (P (Fin.last (k + 1)))).shortExact (k + 1) 1 (ih _) (KernelsDet.ofRank_one _)

omit [GrpObj X] [IsAbelianVariety ℂ X] in
/-- **`det (P₀ ⊕ ⋯ ⊕ P_k) = P₀ ⊗ ⋯ ⊗ P_k`**: for `F ≅ P₀ ⊕ ⋯ ⊕ P_k` with `Pᵢ` invertible,
`[⋀^{k+1} F] = ∑ᵢ [Pᵢ]` (Stacks 0B38, `Scheme.Modules.exteriorPowerTensorExteriorPowerIso`, on
`0 → P₀ ⊕ ⋯ ⊕ P_{k-1} → F → P_k → 0`). -/
theorem cls_exteriorPower_of_iso_dsum (k : ℕ) :
    ∀ (P : Fin (k + 1) → X.left.Modules) [∀ i, Stacks.Ample.IsInvertibleModule X.left (P i)]
      {F : X.left.Modules} (_ : F ≅ dsum k P)
      [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} F (k + 1)],
      cls (Scheme.Modules.exteriorPower F ((k + 1 : ℕ) : ℤ)) = ∑ i, cls (P i) := by
  induction k with
  | zero =>
    intro P _ F e _
    have e' : Scheme.Modules.exteriorPower F ((0 + 1 : ℕ) : ℤ) ≅ P 0 :=
      Scheme.Modules.exteriorPowerOneIsoSelf F ≪≫ e
    rw [KernelsDet.cls_congr e', Fin.sum_univ_one]
  | succ k ih =>
    intro P _ F e hF
    replace e : F ≅ dsum k (fun i => P i.castSucc) ⊞ P (Fin.last (k + 1)) := e
    have hG : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0}
        (dsum k fun i => P i.castSucc) (k + 1) :=
      dsum_isFiniteLocallyFreeOfRank (X := X) k (fun i => P i.castSucc)
    have hQ : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} (P (Fin.last (k + 1))) (0 + 1) :=
      KernelsDet.ofRank_one _
    have hF' : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} F (k + 1 + (0 + 1)) := hF
    let f : dsum k (fun i => P i.castSucc) ⟶ F := biprod.inl ≫ e.inv
    let g : F ⟶ P (Fin.last (k + 1)) := e.hom ≫ biprod.snd
    have w : f ≫ g = 0 := by simp [f, g]
    have hS : (ShortComplex.mk f g w).ShortExact := by
      refine ShortComplex.shortExact_of_iso ?_ (ShortComplex.Splitting.ofHasBinaryBiproduct
        (dsum k fun i => P i.castSucc) (P (Fin.last (k + 1)))).shortExact
      exact ShortComplex.isoMk (Iso.refl _) e.symm (Iso.refl _) (by simp [f]) (by simp [g])
    have b : tens X.left
        (Scheme.Modules.exteriorPower (dsum k fun i => P i.castSucc) ((k + 1 : ℕ) : ℤ))
        (Scheme.Modules.exteriorPower (P (Fin.last (k + 1))) ((0 + 1 : ℕ) : ℤ)) ≅
        Scheme.Modules.exteriorPower F ((k + 1 + (0 + 1) : ℕ) : ℤ) :=
      Scheme.Modules.exteriorPowerTensorExteriorPowerIso f g w hS (k + 1) 0 (hE' := hG)
        (hE'' := hQ)
    have e₁ : Scheme.Modules.exteriorPower (P (Fin.last (k + 1))) ((0 + 1 : ℕ) : ℤ) ≅
        P (Fin.last (k + 1)) :=
      Scheme.Modules.exteriorPowerOneIsoSelf _
    have : Stacks.Ample.IsInvertibleModule X.left
        (Scheme.Modules.exteriorPower (dsum k fun i => P i.castSucc) ((k + 1 : ℕ) : ℤ)) :=
      @KernelsDet.isInvertibleModule_exteriorPower _ _ (k + 1) hG
    have h1 := KernelsDet.cls_congr b
    rw [KernelsDet.cls_tens, @ih _ _ _ (Iso.refl _) hG, KernelsDet.cls_congr e₁] at h1
    rw [Fin.sum_univ_castSucc]
    exact h1.symm


omit [GrpObj X] [IsAbelianVariety ℂ X] in
/-- **(H4) The classes add up to `0`.** If `F ≅ P₀ ⊕ ⋯ ⊕ P_k` with `Pᵢ` invertible and
`det F = ⋀^{k+1} F ≅ 𝒪_X`, then `[P₀] + ⋯ + [P_k] = 0` (`cls_exteriorPower_of_iso_dsum`). -/
theorem sum_cls_eq_zero (k : ℕ) (P : Fin (k + 1) → X.left.Modules)
    [∀ i, Stacks.Ample.IsInvertibleModule X.left (P i)] {F : X.left.Modules} (e : F ≅ dsum k P)
    (hdet : Nonempty (Scheme.Modules.exteriorPower F ((k + 1 : ℕ) : ℤ) ≅
      SheafOfModules.unit X.left.ringCatSheaf)) :
    ∑ i, cls (P i) = 0 := by
  have : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} F (k + 1) :=
    SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso.{0, 0, 0} e.symm
      (dsum_isFiniteLocallyFreeOfRank k P)
  rw [← cls_exteriorPower_of_iso_dsum k P e]
  obtain ⟨d⟩ := hdet
  rw [KernelsDet.cls_congr d]
  exact KernelsDet.cls_unit

/-- **No map from a further class.** If `[P'] ≠ [Pᵢ]` for every `i` (all in `Pic⁰(X)`), every
`P' → P₀ ⊕ ⋯ ⊕ P_k` is zero (`KernelsPicZero.hom_eq_zero_of_cls_ne` on each summand). -/
theorem hom_dsum_eq_zero (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (P' : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P']
    (hp' : cls P' ∈ Faltings.picZero ℂ X) (k : ℕ) :
    ∀ (P : Fin (k + 1) → X.left.Modules) [∀ i, Stacks.Ample.IsInvertibleModule X.left (P i)],
      (∀ i, cls (P i) ∈ Faltings.picZero ℂ X) → (∀ i, cls P' ≠ cls (P i)) →
      ∀ w : P' ⟶ dsum k P, w = 0 := by
  induction k with
  | zero =>
    intro P _ hp hne w
    exact KernelsPicZero.hom_eq_zero_of_cls_ne hdim hamp hNS P' (P 0) hp' (hp 0) (hne 0) w
  | succ k ih =>
    intro P _ hp hne w
    change P' ⟶ dsum k (fun i => P i.castSucc) ⊞ P (Fin.last (k + 1)) at w
    change w = 0
    refine biprod.hom_ext _ _ ?_ ?_
    · rw [zero_comp]
      exact ih (fun i => P i.castSucc) (fun i => hp _) (fun i => hne _) _
    · rw [zero_comp]
      exact KernelsPicZero.hom_eq_zero_of_cls_ne hdim hamp hNS P' _ hp' (hp _) (hne _) _

/-- **(H3') Every class of `Pic⁰` in `F` is one of the `[Pᵢ]`.** Under the hypotheses of
`isIso_dsumDesc`, a further `P' ∈ Pic⁰(X)` with a nonzero map `P' → F` has the class of some `Pᵢ`
(`KernelsPicZero.cls_eq_or_eq_of_hom_ne_zero` for `k + 1` summands). -/
theorem exists_cls_eq_of_hom_ne_zero (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    {F : X.left.Modules} (hF : IsMuSemistable X L F) (hdeg : degH X L F = 0)
    (hchi : chi X F = 0) (k : ℕ) (hrk : rk X F = k + 1)
    (P : Fin (k + 1) → X.left.Modules) [∀ i, Stacks.Ample.IsInvertibleModule X.left (P i)]
    (hp : ∀ i, cls (P i) ∈ Faltings.picZero ℂ X) (hinj : Function.Injective (fun i => cls (P i)))
    (u : ∀ i, P i ⟶ F) (hu : ∀ i, u i ≠ 0) (P' : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left P'] (hp' : cls P' ∈ Faltings.picZero ℂ X)
    (u' : P' ⟶ F) (hu' : u' ≠ 0) : ∃ i, cls P' = cls (P i) := by
  have := isIso_dsumDesc hdim hamp hNS hF hdeg hchi k hrk P hp hinj u hu
  by_contra h
  apply hu'
  have h0 := hom_dsum_eq_zero hdim hamp hNS P' hp' k P hp (fun i hi => h ⟨i, hi⟩)
    (u' ≫ inv (dsumDesc k P u))
  rw [← cancel_mono (inv (dsumDesc k P u)), h0, zero_comp]

/-! ### Splitting -/

omit [GrpObj X] [IsAbelianVariety ℂ X] [Stacks.Ample.IsInvertibleModule X.left L] in
/-- Lifting through an equivalence: let `0 → S₁ → S₂ → S₃ → 0` be exact and `F` an equivalence
with `F Q ≅ 𝒪` and `H¹(F S₁) = 0`. Then every `Q → S₃` lifts to `S₂`
(`KernelsSymmetry.exists_section_of_equivalence` for a map in place of a section). -/
theorem exists_lift_of_equivalence' {Y : Scheme.{0}} (g : Y ⟶ Spec (.of ℂ))
    (F : Y.Modules ⥤ Y.Modules) [F.IsEquivalence] {S : ShortComplex Y.Modules}
    (hS : S.ShortExact) {Q : Y.Modules} (e : F.obj Q ≅ structureModule Y)
    (h1 : Subsingleton (cohomologyOverField ℂ g (F.obj S.X₁) 1)) (v : Q ⟶ S.X₃) :
    ∃ u : Q ⟶ S.X₂, u ≫ S.g = v := by
  have hS' : (S.map F).ShortExact := hS.map_of_exact F
  obtain ⟨b, hb⟩ := KernelsEigen.exists_unit_lift g hS' h1 (e.inv ≫ F.map v)
  refine ⟨F.preimage (e.hom ≫ b), F.map_injective ?_⟩
  have hb' : b ≫ F.map S.g = e.inv ≫ F.map v := hb
  rw [F.map_comp, F.map_preimage, Category.assoc, hb', Iso.hom_inv_id_assoc]

/-- **Lifting along an extension by `P ∈ Pic⁰`.** Let `0 → P → S₂ → S₃ → 0` be exact with
`P ∈ Pic⁰(X)`, and `Q ∈ Pic⁰(X)` with `[Q] ≠ [P]`. Every `Q → S₃` lifts to `S₂`: after the twist by
`Q⁻¹` it is a section of `S₃ ⊗ Q⁻¹`, and `H¹(P ⊗ Q⁻¹) = 0` (`KLVanish.hi_eq_zero`). This is
`Ext¹(Q, P) = 0`. -/
theorem exists_lift_of_cls_ne (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    {S : ShortComplex X.left.Modules} (hS : S.ShortExact)
    [Stacks.Ample.IsInvertibleModule X.left S.X₁] (hp : cls S.X₁ ∈ Faltings.picZero ℂ X)
    (Q : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left Q]
    (hq : cls Q ∈ Faltings.picZero ℂ X) (hne : cls Q ≠ cls S.X₁) (v : Q ⟶ S.X₃) :
    ∃ u : Q ⟶ S.X₂, u ≫ S.g = v := by
  have : IsProper X.hom := inferInstance
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have := isInvertibleModule_invL Q
  let F : X.left.Modules ⥤ X.left.Modules := KL.tensR X.left (invL X Q)
  have : F.IsEquivalence :=
    Stacks.SheafOfModules.Invertible.tensorRightFunctor_isEquivalence X.left.presheaf
      X.left.ringCatSheaf.property (invL X Q)
  let e₁ : F.obj Q ≅ structureModule X.left :=
    Stacks.SheafOfModules.TensorPresentations.tensorSheafSwap X.left.toRingedSpace Q
      (invL X Q) ≪≫ invLTensorIso X Q
  have hc : cls (tens X.left S.X₁ (invL X Q)) = cls S.X₁ - cls Q := by
    rw [KernelsDet.cls_tens, cls_invL, sub_eq_add_neg]
  have hfd : FiniteDimensional ℂ
      (cohomologyOverField ℂ X.hom (tens X.left S.X₁ (invL X Q)) 1) := by
    have : (tens X.left S.X₁ (invL X Q)).IsCoherent :=
      Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible X.left _
    exact finiteDimensional_cohomologyOverField_of_isProper ℂ X.hom _ 1
  have h1 : Subsingleton (cohomologyOverField ℂ X.hom (tens X.left S.X₁ (invL X Q)) 1) :=
    Module.finrank_zero_iff.1 (hi_eq_zero hdim L hamp hNS (tens X.left S.X₁ (invL X Q))
      (by rw [hc]; exact sub_mem hp hq) (by rw [hc]; exact sub_ne_zero.2 hne.symm) 1)
  exact exists_lift_of_equivalence' X.hom F hS e₁ h1 v

/-- Lifting `Q₀ ⊕ ⋯ ⊕ Q_k → S₃` along `0 → P → S₂ → S₃ → 0` when `[Qᵢ] ≠ [P]` for all `i`
(`exists_lift_of_cls_ne` on each summand). -/
theorem exists_lift_dsum (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    {S : ShortComplex X.left.Modules} (hS : S.ShortExact)
    [Stacks.Ample.IsInvertibleModule X.left S.X₁] (hp : cls S.X₁ ∈ Faltings.picZero ℂ X)
    (k : ℕ) :
    ∀ (Q : Fin (k + 1) → X.left.Modules) [∀ i, Stacks.Ample.IsInvertibleModule X.left (Q i)],
      (∀ i, cls (Q i) ∈ Faltings.picZero ℂ X) → (∀ i, cls (Q i) ≠ cls S.X₁) →
      ∀ v : dsum k Q ⟶ S.X₃, ∃ u : dsum k Q ⟶ S.X₂, u ≫ S.g = v := by
  induction k with
  | zero =>
    intro Q _ hq hne v
    exact exists_lift_of_cls_ne hdim hamp hNS hS hp (Q 0) (hq 0) (hne 0) v
  | succ k ih =>
    intro Q _ hq hne v
    change dsum k (fun i => Q i.castSucc) ⊞ Q (Fin.last (k + 1)) ⟶ S.X₃ at v
    obtain ⟨u₁, hu₁⟩ :=
      ih (fun i => Q i.castSucc) (fun i => hq _) (fun i => hne _) (biprod.inl ≫ v)
    obtain ⟨u₂, hu₂⟩ := exists_lift_of_cls_ne hdim hamp hNS hS hp _ (hq _) (hne _) (biprod.inr ≫ v)
    change ∃ u : dsum k (fun i => Q i.castSucc) ⊞ Q (Fin.last (k + 1)) ⟶ S.X₂, u ≫ S.g = v
    refine ⟨biprod.desc u₁ u₂, ?_⟩
    apply biprod.hom_ext'
    · rw [biprod.inl_desc_assoc, hu₁]
    · rw [biprod.inr_desc_assoc, hu₂]

/-- **(H5) The extension splits.** Let `0 → P → S₂ → S₃ → 0` be exact with `P ∈ Pic⁰(X)` and
`S₃ ≅ Q₀ ⊕ ⋯ ⊕ Q_k`, `Qᵢ ∈ Pic⁰(X)` with `[Qᵢ] ≠ [P]` (the `Qᵢ` need not be distinct). Then the
sequence has a section and `S₂ ≅ P ⊕ S₃`: `Ext¹(Qᵢ, P) = H¹(P ⊗ Qᵢ⁻¹) = 0`. For `k = 0` this is
`KernelsSymmetry.exists_section_of_pencil` with `Q₀ = P⁻¹` (where `2 [P] ≠ 0`). -/
theorem exists_section_of_iso_dsum (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    {S : ShortComplex X.left.Modules} (hS : S.ShortExact)
    [Stacks.Ample.IsInvertibleModule X.left S.X₁] (hp : cls S.X₁ ∈ Faltings.picZero ℂ X)
    (k : ℕ) (Q : Fin (k + 1) → X.left.Modules) [∀ i, Stacks.Ample.IsInvertibleModule X.left (Q i)]
    (hq : ∀ i, cls (Q i) ∈ Faltings.picZero ℂ X) (hne : ∀ i, cls (Q i) ≠ cls S.X₁)
    (e : S.X₃ ≅ dsum k Q) :
    ∃ σ : S.X₃ ⟶ S.X₂, σ ≫ S.g = 𝟙 _ ∧ Nonempty (S.X₂ ≅ S.X₁ ⊞ S.X₃) := by
  obtain ⟨u, hu⟩ := exists_lift_dsum hdim hamp hNS hS hp k Q hq hne e.inv
  have hσ : (e.hom ≫ u) ≫ S.g = 𝟙 _ := by rw [Category.assoc, hu, Iso.hom_inv_id]
  exact ⟨e.hom ≫ u, hσ,
    ⟨(ShortComplex.Splitting.ofExactOfSection _ hS.exact _ hσ hS.mono_f).isoBinaryBiproduct⟩⟩


/-! ### The kernels of `E_{C,A}` for `h⁰(A) = r + 1` -/

/-- **(H6) At most `h⁰(A)` classes of `Pic⁰` in a kernel.** For `ψ : E → i_* B` nonzero
(`h⁰(A)` arbitrary) and `P₀, …, P_k ∈ Pic⁰(X)` of pairwise different classes with nonzero maps
`uᵢ : Pᵢ → ker ψ`, the map `P₀ ⊕ ⋯ ⊕ P_k → ker ψ` is injective and `k + 1 ≤ h⁰(A)`
(`ker ψ` is semistable with `c₁ · H = 0`: `KernelsChiZero.kernel_invariants`). -/
theorem mono_dsumDesc_kernel (hdim : topologicalKrullDim X.left = 2)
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
    (ψ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hψ : ψ ≠ 0) (k : ℕ)
    (P : Fin (k + 1) → X.left.Modules) [∀ i, Stacks.Ample.IsInvertibleModule X.left (P i)]
    (hp : ∀ i, cls (P i) ∈ Faltings.picZero ℂ X) (hinj : Function.Injective (fun i => cls (P i)))
    (u : ∀ i, P i ⟶ kernel ψ) (hu : ∀ i, u i ≠ 0) :
    Mono (dsumDesc k P u) ∧ k + 1 ≤ h0 (curveOf X L t) D := by
  obtain ⟨-, hss, hrk, hdeg, -⟩ :=
    KernelsChiZero.kernel_invariants hdim hamp n hn hh0 hNS t D K hKc s hD hs ψ hψ
  refine ⟨mono_dsumDesc hdim hamp hNS hss hdeg k P hp hinj u hu, ?_⟩
  rw [← hrk]
  exact card_le_rank hdim hamp hNS hss hdeg k P hp hinj u hu

/-- **(H6) `h⁰(A)` classes fill the kernel.** Under the hypotheses of `mono_dsumDesc_kernel` with
`k + 1 = h⁰(A)`: `P₀ ⊕ ⋯ ⊕ P_k ≅ ker ψ`, and every `P' ∈ Pic⁰(X)` with a nonzero map to `ker ψ`
has the class of some `Pᵢ` (`ker ψ` has `χ = 0`). -/
theorem isIso_dsumDesc_kernel (hdim : topologicalKrullDim X.left = 2)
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
    (ψ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hψ : ψ ≠ 0) (k : ℕ)
    (hk : k + 1 = h0 (curveOf X L t) D)
    (P : Fin (k + 1) → X.left.Modules) [∀ i, Stacks.Ample.IsInvertibleModule X.left (P i)]
    (hp : ∀ i, cls (P i) ∈ Faltings.picZero ℂ X) (hinj : Function.Injective (fun i => cls (P i)))
    (u : ∀ i, P i ⟶ kernel ψ) (hu : ∀ i, u i ≠ 0) :
    IsIso (dsumDesc k P u) ∧
      ∀ (P' : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P'],
        cls P' ∈ Faltings.picZero ℂ X → ∀ u' : P' ⟶ kernel ψ, u' ≠ 0 →
          ∃ i, cls P' = cls (P i) := by
  obtain ⟨-, hss, hrk, hdeg, hchi⟩ :=
    KernelsChiZero.kernel_invariants hdim hamp n hn hh0 hNS t D K hKc s hD hs ψ hψ
  exact ⟨isIso_dsumDesc hdim hamp hNS hss hdeg hchi k (hrk.trans hk.symm) P hp hinj u hu,
    fun P' _ hp' u' hu' => exists_cls_eq_of_hom_ne_zero hdim hamp hNS hss hdeg hchi k
      (hrk.trans hk.symm) P hp hinj u hu P' hp' u' hu'⟩

/-- **(H6) The classes in a locally free kernel add up to `0`.** Under the hypotheses of
`isIso_dsumDesc_kernel`, if moreover `ker ψ` is finite locally free (the hypothesis of
`KernelsDet.nonempty_det_kernel_iso_unit`, giving `det ker ψ ≅ 𝒪_X`), then
`[P₀] + ⋯ + [P_k] = 0` (`sum_cls_eq_zero`). -/
theorem sum_cls_eq_zero_kernel (hdim : topologicalKrullDim X.left = 2)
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
    (ψ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hψ : ψ ≠ 0)
    (hKf : SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} (kernel ψ)) (k : ℕ)
    (hk : k + 1 = h0 (curveOf X L t) D)
    (P : Fin (k + 1) → X.left.Modules) [∀ i, Stacks.Ample.IsInvertibleModule X.left (P i)]
    (hp : ∀ i, cls (P i) ∈ Faltings.picZero ℂ X) (hinj : Function.Injective (fun i => cls (P i)))
    (u : ∀ i, P i ⟶ kernel ψ) (hu : ∀ i, u i ≠ 0) :
    ∑ i, cls (P i) = 0 := by
  have := (isIso_dsumDesc_kernel hdim hamp n hn hh0 hNS t D K hKc s hD hs ψ hψ k hk P hp hinj u
    hu).1
  obtain ⟨d⟩ := KernelsDet.nonempty_det_kernel_iso_unit hdim hamp n hn hh0 hNS t D K hKc s hD hs
    ψ hψ hKf
  exact sum_cls_eq_zero k P (asIso (dsumDesc k P u)).symm
    ⟨eqToIso (congrArg (fun m : ℕ => Scheme.Modules.exteriorPower (kernel ψ) (m : ℤ)) hk) ≪≫ d⟩

end KernelsHigherRank
end AbelianPetri
