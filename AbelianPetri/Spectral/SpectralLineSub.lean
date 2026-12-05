/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.KernelsDet
import AbelianPetri.Spectral.NoSections
import AbelianPetri.Spectral.PencilChart

/-!
# A kernel of the pencil with a nonzero non-injective endomorphism contains a line of `Pic⁰`

Plan J v2. `X` an abelian surface with `NS(X) = ℤ[L]`, `L` ample.

## What is proved

* `exists_hull`: a coherent torsion-free `T` of rank `1` with `c₁(T) · H = 0` has an invertible
  double dual `T^∨∨` of `Pic⁰(X)`, `χ(T) ≤ 0`, and `T → T^∨∨` is an isomorphism when `χ(T) = 0`
  (the cokernel is supported at points, `Bogo.supp_cokernel_toDoubleDual_le_zero`, so its `χ`
  is its length).
* `exists_picZero_of_endo`: let `F` be μ_H-semistable of rank `2` with `c₁(F) · H = 0` and
  `χ(F) = 0`, and `W : F ⟶ F` nonzero and not a monomorphism. Then `ker W` is an invertible sheaf
  of `Pic⁰(X)`; in particular there are `P` invertible of `Pic⁰(X)` and `u : P ⟶ F`, `u ≠ 0`
  (indeed `u` is `ker W ↪ F` through `ker W ≅ (ker W)^∨∨`). Proof: `A = ker W` and
  `F/A ≅ im W ⊆ F` have rank `1` and `c₁ · H ≤ 0` by semistability, hence `= 0`; both have
  `χ ≤ 0` by `exists_hull` and `χ(A) + χ(F/A) = 0`, so `χ(A) = 0` and `A ≅ A^∨∨`.
  No use is made of `W ≫ (W + 2c) = 0`, nor of `F` being locally free.
* `exists_picZero_kernel`: the statement for `F = ker(φ - l q)`, every `l : ℂ`, for the
  Lazarsfeld–Mukai pencil with `h⁰(A) = 2`.
* `exists_picZero_kernel_infty`: the same for `ker(q - l φ)`, every `l : ℂ` (`q - l φ` is a
  member of the pencil too, so `KernelsChiZero.pencil_kernel` applies directly and
  `PencilChart.kernelSwapIso` is not needed).
* `exists_picZero_kernel_zero`: `ker q` contains `𝒪_X` (no endomorphism needed), when `q` is the
  quotient of a sequence `0 → 𝒪_X^m → E → Q → 0`.

## Not proved

* That `u` is a monomorphism with invertible cokernel (it is: `KernelsDet.exists_shortExact_invL`
  applies to the `P` found here), and nothing about uniqueness of `P`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Zeta

namespace AbelianPetri.Spectral.SpectralLine

open Stacks.AlgebraicGeometry.ReflexiveModules KLVanish DegDiv ExceptionalCurveContraction
  KernelsDet

section General

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

/-- **The reflexive hull of a torsion-free sheaf of rank `1` and degree `0`** is a line bundle of
`Pic⁰(X)`; `χ(T) ≤ 0`, with equality only if `T` is its hull. -/
theorem exists_hull (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    {T : X.left.Modules} (hTc : T.IsCoherent) (hTtf : IsTorsionFree T) (hr : rk X T = 1)
    (hd : degH X L T = 0) :
    ∃ (_ : Stacks.Ample.IsInvertibleModule X.left (dualSheaf (dualSheaf T))),
      cls (dualSheaf (dualSheaf T)) ∈ Faltings.picZero ℂ X ∧ chi X T ≤ 0 ∧
        (chi X T = 0 → IsIso (toDoubleDual T)) := by
  have : IsProper X.hom := inferInstance
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsIntegral X.left := inferInstance
  have : Smooth X.hom := smooth_hom X
  have := hTc
  have hTv := Bogo.isCoherent_dualSheaf hdim T hTc
  have hTvv := Bogo.isCoherent_dualSheaf hdim _ hTv
  have hη : Mono (toDoubleDual T) := mono_toDoubleDual_of_isTorsionFree T hTtf
  obtain ⟨hCc, hrC, hdC⟩ := Bogo.rk_deg_of_mono L (toDoubleDual T) hTc hTvv
  have hrM : rk X (dualSheaf (dualSheaf T)) = 1 := by
    rw [rk_dualSheaf_of_isCoherent _ hTv, rk_dualSheaf_of_isCoherent _ hTc, hr]
  have hrC0 : rk X (cokernel (toDoubleDual T)) = 0 := by omega
  have hsC := Bogo.supp_cokernel_toDoubleDual_le_zero hdim T hTc hTtf
  have hdC0 : degH X L (cokernel (toDoubleDual T)) = 0 := degH_eq_zero_of_supp L hCc hrC0 hsC
  have hMf := isFiniteLocallyFree_dualSheaf X hdim _ hTv
  have hM1 : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} (dualSheaf (dualSheaf T)) 1 :=
    isFiniteLocallyFreeOfRank_of_rk_eq _ hMf hrM
  have hMinv : Stacks.Ample.IsInvertibleModule X.left (dualSheaf (dualSheaf T)) :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).1
      ((Stacks.SheafOfModules.Scheme.isInvertible_iff_isFiniteLocallyFreeOfRank_one _ _).2 hM1)
  have hpM := cls_mem_picZero_of_degH hdim hamp hNS (dualSheaf (dualSheaf T)) (by omega)
  have hχM := KLVanish.chi_picZero hdim L hamp _ hpM
  have hSη : (ShortComplex.mk (toDoubleDual T) (cokernel.π (toDoubleDual T))
      (cokernel.condition _)).ShortExact := { exact := ShortComplex.exact_cokernel _ }
  have hχC := chi_add_of_shortExact hSη hTc hTvv hCc
  change chi X (dualSheaf (dualSheaf T)) = chi X T + chi X (cokernel (toDoubleDual T)) at hχC
  have hχ0 := Bogo.chi_nonneg_of_supp hCc hsC
  refine ⟨hMinv, hpM, by omega, fun h0 => ?_⟩
  have hCz := KernelsPicZero.isZero_of_rk_degH_chi hdim hamp hCc hrC0 hdC0 (by omega)
  have : Epi (toDoubleDual T) := Preadditive.epi_of_isZero_cokernel _ hCz
  exact isIso_of_mono_of_epi _

/-- **The kernel of a nonzero, non-injective endomorphism** of a μ_H-semistable sheaf `F` of
rank `2` with `c₁(F) · H = 0`, `χ(F) = 0` is a line bundle of `Pic⁰(X)`: there are `P` invertible
with `[P] ∈ Pic⁰(X)` and a nonzero `u : P ⟶ F` (with `u ≫ W = 0`). -/
theorem exists_picZero_of_endo (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    {F : X.left.Modules} (hF : IsMuSemistable X L F) (hrk : rk X F = 2)
    (hdeg : degH X L F = 0) (hchi : chi X F = 0) (W : F ⟶ F) (hW : W ≠ 0) (hm : ¬ Mono W) :
    ∃ (P : X.left.Modules) (_ : Stacks.Ample.IsInvertibleModule X.left P) (u : P ⟶ F),
      cls P ∈ Faltings.picZero ℂ X ∧ u ≠ 0 ∧ u ≫ W = 0 := by
  have : IsProper X.hom := inferInstance
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsIntegral X.left := inferInstance
  obtain ⟨hFc, hFtf, -, hss⟩ := hF
  have hAc : (kernel W).IsCoherent := @SheafOfModules.kernel_isCoherent _ _ _ _ _ hFc hFc W
  obtain ⟨hQc, hrQ, hdQ⟩ := Bogo.rk_deg_of_mono L (kernel.ι W) hAc hFc
  -- `F / ker W ↪ F`
  obtain ⟨g, hgm, hg⟩ : ∃ g : cokernel (kernel.ι W) ⟶ F, Mono g ∧
      cokernel.π (kernel.ι W) ≫ g = W :=
    ⟨Abelian.factorThruCoimage W, inferInstance, Abelian.coimage.fac W⟩
  have hA0 : rk X (kernel W) ≠ 0 := fun h0 => hm (Preadditive.mono_of_kernel_zero
    ((isZero_of_mono_torsionFree X hFtf (kernel.ι W) hAc h0).eq_of_src _ _))
  have hQ0 : rk X (cokernel (kernel.ι W)) ≠ 0 := fun h0 => hW (by
    rw [← hg, (isZero_of_mono_torsionFree X hFtf g hQc h0).eq_of_tgt (cokernel.π _) 0,
      zero_comp])
  have hrA1 : rk X (kernel W) = 1 := by omega
  have hrQ1 : rk X (cokernel (kernel.ι W)) = 1 := by omega
  have hAd : degH X L (kernel W) ≤ 0 := by
    have hslope := hss _ (kernel.ι W) ⟨inferInstance, hAc, by omega, by omega⟩
    unfold slope at hslope
    rw [hdeg, hrA1] at hslope
    have : (degH X L (kernel W) : ℚ) ≤ 0 := by simpa using hslope
    exact_mod_cast this
  have hQd : degH X L (cokernel (kernel.ι W)) ≤ 0 := by
    have hslope := hss _ g ⟨hgm, hQc, by omega, by omega⟩
    unfold slope at hslope
    rw [hdeg, hrQ1] at hslope
    have : (degH X L (cokernel (kernel.ι W)) : ℚ) ≤ 0 := by simpa using hslope
    exact_mod_cast this
  have hAtf : IsTorsionFree (kernel W) :=
    isTorsionFree_of_injective_app (kernel.ι W)
      (fun U => Scheme.Modules.injective_app_of_mono _ U) hFtf
  have hQtf : IsTorsionFree (cokernel (kernel.ι W)) :=
    isTorsionFree_of_injective_app g (fun U => Scheme.Modules.injective_app_of_mono _ U) hFtf
  have hS : (ShortComplex.mk (kernel.ι W) (cokernel.π (kernel.ι W))
      (cokernel.condition _)).ShortExact := { exact := ShortComplex.exact_cokernel _ }
  have hχ := chi_add_of_shortExact hS hAc hFc hQc
  change chi X F = chi X (kernel W) + chi X (cokernel (kernel.ι W)) at hχ
  obtain ⟨hinv, hp, hχA, hiso⟩ := exists_hull hdim hamp hNS hAc hAtf hrA1 (by omega)
  obtain ⟨-, -, hχQ, -⟩ := exists_hull hdim hamp hNS hQc hQtf hrQ1 (by omega)
  have := hiso (by omega)
  refine ⟨_, hinv, inv (toDoubleDual (kernel W)) ≫ kernel.ι W, hp, fun h0 => hm ?_, by simp⟩
  refine Preadditive.mono_of_kernel_zero ?_
  rw [← IsIso.hom_inv_id_assoc (toDoubleDual (kernel W)) (kernel.ι W), h0, comp_zero]

end General

section LM

open PencilChart

attribute [local instance] AlgebraicGeometry.modulesLinear

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

/-- **Chart `l`.** For the Lazarsfeld–Mukai pencil with `h⁰(A) = 2` and every `l : ℂ`: if
`ker(φ - l q)` has a nonzero endomorphism `W` which is not a monomorphism, it contains a line
bundle of `Pic⁰(X)` (namely `ker W`). -/
theorem exists_picZero_kernel (hdim : topologicalKrullDim X.left = 2)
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
    (h2 : h0 (curveOf X L t) D = 2)
    (q φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hq : q ≠ 0) (hφ : ∀ c : ℂ, φ ≠ c • q)
    (l : ℂ) (W : kernel (φ - l • q) ⟶ kernel (φ - l • q)) (hW : W ≠ 0) (hm : ¬ Mono W) :
    ∃ (P : X.left.Modules) (_ : Stacks.Ample.IsInvertibleModule X.left P)
      (u : P ⟶ kernel (φ - l • q)), cls P ∈ Faltings.picZero ℂ X ∧ u ≠ 0 ∧ u ≫ W = 0 := by
  have h := KernelsChiZero.pencil_kernel hdim hamp n hn hh0 hNS t D K hKc s hD hs q φ hq hφ
    1 (-l) (Or.inl one_ne_zero)
  rw [show (1 : ℂ) • φ + (-l) • q = φ - l • q by module] at h
  exact exists_picZero_of_endo hdim hamp hNS h.2.1 (h.2.2.1.trans h2) h.2.2.2.1 h.2.2.2.2
    W hW hm

/-- **Chart `∞`.** The same for `ker(q - l φ)`, every `l : ℂ` (for `l = 0` see also
`exists_picZero_kernel_zero`, which needs no endomorphism). -/
theorem exists_picZero_kernel_infty (hdim : topologicalKrullDim X.left = 2)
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
    (h2 : h0 (curveOf X L t) D = 2)
    (q φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hq : q ≠ 0) (hφ : ∀ c : ℂ, φ ≠ c • q)
    (l : ℂ) (W : kernel (q - l • φ) ⟶ kernel (q - l • φ)) (hW : W ≠ 0) (hm : ¬ Mono W) :
    ∃ (P : X.left.Modules) (_ : Stacks.Ample.IsInvertibleModule X.left P)
      (u : P ⟶ kernel (q - l • φ)), cls P ∈ Faltings.picZero ℂ X ∧ u ≠ 0 ∧ u ≫ W = 0 := by
  have h := KernelsChiZero.pencil_kernel hdim hamp n hn hh0 hNS t D K hKc s hD hs q φ hq hφ
    (-l) 1 (Or.inr one_ne_zero)
  rw [show (-l) • φ + (1 : ℂ) • q = q - l • φ by module] at h
  exact exists_picZero_of_endo hdim hamp hNS h.2.1 (h.2.2.1.trans h2) h.2.2.2.1 h.2.2.2.2
    W hW hm

/-- **Chart `∞`, `l = 0`.** `ker q ≅ 𝒪_X^2` contains `𝒪_X`: a nonzero (indeed injective) map
`𝒪_X ⟶ ker q`, with `[𝒪_X] = 0 ∈ Pic⁰(X)`. -/
theorem exists_picZero_kernel_zero (hdim : topologicalKrullDim X.left = 2)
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
    (h2 : h0 (curveOf X L t) D = 2)
    {m : ℕ} (j : trivialSheaf X.left m ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact) (hq : q ≠ 0)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hφ : ∀ c : ℂ, φ ≠ c • q) :
    ∃ (P : X.left.Modules) (_ : Stacks.Ample.IsInvertibleModule X.left P) (u : P ⟶ kernel q),
      cls P ∈ Faltings.picZero ℂ X ∧ u ≠ 0 := by
  have : IsIntegral X.left := inferInstance
  obtain rfl : m = 2 := eq_two_of_shortExact hdim hamp n hn hh0 hNS t D K hKc s hD hs
    h2 j q w hS hq φ hφ
  have : Mono j := hS.mono_f
  have : Mono (kernel.lift q j w) := mono_of_mono_fac (kernel.lift_ι q j w)
  refine ⟨structureModule X.left, inferInstance,
    biprod.inl ≫ (trivialSheafSuccIso X.left 1).inv ≫ kernel.lift q j w, ?_, fun h0 => ?_⟩
  · rw [cls_unit]
    exact zero_mem _
  · have hz : IsZero (structureModule X.left) := IsZero.of_mono_eq_zero _ h0
    have h1 := rk_eq_zero_of_isZero hz
    rw [rk_unit] at h1
    exact one_ne_zero h1

end LM

end AbelianPetri.Spectral.SpectralLine
