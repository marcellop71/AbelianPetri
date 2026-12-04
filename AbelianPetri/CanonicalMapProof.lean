/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.ExtensionStableProof

/-!
# `CanonicalMap` from a nonzero map on the curve

* G1 (`divisorClass_canonical_eq_restriction`): `𝒪_C(K) ≅ L|_C` for `K` numerically canonical.
* `canonicalMap_of_nonzero`: a nonzero `E → i_*𝒪_C(K - D)` suffices (onto by `prop_3_1`).
* `canonicalNonzero_of_homTwist_pos`, `canonicalNonzero_of_quotient` (G2c).
* G2a (`mulSectionLift`): `t·` factors through `E^∨`.

`SurfaceBackground47`, `mainTheorem_of_47`: the theorem from 6 named statements, with
`CanonicalQuotientOnCurve` (a nonzero `i^*E_{C,A} → N`, `[N] + [A] = [L|_C]`) in place of
`CanonicalMap`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Zeta


namespace AbelianPetri

section G1a

variable {C : Scheme.{0}} (g : C ⟶ Spec (.of ℂ)) [IsProper g] [Smooth g] [IsCurve ℂ g]
  [IsLocallyNoetherian C]

/-- **An invertible module of degree `2γ - 2` with `H¹ ≠ 0` has the class of `ω_C`**, written
against a divisor `D'` of the class of `ω_C`: a nonzero `M → ω` (Serre duality) is mono, so
`[M] = [D' - P]` with `P ≥ 0` of degree `0`. -/
theorem picardClass_eq_of_dualizing (M : C.Modules)
    (hM : Stacks.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property M)
    (hdeg : Stacks.Picard.picardDegree g (topologicalKrullDim_le_one g)
      (Stacks.SheafOfModules.picardClass C.sheaf.obj C.ringCatSheaf.property M hM) =
        2 * (genus g : ℤ) - 2)
    (h1 : Module.finrank ℂ (cohomologyOverField ℂ g M 1) ≠ 0)
    (hω : Stacks.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property
      (Stacks.Duality.dualizingSheafOverField g))
    (D' : ClosedPoint C →₀ ℤ)
    (hD' : divisorClass g D' = Stacks.SheafOfModules.picardClass C.sheaf.obj
      C.ringCatSheaf.property _ hω) :
    Stacks.SheafOfModules.picardClass C.sheaf.obj C.ringCatSheaf.property M hM =
      divisorClass g D' := by
  have hdim1 : topologicalKrullDim C = 1 := IsCurve.topologicalKrullDim_eq_one (f := g)
  have : IsIso ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ g.appTop) := isIso_globalSections_of_isAlgClosed ℂ g
  have hωag : SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2
      (Stacks.Duality.dualizingSheafOverField g) :=
        isInvertible_dualizingSheafOverField_of_isCurve g
  have hMag : SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 M :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ M).1 hM
  have hMinv : Stacks.Ample.IsInvertibleModule C M := hM
  have hMq : M.IsQuasicoherent :=
    Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule M
  have hMc : M.IsCoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible _ M
  -- a nonzero map `M → ω`
  obtain ⟨e, -⟩ := Stacks.Duality.exists_natural_addEquiv_hom_dualizingSheafOverField g hdim1.le
  have hnt : Nontrivial (cohomologyOverField ℂ g M 1) := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact h1 (Module.finrank_zero_of_subsingleton)
  obtain ⟨v, hv⟩ := exists_ne (0 : cohomologyOverField ℂ g M 1)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Module.Dual ℂ (cohomologyOverField ℂ g M 1), ψ v ≠ 0 := by
    by_contra h
    push Not at h
    exact hv ((Module.forall_dual_apply_eq_zero_iff ℂ v).1 h)
  let φ : M ⟶ Stacks.Duality.dualizingSheafOverField g := (e M hMq).symm ψ
  have hφ : φ ≠ 0 := by
    intro h0
    have : e M hMq φ = 0 := by rw [h0, map_zero]
    rw [show e M hMq φ = ψ from (e M hMq).apply_symm_apply ψ] at this
    exact hψ (by rw [this]; rfl)
  -- it is mono
  have hmono : Mono φ :=
    @CohenMacaulayCurveSituation.mono_of_ne_zero_of_mono (cohenMacaulayCurveSituationOfIsCurve g)
      inferInstance M M hMag (𝟙 M) inferInstance hMc φ hφ
  obtain ⟨P, hP, hcl⟩ := exists_effective_class_of_mono g M _ hM hω φ D' hD'
  -- degrees
  have hdω : Stacks.Picard.picardDegree g (topologicalKrullDim_le_one g) (divisorClass g D') =
      2 * (genus g : ℤ) - 2 := by
    rw [hD']
    exact (Stacks.Picard.picardDegreeFun_picardClass g (topologicalKrullDim_le_one g) _ hω).trans
      (invertibleCurveDegree_dualizingSheafOverField_of_isInvertible ℂ g _)
  have hd1 := picardDegree_divisorClass g D'
  have hd2 := picardDegree_divisorClass g (D' - P)
  rw [hcl, hdeg] at hd2
  rw [hdω] at hd1
  have hPdeg : divDeg P = 0 := by
    have : divDeg (D' - P) = divDeg D' - divDeg P := divDeg_sub D' P
    unfold divDeg at this
    unfold divDeg
    omega
  have hP0 := eq_zero_of_nonneg_of_divDeg hP hPdeg
  rw [← hcl, hP0, sub_zero]


/-- **A numerically canonical invertible module has the class of every numerically canonical
divisor**: if `deg M = 2γ - 2` and `H¹(M) ≠ 0`, and `K` has degree `2γ - 2` and `h⁰(K) = γ`, then
`[M] = [K]` (both are `[ω_C]`). -/
theorem picardClass_eq_divisorClass_of_isCanonical (M : C.Modules)
    (hM : Stacks.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property M)
    (hdeg : Stacks.Picard.picardDegree g (topologicalKrullDim_le_one g)
      (Stacks.SheafOfModules.picardClass C.sheaf.obj C.ringCatSheaf.property M hM) =
        2 * (genus g : ℤ) - 2)
    (h1 : Module.finrank ℂ (cohomologyOverField ℂ g M 1) ≠ 0)
    (K : ClosedPoint C →₀ ℤ) (hK : IsCanonicalDivisor g K) :
    Stacks.SheafOfModules.picardClass C.sheaf.obj C.ringCatSheaf.property M hM =
      divisorClass g K := by
  have hωag : SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2
      (Stacks.Duality.dualizingSheafOverField g) :=
        isInvertible_dualizingSheafOverField_of_isCurve g
  have hω : Stacks.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property
      (Stacks.Duality.dualizingSheafOverField g) :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 hωag
  obtain ⟨D', hD'⟩ := exists_divisorClass_eq g
    (Stacks.SheafOfModules.picardClass C.sheaf.obj C.ringCatSheaf.property _ hω)
  rw [picardClass_eq_of_dualizing g M hM hdeg h1 hω D' hD']
  -- `K` itself
  set c := divisorClass g K
  let R := Stacks.Picard.picardRepresentative C.toRingedSpace c
  have hR : Stacks.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property R.obj :=
    R.property
  have hRc : Stacks.SheafOfModules.picardClass C.sheaf.obj C.ringCatSheaf.property R.obj hR = c :=
    Stacks.Picard.classOf_picardRepresentative C.toRingedSpace c
  have hdegK : Stacks.Picard.picardDegree g (topologicalKrullDim_le_one g) c =
      2 * (genus g : ℤ) - 2 := by
    rw [picardDegree_divisorClass]; exact hK.1
  have hRR := h0_sub_h1 g c
  have hh0 : (Stacks.Zeta.h0 g c : ℤ) = genus g := by
    have := hK.2
    unfold AbelianPetri.h0 at this
    rw [finrank_rrSpace] at this
    exact_mod_cast this
  have h1K : Module.finrank ℂ (cohomologyOverField ℂ g R.obj 1) ≠ 0 := by
    intro h0
    change (Stacks.Zeta.h0 g c : ℤ) - (Module.finrank ℂ (cohomologyOverField ℂ g R.obj 1) : ℤ) = _
      at hRR
    rw [h0, hh0, hdegK] at hRR
    push_cast at hRR
    omega
  have := picardClass_eq_of_dualizing g R.obj hR (by rw [hRc]; exact hdegK) h1K hω D' hD'
  rw [hRc] at this
  exact this.symm

end G1a


end AbelianPetri

namespace AbelianPetri

section G1b

variable (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]

/-- **`i^*L` on a smooth `C ∈ |L|` is numerically canonical**: it is invertible, of degree
`2g - 2 = 2n` (`χ(i^*L) = χ(L) - χ(𝒪_X) = n` and Riemann–Roch) and `H¹(C, i^*L) ≠ 0`
(`H¹(C, i^*L) ↠ H²(𝒪_X) ≅ ℂ`, as `H²(L) = 0`). -/
theorem restriction_numericallyCanonical (hdim : topologicalKrullDim X.left = 2)
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme] :
    ∃ hM : Stacks.SheafOfModules.IsInvertible
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property
        ((Scheme.Modules.pullback (curveι L t)).obj L),
      Stacks.Picard.picardDegree (curveOf X L t) (topologicalKrullDim_le_one (curveOf X L t))
          (Stacks.SheafOfModules.picardClass _ _ _ hM) =
        2 * (genus (curveOf X L t) : ℤ) - 2 ∧
      Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t)
        ((Scheme.Modules.pullback (curveι L t)).obj L) 1) ≠ 0 := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hχ : chi X L = n := by rw [chi_eq_h0 X hdim L hamp, hh0]
  have hO : ChiStructureZero X := chiStructureZero X hdim L hamp
  have hg : genus (curveOf X L t) = n + 1 :=
    (adjunction_of X hdim L hamp n hO hχ t (ne_zero_of_isCurve X L hdim t) inferInstance).2
  have hLst : Stacks.SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L :=
    ‹Stacks.Ample.IsInvertibleModule X.left L›
  have hLag : SheafOfModules.IsInvertible X.left.presheaf X.left.ringCatSheaf.2 L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).1 hLst
  set M := (Scheme.Modules.pullback (curveι L t)).obj L
  have hM : Stacks.SheafOfModules.IsInvertible
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property M :=
    Stacks.ProjectiveBundleQuotients.isInvertible_pullback_obj (curveι L t) L
  have hMag : SheafOfModules.IsInvertible
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.presheaf
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.2 M :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ M).1 hM
  have hMc : M.IsCoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible _ M
  have hpush : ((Scheme.Modules.pushforward (curveι L t)).obj M).IsCoherent :=
    @ProperCoherenceWitness.isCoherent_pushforward _ _ (curveι L t) _ _ M hMc
  have hLc : L.IsCoherent :=
    Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible X.left L
  have hOc : (SheafOfModules.unit X.left.ringCatSheaf).IsCoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent X.left
  -- the restriction sequence `0 → 𝒪_X → L → i_* i^* L → 0`
  obtain ⟨s, rfl⟩ : ∃ s : L.sections, s.eval (Opposite.op ⊤) = t :=
    ⟨_, Stacks.Divisors.sectionsOfTop_eval_top L t⟩
  have hs := AlgebraicGeometry.isRegularSection_of_eval_top_ne_zero L s
    (ne_zero_of_isCurve X L hdim _)
  have : Mono (L.unitHomEquiv.symm s) := hs
  obtain ⟨hz, hS⟩ := Stacks.Tag0C6KSectionIdeal.shortExact_zeroScheme X.left L s
  set S := ShortComplex.mk (L.unitHomEquiv.symm s) (Stacks.RegularSectionSequence.restrictionUnit
    (Stacks.RegularSectionSequence.zeroScheme X.left L (s.eval (Opposite.op ⊤))) L) hz
  have h3 : S.X₃ = (Scheme.Modules.pushforward (curveι L _)).obj M := rfl
  refine ⟨hM, ?_, ?_⟩
  · -- degree
    have hchi := chi_add_of_shortExact hS hOc hLc (h3 ▸ hpush)
    change chi X L = chi X (SheafOfModules.unit X.left.ringCatSheaf) +
      chi X ((Scheme.Modules.pushforward (curveι L _)).obj M) at hchi
    have hO' : chi X (SheafOfModules.unit X.left.ringCatSheaf) = 0 := hO
    have hdimC : topologicalKrullDim
        (Stacks.RegularSectionSequence.zeroScheme X.left L (s.eval (Opposite.op ⊤))).subscheme
        ≤ 1 := (IsCurve.topologicalKrullDim_eq_one (curveOf X L _)).le
    have : IsIso ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (curveOf X L (s.eval (Opposite.op ⊤))).appTop) :=
      isIso_globalSections_of_isAlgClosed ℂ (curveOf X L _)
    have hp := eulerCharacteristic_pushforward_of_isClosedImmersion ℂ (curveι L _) X.hom M hMc
      hpush
    have hrr := @eulerCharacteristic_eq_invertibleCurveDegree_add_one_sub_genus ℂ _ _
      (curveOf X L _) _ hdimC _ M hMag hMc
    have e1 : chi X ((Scheme.Modules.pushforward (curveι L _)).obj M) =
        eulerCharacteristic ℂ (curveOf X L _) M := hp
    rw [Stacks.Picard.picardDegree_apply]
    refine (Stacks.Picard.picardDegreeFun_picardClass (curveOf X L _)
      (topologicalKrullDim_le_one (curveOf X L (s.eval (Opposite.op ⊤)))) M hM).trans ?_
    rw [hχ, hO', e1, hrr, hg] at hchi
    rw [hg]
    push_cast at hchi ⊢
    have : invertibleCurveDegree ℂ (curveOf X L _) hdimC M =
        invertibleCurveDegree ℂ (curveOf X L _) (topologicalKrullDim_le_one (curveOf X L _)) M :=
      rfl
    linarith
  · -- `H¹ ≠ 0`
    rw [show curveOf X L (s.eval (Opposite.op ⊤)) = curveι L _ ≫ X.hom from rfl,
      finrank_cohomologyOverField_pushforward_of_isClosedImmersion ℂ (curveι L _) X.hom M 1]
    obtain ⟨d, -, -, -, hex⟩ := exists_cohomologyOverField_longExactSequence ℂ X.hom hS
    have hfinL := finiteDimensional_cohomologyOverField_of_isProper ℂ X.hom L 2
    have hL2 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 2) = 0 :=
      finrank_cohomology_eq_zero_of_pos X hdim L hamp 2 (by norm_num)
    have hsub : Subsingleton (cohomologyOverField ℂ X.hom L 2) :=
      Module.finrank_zero_iff.1 hL2
    have hO2 : Module.finrank ℂ
        (cohomologyOverField ℂ X.hom (SheafOfModules.unit X.left.ringCatSheaf) 2) = 1 :=
      hi_unit_two X L hamp hdim
    have hsurj : Function.Surjective (d 1) := fun y =>
      (hex 1 y).1 (Subsingleton.elim _ _)
    have hfin3 := finiteDimensional_cohomologyOverField_of_isProper ℂ X.hom
      ((Scheme.Modules.pushforward (curveι L _)).obj M) 1
    intro h0
    have hsub3 : Subsingleton (cohomologyOverField ℂ X.hom
        ((Scheme.Modules.pushforward (curveι L _)).obj M) 1) := Module.finrank_zero_iff.1 h0
    have : Subsingleton (cohomologyOverField ℂ X.hom (SheafOfModules.unit X.left.ringCatSheaf) 2) :=
      ⟨fun a b => by
        obtain ⟨a', rfl⟩ := hsurj a
        obtain ⟨b', rfl⟩ := hsurj b
        rw [@Subsingleton.elim _ hsub3 a' b']⟩
    rw [Module.finrank_zero_of_subsingleton] at hO2
    exact absurd hO2 (by norm_num)

end G1b

end AbelianPetri

namespace AbelianPetri

/-- **G1: `𝒪_C(K) ≅ L|_C`.** For a smooth `C = Z(t) ∈ |L|` on the abelian surface and `K` a
(numerically) canonical divisor on `C`, the class of `K` is the class of `i^*L`. -/
theorem divisorClass_canonical_eq_restriction (X : Over (Spec (.of ℂ))) [GrpObj X]
    [IsAbelianVariety ℂ X] (hdim : topologicalKrullDim X.left = 2)
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hK : IsCanonicalDivisor (curveOf X L t) K) :
    ∃ hM : Stacks.SheafOfModules.IsInvertible
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property
        ((Scheme.Modules.pullback (curveι L t)).obj L),
      Stacks.SheafOfModules.picardClass _ _ _ hM = divisorClass (curveOf X L t) K := by
  obtain ⟨hM, hdeg, h1⟩ := restriction_numericallyCanonical X hdim L hamp n hh0 t
  exact ⟨hM, picardClass_eq_divisorClass_of_isCanonical (curveOf X L t) _ hM hdeg h1 K hK⟩

end AbelianPetri



namespace AbelianPetri

/-- **The residual gap of `CanonicalMap`**: there is SOME nonzero
`φ : E_{C,A} → i_*𝒪_C(K - D)`. (Surjectivity then comes for free from Prop 3.1.) -/
def CanonicalNonzero (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections),
    IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
    IsLMData L t D s →
    ∃ φ : lmE _ s ⟶ pushedLineBundle L t (K - D), φ ≠ 0

/-- **`CanonicalMap` from a nonzero map**, in the setting: every nonzero
`φ : E → i_*(A^∨ ⊗ K_C)` is onto (`prop_3_1`), given the named statements `DegreeDivisible`,
`BogomolovSemistable`, `LMStability` (all already hypotheses of `mainTheorem_of_42`). -/
theorem canonicalMap_of_nonzero (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]
    (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ)
    (hn : 2 ≤ n) (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hdiv : DegreeDivisible X L) (hBog : BogomolovSemistable X L) (hS : LMStability X L)
    (hnz : CanonicalNonzero X L) : CanonicalMap X L := by
  intro t _ _ _ _ D K s hKc hD hs
  have hχ : chi X L = n := by rw [chi_eq_h0 X hdim L hamp, hh0]
  have hO : ChiStructureZero X := chiStructureZero X hdim L hamp
  have hE : LMStableE X L n := lmStableE_of X hdim L hamp n hχ hS
  have hK : ElementaryKernel X L n := elementaryKernel_of X hdim L hamp n hO hχ hE
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hImg : ImageOnCurve X L := imageOnCurve X L
  have hAdj : Adjunction X L n := adjunction_of X hdim L hamp n hO hχ
  have hg : genus (curveOf X L t) = n + 1 :=
    (hAdj t (ne_zero_of_isCurve X L hdim t) inferInstance).2
  have hχpos : 0 < chi X L := by rw [hχ]; exact_mod_cast (by omega : 0 < n)
  obtain ⟨φ, hφ⟩ := hnz t D K s hKc hD hs
  exact ⟨φ, prop_3_1 X L n hdiv hχpos hE hK hBog hImg t hg D K hKc s hD hs φ hφ, hφ⟩


-- the unused hypothesis is part of the statement, which is not changed
set_option linter.unusedVariables false in
/-- A positive `h⁰(C, B ⊗ i^*D')`, `D' ≅ E^∨`, gives a nonzero `E ⟶ i_* B`. -/
theorem exists_ne_zero_of_finrank_pos {C Y : Scheme.{0}} (i : C ⟶ Y) (p : Y ⟶ Spec (.of ℂ))
    [IsProper (i ≫ p)] [IsLocallyNoetherian C] (E D' : Y.Modules)
    (hE : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} E)
    (e : D' ≅ Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf E) (B : C.Modules)
    [hB : AlgebraicGeometry.SheafOfModules.IsInvertible C.toRingedSpace.presheaf
      (structureSheafRing C.toRingedSpace).property B]
    (hpos : 0 < Module.finrank ℂ (cohomologyOverField ℂ (i ≫ p)
      (Scheme.Modules.tensorProductModule _ B ((Scheme.Modules.pullback i).obj D')) 0)) :
    ∃ φ : E ⟶ (Scheme.Modules.pushforward i).obj B, φ ≠ 0 := by
  let f : (Scheme.Modules.pullback i).obj D' ≅
      Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf ((Scheme.Modules.pullback i).obj E) :=
    (Scheme.Modules.pullback i).mapIso e ≪≫ Stacks.FundamentalGroup.pullbackDualSheafIso i _ hE
  rw [finrank_cohomologyOverField_eq_of_iso ℂ (i ≫ p)
    (((Stacks.SheafOfModules.Tensor.sheafTensor _).obj B).mapIso f)] at hpos
  let := Scheme.Modules.linearOverBase p
  let eqv := h0TwistLinearEquiv i p E hE B
  have hpos' : 0 < Module.finrank ℂ (E ⟶ (Scheme.Modules.pushforward i).obj B) := by
    rw [← eqv.finrank_eq]; exact hpos
  by_contra hne
  push Not at hne
  have : Subsingleton (E ⟶ (Scheme.Modules.pushforward i).obj B) :=
    ⟨fun a b => (hne a).trans (hne b).symm⟩
  rw [Module.finrank_zero_of_subsingleton] at hpos'
  exact lt_irrefl 0 hpos'

/-- **The gap as a number**: `CanonicalNonzero` from `h⁰(C, 𝒪_C(K - D) ⊗ i^*E^∨) > 0`
(i.e. `homTwist > 0`), on the abelian surface. -/
theorem canonicalNonzero_of_homTwist_pos (X : Over (Spec (.of ℂ))) [GrpObj X]
    [IsAbelianVariety ℂ X] (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L]
    (hpos : ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)]
      [IsCurve ℂ (curveOf X L t)]
      [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
      (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
      (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections),
      IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
      IsLMData L t D s → 0 < homTwist L t D K s) :
    CanonicalNonzero X L := by
  intro t _ _ _ _ D K s hKc hD hs
  have : Smooth X.hom := smooth_hom X
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hF := isFiniteLocallyFree_lmDual_of_isLMData hdim L t D s hs
  have hc : (lmDual _ s).IsCoherent :=
    @Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFiniteLocallyFree X.left _ _ hF
  have hr : Stacks.AlgebraicGeometry.ReflexiveModules.IsReflexive (lmDual _ s) :=
    (@isReflexive_iff_isFiniteLocallyFree_of_isRegular_of_dim_le_two X.left
      (isRegular_of_smooth_over_field X.hom) hdim.le _ hc).2 hF
  have hE := isFiniteLocallyFree_lmE X hdim s hc
  have e : lmDual _ s ≅ Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf (lmE _ s) :=
    @asIso _ _ _ _ (Stacks.AlgebraicGeometry.ReflexiveModules.toDoubleDual (lmDual _ s)) hr
  have hp := hpos t D K s hKc hD hs
  have hB := (Stacks.Picard.picardRepresentative _
      (divisorClass (curveOf X L t) (K - D))).property.toAlgebraicGeometry
  unfold homTwist at hp
  exact exists_ne_zero_of_finrank_pos (curveι L t) X.hom (lmE _ s) (lmDual _ s) hE e
    (lineBundle L t (K - D)) (hB := hB) hp


end AbelianPetri


section G2aSec
open MonoidalCategory


/-- The tensor product sheaf as a monoidal structure (as in `ZeroSchemeExactSequenceTwist`). -/
noncomputable local instance canmapModulesMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

namespace AbelianPetri

section G2a

variable {X : Scheme.{0}} (L : X.Modules)
  [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
  (s : L.sections) (hs : IsRegularSection X.sheaf.obj X.ringCatSheaf.property s)
  (M : X.Modules) [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M]
  (α : (M ⊗ L : X.Modules) ≅ SheafOfModules.unit X.ringCatSheaf)

/-- Multiplication by `s`, `M → 𝒪_X` for `M ⊗ L ≅ 𝒪_X` (the ideal sheaf of `Z(s)`). -/
noncomputable abbrev mulSection : M ⟶ SheafOfModules.unit X.ringCatSheaf :=
  ((MonoidalCategory.rightUnitor M).inv ≫ MonoidalCategory.whiskerLeft M (L.unitHomEquiv.symm s)) ≫
    α.hom

include hs in
/-- **`s` kills every module pushed forward from `Z(s)`**: for every `f : 𝒪_X → i_* A'`,
`(s·) ≫ f = 0`. `f` factors through the unit `𝒪_X → i_* i^* 𝒪_X`, and `(s·)` followed by the unit
is zero by the twisted restriction sequence `0 → M → M ⊗ L → i_* i^*(M ⊗ L) → 0`. -/
theorem mulSection_comp_eq_zero
    (A' : (Stacks.RegularSectionSequence.zeroScheme X L (s.eval (Opposite.op ⊤))).subscheme.Modules)
    (f : SheafOfModules.unit X.ringCatSheaf ⟶ (Scheme.Modules.pushforward
      (Stacks.RegularSectionSequence.zeroScheme X L (s.eval (Opposite.op ⊤))).subschemeι).obj A') :
    mulSection L s M α ≫ f = 0 := by
  let i := (Stacks.RegularSectionSequence.zeroScheme X L (s.eval (Opposite.op ⊤))).subschemeι
  obtain ⟨h, -⟩ := shortExact_zeroScheme_twist_of_isRegularSection X L s hs M
  let adj := Scheme.Modules.pullbackPushforwardAdjunction i
  have hf : f = adj.unit.app _ ≫ (Scheme.Modules.pushforward i).map ((adj.homEquiv _ _).symm f) :=
    ((adj.homEquiv _ _).apply_symm_apply f).symm.trans
      (adj.homEquiv_unit (SheafOfModules.unit X.ringCatSheaf) A' ((adj.homEquiv _ _).symm f))
  let a : M ⟶ M ⊗ L :=
    (MonoidalCategory.rightUnitor M).inv ≫ MonoidalCategory.whiskerLeft M (L.unitHomEquiv.symm s)
  have ha : a ≫ adj.unit.app (M ⊗ L) = 0 := h
  have hu : mulSection L s M α ≫ adj.unit.app _ = 0 := by
    have e1 : mulSection L s M α ≫ adj.unit.app _ = a ≫ (α.hom ≫ adj.unit.app _) :=
      Category.assoc _ _ _
    have e2 : α.hom ≫ adj.unit.app (SheafOfModules.unit X.ringCatSheaf) =
        adj.unit.app (M ⊗ L) ≫ (Scheme.Modules.pushforward i).map
          ((Scheme.Modules.pullback i).map α.hom) := (adj.unit_naturality α.hom).symm
    rw [e1]
    exact (congrArg (a ≫ ·) e2).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) ha).trans zero_comp))
  exact (congrArg (mulSection L s M α ≫ ·) hf).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) hu).trans zero_comp))

end G2a

variable {X : Over (Spec (.of ℂ))} (L : X.left.Modules)
  [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L]

/-- **G2, first step: `t·` factors through `E^∨`.** For `s` a regular section of `L`, any
`c : 𝒪_X → 𝒪_X^h` and any sections `σ` of a module pushed forward from `Z(s)`, the composite
`L^∨ →(t·) 𝒪_X →c 𝒪_X^h` lands in `E^∨ = ker(𝒪_X^h → i_*A)`. -/
noncomputable def mulSectionLift (s : L.sections)
    (hs : IsRegularSection X.left.sheaf.obj X.left.ringCatSheaf.property s) (M : X.left.Modules)
    [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property M]
    (α : (M ⊗ L : X.left.Modules) ≅ SheafOfModules.unit X.left.ringCatSheaf)
    (A' : (Stacks.RegularSectionSequence.zeroScheme X.left L
      (s.eval (Opposite.op ⊤))).subscheme.Modules) {h : ℕ}
    (σ : Fin h → ((Scheme.Modules.pushforward (Stacks.RegularSectionSequence.zeroScheme X.left L
      (s.eval (Opposite.op ⊤))).subschemeι).obj A').sections)
    (c : SheafOfModules.unit X.left.ringCatSheaf ⟶ SheafOfModules.free (Fin h)) :
    M ⟶ lmDual _ σ :=
  kernel.lift (evalMap _ σ) (mulSection L s M α ≫ c) (by
    exact (Category.assoc _ _ _).trans (mulSection_comp_eq_zero L s hs M α A' (c ≫ evalMap _ σ)))

theorem mulSectionLift_ι (s : L.sections)
    (hs : IsRegularSection X.left.sheaf.obj X.left.ringCatSheaf.property s) (M : X.left.Modules)
    [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property M]
    (α : (M ⊗ L : X.left.Modules) ≅ SheafOfModules.unit X.left.ringCatSheaf)
    (A' : (Stacks.RegularSectionSequence.zeroScheme X.left L
      (s.eval (Opposite.op ⊤))).subscheme.Modules) {h : ℕ}
    (σ : Fin h → ((Scheme.Modules.pushforward (Stacks.RegularSectionSequence.zeroScheme X.left L
      (s.eval (Opposite.op ⊤))).subschemeι).obj A').sections)
    (c : SheafOfModules.unit X.left.ringCatSheaf ⟶ SheafOfModules.free (Fin h)) :
    mulSectionLift L s hs M α A' σ c ≫ kernel.ι (evalMap _ σ) = mulSection L s M α ≫ c := by
  unfold mulSectionLift
  exact kernel.lift_ι (evalMap _ σ) (mulSection L s M α ≫ c) _

end AbelianPetri


end G2aSec


namespace AbelianPetri

/-- **G2b, the remaining gap**: on the curve, the restriction `i^*E_{C,A}` has a nonzero map to an
invertible `N` with `[N] + [A] = [L|_C]` (classically `N = A^∨ ⊗ L|_C`, the restriction of the
canonical map). -/
def CanonicalQuotientOnCurve (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections),
    IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
    IsLMData L t D s →
    ∃ (N : (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules)
      (hN : Stacks.SheafOfModules.IsInvertible
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property N)
      (hM : Stacks.SheafOfModules.IsInvertible
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property
        ((Scheme.Modules.pullback (curveι L t)).obj L)),
      (Stacks.SheafOfModules.picardClass _ _ N hN :
          Stacks.Picard.ofScheme (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme) +
          divisorClass (curveOf X L t) D =
        (Stacks.SheafOfModules.picardClass _ _ _ hM :
          Stacks.Picard.ofScheme (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme) ∧
      ∃ ψ : (Scheme.Modules.pullback (curveι L t)).obj (lmE _ s) ⟶ N, ψ ≠ 0

/-- **G2c**: `CanonicalNonzero` from `CanonicalQuotientOnCurve`, through G1 (`[L|_C] = [K]`), so
`N ≅ 𝒪_C(K - D)`, and the pullback–pushforward adjunction. -/
theorem canonicalNonzero_of_quotient (X : Over (Spec (.of ℂ))) [GrpObj X]
    [IsAbelianVariety ℂ X] (hdim : topologicalKrullDim X.left = 2)
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hq : CanonicalQuotientOnCurve X L) : CanonicalNonzero X L := by
  intro t _ _ _ _ D K s hKc hD hs
  obtain ⟨N, hN, hM, hcl, ψ, hψ⟩ := hq t D K s hKc hD hs
  obtain ⟨hM', hK⟩ := divisorClass_canonical_eq_restriction X hdim L hamp n hh0 t K hKc
  have hNcl : (Stacks.SheafOfModules.picardClass _ _ N hN :
      Stacks.Picard.ofScheme (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme) =
      divisorClass (curveOf X L t) (K - D) := by
    rw [map_sub]; exact eq_sub_of_add_eq (hcl.trans (by exact hK))
  let B := Stacks.Picard.picardRepresentative _ (divisorClass (curveOf X L t) (K - D))
  have hB : Stacks.SheafOfModules.IsInvertible
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property B.obj :=
    B.property
  have hBcl : Stacks.SheafOfModules.picardClass _ _ B.obj hB =
      divisorClass (curveOf X L t) (K - D) :=
    Stacks.Picard.classOf_picardRepresentative _ _
  obtain ⟨e⟩ :=
    (Stacks.SheafOfModules.picardClass_eq_iff _ _ N B.obj hN hB).1 (hNcl.trans hBcl.symm)
  let Bm : (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules := B.obj
  let e' : N ≅ Bm := e
  let adj := Scheme.Modules.pullbackPushforwardAdjunction (curveι L t)
  refine ⟨adj.homEquiv _ _ (ψ ≫ e'.hom), fun h0 => hψ ?_⟩
  have hz : adj.homEquiv _ _
      (0 : (Scheme.Modules.pullback (curveι L t)).obj (lmE _ s) ⟶ Bm) = 0 := by
    rw [adj.homEquiv_unit, Functor.map_zero, comp_zero]
  have h1 : ψ ≫ e'.hom = 0 := (adj.homEquiv _ _).injective (h0.trans hz.symm)
  calc ψ = (ψ ≫ e'.hom) ≫ e'.inv := by rw [Category.assoc, e'.hom_inv_id, Category.comp_id]
    _ = 0 := by rw [h1, zero_comp]

end AbelianPetri

namespace AbelianPetri

/-- **`CanonicalMap` from `CanonicalQuotientOnCurve` and `BogomolovSemistable`** in the setting. -/
theorem canonicalMap_of_quotient (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]
    (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L)
    (n : ℕ) (hn : 2 ≤ n) (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (hBog : BogomolovSemistable X L) (hq : CanonicalQuotientOnCurve X L) : CanonicalMap X L := by
  have : IsProper X.hom := inferInstance
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : Smooth X.hom := smooth_hom X
  have : IsNormal X.left := isNormal_of_smooth_over_field X.hom
  have hpos : 0 < chi X L := by
    rw [chi_eq_h0 X hdim L hamp, hh0]
    exact_mod_cast (by omega : 0 < n)
  have hdiv := degreeDivisible X hdim L hamp n hn hh0 hNS
  exact canonicalMap_of_nonzero X hdim L hamp n hn hh0 hdiv hBog
    (lmStability_of X hdim L hamp hpos hdiv
      (flatInTrivial hdim hamp (chiStructureZero X hdim L hamp)))
    (canonicalNonzero_of_quotient X hdim L hamp n hh0 hq)

/-- The 6 named statements, with `CanonicalQuotientOnCurve` in place of `CanonicalMap`. -/
def SurfaceBackground47 (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ) : Prop :=
  BogomolovSemistable X L ∧ MukaiKernelHomogeneous X L ∧ CanonicalQuotientOnCurve X L ∧
    Prop314 X L ∧ Prop315 X L ∧ InfinitesimalCriterion X L n

/-- **The thesis's theorem from 6 named statements**, the construction now on the curve. -/
theorem mainTheorem_of_47
    (hX : ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
      topologicalKrullDim X.left = 2 →
      ∀ (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L],
      Scheme.Modules.IsAmple X.left L →
      ∀ n : ℕ, 2 ≤ n → Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n →
      (∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) →
      SurfaceBackground47 X L n) :
    MainTheorem :=
  mainTheorem_of_46 fun X _ _ hdim L _ hamp n hn hh0 hNS => by
    obtain ⟨hBog, hM, hq, h314, h315, h1⟩ := hX X hdim L hamp n hn hh0 hNS
    exact ⟨hBog, hM, canonicalMap_of_quotient X hdim L hamp n hn hh0 hNS hBog hq, h314, h315, h1⟩

end AbelianPetri
