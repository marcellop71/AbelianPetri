/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.SurfaceDuality
import MMP.AlgebraicGeometry.Vanishing.KodairaComplex
import StacksFrontier.AlgebraicGeometry.Duality.CohomologyHypercohomology

/-!
# Kodaira vanishing on the abelian surface, and `χ(L) = h⁰(L)`

For `L` ample on the abelian surface `X`, `H^i(X, L) = 0` for `i > 0`
(`finrank_cohomology_eq_zero_of_pos`): Serre duality turns `H^i(L)` into `H^{2-i}(K_X ⊗ L⁻¹)`,
`K_X ⊗ L⁻¹ ≅ L⁻¹ ≅ L^∨` (`canonical_iso_unit`, `tensorInverseIsoDualSheaf`), and Kodaira
vanishing (`MMP.Mori.subsingleton_derivedCohomologyOverField_dualSheaf_of_isAmple_complex`)
kills `H^j(L^∨)` for `j < 2`. Hence `χ(L) = h⁰(L)` (`chi_eq_h0`), which removes `χ(H) = n`
from the named statements (`mainTheorem_of_33`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.SheafOfModules.Invertible

namespace AbelianPetri

variable (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]

/-- **Kodaira vanishing on the abelian surface**: `H^i(X, L) = 0` for `i > 0` and `L` ample
(Kodaira: `H^j(L^∨) = 0` for `j < 2`, Serre duality with `K_X ≅ 𝒪_X`). -/
theorem finrank_cohomology_eq_zero_of_pos (hdim : topologicalKrullDim X.left = 2)
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
    (hamp : Scheme.Modules.IsAmple X.left L) (i : ℕ) (hi : 0 < i) :
    Module.finrank ℂ (cohomologyOverField ℂ X.hom L i) = 0 := by
  have := isProjectiveVariety X L hamp
  have := smoothOfRelativeDimension_two X hdim
  have hsmooth : Smooth X.hom := smooth_hom X
  have S := Faltings.finrank_cohomologyOverField_eq_finrank_cohomologyOverField_canonical_twist
    ℂ X.hom L i
  rw [ite_eq_left (by omega), Int.toNat_natCast] at S
  rw [S]
  by_cases h2 : 0 ≤ 2 - (i : ℤ)
  swap
  · rw [ite_eq_right h2]
  rw [ite_eq_left h2]
  obtain ⟨eK⟩ := canonical_iso_unit X hdim
  let e : twistedSheaf (Scheme.Modules.exteriorPower X.hom.relativeDifferentials 2)
      (fun _ : Fin 1 => L) (fun _ => -1) ≅ invL X L :=
    tensorProductIso X.left.presheaf X.left.ringCatSheaf.2 eK (Iso.refl _) ≪≫
      tensorProductLeftUnitor X.left.presheaf X.left.ringCatSheaf.2 _
  let d : invL X L ≅ Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf L :=
    tensorInverseIsoDualSheaf X.left.presheaf
      (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X.left) L (invL X L)
      (tensorProductBraiding X.left.presheaf X.left.ringCatSheaf.2 _ _ ≪≫
        tensorPowerSuccIso X.left.presheaf X.left.ringCatSheaf.2 L (-1) ≪≫
        tensorPowerReindex X.left.presheaf X.left.ringCatSheaf.2 L (by norm_num : (-1 : ℤ) + 1 = 0))
  rw [finrank_cohomologyOverField_eq_of_iso ℂ X.hom (e ≪≫ d)]
  have hK := MMP.Mori.subsingleton_derivedCohomologyOverField_dualSheaf_of_isAmple_complex X.hom
    ((MMP.Mori.isSmoothScheme_iff X.hom).2 hsmooth) 2 (by rw [hdim]; rfl) L
    ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X.left L).1 hamp)
    ((2 - (i : ℤ)).toNat : ℤ) (by omega)
  have hiso := Stacks.Duality.cohomologyOverFieldIsoDerivedCohomologyOverField ℂ X.hom
    (Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf L) (2 - (i : ℤ)).toNat
  have : Subsingleton (cohomologyOverField ℂ X.hom
      (Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf L) (2 - (i : ℤ)).toNat) :=
    hiso.toLinearEquiv.toEquiv.subsingleton_congr.2 hK
  exact Module.finrank_zero_of_subsingleton

/-- **`χ(L) = h⁰(L)`** for `L` ample on the abelian surface. -/
theorem chi_eq_h0 (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L) :
    chi X L = Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hLc : L.IsCoherent :=
    Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible X.left L
  have h := eulerCharacteristic_eq_of_finrank_eq_zero' ℂ X.hom L
    (fun n hn => finrank_cohomology_eq_zero_of_pos X hdim L hamp n (by omega))
  rw [finrank_cohomology_eq_zero_of_pos X hdim L hamp 1 one_pos,
    finrank_cohomology_eq_zero_of_pos X hdim L hamp 2 two_pos] at h
  simp only [Nat.cast_zero, sub_zero, add_zero] at h
  exact h

/-- `SurfaceBackground32` without `chi X L = n`. -/
def SurfaceBackground33 (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ) : Prop :=
  Adjunction X L n ∧ DegreeDivisible X L ∧ BogomolovSemistable X L ∧
    LMConstruction X L n ∧ FlatInTrivial X L ∧
    ChiStructureZero X ∧ CurveQuotientZeroDim X L ∧
    LMStableE X L n ∧ ElementaryKernel X L n ∧
    ImageOnCurve X L ∧ MukaiKernelHomogeneous X L ∧ CanonicalMap X L ∧ Prop314 X L ∧
    ExtensionStable X L ∧ Prop315 X L ∧ MonoEndIsIso X ∧ HomCount X L ∧
    InfinitesimalCriterion X L n

/-- **The thesis's theorem from the named statements**, with `χ(L) = n` proved. -/
theorem mainTheorem_of_33
    (hX : ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
      topologicalKrullDim X.left = 2 →
      ∀ (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L],
      Scheme.Modules.IsAmple X.left L →
      ∀ n : ℕ, 2 ≤ n → Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n →
      (∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) →
      SurfaceBackground33 X L n) :
    MainTheorem :=
  mainTheorem_of_32 fun X _ _ hdim L _ hamp n hn hh0 hNS => by
    obtain ⟨hAdj, hdiv, hBog, hcon, hF, hO, hZ, hE, hKer, hImg, hM,
      hcan, h314, hext, h315, hME, hcount, h1⟩ := hX X hdim L hamp n hn hh0 hNS
    exact ⟨hAdj, by rw [chi_eq_h0 X hdim L hamp, hh0], hdiv, hBog, hcon, hF, hO, hZ, hE, hKer,
      hImg, hM, hcan, h314, hext, h315, hME, hcount, h1⟩

end AbelianPetri
