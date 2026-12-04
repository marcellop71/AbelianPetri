/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.KLMumford
import StacksFrontier.AlgebraicGeometry.Perfect.CohomologyAndBaseChangeVanishing
import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.AffineBaseCohomology
import StacksFrontier.AlgebraicGeometry.HigherDirectImage.Basic
import StacksFrontier.AlgebraicGeometry.Variety.Curve.SectionDegree
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.DivisorIntersectionProper
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.ClosedImmersionTransport

/-!
# Mumford's vanishing on `X × X`

A nontrivial `P ∈ Pic⁰(X)` has no cohomology (Mumford §8 (vii), `hi_eq_zero`). Hence
`Hⁿ(X × X, M) = 0` for `n ≠ 2` (`globalVanishM`, through the shear and Künneth along `pr₂`), the
fibres of `M` over `a ∉ K(L)` have no cohomology (`hi_fibreBundle_eq_zero`), and cohomology and base
change in its vanishing form over an affine Noetherian base (`CBC.exists_away_isZero`, Stacks
07VK/0BDK). With `MumfordBaseChange` (the same along `pr₁`) and `K(L)` finite, every `Rᵠ pr₁_* M`
is supported on finitely many closed points (`rqSuppFinite`).
-/

open AlgebraicGeometry CategoryTheory Opposite Topology Stacks.SheafOfModules.Invertible

namespace AbelianPetri.KLVanish

open ExceptionalCurveContraction DegDiv LengthBoundProof BasePointsClosedProof

section Dual

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  (P : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P]

omit [GrpObj X] [IsAbelianVariety ℂ X] in
/-- `invL P` is invertible, in the scheme spelling. -/
theorem isInvertibleModule_invL : Stacks.Ample.IsInvertibleModule X.left (invL X P) :=
  (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 inferInstance

omit [GrpObj X] [IsAbelianVariety ℂ X] in
/-- `[P⁻¹] = -[P]`. -/
theorem cls_invL :
    haveI := isInvertibleModule_invL P
    cls (invL X P) = -cls P := by
  have := isInvertibleModule_invL P
  have hT : Stacks.Ample.IsInvertibleModule X.left (tens X.left (invL X P) P) :=
    Stacks.SheafOfModules.isInvertible_tensorSheaf _ _ _ _
  have h := Stacks.SheafOfModules.picardClass_tensorSheaf X.left.presheaf
    (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) (invL X P) P
    (Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ inferInstance)
    (Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ inferInstance)
    (Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ hT)
  have h0 : cls (tens X.left (invL X P) P) = 0 :=
    (Stacks.SheafOfModules.picardClass_eq_zero_iff _ _ _ _).2 ⟨invLTensorIso X P⟩
  change cls (invL X P) + cls P = cls (tens X.left (invL X P) P) at h
  rw [h0] at h
  exact eq_neg_of_add_eq_zero_left h

end Dual

section Setting

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  (hdim : topologicalKrullDim X.left = ((2 : ℕ) : WithBot ℕ∞))
  (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
  (hamp : Scheme.Modules.IsAmple X.left L)
  (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)

include hamp hNS in
/-- `(L · p) = 0` for `p ∈ Pic⁰`. -/
theorem β_cls_picZero {p : Stacks.Picard.ofScheme X.left} (hp : p ∈ Faltings.picZero ℂ X) :
    β X hdim.le (cls L) p = 0 := by
  obtain ⟨m0, hm0⟩ := hNS (Stacks.Picard.schemePullbackClassHom (invX (X := X)).left (cls L))
  exact β_picZero_right hdim.le (hasCube X) hdim (cls L) (β_cls_pos hdim L L hamp hamp)
    (β_inv_pos hdim L hamp) m0 hm0 hp

/-- A nowhere vanishing section trivialises `P`. -/
theorem cls_eq_zero_of_isEmpty (P : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P]
    (s : Γ(P, ⊤)) (hs : s ≠ 0) (he : IsEmpty (zeroScheme X.left P s).subscheme) : cls P = 0 := by
  have hev := Stacks.SheafOfModules.sectionsOfTop_eval_top P s
  have hsupp : (zeroScheme X.left P s).supportSet = ∅ := by
    rw [show ∀ D : X.left.IdealSheafData, D.supportSet = (D.support : Set X.left) from fun _ => rfl,
      ← Scheme.IdealSheafData.range_subschemeι]
    exact Set.range_eq_empty _
  have hnv := nonvanishingLocus_eq_compl_supportSet_zeroScheme P
    (Stacks.SheafOfModules.sectionsOfTop P s) (by rw [hev]; exact hs)
  rw [hev, hsupp, Set.compl_empty] at hnv
  have hiso := isIso_unitHomEquiv_symm_of_nonvanishingLocus_eq_univ P _ hnv
  exact (Stacks.SheafOfModules.picardClass_eq_zero_iff _ _ _ _).2
    ⟨(asIso (P.unitHomEquiv.symm (Stacks.SheafOfModules.sectionsOfTop P s))).symm⟩

include hdim hamp hNS in
/-- **`h⁰(P) = 0`**: a nonzero section of `P ∈ Pic⁰`, `P ≄ 𝒪`, would cut out a curve `D` with
`(L · D) > 0`, while `(L · P) = 0`. -/
theorem section_eq_zero (P : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P]
    (hp : cls P ∈ Faltings.picZero ℂ X) (hne : cls P ≠ 0) (s : Γ(P, ⊤)) : s = 0 := by
  by_contra hs
  rcases isEmpty_or_nonempty (zeroScheme X.left P s).subscheme with he | hne'
  · exact hne (cls_eq_zero_of_isEmpty P s hs he)
  have := Koszul.isEffectiveCartierDivisor_zeroScheme P s hs
  have h1 := dim_zeroScheme hdim P s hs
  have hpos := intersectionNumber_pos ℂ X.hom (zeroScheme X.left P s).subschemeι 1 h1
    (fun t : Fin 1 => ![P, L] t.succ) (fun j => by fin_cases j; exact hamp)
  have h0 := β_cls_picZero hdim L hamp hNS hp
  rw [β_comm, β_cls,
    intersectionNumber_eq_of_isEffectiveCartierDivisor' ℂ X.hom (𝟙 X.left) 1 hdim.le ![P, L]
      (zeroScheme X.left P s) (Koszul.nonempty_iso_zeroScheme P s hs).some,
    intersectionNumber_congr_immersion ℂ X.hom (Category.comp_id _)] at h0
  omega

include hdim hamp hNS in
/-- `h⁰(P) = 0` for `P ∈ Pic⁰` nontrivial. -/
theorem hi_zero (P : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P]
    (hp : cls P ∈ Faltings.picZero ℂ X) (hne : cls P ≠ 0) : hi X P 0 = 0 := by
  unfold hi
  let e := cohomologyOverFieldZeroIsoSections ℂ X.hom P
  have : Subsingleton (cohomologyOverField ℂ X.hom P 0) := by
    refine ⟨fun a b => ?_⟩
    have key : ∀ h : cohomologyOverField ℂ X.hom P 0, h = 0 := by
      intro h
      have h0 := section_eq_zero hdim L hamp hNS P hp hne (e.hom.hom h)
      have := congrArg e.inv.hom h0
      rw [← ModuleCat.comp_apply, e.hom_inv_id, ModuleCat.id_apply] at this
      exact this.trans (LinearMap.map_zero _)
    rw [key a, key b]
  exact Module.finrank_zero_of_subsingleton

include hdim hamp in
/-- **Serre duality for an invertible `P`** (`K_X ≅ 𝒪_X`): `h^i(P) = h^{2-i}(P⁻¹)` for `i ≤ 2`,
and `h^i(P) = 0` for `i ≥ 3`. -/
theorem hi_duality (P : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P] (i : ℕ) :
    hi X P i = if i ≤ 2 then hi X (invL X P) (2 - i) else 0 := by
  have hdim2 : topologicalKrullDim X.left = 2 := hdim
  have := isProjectiveVariety X L hamp
  have := smoothOfRelativeDimension_two X hdim2
  have S := Faltings.finrank_cohomologyOverField_eq_finrank_cohomologyOverField_canonical_twist
    ℂ X.hom P i
  rw [ite_eq_left (by omega), Int.toNat_natCast] at S
  unfold hi
  rw [S]
  obtain ⟨eK⟩ := canonical_iso_unit X hdim2
  let e : twistedSheaf (Scheme.Modules.exteriorPower X.hom.relativeDifferentials 2)
      (fun _ : Fin 1 => P) (fun _ => -1) ≅ invL X P :=
    tensorProductIso X.left.presheaf X.left.ringCatSheaf.2 eK (Iso.refl _) ≪≫
      tensorProductLeftUnitor X.left.presheaf X.left.ringCatSheaf.2 _
  split_ifs with h1 h2 h2
  · rw [finrank_cohomologyOverField_eq_of_iso ℂ X.hom e,
      show (2 - (i : ℤ)).toNat = 2 - i by omega]
  · omega
  · omega
  · rfl

include hdim hamp in
/-- `χ(P⁻¹) = χ(P)` for any invertible `P` (Serre duality, `K_X ≅ 𝒪_X`). -/
theorem chi_invL' (P : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P] :
    chi X (invL X P) = chi X P := by
  have hdim2 : topologicalKrullDim X.left = 2 := hdim
  have := isProjectiveVariety X L hamp
  have := smoothOfRelativeDimension_two X hdim2
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have := invL_isCoherent X P
  obtain ⟨eK⟩ := canonical_iso_unit X hdim2
  have hPc : P.IsCoherent :=
    Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible X.left P
  let T := twistedSheaf (Scheme.Modules.exteriorPower X.hom.relativeDifferentials 2)
    (fun _ : Fin 1 => P) (fun _ => -1)
  let e : T ≅ invL X P :=
    tensorProductIso X.left.presheaf X.left.ringCatSheaf.2 eK (Iso.refl _) ≪≫
      tensorProductLeftUnitor X.left.presheaf X.left.ringCatSheaf.2 _
  have hTc : T.IsCoherent := Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso e
  have h1 := eulerCharacteristic_canonical_twist' ℂ X.hom P
  have h2 := eulerCharacteristic_eq_of_iso ℂ X.hom e
  exact h2.symm.trans h1

include hdim hamp in
/-- **Riemann–Roch for `P ∈ Pic⁰`**: `χ(P) = 0`. From `(P · P⁻¹) = -(P · P) = 0`,
`χ(P ⊗ P⁻¹) = χ(𝒪_X) = 0` and `χ(P⁻¹) = χ(P)`. -/
theorem chi_picZero (P : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P]
    (hp : cls P ∈ Faltings.picZero ℂ X) : chi X P = 0 := by
  have hdim2 : topologicalKrullDim X.left = 2 := hdim
  have := isInvertibleModule_invL P
  have hχ : chi X (SheafOfModules.unit X.left.ringCatSheaf) = 0 :=
    chiStructureZero X hdim2 L hamp
  have hβ : β X hdim.le (cls P) (cls (invL X P)) = 0 := by
    rw [cls_invL, β_neg_right, β_self_picZero hdim.le (hasCube X) hdim hp, neg_zero]
  rw [β_cls, intersectionNumber_two_eq_eulerCharacteristic ℂ X.hom hdim.le] at hβ
  change chi X (tens X.left P (invL X P)) - chi X P - chi X (invL X P) +
    chi X (SheafOfModules.unit X.left.ringCatSheaf) = 0 at hβ
  have e : tens X.left P (invL X P) ≅ tens X.left (invL X P) P :=
    Stacks.SheafOfModules.TensorPresentations.tensorSheafSwap X.left.toRingedSpace P (invL X P)
  rw [chi_congr X (e ≪≫ invLTensorIso X P), chi_invL' hdim L hamp P, hχ] at hβ
  linarith

include hdim hamp hNS in
/-- **Mumford §8 (vii)**: `Hⁱ(X, P) = 0` for every `i`, for `P ∈ Pic⁰(X)` nontrivial. -/
theorem hi_eq_zero (P : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P]
    (hp : cls P ∈ Faltings.picZero ℂ X) (hne : cls P ≠ 0) (i : ℕ) : hi X P i = 0 := by
  have := isInvertibleModule_invL P
  have h0 := hi_zero hdim L hamp hNS P hp hne
  have h2 : hi X P 2 = 0 := by
    rw [hi_duality hdim L hamp P 2, ite_eq_left le_rfl]
    exact hi_zero hdim L hamp hNS (invL X P)
      (by rw [cls_invL]; exact neg_mem hp) (by rw [cls_invL]; exact neg_ne_zero.2 hne)
  have h3 : ∀ n, 3 ≤ n → hi X P n = 0 := fun n hn => by
    rw [hi_duality hdim L hamp P n, ite_eq_right (by omega)]
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsProper X.hom := inferInstance
  have hPc : P.IsCoherent :=
    Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible X.left P
  have hχ := chi_picZero hdim L hamp P hp
  have he := eulerCharacteristic_eq_of_finrank_eq_zero' ℂ X.hom P h3
  have h1 : hi X P 1 = 0 := by
    change chi X P = (hi X P 0 : ℤ) - hi X P 1 + hi X P 2 at he
    rw [h0, h2, hχ] at he
    omega
  rcases i with _ | _ | _ | i
  · exact h0
  · exact h1
  · exact h2
  · exact h3 _ (by omega)

end Setting

/-! ### The fibre `t_a^* L ⊗ L⁻¹` of the Mumford bundle -/

section Fibre

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

variable {X : Over (Spec (.of ℂ))} [GrpObj X] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]

omit [GrpObj X] in
/-- `pullbackPicardClass` is the pullback of the class. -/
theorem ppc_eq {Y : Scheme.{0}} (φ : Y ⟶ X.left) :
    Stacks.SheafOfModules.pullbackPicardClass φ L (KL.hInv X L) =
      Stacks.Picard.schemePullbackClassHom φ (cls L) :=
  (Stacks.Picard.pullbackClass_classOf _ _ _).symm

omit [GrpObj X] in
theorem ppc_id : Stacks.SheafOfModules.pullbackPicardClass (𝟙 X.left) L (KL.hInv X L) = cls L := by
  rw [ppc_eq]; exact Stacks.Picard.schemePullbackClass_id _ _

/-- `φ_L(a) = t_a^*[L] - [L]`. -/
theorem phi_eq (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    KL.phi X L a = Stacks.Picard.schemePullbackClassHom (translate X a).left (cls L) - cls L := by
  rw [KL.phi, ppc_eq, ppc_id]

variable [IsAbelianVariety ℂ X]

/-- **Theorem of the square, `Pic⁰` form**: `φ_L(a) ∈ Pic⁰(X)`. -/
theorem phi_mem_picZero (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    KL.phi X L a ∈ Faltings.picZero ℂ X := by
  have h := Stacks.Groupoids.pullbackPicardClass_cubeRelation X (hasCube X) L (KL.hInv X L)
    (fst X X) (snd X X) (toUnit (X ⊗ X) ≫ a)
  rw [KL.pullbackPicardClass_comp_point_eq_zero X L a] at h
  simp only [ppc_eq] at h
  have hμ : fst X X * snd X X = μ[X] := by
    rw [Hom.mul_def, lift_fst_snd, Category.id_comp]
  have ht : ∀ {B : Over (Spec (.of ℂ))} (g : B ⟶ X), g * (toUnit B ≫ a) = g ≫ translate X a := by
    intro B g
    rw [translate, MonObj.comp_mul, Category.comp_id, ← Category.assoc,
      toUnit_unique (g ≫ toUnit X)]
  rw [ht, ht, ht, hμ] at h
  simp only [Over.comp_left] at h
  change Stacks.Picard.schemePullbackClassHom μ[X].left (KL.phi X L a) =
    (Stacks.Picard.schemePullbackClassHom (fst X X).left +
      Stacks.Picard.schemePullbackClassHom (snd X X).left) (KL.phi X L a)
  rw [phi_eq, AddMonoidHom.add_apply, map_sub, map_sub, map_sub]
  have hc : ∀ {Y Z : Scheme.{0}} (f : Y ⟶ Z) (g : Z ⟶ X.left) (x : Stacks.Picard.ofScheme X.left),
      Stacks.Picard.schemePullbackClassHom f (Stacks.Picard.schemePullbackClassHom g x) =
        Stacks.Picard.schemePullbackClassHom (f ≫ g) x :=
    fun f g x => Stacks.Picard.schemePullbackClass_comp f g x
  rw [hc, hc, hc]
  rw [← sub_eq_zero] at h ⊢
  convert h using 1
  abel

end Fibre

section FibreVanish

open MonoidalCategory CartesianMonoidalCategory

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  (hdim : topologicalKrullDim X.left = ((2 : ℕ) : WithBot ℕ∞))
  (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
  (hamp : Scheme.Modules.IsAmple X.left L)
  (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)

/-- The fibre `t_a^* L ⊗ L⁻¹` of the Mumford bundle over the `ℂ`-point `a`. -/
noncomputable abbrev fibreBundle (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) : X.left.Modules :=
  tens X.left ((Scheme.Modules.pullback (translate X a).left).obj L) (invL X L)

omit [IsAbelianVariety ℂ X] in
theorem isInvertibleModule_fibreBundle (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    Stacks.Ample.IsInvertibleModule X.left (fibreBundle L a) := by
  have := isInvertibleModule_invL L
  have : Stacks.Ample.IsInvertibleModule X.left
      ((Scheme.Modules.pullback (translate X a).left).obj L) := isInvertible_pullbackObj _ L
  exact Stacks.SheafOfModules.isInvertible_tensorSheaf _ _ _ _

omit [IsAbelianVariety ℂ X] in
/-- `[t_a^* L ⊗ L⁻¹] = φ_L(a)`. -/
theorem cls_fibreBundle (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    haveI := isInvertibleModule_fibreBundle L a
    cls (fibreBundle L a) = KL.phi X L a := by
  have := isInvertibleModule_invL L
  have : Stacks.Ample.IsInvertibleModule X.left
      ((Scheme.Modules.pullback (translate X a).left).obj L) := isInvertible_pullbackObj _ L
  have := isInvertibleModule_fibreBundle L a
  have h := Stacks.SheafOfModules.picardClass_tensorSheaf X.left.presheaf
    (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace)
    ((Scheme.Modules.pullback (translate X a).left).obj L) (invL X L)
    (Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ inferInstance)
    (Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ inferInstance)
    (Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ inferInstance)
  change cls _ + cls (invL X L) = cls (fibreBundle L a) at h
  rw [← h, cls_invL, phi_eq, ← schemePullbackClass_cls, sub_eq_add_neg]
  rfl

include hdim hamp hNS in
/-- **The fibre of the Mumford bundle has no cohomology off `K(L)`**:
`Hⁱ(X, t_a^* L ⊗ L⁻¹) = 0` for every `i` when `a ∉ K(L)`. -/
theorem hi_fibreBundle_eq_zero (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (ha : a ∉ KL.kernelSet X L)
    (i : ℕ) : hi X (fibreBundle L a) i = 0 := by
  have := isInvertibleModule_fibreBundle L a
  refine hi_eq_zero hdim L hamp hNS (fibreBundle L a) ?_ ?_ i
  · rw [cls_fibreBundle]; exact phi_mem_picZero L a
  · rw [cls_fibreBundle]; exact fun h => ha ((KL.mem_kernelSet_iff X L a).2 h)

end FibreVanish

/-! ### `MumfordVanish` / `MumfordRTwoSuppDim`: the base-change piece -/

section BaseChange

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable (X : Over (Spec (.of ℂ))) [GrpObj X] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- The section `X ⟶ X × X`, `y ↦ (a, y)`, identifying `X` with the fibre `{a} × X` of `pr₁`. -/
noncomputable abbrev fibreSection (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) : X ⟶ X ⊗ X :=
  lift (toUnit X ≫ a) (𝟙 X)

/-- The point of `X` underlying a `ℂ`-point. -/
noncomputable abbrev pointOf (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) : X.left :=
  a.left.base (IsLocalRing.closedPoint ℂ : Spec (.of ℂ))

/-- **Cohomology and base change, vanishing form** (Mumford, *Abelian Varieties* §5 Cor. 3;
Hartshorne III.12.11; along the proper flat `pr₁` with `M` locally free): if the restriction of
`M` to the fibre `{a} × X` has no cohomology, then `a` is outside the support of every
`Rᵠ pr₁_* M`. The mathematics is `CBC.exists_away_isZero` (proved, from Stacks'
`exists_away_cohomologyBaseChange`, 07VK/0BDK) over an affine Noetherian base. Open: the
bookkeeping from it to `pr₁` — an affine `V ∋ a`, `pr₁ ∣_ V ≫ V.isoSpec`, `M|` flat over `Γ(V)`,
the fibre over `κ(p) = ℂ` identified with `(a,𝟙)^*M` on `X` (cohomology across that iso),
and `D(g) ⊆ V` back to the stalk of `Rᵠ pr₁_* M` at `a`. -/
def MumfordBaseChange : Prop :=
  ∀ a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X,
    (∀ i, hi X ((Scheme.Modules.pullback (fibreSection X a).left).obj
      (KL.mumfordBundle X L)) i = 0) →
      ∀ q : ℕ, pointOf X a ∉ SheafOfModules.supp (KL.RPush (fst X X).left q (KL.mumfordBundle X L))

/-- **The fibre of `M = μ^*L ⊗ pr₂^*L^∨` over `a`** is `t_a^*L ⊗ L⁻¹` (pullback commutes with `⊗`,
`μ ∘ (a, 𝟙) = t_a`, `pr₂ ∘ (a, 𝟙) = 𝟙`, `L^∨ ≅ L⁻¹`). Proved: `mumfordFibreIso`. -/
def MumfordFibreIso : Prop :=
  ∀ a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X,
    Nonempty ((Scheme.Modules.pullback (fibreSection X a).left).obj (KL.mumfordBundle X L) ≅
      fibreBundle L a)

variable [IsAbelianVariety ℂ X]

omit [Stacks.Ample.IsInvertibleModule X.left L] in
theorem fibreSection_mu (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    (fibreSection X a).left ≫ μ[X].left = (translate X a).left := by
  have : IsCommMonObj X := isCommMonObj_of_isProper_of_geometricallyIntegral X
  rw [← Over.comp_left, KL.mu_eq, MonObj.comp_mul, lift_fst, lift_snd, translate, mul_comm]

omit [IsAbelianVariety ℂ X] [Stacks.Ample.IsInvertibleModule X.left L] in
omit [GrpObj X] in
theorem fibreSection_snd (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    (fibreSection X a).left ≫ (snd X X).left = 𝟙 X.left := by
  rw [← Over.comp_left, lift_snd, Over.id_left]

/-- **`MumfordFibreIso` holds.** -/
theorem mumfordFibreIso : MumfordFibreIso X L := by
  intro a
  have hLag : SheafOfModules.IsInvertible X.left.presheaf X.left.ringCatSheaf.2 L := inferInstance
  have hLst : Stacks.SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).2 hLag
  have hL1 : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} L 1 :=
    (Stacks.SheafOfModules.Scheme.isInvertible_iff_isFiniteLocallyFreeOfRank_one X.left L).1 hLst
  have hLf : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} L :=
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree.{0, 0, 0} L 1
  exact ⟨KL.pullbackTensIso (fibreSection X a).left _ _ ≪≫
    ((Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨X.left.toRingedSpace.presheaf, X.left.toRingedSpace.IsSheaf⟩).mapIso
        ((Scheme.Modules.pullbackComp (fibreSection X a).left μ[X].left).app L ≪≫
          eqToIso (congrArg (fun h => (Scheme.Modules.pullback h).obj L)
            (fibreSection_mu X a)))).app _ ≪≫
    ((Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨X.left.toRingedSpace.presheaf, X.left.toRingedSpace.IsSheaf⟩).obj _).mapIso
        ((Scheme.Modules.pullbackComp (fibreSection X a).left (snd X X).left).app _ ≪≫
          eqToIso (congrArg (fun h => (Scheme.Modules.pullback h).obj
            (Stacks.Duality.dualModule L)) (fibreSection_snd X a)) ≪≫
          (Scheme.Modules.pullbackId X.left).app _ ≪≫ (invLIsoDual X L hLf).symm)⟩

variable {X}
  (hdim : topologicalKrullDim X.left = ((2 : ℕ) : WithBot ℕ∞))
  (hamp : Scheme.Modules.IsAmple X.left L)
  (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)

include hdim hamp hNS in
/-- **The `Rᵠ pr₁_* M` live over `K(L)`**: a `ℂ`-point in the support of some `Rᵠ pr₁_* M` lies
in `K(L)`, given cohomology and base change (`MumfordBaseChange`). -/
theorem mem_kernelSet_of_mem_supp (hbc : MumfordBaseChange X L)
    (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (q : ℕ)
    (ha : pointOf X a ∈ SheafOfModules.supp (KL.RPush (fst X X).left q (KL.mumfordBundle X L))) :
    a ∈ KL.kernelSet X L := by
  by_contra hk
  refine hbc a (fun i => ?_) q ha
  obtain ⟨e⟩ := mumfordFibreIso X L a
  unfold hi
  rw [finrank_cohomologyOverField_eq_of_iso ℂ X.hom e]
  exact hi_fibreBundle_eq_zero hdim L hamp hNS a hk i

end BaseChange

/-! ### global vanishing on `X × X` -/

section Global

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]
  (hdim : topologicalKrullDim X.left = 2) (hamp : Scheme.Modules.IsAmple X.left L)

include hdim hamp in
/-- `hⁿ(X × X, pr₁^* L ⊗ pr₂^* L^∨) = h⁰(L)²` for `n = 2`, `0` otherwise. -/
theorem hi_productBundle (n : ℕ) :
    hi (X ⊗ X) (KL.productBundle X L) n = if n = 2 then hi X L 0 * hi X L 0 else 0 := by
  have hLf : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} L :=
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree.{0, 0, 0} L 1
  have hd := finrank_dual_eq X L hamp hdim L hLf 0
  simp only [le_refl, ite_true, Int.toNat_zero, sub_zero, Nat.ofNat_nonneg] at hd
  have hd' : hi X (Stacks.Duality.dualModule L) 2 = hi X L 0 := hd.symm
  have h := KL.leray_row_zero (snd X X).left X.hom (KL.productBundle X L)
    (KL.productSndVanish_holds X L hdim hamp) n
  rw [KL.snd_left_comp] at h
  change hi (X ⊗ X) (KL.productBundle X L) n = _ at h
  rw [h]
  change hi X _ n = _
  rw [KL.productSndPush_holds X L hdim hamp n]
  by_cases h2 : n = 2
  · subst h2; simp [hd']
  · rw [ite_eq_right h2, KL.hi_dual_eq_zero X L hdim hamp n h2, mul_zero]

omit [IsAbelianVariety ℂ X] in
/-- Cohomology dimensions are invariant under pullback by an automorphism over `ℂ`. -/
theorem hi_pullback_of_isIso (Y : Over (Spec (.of ℂ))) (f : Y ⟶ Y) [IsIso f]
    (F : Y.left.Modules) (n : ℕ) : hi Y ((Scheme.Modules.pullback f.left).obj F) n = hi Y F n := by
  unfold hi
  have h := finrank_cohomologyOverField_pullback ℂ f.left Y.hom F n
  rw [Over.w f] at h
  exact h

include hdim hamp in
/-- **Global vanishing**: `hⁿ(X × X, M) = 0` for `n ≠ 2` and `h²(X × X, M) = h⁰(L)²`. -/
theorem hi_mumfordBundle (n : ℕ) :
    hi (X ⊗ X) (KL.mumfordBundle X L) n = if n = 2 then hi X L 0 * hi X L 0 else 0 := by
  rw [← hi_productBundle X L hdim hamp n,
    ← hi_pullback_of_isIso (X ⊗ X) (KL.shear X) (KL.productBundle X L)]
  unfold hi
  exact (finrank_cohomologyOverField_eq_of_iso ℂ _ (KL.shearIso X L) n).symm

end Global

/-! ### the names `GlobalVanishM` and `RqSuppFinite` -/

section Names

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- **`GlobalVanishM`**: `Hⁿ(X × X, M) = 0` for `n ≠ 2`. -/
def GlobalVanishM : Prop := ∀ n : ℕ, n ≠ 2 → hi (X ⊗ X) (KL.mumfordBundle X L) n = 0

/-- **`RqSuppFinite`**: each `Rᵠ pr₁_* M` is supported in a finite set of closed points. -/
def RqSuppFinite : Prop :=
  ∀ q : ℕ, ∃ T : Finset X.left, (∀ x ∈ T, IsClosed ({x} : Set X.left)) ∧
    SheafOfModules.supp (KL.RPush (fst X X).left q (KL.mumfordBundle X L)) ⊆ (T : Set X.left)

/-- **`K(L)` is finite.** Proved in the setting of the theorem: `openKLFinite`. -/
def KLFinite : Prop := (KL.kernelSet X L).Finite

theorem globalVanishM (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) : GlobalVanishM X L := fun n hn => by
  rw [hi_mumfordBundle X L hdim hamp n, ite_eq_right hn]

omit [Stacks.Ample.IsInvertibleModule X.left L] in
/-- A closed point is a `ℂ`-point (Nullstellensatz). -/
theorem exists_pointOf (x : X.left) (hx : IsClosed ({x} : Set X.left)) :
    ∃ a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X, pointOf X a = x :=
  ⟨Over.homMk (pointOfClosedPoint X.hom x hx) (pointOfClosedPoint_comp X.hom x hx),
    pointOfClosedPoint_apply X.hom x hx _⟩

omit [Stacks.Ample.IsInvertibleModule X.left L] in
omit [GrpObj X] [IsAbelianVariety ℂ X] in
/-- A `ℂ`-point is a closed point. -/
theorem isClosed_pointOf (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    IsClosed ({pointOf X a} : Set X.left) := by
  have : IsClosedImmersion a.left :=
    isClosedImmersion_of_comp_eq_id (Y := Spec (.of ℂ)) X.hom a.left (Over.w a)
  have h := a.left.isClosedEmbedding.isClosed_range
  convert h using 1
  ext y
  constructor
  · rintro rfl; exact ⟨_, rfl⟩
  · rintro ⟨z, rfl⟩
    have hs : ∀ u v : Spec (.of ℂ), u = v := fun u v => Subsingleton.elim u v
    exact congrArg a.left.base (hs z _)

omit [Stacks.Ample.IsInvertibleModule X.left L] in
omit [GrpObj X] [IsAbelianVariety ℂ X] in
/-- A set contained in a finite set of closed points has dimension `≤ 0`. -/
theorem topologicalKrullDim_le_zero_of_subset {Z : Set X.left} (T : Finset X.left)
    (hT : ∀ x ∈ T, IsClosed ({x} : Set X.left)) (hZ : Z ⊆ (T : Set X.left)) :
    topologicalKrullDim Z ≤ 0 := by
  have : Finite Z := (T.finite_toSet.subset hZ).to_subtype
  have : T1Space Z := ⟨fun z => by
    have : ({z} : Set Z) = Subtype.val ⁻¹' {z.1} := by
      ext w; simp only [Set.mem_singleton_iff, Set.mem_preimage, Subtype.ext_iff]
    rw [this]
    exact (hT _ (hZ z.2)).preimage continuous_subtype_val⟩
  have : DiscreteTopology Z := Finite.instDiscreteTopology
  exact topologicalKrullDim_zero_of_discreteTopology Z

variable {X}
  (hdim : topologicalKrullDim X.left = ((2 : ℕ) : WithBot ℕ∞))
  (hamp : Scheme.Modules.IsAmple X.left L)
  (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)

include hdim hamp hNS in
/-- **`RqSuppFinite` from cohomology and base change and `K(L)` finite** (Jacobson: a closed set
is the closure of its closed points, here ℂ-points of `K(L)`). -/
theorem rqSuppFinite (hbc : MumfordBaseChange X L) (hfin : KLFinite X L) : RqSuppFinite X L := by
  classical
  intro q
  let T : Finset X.left := hfin.toFinset.image (pointOf X)
  have hTc : ∀ x ∈ T, IsClosed ({x} : Set X.left) := by
    intro x hx
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
    exact isClosed_pointOf X a
  refine ⟨T, hTc, ?_⟩
  set F := KL.RPush (fst X X).left q (KL.mumfordBundle X L)
  have : F.IsCoherent := KL.isCoherent_RPush_mumford X L q
  have : F.IsFiniteType := SheafOfModules.IsCoherent.isFiniteType
  have hZ : IsClosed (SheafOfModules.supp F) := SheafOfModules.isClosed_supp F
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  have hTcl : IsClosed (T : Set X.left) := by
    rw [← Set.biUnion_of_singleton (T : Set X.left)]
    exact T.finite_toSet.isClosed_biUnion fun x hx => hTc x (Finset.mem_coe.1 hx)
  have hcp : SheafOfModules.supp F ∩ closedPoints X.left ⊆ T := by
    rintro x ⟨hx, hxc⟩
    obtain ⟨a, rfl⟩ := exists_pointOf X x (mem_closedPoints_iff.1 hxc)
    have ha := mem_kernelSet_of_mem_supp L hdim hamp hNS hbc a q hx
    exact Finset.mem_image.2 ⟨a, hfin.mem_toFinset.2 ha, rfl⟩
  calc SheafOfModules.supp F = closure (SheafOfModules.supp F) := hZ.closure_eq.symm
    _ = closure (SheafOfModules.supp F ∩ closedPoints X.left) :=
        (JacobsonSpace.closure_inter_closedPoints_eq_closure hZ.isLocallyClosed).symm
    _ ⊆ T := hTcl.closure_subset_iff.2 hcp

omit [Stacks.Ample.IsInvertibleModule X.left L] in
omit [IsAbelianVariety ℂ X] in
/-- `MumfordRTwoSuppDim` (and the same in every degree) from `RqSuppFinite`. -/
theorem suppDim_of_rqSuppFinite (h : RqSuppFinite X L) (q : ℕ) :
    topologicalKrullDim
      (SheafOfModules.supp (KL.RPush (fst X X).left q (KL.mumfordBundle X L))) ≤ 0 := by
  obtain ⟨T, hT, hs⟩ := h q
  exact topologicalKrullDim_le_zero_of_subset X T hT hs

omit [Stacks.Ample.IsInvertibleModule X.left L] in
omit [IsAbelianVariety ℂ X] in
theorem mumfordRTwoSuppDim_of_rqSuppFinite (h : RqSuppFinite X L) : KL.MumfordRTwoSuppDim X L :=
  suppDim_of_rqSuppFinite L h 2

end Names

end AbelianPetri.KLVanish

/-! ### cohomology and base change, all degrees, over an affine Noetherian base -/

namespace AbelianPetri.KLVanish.CBC

open CategoryTheory.Limits

open Stacks.AlgebraicGeometry.ProperFlatGlobalSections

section
attribute [local instance] HasDerivedCategory.standard

variable {A : Type} [CommRing A] {X : Scheme.{0}} (f : X ⟶ Spec (.of A)) (F : X.Modules)

/-- Degree-`0` cohomology is global sections. -/
theorem subsingleton_sections_of_rightDerived_zero {Y : Scheme.{0}} (G : Y.Modules)
    (h : Subsingleton (((AlgebraicGeometry.moduleGlobalSections Y).rightDerived 0).obj G)) :
    Subsingleton Γ(G, ⊤) :=
  ((AlgebraicGeometry.moduleGlobalSections Y).rightDerivedZeroIsoSelf.app
    G).symm.toLinearEquiv.toEquiv.subsingleton

/-- **Cohomology and base change, vanishing in every degree.** If the fibre over `p` has no
cohomology at all, then over some `D(g) ∋ p` every higher direct image vanishes. -/
theorem exists_away_isZero [IsNoetherianRing A] [IsProper f] [F.IsCoherent]
    (hflat : IsFlatOver f.toLRSHom.toShHom F)
    (p : Ideal A) [p.IsPrime] {Xp : Scheme.{0}} {fp : Xp ⟶ Spec (.of p.ResidueField)}
    {gp : Xp ⟶ X}
    (hsq : IsPullback gp fp f (Spec.map (CommRingCat.ofHom (algebraMap A p.ResidueField))))
    (hvan : ∀ i : ℕ, Subsingleton
      (((AlgebraicGeometry.moduleGlobalSections Xp).rightDerived i).obj
        ((Scheme.Modules.pullback gp).obj F))) :
    ∃ g : A, g ∉ p ∧ ∀ {X' : Scheme.{0}} {f' : X' ⟶ Spec (.of (Localization.Away g))}
      {g' : X' ⟶ X}
      (_ : IsPullback g' f' f (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away g)))))
      (i : ℕ), IsZero (((Scheme.Modules.pushforward f').rightDerivedPlus (i : ℤ)).obj
        ((Scheme.Modules.pullback g').obj F)) := by
  obtain ⟨g, hg, n, H⟩ := exists_away_cohomologyBaseChange f F hflat p hsq (fun i _ => hvan i)
  refine ⟨g, hg, fun {X'} {f'} {g'} hsq' i => ?_⟩
  have hu : IsUnit (algebraMap A p.ResidueField g) := by
    refine IsUnit.mk0 _ fun h => hg ?_
    rwa [Ideal.algebraMap_residueField_eq_zero] at h
  let ψ : Localization.Away g →+* p.ResidueField := IsLocalization.Away.lift g hu
  have hψ : ψ.comp (algebraMap A (Localization.Away g)) = algebraMap A p.ResidueField :=
    IsLocalization.Away.lift_comp g hu
  obtain ⟨-, -, ⟨b⟩⟩ := H ψ (X' := Xp) (f' := fp) (g' := gp) (by rw [hψ]; exact hsq)
  have h0 := subsingleton_sections_of_rightDerived_zero _ (hvan 0)
  have h0' : Subsingleton Γ((Scheme.Modules.pullback gp).obj F, gp ⁻¹ᵁ ⊤) := by
    rw [Scheme.Hom.preimage_top]; exact h0
  have hn : n = 0 := by
    by_contra hn
    have k : Fin n := ⟨0, by omega⟩
    let := Stacks.Cech.sectionsModule fp ((Scheme.Modules.pullback gp).obj F) (gp ⁻¹ᵁ ⊤)
    have hb := b.ne_zero k
    exact hb (@Subsingleton.elim _ h0' _ _)
  subst hn
  obtain ⟨hpos, -, ⟨b'⟩⟩ := H (RingHom.id _) (X' := X') (f' := f') (g' := g') (by simpa using hsq')
  let := Stacks.Cech.sectionsModule f' ((Scheme.Modules.pullback g').obj F) (g' ⁻¹ᵁ ⊤)
  have hΓ : Subsingleton Γ((Scheme.Modules.pullback g').obj F, g' ⁻¹ᵁ ⊤) :=
    b'.repr.toEquiv.subsingleton
  have hΓ' : Subsingleton Γ((Scheme.Modules.pullback g').obj F, ⊤) := by
    rw [← Scheme.Hom.preimage_top g']; exact hΓ
  have hq : F.IsQuasicoherent :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent F).1
  have : ((Scheme.Modules.pullback g').obj F).IsQuasicoherent :=
    Stacks.AlgebraicGeometry.AffineBaseChange.isQuasicoherent_pullback g' F
  have : IsProper f' := MorphismProperty.of_isPullback hsq' ‹IsProper f›
  have hi : IsZero (((AlgebraicGeometry.moduleGlobalSections X').rightDerived i).obj
      ((Scheme.Modules.pullback g').obj F)) := by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact (ModuleCat.isZero_iff_subsingleton.2 hΓ').of_iso
        ((AlgebraicGeometry.moduleGlobalSections X').rightDerivedZeroIsoSelf.app _)
    · exact ModuleCat.isZero_iff_subsingleton.2 (hpos i hi)
  open Stacks.AlgebraicGeometry.TopDegreeBaseChange in
  exact isZero_rightDerivedPlus_pushforward_of_isZero_cohomology
    f' (i : ℤ) _ (hi.of_iso ((Stacks.DerivedIndexing.rightDerivedIso _ i).app _).symm)

end

end AbelianPetri.KLVanish.CBC
