/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.KernelCurve

/-!
# `c₁(𝒪_X^k) · H = 0`

`TrivialDegreeZero` derived (`trivialDegreeZero_of`) from `ChiStructureZero`: `χ(𝒪_X) = 0`, as
on every abelian variety of positive dimension (`h^i(𝒪_X) = binom(g, i)`; neither library on
PF1 has it).

* `degH_eq_of_iso`, `chi_eq_of_iso`: `c₁ · H` and `χ` are invariant under isomorphism (a short
  exact sequence `0 → ker e → F → G → 0` with `ker e = 0`, and both additive);
* `degH_unit`: `c₁(𝒪_X) · H = -χ(𝒪_X)`, from `L ⊗ 𝒪_X ≅ L`
  (`Stacks.SheafOfModules.Invertible.tensorProductRightUnitor`) and `rk 𝒪_X = 1`;
* `trivialSheafSuccIso`: `𝒪^{k+1} ≅ 𝒪 ⊞ 𝒪^k`, and the split sequence `0 → 𝒪 → 𝒪^{k+1} → 𝒪^k → 0`
  gives the induction step.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AbelianPetri

/-- `χ(𝒪_X) = 0`. -/
def ChiStructureZero (X : Over (Spec (.of ℂ))) : Prop :=
  chi X (SheafOfModules.unit X.left.ringCatSheaf) = 0

variable {X : Over (Spec (.of ℂ))} [IsIntegral X.left] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- A zero sheaf has `c₁ · H = 0`. -/
theorem degH_eq_zero_of_isZero [IsProper X.hom] [IsLocallyNoetherian X.left] {Z : X.left.Modules}
    (hZ : IsZero Z) (hc : Z.IsCoherent) : degH X L Z = 0 := by
  have hS : (ShortComplex.mk (𝟙 Z) (𝟙 Z) (hZ.eq_of_src _ _)).ShortExact :=
    { exact := ShortComplex.exact_of_isZero_X₂ _ hZ }
  have := degH_add_of_shortExact L hS hc hc hc (rankAdditive X _ hS hc hc hc)
  change degH X L Z = degH X L Z + degH X L Z at this
  omega

/-- `c₁ · H` is invariant under isomorphism. -/
theorem degH_eq_of_iso [IsProper X.hom] [IsLocallyNoetherian X.left] {F G : X.left.Modules}
    (e : F ≅ G) (hF : F.IsCoherent) (hG : G.IsCoherent) : degH X L F = degH X L G := by
  have hK : (kernel e.hom).IsCoherent := @SheafOfModules.kernel_isCoherent _ _ _ _ _ hF hG e.hom
  have hS : (ShortComplex.mk (kernel.ι e.hom) e.hom (kernel.condition _)).ShortExact :=
    { exact := ShortComplex.exact_kernel e.hom, epi_g := (inferInstance : Epi e.hom) }
  have := degH_add_of_shortExact L hS hK hF hG (rankAdditive X _ hS hK hF hG)
  have hz := degH_eq_zero_of_isZero L (isZero_kernel_of_mono e.hom) hK
  change degH X L F = degH X L (kernel e.hom) + degH X L G at this
  omega

omit [IsIntegral X.left] in
/-- A zero sheaf has `χ = 0`. -/
theorem chi_eq_zero_of_isZero [IsProper X.hom] {Z : X.left.Modules}
    (hZ : IsZero Z) (hc : Z.IsCoherent) : chi X Z = 0 := by
  have hS : (ShortComplex.mk (𝟙 Z) (𝟙 Z) (hZ.eq_of_src _ _)).ShortExact :=
    { exact := ShortComplex.exact_of_isZero_X₂ _ hZ }
  have := chi_add_of_shortExact hS hc hc hc
  change chi X Z = chi X Z + chi X Z at this
  omega

omit [IsIntegral X.left] in
/-- `χ` is invariant under isomorphism. -/
theorem chi_eq_of_iso [IsProper X.hom] {F G : X.left.Modules}
    (e : F ≅ G) (hF : F.IsCoherent) (hG : G.IsCoherent) : chi X F = chi X G := by
  have hK : (kernel e.hom).IsCoherent := @SheafOfModules.kernel_isCoherent _ _ _ _ _ hF hG e.hom
  have hS : (ShortComplex.mk (kernel.ι e.hom) e.hom (kernel.condition _)).ShortExact :=
    { exact := ShortComplex.exact_kernel e.hom, epi_g := (inferInstance : Epi e.hom) }
  have := chi_add_of_shortExact hS hK hF hG
  have hz := chi_eq_zero_of_isZero (isZero_kernel_of_mono e.hom) hK
  change chi X F = chi X (kernel e.hom) + chi X G at this
  omega

/-- `rk 𝒪_X = 1`. -/
theorem rk_unit : rk X (SheafOfModules.unit X.left.ringCatSheaf) = 1 := by
  have := SheafOfModules.isFiniteLocallyFreeOfRank_unit X.left
  have h := SheafOfModules.rank_stalk_of_isFiniteLocallyFreeOfRank
    (SheafOfModules.unit X.left.ringCatSheaf) 1 (genericPoint X.left)
  have h' : Scheme.Modules.rank (SheafOfModules.unit X.left.ringCatSheaf) = 1 := h
  unfold rk
  rw [h']
  simp

/-- `c₁(𝒪_X) · H = -χ(𝒪_X)`. -/
theorem degH_unit [IsProper X.hom] [IsLocallyNoetherian X.left] :
    degH X L (SheafOfModules.unit X.left.ringCatSheaf) =
      -chi X (SheafOfModules.unit X.left.ringCatSheaf) := by
  have hU := Stacks.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent X.left
  have hA : AlgebraicGeometry.SheafOfModules.IsInvertible X.left.presheaf
      X.left.ringCatSheaf.2 L := inferInstance
  have : Stacks.SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).2 hA
  have hL := Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible X.left L
  have e : Scheme.Modules.tensorProductModule X.left L
      (SheafOfModules.unit X.left.ringCatSheaf) ≅ L :=
    Stacks.SheafOfModules.Invertible.tensorProductRightUnitor X.left.presheaf
      (structureSheafRing X.left.toRingedSpace).property L
  have hχ := chi_eq_of_iso e (isCoherent_twist L hU) hL
  unfold degH
  rw [hχ, rk_unit]
  push_cast
  ring

/-- `𝒪_Y` as an object of `Y.Modules`. -/
noncomputable abbrev structureModule (Y : Scheme.{0}) : Y.Modules :=
  SheafOfModules.unit Y.ringCatSheaf

/-- `𝒪_Y^{k+1} ≅ 𝒪_Y ⊞ 𝒪_Y^k`. -/
noncomputable def trivialSheafSuccIso (Y : Scheme.{0}) (k : ℕ) :
    trivialSheaf Y (k + 1) ≅ structureModule Y ⊞ trivialSheaf Y k :=
  (coproductIsCoproduct fun _ : Fin (k + 1) => structureModule Y).coconePointUniqueUpToIso
      (extendCofanIsColimit (fun _ : Fin (k + 1) => structureModule Y)
        (coproductIsCoproduct fun _ : Fin k => structureModule Y) (coprodIsCoprod _ _)) ≪≫
    (biprod.isoCoprod _ _).symm

/-- `𝒪^0 = 0`. -/
theorem isZero_trivialSheaf_zero (Y : Scheme.{0}) : IsZero (trivialSheaf Y 0) :=
  (IsZero.iff_id_eq_zero _).2
    (Sigma.hom_ext (f := fun _ : Fin 0 => structureModule Y) _ _ fun i => i.elim0)

/-- **`TrivialDegreeZero` from `χ(𝒪_X) = 0`.** -/
theorem trivialDegreeZero_of [IsProper X.hom] [IsLocallyNoetherian X.left]
    (h : ChiStructureZero X) : TrivialDegreeZero X L := by
  have hU := Stacks.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent X.left
  intro k
  induction k with
  | zero =>
    exact degH_eq_zero_of_isZero L (isZero_trivialSheaf_zero X.left) (trivialSheaf_isCoherent _ 0)
  | succ k ih =>
    let e := trivialSheafSuccIso X.left k
    let S₁ := ShortComplex.mk (biprod.inl : structureModule X.left ⟶ _)
      (biprod.snd : _ ⟶ trivialSheaf X.left k) (by simp)
    let S₂ := ShortComplex.mk (biprod.inl ≫ e.inv) (e.hom ≫ biprod.snd) (by simp)
    have hS₂ : S₂.ShortExact :=
      ShortComplex.shortExact_of_iso
        (ShortComplex.isoMk (S₁ := S₁) (S₂ := S₂) (Iso.refl _) e.symm (Iso.refl _)
          (by simp [S₁, S₂]) (by simp [S₁, S₂]))
        (show S₁.ShortExact from (ShortComplex.Splitting.ofHasBinaryBiproduct _ _).shortExact)
    have hc := trivialSheaf_isCoherent X.left
    have := degH_add_of_shortExact L hS₂ hU (hc (k + 1)) (hc k)
      (rankAdditive X _ hS₂ hU (hc (k + 1)) (hc k))
    change degH X L (trivialSheaf X.left (k + 1)) =
      degH X L (SheafOfModules.unit X.left.ringCatSheaf) + degH X L (trivialSheaf X.left k)
      at this
    rw [this, ih, degH_unit, show chi X (SheafOfModules.unit X.left.ringCatSheaf) = 0 from h]
    simp


/-- `SurfaceBackground23` with `TrivialDegreeZero` replaced by `ChiStructureZero`. -/
def SurfaceBackground24 (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ) : Prop :=
  Adjunction X L n ∧ chi X L = n ∧ DegreeDivisible X L ∧ BogomolovSemistable X L ∧
    LMConstruction X L n ∧ TrivialSemistable X L ∧ FlatInTrivial X L ∧
    ChiStructureZero X ∧ CurveSubsheaf X L ∧
    TorsionDegreeNonneg X L ∧ LMStableE X L n ∧ ElementaryKernel X L n ∧ ImageOnCurve X L ∧
    MukaiKernelHomogeneous X L ∧ CanonicalMap X L ∧ Prop314 X L ∧ ExtensionStable X L ∧
    Prop315 X L ∧ StableIsSimple X L ∧ HomCount X L ∧ InfinitesimalCriterion X L n

/-- **The thesis's theorem from the named statements**, with `TrivialDegreeZero` reduced to
`χ(𝒪_X) = 0`. -/
theorem mainTheorem_of_24
    (hX : ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
      topologicalKrullDim X.left = 2 →
      ∀ (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L],
      Scheme.Modules.IsAmple X.left L →
      ∀ n : ℕ, 2 ≤ n → Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n →
      (∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) →
      SurfaceBackground24 X L n) :
    MainTheorem :=
  mainTheorem_of_23 fun X _ _ hdim L _ hamp n hn hh0 hNS => by
    obtain ⟨hAdj, hχ, hdiv, hBog, hcon, hT, hF, hO, hC, hD, hE, hKer, hImg, hM, hcan,
      h314, hext, h315, hsimple, hcount, h1⟩ := hX X hdim L hamp n hn hh0 hNS
    have : IsProper X.hom := inferInstance
    have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
    exact ⟨hAdj, hχ, hdiv, hBog, hcon, hT, hF, trivialDegreeZero_of L hO, hC, hD, hE, hKer,
      hImg, hM, hcan, h314, hext, h315, hsimple, hcount, h1⟩

end AbelianPetri
