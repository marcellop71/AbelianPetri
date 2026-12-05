/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.Theta.RelativeCurve

/-!
# The transform of a point (route T, T4: the source `𝒫′` of the sections)

For a `ℂ`-point `x₀` of `X`, `k(x₀) = x₀_* 𝒪` (`pointSheaf`) and `j : X ⟶ X × X` the slice
`X × {x₀}` (`slice`). The source of the sections `u_M(w)` of `Theta/Sections.lean` is
`𝒫′ = Φ⁰(k(x₀))`.

## What is proved

* `phiZeroPointIso`: `Φ⁰_{K,N}(k(x₀)) ≅ j^* K ⊗ N` for any kernel `K` and twist `N`: affine base
  change for the cartesian square of `pr₂` and `x₀` (`pointBaseChangeIso`), the projection
  formula for the closed immersion `j` (twice), `R⁰ pr₁_* = pr₁_*` and `pr₁ ∘ j = 𝟙`. No base
  change theorem for higher direct images is used.
* For the Mumford kernel and `N` invertible: `isInvertibleModule_phi_zero_pointSheaf` (`𝒫′` is
  invertible), `cls_phi_zero_pointSheaf` (`[𝒫′] = [L] + φ_L(x₀) + [N]`; so `[𝒫′] ∈ Pic⁰` iff
  `[N] + [L] ∈ Pic⁰`), `nonempty_phi_zero_pointSheaf_twistN_iso` (`𝒫′ ≅ 𝒪` for the twist
  `twistN L x₀ = L⁻¹ ⊗ P_{x₀}⁻¹` of `Theta/RelativeCurve.lean`).
* `isCoherent_pointSheaf`: `k(x₀)` is coherent (the hypothesis `hκ` of
  `translate_mem_supp_image_sectionU`).

## What is not proved

* `Hom(k(x₀), k(x₀) ⊗ M) ≅ M(x₀)`, and that a nonzero morphism `k(x₀) ⟶ k(x₀) ⊗ M` is an
  isomorphism for `M` invertible.
* Naturality of `phiZeroPointIso` in anything: it is used only to transport invertibility and
  the Picard class.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

namespace AbelianPetri.Spectral.Theta

open Stacks.ProjectionFormula (tensorRightInvertible)
open KLVanish ExceptionalCurveContraction DegDiv LengthBoundProof BasePointsClosedProof
open DualCurveInfinite

section Point

variable (X : Over (Spec (.of ℂ))) (x₀ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)

/-- The skyscraper `k(x₀)`: the push-forward of `𝒪` along the `ℂ`-point `x₀`. -/
noncomputable def pointSheaf : X.left.Modules :=
  (Scheme.Modules.pushforward x₀.left).obj (SheafOfModules.unit (Spec (.of ℂ)).ringCatSheaf)

/-- The slice `X × {x₀} ⟶ X × X`. -/
noncomputable def slice : X.left ⟶ (X ⊗ X).left := sec₂ X.hom X.hom x₀.left (Over.w x₀)

/-- `pr₁ ∘ j = 𝟙`. -/
theorem slice_fst : slice X x₀ ≫ (fst X X).left = 𝟙 X.left :=
  sec₂_fst X.hom X.hom x₀.left (Over.w x₀)

/-- `pr₂ ∘ j` is the constant map to `x₀`. -/
theorem slice_snd : slice X x₀ ≫ (snd X X).left = X.hom ≫ x₀.left :=
  sec₂_snd X.hom X.hom x₀.left (Over.w x₀)

/-- The slice is the fibre of `pr₂` over `x₀`. -/
theorem isPullback_slice : IsPullback (slice X x₀) X.hom (snd X X).left x₀.left :=
  isPullback_sec₂ X.hom X.hom x₀.left (Over.w x₀)

/-- A `ℂ`-point of a separated scheme is a closed immersion. -/
instance isClosedImmersion_point [IsSeparated X.hom] : IsClosedImmersion x₀.left :=
  have h : x₀.left ≫ X.hom = 𝟙 (Spec (.of ℂ)) := Over.w x₀
  have : IsIso (𝟙 (Spec (CommRingCat.of ℂ))) := IsIso.id _
  have : IsClosedImmersion (x₀.left ≫ X.hom) := by rw [h]; infer_instance
  IsClosedImmersion.of_comp x₀.left X.hom

/-- The slice is a closed immersion. -/
instance isClosedImmersion_slice [IsSeparated X.hom] : IsClosedImmersion (slice X x₀) :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion) (isPullback_slice X x₀).flip
    inferInstance

variable (K : (X ⊗ X).left.Modules) (N : X.left.Modules) [IsSeparated X.hom]

/-- Affine base change: `pr₂^* k(x₀) ≅ j_* 𝒪`, `j` the slice. -/
noncomputable def pointBaseChangeIso :
    (Scheme.Modules.pullback (snd X X).left).obj (pointSheaf X x₀) ≅
      (Scheme.Modules.pushforward (slice X x₀)).obj
        ((Scheme.Modules.pullback X.hom).obj (SheafOfModules.unit (Spec (.of ℂ)).ringCatSheaf)) :=
  haveI : (SheafOfModules.unit (Spec (.of ℂ)).ringCatSheaf :
      (Spec (.of ℂ)).Modules).IsQuasicoherent := inferInstance
  @asIso _ _ _ _ _
    (Stacks.AlgebraicGeometry.AffineBaseChangeIso.isIso_baseChangeNatTrans_of_isAffineHom
      (isPullback_slice X x₀).flip (SheafOfModules.unit (Spec (.of ℂ)).ringCatSheaf))

/-- The restriction of the kernel to the slice, twisted: `K|_{X × {x₀}} ⊗ N`. -/
noncomputable def sliceLine : X.left.Modules :=
  tens X.left ((Scheme.Modules.pullback (slice X x₀)).obj K) N

/-- The projection formula for the slice. -/
noncomputable def sliceProjIso (G : X.left.Modules) (H : (X ⊗ X).left.Modules) :
    tens _ ((Scheme.Modules.pushforward (slice X x₀)).obj G) H ≅
      (Scheme.Modules.pushforward (slice X x₀)).obj
        (tens _ G ((Scheme.Modules.pullback (slice X x₀)).obj H)) :=
  Stacks.AffineProjectionFormula.closedImmersionProjectionFormulaIso (slice X x₀) G H

/-- **`Φ⁰(k(x₀)) ≅ K|_{X × {x₀}} ⊗ N`.** -/
noncomputable def phiZeroPointIso :
    (Phi X K N 0).obj (pointSheaf X x₀) ≅ sliceLine X x₀ K N :=
  (Stacks.RightDerivedPlus.rightDerivedPlusZeroIso
      (Scheme.Modules.pushforward (fst X X).left)).app _ ≪≫
    (Scheme.Modules.pushforward (fst X X).left).mapIso
      (tensMapIso (tensMapIso (pointBaseChangeIso X x₀) K ≪≫ sliceProjIso X x₀ _ K) _ ≪≫
        sliceProjIso X x₀ _ _) ≪≫
    (Scheme.Modules.pushforwardComp (slice X x₀) (fst X X).left).app _ ≪≫
    (Scheme.Modules.pushforwardCongr (slice_fst X x₀)).app _ ≪≫
    (Scheme.Modules.pushforwardId X.left).app _ ≪≫
    tensMapIso (tensMapIso (Scheme.Modules.pullbackUnitIso X.hom) _ ≪≫ KL.unitTensIso _ _) _ ≪≫
    ((Stacks.SheafOfModules.Tensor.sheafTensor
      ⟨X.left.toRingedSpace.presheaf, X.left.toRingedSpace.IsSheaf⟩).obj _).mapIso
      ((Scheme.Modules.pullbackComp (slice X x₀) (fst X X).left).app N ≪≫
        (Scheme.Modules.pullbackCongr (slice_fst X x₀)).app N ≪≫
        (Scheme.Modules.pullbackId X.left).app N)

omit [IsSeparated X.hom] in
/-- The slice is `(𝟙, x₀)`. -/
theorem slice_eq : slice X x₀ = (lift (𝟙 X) (toUnit X ≫ x₀)).left := by
  have h1 : (lift (𝟙 X) (toUnit X ≫ x₀)).left ≫ (fst X X).left = 𝟙 X.left := by
    rw [← Over.comp_left, lift_fst, Over.id_left]
  have h2 : (lift (𝟙 X) (toUnit X ≫ x₀)).left ≫ (snd X X).left = X.hom ≫ x₀.left := by
    rw [← Over.comp_left, lift_snd, Over.comp_left, KLBaseChange.toUnit_left]
  exact pullback.hom_ext ((slice_fst X x₀).trans h1.symm) ((slice_snd X x₀).trans h2.symm)

/-- `k(x₀)` is coherent. -/
theorem isCoherent_pointSheaf [IsLocallyNoetherian X.left] : (pointSheaf X x₀).IsCoherent := by
  have hA := Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible _
    (SheafOfModules.unit (Spec (.of ℂ)).ringCatSheaf : (Spec (.of ℂ)).Modules)
  exact @ProperCoherenceWitness.isCoherent_pushforward _ _ x₀.left _ _ _ hA

end Point

section PointMumford

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  (x₀ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
  (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
  (N : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left N]

omit [IsAbelianVariety ℂ X] in
/-- The restriction of the Mumford bundle to the slice, twisted, is invertible. -/
theorem isInvertibleModule_sliceLine :
    Stacks.Ample.IsInvertibleModule X.left (sliceLine X x₀ (KL.mumfordBundle X L) N) := by
  unfold sliceLine
  infer_instance

attribute [local instance] isInvertibleModule_sliceLine

omit [IsAbelianVariety ℂ X] in
/-- **Its class is `[L] + φ_L(x₀) + [N]`.** -/
theorem cls_sliceLine :
    cls (sliceLine X x₀ (KL.mumfordBundle X L) N) = cls L + KL.phi X L x₀ + cls N := by
  have hptL : Stacks.Picard.schemePullbackClass (toUnit X ≫ x₀).left (cls L) = 0 :=
    spc_point (X' := X) L x₀ (toUnit X) rfl
  have hμ : slice X x₀ ≫ μ[X].left = (translate X x₀).left := by
    rw [slice_eq, ← Over.comp_left]; rfl
  have hs : slice X x₀ ≫ (snd X X).left = (toUnit X ≫ x₀).left := by
    rw [slice_eq, ← Over.comp_left, lift_snd]
  unfold sliceLine
  rw [KernelsDet.cls_tens, ← schemePullbackClass_cls (slice X x₀) (KL.mumfordBundle X L),
    cls_mumfordBundle, sub_eq_add_neg]
  simp only [Stacks.Picard.schemePullbackClass_add, spc_neg,
    Stacks.Picard.schemePullbackClass_comp]
  rw [hμ, hs, hptL, phi_eq]
  change _ = cls L + (Stacks.Picard.schemePullbackClass (translate X x₀).left (cls L) - cls L) +
    cls N
  abel

/-- **`𝒫′ = Φ⁰(k(x₀))` is invertible.** -/
theorem isInvertibleModule_phi_zero_pointSheaf :
    Stacks.Ample.IsInvertibleModule X.left
      ((thetaFunctor L N 0).obj (pointSheaf X x₀)) :=
  KernelsDet.isInvertibleModule_of_iso (phiZeroPointIso X x₀ (KL.mumfordBundle X L) N).symm

attribute [local instance] isInvertibleModule_phi_zero_pointSheaf

/-- **The class of `𝒫′ = Φ⁰(k(x₀))`** is `[L] + φ_L(x₀) + [N]`. -/
theorem cls_phi_zero_pointSheaf :
    cls ((thetaFunctor L N 0).obj (pointSheaf X x₀)) = cls L + KL.phi X L x₀ + cls N :=
  (KernelsDet.cls_congr (phiZeroPointIso X x₀ (KL.mumfordBundle X L) N)).trans
    (cls_sliceLine x₀ L N)

/-- **For the twist `N = L⁻¹ ⊗ P_{x₀}⁻¹` of `RelativeCurve.twistN`, `𝒫′ ≅ 𝒪`.** -/
theorem nonempty_phi_zero_pointSheaf_twistN_iso :
    Nonempty ((thetaFunctor L (twistN L x₀) 0).obj (pointSheaf X x₀) ≅
      SheafOfModules.unit X.left.ringCatSheaf) := by
  have := isInvertibleModule_twistN L x₀
  have hc : cls ((thetaFunctor L (twistN L x₀) 0).obj (pointSheaf X x₀)) = 0 := by
    rw [cls_phi_zero_pointSheaf x₀ L (twistN L x₀), cls_twistN]
    abel
  exact (Stacks.SheafOfModules.picardClass_eq_zero_iff _ _ _ _).1 hc

end PointMumford


end AbelianPetri.Spectral.Theta
