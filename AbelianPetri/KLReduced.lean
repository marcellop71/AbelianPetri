/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.KLDualTop

/-!
# `K(L)` is reduced, from its first-order points

`OpenKLStalkReduced` (the stalks of `R²` of the Mumford bundle on `K(L)` are reduced) is reduced
to one statement about first-order points (`DualPointOfNonReduced`): a non-reduced stalk gives a
non-constant `ℂ[ε]`-point of `X` through a point of `K(L)` along which `R²` has length 2. Such a
point cannot exist: the Mumford bundle over it is trivial (`KL.dualTopTrivial`), so the derivative
of `φ_L` kills its tangent vector, and `T₀K(L) = 0` (`openTangentKernelZeroPic`) makes it constant.

## The Mumford bundle over a `ℂ[ε]`-point
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace AbelianPetri.KL.DualFibre

open InfBN

variable (X : Over (Spec (.of ℂ))) [GrpObj X]

/-- `X[ε] → X`, `(x, ε) ↦ b(ε)`, over `ℂ`. -/
noncomputable def vOf (b : Spec (.of (DualNumber ℂ)) ⟶ X.left) (hb : b ≫ X.hom = dualStructure) :
    XeO X ⟶ X :=
  Over.homMk (pullback.snd X.hom dualStructure ≫ b) (by
    rw [Category.assoc, hb]; exact pullback.condition.symm)

theorem vOf_tangent (ξ : TangentVector X) : vOf X ξ.ξ ξ.overC = ξ.v := rfl

variable [IsAbelianVariety ℂ X]

/-- `μ ∘ s = p ∘ shear_b`. -/
theorem s_mu (b : Spec (.of (DualNumber ℂ)) ⟶ X.left) (hb : b ≫ X.hom = dualStructure)
    (s : pullback X.hom dualStructure ⟶ (X ⊗ X).left)
    (hs₁ : s ≫ (fst X X).left = pullback.snd X.hom dualStructure ≫ b)
    (hs₂ : s ≫ (snd X X).left = pullback.fst X.hom dualStructure) :
    s ≫ μ[X].left = InfBN.shear X (vOf X b hb) ≫ pullback.fst X.hom dualStructure := by
  have : IsCommMonObj X := isCommMonObj_of_isProper_of_geometricallyIntegral X
  have hs : s = (lift (vOf X b hb) (prO X)).left := by
    apply (isPullback_fst_snd X).hom_ext
    · rw [hs₁, ← Over.comp_left, lift_fst]; rfl
    · rw [hs₂, ← Over.comp_left, lift_snd]; rfl
  rw [hs, InfBN.shear_fst, ← Over.comp_left, KL.mu_eq, MonObj.comp_mul, lift_fst, lift_snd,
    mul_comm]

variable (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]

omit [Stacks.Ample.IsInvertibleModule X.left L] in
/-- **Step 2: `s^* M ≅ shear_b^* p^* L ⊗ p^* L^∨`** on `X[ε]`. -/
theorem dualFibreIso (b : Spec (.of (DualNumber ℂ)) ⟶ X.left) (hb : b ≫ X.hom = dualStructure)
    (s : pullback X.hom dualStructure ⟶ (X ⊗ X).left)
    (hs₁ : s ≫ (fst X X).left = pullback.snd X.hom dualStructure ≫ b)
    (hs₂ : s ≫ (snd X X).left = pullback.fst X.hom dualStructure) :
    Nonempty ((Scheme.Modules.pullback s).obj (KL.mumfordBundle X L) ≅
      tens _ ((Scheme.Modules.pullback (InfBN.shear X (vOf X b hb))).obj
          ((Scheme.Modules.pullback (pullback.fst X.hom dualStructure)).obj L))
        ((Scheme.Modules.pullback (pullback.fst X.hom dualStructure)).obj
          (Stacks.Duality.dualModule L))) := by
  let Y := pullback X.hom dualStructure
  exact ⟨KL.pullbackTensIso s _ _ ≪≫
    ((Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨Y.toRingedSpace.presheaf, Y.toRingedSpace.IsSheaf⟩).mapIso
        ((Scheme.Modules.pullbackComp s μ[X].left).app L ≪≫
          eqToIso (congrArg (fun h => (Scheme.Modules.pullback h).obj L)
            (s_mu X b hb s hs₁ hs₂)) ≪≫
          ((Scheme.Modules.pullbackComp (InfBN.shear X (vOf X b hb))
            (pullback.fst X.hom dualStructure)).app L).symm)).app _ ≪≫
    ((Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨Y.toRingedSpace.presheaf, Y.toRingedSpace.IsSheaf⟩).obj _).mapIso
        ((Scheme.Modules.pullbackComp s (snd X X).left).app _ ≪≫
          eqToIso (congrArg (fun h => (Scheme.Modules.pullback h).obj
            (Stacks.Duality.dualModule L)) hs₂))⟩

/-- The same with `L^∨` replaced by `L⁻¹` (`invLIsoDual`), as in `fibreBundle`. -/
theorem dualFibreIso_inv (b : Spec (.of (DualNumber ℂ)) ⟶ X.left) (hb : b ≫ X.hom = dualStructure)
    (s : pullback X.hom dualStructure ⟶ (X ⊗ X).left)
    (hs₁ : s ≫ (fst X X).left = pullback.snd X.hom dualStructure ≫ b)
    (hs₂ : s ≫ (snd X X).left = pullback.fst X.hom dualStructure) :
    Nonempty ((Scheme.Modules.pullback s).obj (KL.mumfordBundle X L) ≅
      tens _ ((Scheme.Modules.pullback (InfBN.shear X (vOf X b hb))).obj
          ((Scheme.Modules.pullback (pullback.fst X.hom dualStructure)).obj L))
        ((Scheme.Modules.pullback (pullback.fst X.hom dualStructure)).obj (invL X L))) := by
  have hLag : SheafOfModules.IsInvertible X.left.presheaf X.left.ringCatSheaf.2 L := inferInstance
  have hLst : Stacks.SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).2 hLag
  have hL1 : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} L 1 :=
    (Stacks.SheafOfModules.Scheme.isInvertible_iff_isFiniteLocallyFreeOfRank_one X.left L).1 hLst
  have hLf : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} L :=
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree.{0, 0, 0} L 1
  let Y := pullback X.hom dualStructure
  obtain ⟨e⟩ := dualFibreIso X L b hb s hs₁ hs₂
  exact ⟨e ≪≫ ((Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨Y.toRingedSpace.presheaf, Y.toRingedSpace.IsSheaf⟩).obj _).mapIso
      ((Scheme.Modules.pullback (pullback.fst X.hom dualStructure)).mapIso
        (invLIsoDual X L hLf).symm)⟩

omit [Stacks.Ample.IsInvertibleModule X.left L] in
/-- **Tangent-vector form**: for `ξ` at the origin, `s^* M ≅ ξ.translate^* p^* L ⊗ p^* L^∨`. -/
theorem dualFibreIso_tangent (ξ : TangentVector X) (s : pullback X.hom dualStructure ⟶ (X ⊗ X).left)
    (hs₁ : s ≫ (fst X X).left = pullback.snd X.hom dualStructure ≫ ξ.ξ)
    (hs₂ : s ≫ (snd X X).left = pullback.fst X.hom dualStructure) :
    Nonempty ((Scheme.Modules.pullback s).obj (KL.mumfordBundle X L) ≅
      tens _ ((Scheme.Modules.pullback ξ.translate).obj
          ((Scheme.Modules.pullback (pullback.fst X.hom dualStructure)).obj L))
        ((Scheme.Modules.pullback (pullback.fst X.hom dualStructure)).obj
          (Stacks.Duality.dualModule L))) :=
  dualFibreIso X L ξ.ξ ξ.overC s hs₁ hs₂

end AbelianPetri.KL.DualFibre



open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

namespace AbelianPetri.KL.Reduced

open InfBN

section Point

variable (X : Over (Spec (.of ℂ)))

/-- `X[ε] → X × X`, `(y, ε) ↦ (b(ε), y)`: the fibre of `pr₁` over a `ℂ[ε]`-point `b`. -/
noncomputable abbrev dualSection (b : Spec (.of (DualNumber ℂ)) ⟶ X.left)
    (hb : b ≫ X.hom = dualStructure) :
    pullback X.hom dualStructure ⟶ (X ⊗ X).left :=
  pullback.lift (pullback.snd X.hom dualStructure ≫ b) (pullback.fst X.hom dualStructure)
    (by rw [Category.assoc, hb, pullback.condition])

theorem dualSection_fst (b : Spec (.of (DualNumber ℂ)) ⟶ X.left) (hb : b ≫ X.hom = dualStructure) :
    dualSection X b hb ≫ (fst X X).left = pullback.snd X.hom dualStructure ≫ b :=
  pullback.lift_fst _ _ _

theorem dualSection_snd (b : Spec (.of (DualNumber ℂ)) ⟶ X.left) (hb : b ≫ X.hom = dualStructure) :
    dualSection X b hb ≫ (snd X X).left = pullback.fst X.hom dualStructure :=
  pullback.lift_snd _ _ _

variable [GrpObj X]

omit [GrpObj X] in
theorem isPullback_dualSection (b : Spec (.of (DualNumber ℂ)) ⟶ X.left)
    (hb : b ≫ X.hom = dualStructure) :
    IsPullback (dualSection X b hb) (pullback.snd X.hom dualStructure) (fst X X).left b := by
  refine IsPullback.of_right (h₁₂ := (snd X X).left) (h₂₂ := X.hom) (v₁₃ := X.hom) ?_
    (dualSection_fst X b hb) (isPullback_fst_snd X).flip
  rw [dualSection_snd, hb]
  exact IsPullback.of_hasPullback X.hom dualStructure

omit [GrpObj X] in
/-- On the closed fibre, `dualSection` is the fibre section over the closed point of `b`. -/
theorem closedFibre_dualSection (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (b : Spec (.of (DualNumber ℂ)) ⟶ X.left) (hb : b ≫ X.hom = dualStructure)
    (hba : dualClosedPoint ≫ b = a.left) :
    closedFibre X ≫ dualSection X b hb = (KLVanish.fibreSection X a).left := by
  apply pullback.hom_ext
  · have h1 : (KLVanish.fibreSection X a).left ≫ (fst X X).left = X.hom ≫ a.left := by
      rw [← Over.comp_left, lift_fst, Over.comp_left]; rfl
    refine Eq.trans ?_ h1.symm
    change closedFibre X ≫ dualSection X b hb ≫ (fst X X).left = _
    rw [dualSection_fst, ← Category.assoc, pullback.lift_snd, Category.assoc, hba]
  · change closedFibre X ≫ dualSection X b hb ≫ (snd X X).left =
      (KLVanish.fibreSection X a).left ≫ (snd X X).left
    rw [dualSection_snd, pullback.lift_fst, KLVanish.fibreSection_snd]

end Point

section Trivial

variable (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]
  (hdim : topologicalKrullDim X.left = 2) (hamp : Scheme.Modules.IsAmple X.left L)

omit [IsAbelianVariety ℂ X] in
theorem isInvertibleModule_mumfordBundle :
    Stacks.Ample.IsInvertibleModule (X ⊗ X).left (mumfordBundle X L) := by
  have hst := (Stacks.SheafOfModules.Scheme.isInvertible_iff_isFiniteLocallyFreeOfRank_one
    (X ⊗ X).left (mumfordBundle X L)).2 (mumfordBundle_rank_one X L)
  exact (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).1 hst

set_option linter.unusedSectionVars false in
include hdim hamp in
/-- **Over a `ℂ[ε]`-point `b` through `a ∈ K(L)` with `Γ(b^* R²)` of length `2`, the Mumford
bundle restricted to `X[ε]` is trivial**, given Serre duality on `X[ε]` (`DualTopTrivial`):
top-degree base change along `b` and the closed fibre `t_a^* L ⊗ L⁻¹ ≅ 𝒪`. -/
theorem trivial_of_length (hD : DualTopTrivial X) (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (ha : a ∈ kernelSet X L) (b : Spec (.of (DualNumber ℂ)) ⟶ X.left)
    (hb : b ≫ X.hom = dualStructure) (hba : dualClosedPoint ≫ b = a.left)
    (hlen : Module.length Γ(Spec (.of (DualNumber ℂ)), ⊤)
      Γ((Scheme.Modules.pullback b).obj (R2 X L), ⊤) = 2) :
    Nonempty ((Scheme.Modules.pullback (dualSection X b hb)).obj (mumfordBundle X L) ≅
      structureModule _) := by
  have hM : (mumfordBundle X L).IsCoherent := mumfordBundle_isCoherent X L
  have := (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent
    (mumfordBundle X L)).1
  have := isInvertibleModule_mumfordBundle X L
  refine hD _ ?_ ?_
  · obtain ⟨e₁⟩ := KLVanish.mumfordFibreIso X L a
    have := KLVanish.isInvertibleModule_fibreBundle L a
    have h0 : ExceptionalCurveContraction.cls (KLVanish.fibreBundle L a) = 0 := by
      rw [KLVanish.cls_fibreBundle]; exact (mem_kernelSet_iff X L a).1 ha
    obtain ⟨e₂⟩ := (Stacks.SheafOfModules.picardClass_eq_zero_iff _ _ _ _).1 h0
    exact ⟨(Scheme.Modules.pullbackComp (closedFibre X) (dualSection X b hb)).app _ ≪≫
      eqToIso (congrArg (fun h => (Scheme.Modules.pullback h).obj (mumfordBundle X L))
        (closedFibre_dualSection X a b hb hba)) ≪≫ e₁ ≪≫ e₂⟩
  · let e := Chart.topBaseChangeIsoOf X hdim b (dualSection X b hb)
      (pullback.snd X.hom dualStructure) (isPullback_dualSection X b hb) (mumfordBundle X L)
    rw [← hlen]
    exact (((SheafOfModules.evaluation _ (Opposite.op ⊤)).mapIso e).toLinearEquiv.length_eq).symm

end Trivial

section Translate

variable {X : Over (Spec (.of ℂ))} [GrpObj X]

/-- `Spec ℂ[ε]` as a scheme over `ℂ`. -/
noncomputable abbrev DO : Over (Spec (.of ℂ)) := Over.mk dualStructure

/-- A `ℂ[ε]`-point as a morphism over `ℂ`. -/
noncomputable abbrev bO (b : Spec (.of (DualNumber ℂ)) ⟶ X.left) (hb : b ≫ X.hom = dualStructure) :
    DO ⟶ X := Over.homMk b hb

/-- The closed point of `Spec ℂ[ε]`, over `ℂ`. -/
noncomputable abbrev cpO : 𝟙_ (Over (Spec (.of ℂ))) ⟶ DO :=
  Over.homMk dualClosedPoint dualClosedPoint_comp_dualStructure'

/-- `X[ε] → Spec ℂ[ε]`, over `ℂ`. -/
noncomputable abbrev pO : XeO X ⟶ DO :=
  Over.homMk (pullback.snd X.hom dualStructure) pullback.condition.symm

/-- **`b` translated to the origin**: `ξ = b · a⁻¹`, a tangent vector at `0`. -/
noncomputable def tvec (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (b : Spec (.of (DualNumber ℂ)) ⟶ X.left) (hb : b ≫ X.hom = dualStructure)
    (hba : dualClosedPoint ≫ b = a.left) : TangentVector X where
  ξ := (bO b hb * (toUnit DO ≫ a)⁻¹).left
  overC := Over.w _
  origin := by
    have h1 : cpO ≫ bO b hb = a := by ext1; exact hba
    have h2 : cpO ≫ (bO b hb * (toUnit DO ≫ a)⁻¹) = η[X] := by
      rw [MonObj.comp_mul, GrpObj.comp_inv, h1, ← Category.assoc,
        toUnit_unique (cpO ≫ toUnit DO) (𝟙 _), Category.id_comp, mul_inv_cancel,
        Hom.one_def, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
    exact congrArg CommaMorphism.left h2

theorem tvec_v (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (b : Spec (.of (DualNumber ℂ)) ⟶ X.left) (hb : b ≫ X.hom = dualStructure)
    (hba : dualClosedPoint ≫ b = a.left) :
    (tvec a b hb hba).v = (pO ≫ bO b hb) * (toUnit (XeO X) ≫ a)⁻¹ := by
  have : (tvec a b hb hba).v = pO ≫ (bO b hb * (toUnit DO ≫ a)⁻¹) := by ext1; rfl
  rw [this, MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc,
    toUnit_unique (pO ≫ toUnit DO) (toUnit (XeO X))]

omit [GrpObj X] in
theorem toUnit_DO_left : (toUnit (DO : Over (Spec (.of ℂ)))).left = dualStructure := by
  simp

/-- **A zero tangent vector is constant**: `ξ = 0 → ξ = (ε ↦ 0)` (the constant vector is `0`,
`KL.tangentVector_eq_zero_of_const`). -/
theorem TangentVector.eq_const_of_eq_zero [LocallyOfFiniteType X.hom] (ξ : TangentVector X)
    (hξ : ξ = 0) : ξ.ξ = dualStructure ≫ η[X].left := by
  let c : TangentVector X :=
    { ξ := dualStructure ≫ η[X].left
      overC := by rw [Category.assoc, InfBN.eta_comp]; exact Category.comp_id _
      origin := by
        rw [← Category.assoc, dualClosedPoint_comp_dualStructure']; exact Category.id_comp _ }
  have hc : c = 0 := KL.tangentVector_eq_zero_of_const c rfl
  rw [hξ, ← hc]

theorem eq_const_of_tvec_eq_zero [LocallyOfFiniteType X.hom] (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (b : Spec (.of (DualNumber ℂ)) ⟶ X.left) (hb : b ≫ X.hom = dualStructure)
    (hba : dualClosedPoint ≫ b = a.left) (h0 : tvec a b hb hba = 0) :
    b = dualStructure ≫ a.left := by
  have h := TangentVector.eq_const_of_eq_zero _ h0
  have h1 : bO b hb * (toUnit DO ≫ a)⁻¹ = 1 := by
    ext1
    rw [Hom.one_def]
    change _ = (toUnit (DO : Over (Spec (.of ℂ)))).left ≫ η[X].left
    rw [toUnit_DO_left]
    exact h
  have h2 : bO b hb = toUnit DO ≫ a := mul_inv_eq_one.1 h1
  have h3 : b = (toUnit DO ≫ a).left := congrArg (fun k => k.left) h2
  calc b = (toUnit DO ≫ a).left := h3
    _ = (toUnit (DO : Over (Spec (.of ℂ)))).left ≫ a.left := rfl
    _ = dualStructure ≫ a.left := by rw [toUnit_DO_left]

variable [IsAbelianVariety ℂ X]

omit [IsAbelianVariety ℂ X] in
/-- **`shear_b = t_a ∘ shear_ξ`** on `X[ε]`, `ξ = b · a⁻¹`. -/
theorem shear_vOf_fst (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (b : Spec (.of (DualNumber ℂ)) ⟶ X.left) (hb : b ≫ X.hom = dualStructure)
    (hba : dualClosedPoint ≫ b = a.left) :
    InfBN.shear X (DualFibre.vOf X b hb) ≫ pullback.fst X.hom dualStructure =
      ((tvec a b hb hba).translate ≫ pullback.fst X.hom dualStructure) ≫ (translate X a).left := by
  have hv : DualFibre.vOf X b hb = pO ≫ bO b hb := by ext1; rfl
  simp only [TangentVector.translate]
  rw [InfBN.shear_fst, InfBN.shear_fst, ← Over.comp_left, KL.comp_translate_gen, tvec_v, hv,
    mul_assoc, mul_assoc, inv_mul_cancel, mul_one]

end Translate

section Class

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] [LocallyOfFiniteType X.hom]
  (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]

theorem stInv {Y : Scheme.{0}} (N : Y.Modules) [Stacks.Ample.IsInvertibleModule Y N] :
    Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf N :=
  inferInstance

omit [LocallyOfFiniteType X.hom] in
/-- **Step 3 (class)**: if the Mumford bundle is trivial on `X[ε]` over `b` (through `a ∈ K(L)`),
then `dφ_L(b · a⁻¹) = 0`. -/
theorem dPhiPic_tvec_eq_zero (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (ha : a ∈ kernelSet X L)
    (b : Spec (.of (DualNumber ℂ)) ⟶ X.left) (hb : b ≫ X.hom = dualStructure)
    (hba : dualClosedPoint ≫ b = a.left)
    (htriv : Nonempty ((Scheme.Modules.pullback (dualSection X b hb)).obj (mumfordBundle X L) ≅
      structureModule _)) :
    InfBN.dPhiPic L (tvec a b hb hba) = 0 := by
  set p := pullback.fst X.hom dualStructure
  set σ := (tvec a b hb hba).translate
  set ds := dualSection X b hb
  have hM := isInvertibleModule_mumfordBundle X L
  have hinv := KLVanish.isInvertibleModule_invL L
  have hLag : SheafOfModules.IsInvertible X.left.presheaf X.left.ringCatSheaf.2 L := inferInstance
  have hLst : Stacks.SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).2 hLag
  have hL1 : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} L 1 :=
    (Stacks.SheafOfModules.Scheme.isInvertible_iff_isFiniteLocallyFreeOfRank_one X.left L).1 hLst
  have hLf : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} L :=
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree.{0, 0, 0} L 1
  have hDual : Stacks.Ample.IsInvertibleModule X.left (Stacks.Duality.dualModule L) :=
    Stacks.SheafOfModules.isInvertible_of_iso _ _ (invLIsoDual X L hLf)
  have hds1 := dualSection_fst X b hb
  have hds2 := dualSection_snd X b hb
  have hmu : ds ≫ μ[X].left = (σ ≫ p) ≫ (translate X a).left := by
    rw [DualFibre.s_mu X b hb ds hds1 hds2]; exact shear_vOf_fst a b hb hba
  -- (T) the class of `ds^* M` vanishes
  have hT : Stacks.SheafOfModules.pullbackPicardClass ds (mumfordBundle X L)
      (stInv (mumfordBundle X L)) = 0 :=
    (Stacks.SheafOfModules.pullbackPicardClass_eq_zero_iff _ _ _).2
      ⟨((Stacks.ProjectiveBundleQuotients.pullbackIso ds).app _).symm ≪≫ htriv.some⟩
  -- (S) additivity
  have hS := Stacks.SheafOfModules.pullbackPicardClass_tensorSheaf ds
    ((Scheme.Modules.pullback μ[X].left).obj L)
    ((Scheme.Modules.pullback (snd X X).left).obj (Stacks.Duality.dualModule L))
    (stInv _) (stInv _) (stInv (mumfordBundle X L))
  -- (A) the first factor
  have hA : Stacks.SheafOfModules.pullbackPicardClass ds ((Scheme.Modules.pullback μ[X].left).obj L)
      (stInv _) = Stacks.SheafOfModules.pullbackPicardClass (σ ≫ p) L (KL.hInv X L) := by
    obtain ⟨e⟩ := ha
    rw [Stacks.SheafOfModules.pullbackPicardClass_congr ds _ _ (stInv _)
        (Stacks.RingedSpace.modulePullback_isInvertible _ L)
        ((Stacks.ProjectiveBundleQuotients.pullbackIso μ[X].left).app L),
      ← Stacks.SheafOfModules.pullbackPicardClass_comp ds μ[X].left L (KL.hInv X L), hmu,
      Stacks.SheafOfModules.pullbackPicardClass_comp (σ ≫ p) (translate X a).left L (KL.hInv X L)
        (Stacks.RingedSpace.modulePullback_isInvertible _ L)]
    exact Stacks.SheafOfModules.pullbackPicardClass_congr _ _ _ _ _
      (((Stacks.ProjectiveBundleQuotients.pullbackIso (translate X a).left).app L).symm ≪≫ e)
  -- (B) the second factor
  have hB : Stacks.SheafOfModules.pullbackPicardClass ds
      ((Scheme.Modules.pullback (snd X X).left).obj (Stacks.Duality.dualModule L)) (stInv _) =
      -Stacks.SheafOfModules.pullbackPicardClass p L (KL.hInv X L) := by
    rw [Stacks.SheafOfModules.pullbackPicardClass_congr ds _ _ (stInv _)
        (Stacks.RingedSpace.modulePullback_isInvertible _ _)
        ((Stacks.ProjectiveBundleQuotients.pullbackIso (snd X X).left).app _),
      ← Stacks.SheafOfModules.pullbackPicardClass_comp ds (snd X X).left _ (stInv _), hds2,
      Stacks.SheafOfModules.pullbackPicardClass_congr p _ (invL X L) (stInv _) (stInv _)
        (invLIsoDual X L hLf).symm,
      KLVanish.ppc_eq, KLVanish.ppc_eq, KLVanish.cls_invL, map_neg]
  unfold InfBN.dPhiPic
  rw [sub_eq_zero, ← add_neg_eq_zero, ← hA, ← hB, ← hS]
  exact hT

end Class

section Compose

variable (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]

set_option linter.unusedVariables false in
/-- **Named (narrow), step 1: a non-reduced stalk of `R²` gives a `ℂ[ε]`-point.** If some stalk of
`R² pr₁_* M` is not killed by its maximal ideal, there are `a ∈ K(L)` and a non-constant
`ℂ[ε]`-point `b` through `a` with `Γ(b^* R²)` of length `2` over `ℂ[ε]`. True: the stalk at
`x = a` is cyclic (`mumfordRTwoFiberCyclic`), `R_x ≅ 𝒪_x/I` with `I ⊊ 𝔪`; a nonzero functional on
`𝔪/(𝔪² + I)` gives a surjective local `ℂ`-algebra map `𝒪_x → ℂ[ε]` killing `I`, and
`Γ(b^* R²) = R_x ⊗ ℂ[ε] = ℂ[ε]`. -/
def DualPointOfNonReduced : Prop :=
  ¬ MumfordRTwoStalkReduced X L →
    ∃ a ∈ kernelSet X L, ∃ (b : Spec (.of (DualNumber ℂ)) ⟶ X.left)
      (hb : b ≫ X.hom = dualStructure), dualClosedPoint ≫ b = a.left ∧
      b ≠ dualStructure ≫ a.left ∧
      Module.length Γ(Spec (.of (DualNumber ℂ)), ⊤)
        Γ((Scheme.Modules.pullback b).obj (R2 X L), ⊤) = 2

/-- **`MumfordRTwoStalkReduced ⇐ TangentKernelZeroPic`**, given Serre duality on `X[ε]` and the
`ℂ[ε]`-point of step 1. -/
theorem stalkReduced_of [LocallyOfFiniteType X.hom] (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (hD : DualTopTrivial X)
    (hK : InfBN.TangentKernelZeroPic L) (h1 : DualPointOfNonReduced X L) :
    MumfordRTwoStalkReduced X L := by
  by_contra hn
  obtain ⟨a, ha, b, hb, hba, hne, hlen⟩ := h1 hn
  exact hne (eq_const_of_tvec_eq_zero a b hb hba (hK _ (dPhiPic_tvec_eq_zero L a ha b hb hba
    (trivial_of_length X L hdim hamp hD a ha b hb hba hlen))))

end Compose


end AbelianPetri.KL.Reduced

namespace AbelianPetri

open KL KL.Reduced

set_option linter.unusedVariables false in
/-- **`OpenKLStalkReduced ⇐ DualTopTrivial + TangentKernelZeroPic`** (with step 1 named). -/
theorem openKLStalkReduced_of
    (hD : ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
      topologicalKrullDim X.left = 2 → DualTopTrivial X)
    (hK : OnEverySetting fun X _ _ L _ _ => InfBN.TangentKernelZeroPic L)
    (h1 : OnEverySetting fun X _ _ L _ _ => DualPointOfNonReduced X L) :
    OpenKLStalkReduced := by
  intro X _ _ hdim L _ hamp n hn hh0 hNS
  exact stalkReduced_of X L hdim hamp (hD X hdim) (hK X hdim L hamp n hn hh0 hNS)
    (h1 X hdim L hamp n hn hh0 hNS)

end AbelianPetri


/-! ## Composition

`DualTopTrivial` ⇒ the Mumford bundle over the `ℂ[ε]`-point is trivial (`trivial_of_length`) ⇒
`dφ_L(b · a⁻¹) = 0` (`dPhiPic_tvec_eq_zero`), composed in `stalkReduced_of`; `TangentKernelZeroPic`
is `openTangentKernelZeroPic`. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AbelianPetri

open KL KL.Reduced

/-- **`MumfordRTwoStalkReduced` from `DualTopTrivial` and step 1**, on one setting, with `K(L)`
finite (which gives `T₀K(L) = 0`, `KL.tangentKernelZeroPic_of_finite`). -/
theorem KL.Reduced.stalkReduced_of_step1 {X : Over (Spec (.of ℂ))} [GrpObj X]
    [IsAbelianVariety ℂ X] (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
    (hdim : topologicalKrullDim X.left = 2) (hamp : Scheme.Modules.IsAmple X.left L)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
      c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
        (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
        Faltings.picZero ℂ X)
    (hfin : (kernelSet X L).Finite)
    (hD : DualTopTrivial X) (h1 : DualPointOfNonReduced X L) : MumfordRTwoStalkReduced X L :=
  stalkReduced_of X L hdim hamp hD (KL.tangentKernelZeroPic_of_finite L hdim hamp hNS hfin) h1

/-- **`OpenKLStalkReduced` from `DualTopTrivial` and step 1** (`TangentKernelZeroPic` proved). -/
theorem openKLStalkReduced_of_step1
    (hD : ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
      topologicalKrullDim X.left = 2 → DualTopTrivial X)
    (h1 : OnEverySetting fun X _ _ L _ _ => DualPointOfNonReduced X L) :
    OpenKLStalkReduced :=
  openKLStalkReduced_of hD openTangentKernelZeroPic h1

end AbelianPetri

namespace AbelianPetri

/-- **The first-order points of `K(L)` along which `R²` has length 2**, on every setting: the one
statement left for `OpenKLStalkReduced`. -/
def OpenDualPointOfNonReduced : Prop :=
  OnEverySetting fun X _ _ L _ _ => KL.Reduced.DualPointOfNonReduced X L

/-- **`OpenKLStalkReduced` from `DualPointOfNonReduced` alone** (`DualTopTrivial` proved). -/
theorem openKLStalkReduced_of_dualPoint (h1 : OpenDualPointOfNonReduced) : OpenKLStalkReduced :=
  openKLStalkReduced_of_step1 (fun X _ _ hdim => KL.dualTopTrivial X hdim) h1

end AbelianPetri

namespace AbelianPetri

/-- The theorem conditional on 3 open points, `Pareschi18Vanishing` among them. -/
theorem mainTheorem_of_openPoints_dualPetriVan (h1 : OpenDualPointOfNonReduced)
    (hP : OpenPetriClosedOnStratum)
    (hV : OpenPareschi18Vanishing) : MainTheorem :=
  mainTheorem_of_openPoints_klStalk (openKLStalkReduced_of_dualPoint h1) hP hV

/-- The full statement on the same 3 open points. -/
theorem mainTheoremFull_of_openPoints_dualPetriVan (h1 : OpenDualPointOfNonReduced)
    (hP : OpenPetriClosedOnStratum) (hV : OpenPareschi18Vanishing) : MainTheoremFull :=
  mainTheoremFull_of_mainTheorem (mainTheorem_of_openPoints_dualPetriVan h1 hP hV)

end AbelianPetri
