/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.KLPhi
import StacksFrontier.AlgebraicGeometry.PullbackTensor.StalkFormula
import StacksFrontier.AlgebraicGeometry.EulerCharIso.SchemeIsoDegree

/-!
# `|K(L)| = χ(L)²` from Mumford's proof of Riemann–Roch (§16), split into standard pieces

`M = μ^* L ⊗ pr₂^* L^∨` on `X × X` restricts on `{x} × X` to `t_x^* L ⊗ L^∨`.
* `ShearChi`: the shear `(x, y) ↦ (x + y, y)` is an automorphism of `X × X` pulling
  `pr₁^* L ⊗ pr₂^* L^∨` back to `M`, so the two have the same `χ`.
* `ChiProduct`: Künneth, `χ(pr₁^* L ⊗ pr₂^* L^∨) = χ(L) χ(L^∨)`.
* `chi_dual_eq` (project, Serre duality): `χ(L^∨) = χ(L)`.
* `ChiKernel`: Leray along `pr₁`: `R^i pr₁_* M` is supported on the finite `K(L)`, zero for
  `i ≠ g = 2`, of length one at each point (`K(L)` reduced in characteristic `0`), so
  `χ(M) = (-1)^g |K(L)| = |K(L)|`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace AbelianPetri.KL

variable (X : Over (Spec (.of ℂ))) [GrpObj X] (L : X.left.Modules)

/-- `M = μ^* L ⊗ pr₂^* L^∨` on `X × X`. -/
noncomputable def mumfordBundle : (X ⊗ X).left.Modules :=
  tens _ ((Scheme.Modules.pullback μ[X].left).obj L)
    ((Scheme.Modules.pullback (snd X X).left).obj (Stacks.Duality.dualModule L))

/-- `pr₁^* L ⊗ pr₂^* L^∨` on `X × X`. -/
noncomputable def productBundle : (X ⊗ X).left.Modules :=
  tens _ ((Scheme.Modules.pullback (fst X X).left).obj L)
    ((Scheme.Modules.pullback (snd X X).left).obj (Stacks.Duality.dualModule L))

/-- **Shear invariance**: `χ(M) = χ(pr₁^* L ⊗ pr₂^* L^∨)`. Proved: `shearChi`. -/
def ShearChi : Prop := chi (X ⊗ X) (mumfordBundle X L) = chi (X ⊗ X) (productBundle X L)

/-- **Künneth**: `χ(pr₁^* L ⊗ pr₂^* L^∨) = χ(L) χ(L^∨)`. Proved: `chiProduct_holds`. -/
def ChiProduct : Prop :=
  chi (X ⊗ X) (productBundle X L) = chi X L * chi X (Stacks.Duality.dualModule L)

/-- **Leray along `pr₁`**: `χ(M) = |K(L)|` (`g = 2`, characteristic `0`, `L` ample). Open. -/
def ChiKernel : Prop := chi (X ⊗ X) (mumfordBundle X L) = Nat.card (kernelSet X L)

/-- `|K(L)| = χ(L)²` from `χ(M) = χ(L)²` and `χ(M) = |K(L)|`. -/
theorem orderChi_of (h1 : chi (X ⊗ X) (mumfordBundle X L) = chi X L ^ 2)
    (h2 : ChiKernel X L) : OrderChi X L := by
  unfold OrderChi
  unfold ChiKernel at h2
  have h : ((Nat.card (kernelSet X L) : ℕ) : ℤ) = ((chi X L).natAbs ^ 2 : ℕ) := by
    rw [← h2, h1]; push_cast; rw [sq_abs]
  exact_mod_cast h

/-- **The Leray inequality `χ(M) ≤ |K(L)|`**, the half of `ChiKernel` the lower bound uses
(`Nat.card` of an infinite set is `0`, so for `χ(M) > 0` it also asserts `K(L)` finite).
Open. -/
def ChiKernelLe : Prop := chi (X ⊗ X) (mumfordBundle X L) ≤ Nat.card (kernelSet X L)

theorem chiKernelLe_of_chiKernel (h : ChiKernel X L) : ChiKernelLe X L := le_of_eq h

/-- `OrderChiLower` from `χ(M) = χ(L)² ≠ 0` and `χ(M) ≤ |K(L)|`. -/
theorem orderChiLower_of_le (hpos : chi X L ≠ 0)
    (h1 : chi (X ⊗ X) (mumfordBundle X L) = chi X L ^ 2) (h2 : ChiKernelLe X L) :
    OrderChiLower X L := by
  unfold ChiKernelLe at h2
  rw [h1] at h2
  have hle : (chi X L).natAbs ^ 2 ≤ Nat.card (kernelSet X L) := by
    have : ((chi X L).natAbs ^ 2 : ℕ) = chi X L ^ 2 := by push_cast; rw [sq_abs]
    exact_mod_cast this ▸ h2
  have hne : Nat.card (kernelSet X L) ≠ 0 := by
    have := pow_pos (Int.natAbs_pos.2 hpos) 2
    omega
  have : Finite (kernelSet X L) := Nat.finite_of_card_ne_zero hne
  have hfin : (kernelSet X L).Finite := Set.toFinite _
  exact ⟨hfin.toFinset, by simp, by rwa [← Nat.card_eq_card_finite_toFinset hfin]⟩

variable [IsAbelianVariety ℂ X] [Stacks.Ample.IsInvertibleModule X.left L]

/-- **`χ(M) = χ(L)²`** on the abelian surface, from shear invariance, Künneth and
`χ(L^∨) = χ(L)`. -/
theorem chi_mumfordBundle (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (hs : ShearChi X L) (hk : ChiProduct X L) :
    chi (X ⊗ X) (mumfordBundle X L) = chi X L ^ 2 := by
  have hLf : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} L :=
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree.{0, 0, 0} L 1
  rw [hs, hk, chi_dual_eq X L hamp hdim L hLf, sq]

end AbelianPetri.KL

namespace AbelianPetri.KL

/-- `χ(f^* F) = χ(F)` for an automorphism `f` over `ℂ`. -/
theorem chi_pullback_of_isIso (Y : Over (Spec (.of ℂ))) (f : Y ⟶ Y) [IsIso f]
    (F : Y.left.Modules) : chi Y ((Scheme.Modules.pullback f.left).obj F) = chi Y F := by
  unfold chi hi
  refine finsum_congr fun n => ?_
  have h := finrank_cohomologyOverField_pullback ℂ f.left Y.hom F n
  rw [Over.w f] at h
  rw [h]

/-- `f^*(A ⊗ B) ≅ f^* A ⊗ f^* B`. -/
noncomputable def pullbackTensIso {Y Z : Scheme.{0}} (f : Y ⟶ Z) (A B : Z.Modules) :
    (Scheme.Modules.pullback f).obj (tens Z A B) ≅
      tens Y ((Scheme.Modules.pullback f).obj A) ((Scheme.Modules.pullback f).obj B) :=
  (Stacks.ProjectiveBundleQuotients.pullbackIso f).app _ ≪≫
    Stacks.RingedSpace.pullbackTensorIsoApp f.toLRSHom.toShHom A B ≪≫
    ((Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨Y.toRingedSpace.presheaf, Y.toRingedSpace.IsSheaf⟩).mapIso
        ((Stacks.ProjectiveBundleQuotients.pullbackIso f).app A).symm).app _ ≪≫
    ((Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨Y.toRingedSpace.presheaf, Y.toRingedSpace.IsSheaf⟩).obj _).mapIso
        ((Stacks.ProjectiveBundleQuotients.pullbackIso f).app B).symm


section Shear

variable (X : Over (Spec (.of ℂ))) [GrpObj X] (L : X.left.Modules)

/-- The shear `(x, y) ↦ (x y, y)` of `X × X`. -/
noncomputable def shear : X ⊗ X ⟶ X ⊗ X := lift (fst X X * snd X X) (snd X X)

/-- Its inverse `(x, y) ↦ (x y⁻¹, y)`. -/
noncomputable def shearInv : X ⊗ X ⟶ X ⊗ X := lift (fst X X * (snd X X)⁻¹) (snd X X)

instance : IsIso (shear X) :=
  ⟨⟨shearInv X, by
    apply CartesianMonoidalCategory.hom_ext
    · simp [shear, shearInv, MonObj.comp_mul, GrpObj.comp_inv]
    · simp [shear, shearInv], by
    apply CartesianMonoidalCategory.hom_ext
    · simp [shear, shearInv, MonObj.comp_mul]
    · simp [shear, shearInv]⟩⟩

theorem mu_eq : μ[X] = fst X X * snd X X := by
  change μ = lift (fst X X) (snd X X) ≫ μ
  rw [lift_fst_snd, Category.id_comp]

theorem shear_fst : (shear X).left ≫ (fst X X).left = μ[X].left := by
  rw [← Over.comp_left, shear, lift_fst, mu_eq]

theorem shear_snd : (shear X).left ≫ (snd X X).left = (snd X X).left := by
  rw [← Over.comp_left, shear, lift_snd]

/-- `shear^* (pr₁^* L ⊗ pr₂^* L^∨) ≅ μ^* L ⊗ pr₂^* L^∨`. -/
noncomputable def shearIso :
    (Scheme.Modules.pullback (shear X).left).obj (productBundle X L) ≅ mumfordBundle X L :=
  pullbackTensIso (shear X).left _ _ ≪≫
    ((Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨(X ⊗ X).left.toRingedSpace.presheaf, (X ⊗ X).left.toRingedSpace.IsSheaf⟩).mapIso
        ((Scheme.Modules.pullbackComp (shear X).left (fst X X).left).app L ≪≫
          eqToIso (congrArg (fun h => (Scheme.Modules.pullback h).obj L) (shear_fst X)))).app _ ≪≫
    ((Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨(X ⊗ X).left.toRingedSpace.presheaf, (X ⊗ X).left.toRingedSpace.IsSheaf⟩).obj _).mapIso
        ((Scheme.Modules.pullbackComp (shear X).left (snd X X).left).app _ ≪≫
          eqToIso (congrArg (fun h => (Scheme.Modules.pullback h).obj
            (Stacks.Duality.dualModule L)) (shear_snd X)))

/-- **`ShearChi` holds.** -/
theorem shearChi : ShearChi X L := by
  unfold ShearChi
  rw [← chi_pullback_of_isIso (X ⊗ X) (shear X) (productBundle X L)]
  exact (chi_congr _ (shearIso X L)).symm

end Shear

end AbelianPetri.KL
