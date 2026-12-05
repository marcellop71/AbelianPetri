/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.Theta.Sections
import AbelianPetri.Spectral.Theta.SectionsPoint
import AbelianPetri.Spectral.Theta.FiniteLength
import AbelianPetri.Spectral.Theta.EigenPoints
import AbelianPetri.Spectral.Theta.EigenPointsSupport
import AbelianPetri.Spectral.Theta.Numerics2
import AbelianPetri.Spectral.CurveNumerics
import AbelianPetri.StableSimple
import AbelianPetri.KLFinite
import AbelianPetri.LMDualFree
import StacksFrontier.Topology.Sheaves.Cohomology.PerfectComplexes.UnitComplexMaps
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.DualSectionsInfinitesimal
import StacksFrontier.AlgebraicGeometry.Chow.BivariantLemmas.DualBaseChangeNaturality
import StacksFrontier.AlgebraicGeometry.Modules.DualFiniteLocallyFreeReflexive
import StacksFrontier.AlgebraicGeometry.Modules.DualFiniteLocallyFree

/-!
# The dual form of the eigen-points, and the count for one section (route T: T5 (iii)–(iv), T5′)

`Theta/EigenPoints.lean` gives, for a direction `v` of the fibre `E(x₀)` (`E = lmE _ s`), points
`a` with `ψ : P_a ⟶ E` whose fibre at `x₀` lands in `ℂ v`. The sections `u_M(w)` of
`Theta/Sections.lean` take `w : κ ⟶ κ ⊗ W` (`W = lmDual _ s`, `E = W^∨`) and the transpose
`θ = (W ⟶ W^∨∨ ⟶ P_a^∨)`. This file is the bridge between the two and the resulting count.

## What is proved

* **The duality bridge (1)**, `exists_fibre_kill`, `exists_killsLine`: for `W` finite locally
  free, a `ℂ`-point `x₀` and `v ∈ W^∨(x₀)` with `ℂ v ≠ W^∨(x₀)`, there is
  `w : k(x₀) ⟶ k(x₀) ⊗ W`, `w ≠ 0`, with `w ≫ (k(x₀) ⊗ θ) = 0` for every invertible `P` and
  every `ψ : P ⟶ W^∨` whose fibre at `x₀` lands in `ℂ v` (`KillsLine`). The vector `t ∈ W(x₀)`
  behind `w` is the image of a functional on `W^∨(x₀)` vanishing on `v`
  (`exists_hom_unit_of_functional`: tilde–Γ adjunction on the point), through
  `x₀^*(W^∨∨) ≅ (x₀^* W^∨)^∨` (`Stacks.FundamentalGroup.pullbackDualSheafIso`) and
  `W ≅ W^∨∨`; the vanishing is the naturality of the dual base-change map
  (`Stacks.Chow.pullbackDualMap_naturality`), so no pairing on fibres is computed. `w` is
  `pointW x₀ W t`: `𝒪 ⟶ 𝒪 ⊗ x₀^* W` of `t`, pushed forward, through the projection formula
  (`pointProjIso`); `pointW_comp` is its naturality in `W`, `pointW_ne_zero` its injectivity.
  `killsLine_comp_iso` moves `w` to any `Q ≅ k(x₀)` (the quotient of a `TwoStep`).
* **(2)** `transpose_ne_zero`: `ψ ≠ 0 → θ ≠ 0`.
* **(3)** `supp_cokernel_dim_le_one`: a nonzero `θ : W ⟶ M'` into an invertible sheaf on the
  integral surface has a cokernel with support of dimension `≤ 1` (rank additivity).
* **(4)** `cls_dualSheaf_fibreBundle`: `[P_a^∨] = -φ_L(a)`; `dualSheaf_fibreBundle_matching`:
  the two hypotheses `[M'] ∈ Pic⁰`, `[M'] + φ_L(a) = 0` of
  `EigenPointsSupport.mem_supp_cokernel_of_comp_theta_eq_zero` for `M' = P_a^∨`.
* **(5) The count.** `exists_points_supp_cokernel_sectionU`: under the block of
  `exists_points_of_direction`, for any `TwoStep` `E` from `𝒪`, any source `κ` with `Φ⁰(κ)`
  invertible and any `w : κ ⟶ E.S₂.X₃ ⊗ W` killing the line `ℂ v`, `supp (coker u_W(w))`
  contains `(d + 1) · |K(L)|` distinct points (`d · |K(L)|` from E3 and T5′, `|K(L)|` from
  T3, disjoint). `exists_points_supp_cokernel_sectionU_point` packages it with the bridge:
  `κ = k(x₀)`, `E.S₂.X₃ ≅ k(x₀)` (the form `exists_twoStep_point` produces), and for all
  `v = v₀ b₀ + v₁ b₁` with `v₀ ≠ 0`, `v₁ / v₀ ∉ B` (`B` finite) a nonzero `w` and a set
  `T ⊆ supp (coker u_W(w))` with `T.ncard = (d + 1) · |K(L)|`, the shape
  `FiniteSupportCount.ncard_le_chi_of_subset_supp` takes.

## What is NOT proved

* The finiteness of `A₂ = {a ∉ K(L) : dim Hom(P_a, E) ≥ 2}`: it is the hypothesis `hA₂` (T6).
* That `supp (coker u_W(w))` has dimension `≤ 0`, the other hypothesis of
  `ncard_le_chi_of_subset_supp` (T6), and `|K(L)| = n²`.
* The invertibility of `Φ⁰(k(x₀))` is an instance hypothesis
  (`SectionsPoint.isInvertibleModule_phi_zero_pointSheaf` gives it for `N` invertible).
* `w` is chosen (an existence statement), not a function of `v`; nothing is said about
  `u_W(w)` being an epimorphism or nonzero (that is `exists_twoStep_point`, under `Φ⁰(w)` epi).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open Stacks.AlgebraicGeometry.ReflexiveModules Stacks.SheafOfModules.SheafHomStalk
open scoped CategoryTheory.MonObj

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

namespace AbelianPetri.Spectral.Theta

attribute [local instance] tpModulesMonoidal

open Stacks.ProjectionFormula (tensorRightInvertible)
open ExceptionalCurveContraction KLVanish PencilIncidenceFibres
open LaurentPolynomial PencilEndAlgebra PencilFamily PencilChart PencilEndFibre FibreLine
open PencilEnd PencilEndRestrict Module SpectralLine NotSquare FibreMatrix
open Stacks.Zeta DegDiv EigenQuotient

attribute [local instance] AlgebraicGeometry.modulesLinear famLinear famGmLinear
attribute [local instance] KL.Reduced.isInvertibleModule_mumfordBundle KernelsDet.ofRank_one

section Spec

/-- An isomorphism is injective on global sections. -/
theorem app_top_eq_zero_of_iso {Y : Scheme.{0}} {A B : Y.Modules} (e : A ≅ B) (a : Γ(A, ⊤))
    (h : e.hom.app ⊤ a = 0) : a = 0 := by
  have h1 : e.inv.app ⊤ (e.hom.app ⊤ a) = a := by
    have := congrArg (fun k => Scheme.Modules.Hom.app k ⊤ a) e.hom_inv_id
    exact this
  rw [← h1, h, map_zero]

/-- A finite locally free module is quasi-coherent. -/
theorem isQuasicoherent_of_isFiniteLocallyFree' {Y : Scheme.{0}} (F : Y.Modules)
    (hF : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} F) :
    F.IsQuasicoherent :=
  have := Stacks.Chow.isFinitePresentation_of_isFiniteLocallyFree F hF
  isQuasicoherent_of_isFinitePresentation F

/-- **A functional on the fibre is the global-section map of a morphism to `𝒪`.** -/
theorem exists_hom_unit_of_functional (F : (Spec (.of ℂ)).Modules) [F.IsQuasicoherent]
    (ℓ : fibreModule F →ₗ[ℂ] ℂ) :
    ∃ σ : F ⟶ (SheafOfModules.unit (Spec (.of ℂ)).ringCatSheaf : (Spec (.of ℂ)).Modules),
      ∀ u : fibreModule F, (σ.app ⊤ u = 0 ↔ ℓ u = 0) := by
  let iR : ModuleCat.of (CommRingCat.of ℂ) (CommRingCat.of ℂ) ⟶
      moduleSpecΓFunctor.obj (SheafOfModules.unit (Spec (.of ℂ)).ringCatSheaf) :=
    (tilde.isoTop (ModuleCat.of (CommRingCat.of ℂ) (CommRingCat.of ℂ))).hom
  let ℓ' : moduleSpecΓFunctor.obj F ⟶ ModuleCat.of (CommRingCat.of ℂ) (CommRingCat.of ℂ) :=
    ModuleCat.ofHom (R := CommRingCat.of ℂ) (X := fibreModule F) (Y := CommRingCat.of ℂ) ℓ
  let lam : moduleSpecΓFunctor.obj F ⟶
      moduleSpecΓFunctor.obj (SheafOfModules.unit (Spec (.of ℂ)).ringCatSheaf) := ℓ' ≫ iR
  let σ' := (tilde.adjunction.homEquiv _ _).symm lam
  let c := tilde.adjunction.counit.app F
  have : IsIso c := (inferInstance : IsIso F.fromTildeΓ)
  refine ⟨inv c ≫ σ', fun u => ?_⟩
  have h : tilde.adjunction.unit.app (moduleSpecΓFunctor.obj F) ≫
      moduleSpecΓFunctor.map c = 𝟙 _ := tilde.adjunction.right_triangle_components F
  have hu : moduleSpecΓFunctor.map (inv c) =
      tilde.adjunction.unit.app (moduleSpecΓFunctor.obj F) :=
    (CategoryTheory.Functor.map_inv _ c).trans (IsIso.inv_eq_of_inv_hom_id h)
  have hΓ : moduleSpecΓFunctor.map (inv c ≫ σ') = lam :=
    (CategoryTheory.Functor.map_comp _ _ _).trans ((congrArg (· ≫ _) hu).trans
      ((tilde.adjunction.homEquiv_unit _ _ σ').symm.trans
        ((tilde.adjunction.homEquiv _ _).apply_symm_apply lam)))
  have h1 : (inv c ≫ σ').app ⊤ u = iR.hom (ℓ u) :=
    congrArg (fun k => k.hom u) hΓ
  rw [h1]
  constructor
  · intro h
    have hi : Function.Injective iR.hom :=
      ((ModuleCat.mono_iff_injective _).1 (inferInstance : Mono (tilde.isoTop _).hom))
    exact hi (h.trans (map_zero _).symm)
  · intro h
    rw [h]
    exact map_zero _

end Spec

section StepB

/-- The morphism of the zero section is zero. -/
theorem unitHomOfTop_zero {T : TopCat.{0}}
    {S : Sheaf (Opens.grothendieckTopology T) RingCat.{0}} (A : SheafOfModules.{0} S) :
    Stacks.Cohomology.LeftDualPerfect.unitHomOfTop A 0 = 0 :=
  left_eq_add.mp ((congrArg (Stacks.Cohomology.LeftDualPerfect.unitHomOfTop A)
    (add_zero 0)).symm.trans (Stacks.Cohomology.LeftDualPerfect.unitHomOfTop_add 0 0))

/-- `(Q ⊗ θ)` is the tensor bifunctor applied to `θ` in the second variable. -/
theorem tensorRightMap_app {Z : Scheme.{0}} {M M' : Z.Modules} (θ : M ⟶ M') (A : Z.Modules) :
    (tensorRightMap θ).app A = ((Stacks.SheafOfModules.Tensor.sheafTensor
      ⟨Z.toRingedSpace.presheaf, Z.toRingedSpace.IsSheaf⟩).obj A).map θ := by
  have h : (tensorRightMap θ).app A = A ◁ θ :=
    (Category.id_comp _).trans (Category.comp_id _)
  rw [h]
  rfl

variable {X : Over (Spec (.of ℂ))} (x₀ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)

/-- The projection formula at a point: `k(x₀) ⊗ H ≅ x₀_* (𝒪 ⊗ x₀^* H)`. -/
noncomputable def pointProjIso (H : X.left.Modules) :
    (tensorRightInvertible X.left H).obj (pointSheaf X x₀) ≅
      (Scheme.Modules.pushforward x₀.left).obj
        (tens _ (SheafOfModules.unit (Spec (.of ℂ)).ringCatSheaf)
          ((Scheme.Modules.pullback x₀.left).obj H)) :=
  haveI := isClosedImmersion_point_fl x₀.left (Over.w x₀)
  Stacks.AffineProjectionFormula.closedImmersionProjectionFormulaIso x₀.left _ H

theorem pointProjIso_naturality {H H' : X.left.Modules} (θ : H ⟶ H') :
    (tensorRightMap θ).app (pointSheaf X x₀) ≫ (pointProjIso x₀ H').hom =
      (pointProjIso x₀ H).hom ≫ (Scheme.Modules.pushforward x₀.left).map
        (((Stacks.SheafOfModules.Tensor.sheafTensor
          ⟨(Spec (.of ℂ)).toRingedSpace.presheaf, (Spec (.of ℂ)).toRingedSpace.IsSheaf⟩).obj
            (SheafOfModules.unit (Spec (.of ℂ)).ringCatSheaf)).map
          ((Scheme.Modules.pullback x₀.left).map θ)) := by
  have h := Stacks.AffineProjectionFormula.projectionFormulaMap_natural
    x₀.left.toLRSHom.toShHom (𝟙 (SheafOfModules.unit (Spec (.of ℂ)).ringCatSheaf)) θ
  rw [tensorRightMap_app]
  refine ((congrArg (· ≫ (pointProjIso x₀ H').hom) ?_).trans h).trans
    (congrArg (fun t => (pointProjIso x₀ H).hom ≫ (Scheme.Modules.pushforward x₀.left).map t) ?_)
  · refine Eq.trans ?_ (congrArg (fun a => (Functor.uncurry.obj
      (Stacks.SheafOfModules.Tensor.sheafTensor X.left.sheaf)).map (Prod.mkHom a θ))
      (CategoryTheory.Functor.map_id _ _).symm)
    exact (Stacks.SheafOfModules.Tensor.sheafTensor_uncurry_map _ (𝟙 _) θ).symm
  · exact Stacks.SheafOfModules.Tensor.sheafTensor_uncurry_map _ (𝟙 _) _

/-- The morphism `k(x₀) ⟶ k(x₀) ⊗ H` of a morphism `𝒪 ⟶ 𝒪 ⊗ x₀^* H` on the point. -/
noncomputable def pointHom (H : X.left.Modules)
    (σ : SheafOfModules.unit (Spec (.of ℂ)).ringCatSheaf ⟶
      tens _ (SheafOfModules.unit (Spec (.of ℂ)).ringCatSheaf)
        ((Scheme.Modules.pullback x₀.left).obj H)) :
    pointSheaf X x₀ ⟶ (tensorRightInvertible X.left H).obj (pointSheaf X x₀) :=
  (Scheme.Modules.pushforward x₀.left).map σ ≫ (pointProjIso x₀ H).inv

theorem pointHom_comp {H H' : X.left.Modules} (θ : H ⟶ H')
    (σ : SheafOfModules.unit (Spec (.of ℂ)).ringCatSheaf ⟶
      tens _ (SheafOfModules.unit (Spec (.of ℂ)).ringCatSheaf)
        ((Scheme.Modules.pullback x₀.left).obj H)) :
    pointHom x₀ H σ ≫ (tensorRightMap θ).app (pointSheaf X x₀) =
      pointHom x₀ H' (σ ≫ ((Stacks.SheafOfModules.Tensor.sheafTensor
          ⟨(Spec (.of ℂ)).toRingedSpace.presheaf, (Spec (.of ℂ)).toRingedSpace.IsSheaf⟩).obj
            (SheafOfModules.unit (Spec (.of ℂ)).ringCatSheaf)).map
          ((Scheme.Modules.pullback x₀.left).map θ)) := by
  have h : (pointProjIso x₀ H).inv ≫ (tensorRightMap θ).app (pointSheaf X x₀) =
      (Scheme.Modules.pushforward x₀.left).map
        (((Stacks.SheafOfModules.Tensor.sheafTensor
          ⟨(Spec (.of ℂ)).toRingedSpace.presheaf, (Spec (.of ℂ)).toRingedSpace.IsSheaf⟩).obj
            (SheafOfModules.unit (Spec (.of ℂ)).ringCatSheaf)).map
          ((Scheme.Modules.pullback x₀.left).map θ)) ≫ (pointProjIso x₀ H').inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← pointProjIso_naturality, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (pointProjIso x₀ H').inv) (Functor.map_comp _ _ _).symm)))

/-- **The morphism `w` of a vector `t` of the fibre `H(x₀)`**: `k(x₀) ⟶ k(x₀) ⊗ H`. -/
noncomputable def pointW (H : X.left.Modules)
    (t : ((Scheme.Modules.pullback x₀.left).obj H).val.obj (Opposite.op ⊤)) :
    pointSheaf X x₀ ⟶ (tensorRightInvertible X.left H).obj (pointSheaf X x₀) :=
  pointHom x₀ H (Stacks.Cohomology.LeftDualPerfect.unitHomOfTop _ t ≫
    (MonoidalCategory.leftUnitor (C := (Spec (.of ℂ)).Modules)
      ((Scheme.Modules.pullback x₀.left).obj H)).inv)

theorem pointW_comp {H H' : X.left.Modules} (θ : H ⟶ H')
    (t : ((Scheme.Modules.pullback x₀.left).obj H).val.obj (Opposite.op ⊤)) :
    pointW x₀ H t ≫ (tensorRightMap θ).app (pointSheaf X x₀) =
      pointW x₀ H' (((Scheme.Modules.pullback x₀.left).map θ).val.app (Opposite.op ⊤) t) := by
  unfold pointW
  rw [pointHom_comp]
  congr 1
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (MonoidalCategory.leftUnitor_inv_naturality (C := (Spec (.of ℂ)).Modules)
      ((Scheme.Modules.pullback x₀.left).map θ)).symm).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (Stacks.Cohomology.LeftDualPerfect.unitHomOfTop_comp t
        ((Scheme.Modules.pullback x₀.left).map θ)))))

theorem pointW_zero (H : X.left.Modules) : pointW x₀ H 0 = 0 := by
  refine (congrArg (fun u => pointHom x₀ H (u ≫ (MonoidalCategory.leftUnitor
    (C := (Spec (.of ℂ)).Modules) ((Scheme.Modules.pullback x₀.left).obj H)).inv))
    (unitHomOfTop_zero ((Scheme.Modules.pullback x₀.left).obj H))).trans ?_
  refine (congrArg (pointHom x₀ H) zero_comp).trans ?_
  exact (congrArg (· ≫ (pointProjIso x₀ H).inv)
    (Functor.map_zero (Scheme.Modules.pushforward x₀.left) _ _)).trans zero_comp

theorem pointW_ne_zero (H : X.left.Modules)
    (t : ((Scheme.Modules.pullback x₀.left).obj H).val.obj (Opposite.op ⊤)) (ht : t ≠ 0) :
    pointW x₀ H t ≠ 0 := by
  intro h
  have h1 : (Scheme.Modules.pushforward x₀.left).map
      (Stacks.Cohomology.LeftDualPerfect.unitHomOfTop _ t ≫
        (MonoidalCategory.leftUnitor (C := (Spec (.of ℂ)).Modules)
          ((Scheme.Modules.pullback x₀.left).obj H)).inv) = 0 :=
    (cancel_mono (pointProjIso x₀ H).inv).1 (h.trans zero_comp.symm)
  have h3 : (Scheme.Modules.pushforward x₀.left).map
      (Stacks.Cohomology.LeftDualPerfect.unitHomOfTop
        ((Scheme.Modules.pullback x₀.left).obj H) t) = 0 := by
    have e : Stacks.Cohomology.LeftDualPerfect.unitHomOfTop
        ((Scheme.Modules.pullback x₀.left).obj H) t =
        (Stacks.Cohomology.LeftDualPerfect.unitHomOfTop _ t ≫
          (MonoidalCategory.leftUnitor (C := (Spec (.of ℂ)).Modules)
            ((Scheme.Modules.pullback x₀.left).obj H)).inv) ≫
          (MonoidalCategory.leftUnitor (C := (Spec (.of ℂ)).Modules)
            ((Scheme.Modules.pullback x₀.left).obj H)).hom :=
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans
        (Category.comp_id _))).symm
    exact (congrArg _ e).trans ((Functor.map_comp _ _ _).trans
      ((congrArg (· ≫ _) h1).trans zero_comp))
  have h5 : (Stacks.Cohomology.LeftDualPerfect.unitHomOfTop
      ((Scheme.Modules.pullback x₀.left).obj H) t).val.app (Opposite.op ⊤)
        (Stacks.Cohomology.LeftDualPerfect.oneS _) = 0 :=
    congrArg (fun (k : (Scheme.Modules.pushforward x₀.left).obj
        (SheafOfModules.unit (Spec (.of ℂ)).ringCatSheaf) ⟶
        (Scheme.Modules.pushforward x₀.left).obj ((Scheme.Modules.pullback x₀.left).obj H)) =>
      k.val.app (Opposite.op ⊤)
        (Stacks.Cohomology.LeftDualPerfect.oneS (Spec (.of ℂ)).ringCatSheaf :
          ((Scheme.Modules.pushforward x₀.left).obj
            (SheafOfModules.unit (Spec (.of ℂ)).ringCatSheaf)).val.obj (Opposite.op ⊤))) h3
  exact ht ((Stacks.Cohomology.LeftDualPerfect.unitHomOfTop_app_oneS _ t).symm.trans h5)

end StepB

section Bridge

variable {X : Over (Spec (.of ℂ))}

/-- **`w` kills the line `ℂ v`**: for every invertible `P` and `ψ : P ⟶ W^∨` whose fibre at `x`
has image in `ℂ v ⊂ W^∨(x)`, the transpose `θ = (W ⟶ W^∨∨ ⟶ P^∨)` satisfies
`w ≫ (Q ⊗ θ) = 0`. -/
def KillsLine (x : Spec (.of ℂ) ⟶ X.left) (W : X.left.Modules) (v : fibreAt x (dualSheaf W))
    {κ Q : X.left.Modules} (w : κ ⟶ (tensorRightInvertible X.left W).obj Q) : Prop :=
  ∀ (P : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P] (ψ : P ⟶ dualSheaf W),
    (∀ p : Γ((Scheme.Modules.pullback x).obj P, ⊤),
      ((Scheme.Modules.pullback x).map ψ).app ⊤ p ∈ Submodule.span ℂ {v}) →
    w ≫ (tensorRightMap (toDoubleDual W ≫ dualMap ψ)).app Q = 0

/-- **The fibre form of the bridge.** For `W` finite locally free and `v ∈ W^∨(x)` with
`ℂ v ≠ W^∨(x)` there is `t ∈ W(x)`, `t ≠ 0`, killed by the fibre at `x` of the transpose
`θ = (W ⟶ W^∨∨ ⟶ P^∨)` of every `ψ : P ⟶ W^∨` (`P` invertible) whose fibre has image in `ℂ v`.
The pairing is the one of `x^*(W^∨) ≅ (x^* W)^∨` (`pullbackDualSheafIso`). -/
theorem exists_fibre_kill (x : Spec (.of ℂ) ⟶ X.left) (W : X.left.Modules)
    [hW : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} W]
    (v : fibreAt x (dualSheaf W)) (hv : Submodule.span ℂ {v} ≠ ⊤) :
    ∃ t : Γ((Scheme.Modules.pullback x).obj W, ⊤), t ≠ 0 ∧
      ∀ (P : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P] (ψ : P ⟶ dualSheaf W),
        (∀ p : Γ((Scheme.Modules.pullback x).obj P, ⊤),
          ((Scheme.Modules.pullback x).map ψ).app ⊤ p ∈ Submodule.span ℂ {v}) →
        ((Scheme.Modules.pullback x).map (toDoubleDual W ≫ dualMap ψ)).app ⊤ t = 0 := by
  obtain ⟨ℓ, hℓ0, hℓv⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hv)
  have hℓ : ℓ v = 0 := hℓv (Submodule.mem_span_singleton_self v)
  have hWd := Stacks.AlgebraicGeometry.ReflexiveModules.isFiniteLocallyFree_dualSheaf W hW
  have : (dualSheaf W).IsQuasicoherent := isQuasicoherent_of_isFiniteLocallyFree' _ hWd
  obtain ⟨σ, hσ⟩ := exists_hom_unit_of_functional
    ((Scheme.Modules.pullback x).obj (dualSheaf W)) ℓ
  let s := Stacks.FundamentalGroup.dualSectionsHom _ σ
  let e₁ := Stacks.FundamentalGroup.pullbackDualSheafIso x (dualSheaf W) hWd
  have : IsIso (toDoubleDual W) := isIso_toDoubleDual_of_isFiniteLocallyFree W
  let t := ((Scheme.Modules.pullback x).map (inv (toDoubleDual W))).app ⊤ (e₁.inv.app ⊤ s)
  refine ⟨t, ?_, ?_⟩
  · intro ht
    obtain ⟨u, hu⟩ : ∃ u, ¬ ℓ u = 0 := not_forall.1 fun hc =>
      hℓ0 (LinearMap.ext fun y => (hc y).trans (LinearMap.zero_apply y).symm)
    have h1 : e₁.inv.app ⊤ s = 0 := app_top_eq_zero_of_iso
      ((Scheme.Modules.pullback x).mapIso (asIso (inv (toDoubleDual W)))) _ ht
    have hs : s = 0 := app_top_eq_zero_of_iso e₁.symm s h1
    have h2 := Stacks.FundamentalGroup.dualSectionsHom_app _ σ (Over.mk (𝟙 ⊤))
    have h3 : σ.app ⊤ u = 0 := by
      have h4 : σ.val.app (Opposite.op ⊤) = 0 := h2.symm.trans
        ((congrArg (fun k => PresheafOfModules.Hom.app k (Opposite.op (Over.mk (𝟙 ⊤)))) hs).trans
          (PresheafOfModules.zero_app _ _ _))
      exact congrArg (fun k => k u) h4
    exact hu ((hσ u).1 h3)
  · intro P _ ψ hfib
    have hP := DualCurveInfinite.isFiniteLocallyFree_of_invertible P
    have : P.IsQuasicoherent := isQuasicoherent_of_isFiniteLocallyFree' P hP
    have hz := FibreMatrix.eq_zero_of_app_top _ ((Scheme.Modules.pullback x).map ψ ≫ σ)
      fun p => by
        obtain ⟨c, hc⟩ := (Submodule.mem_span_singleton
          (M := fibreAt x (dualSheaf W))).1 (hfib p)
        have e : ((Scheme.Modules.pullback x).map ψ ≫ σ).app ⊤ p =
            σ.app ⊤ (((Scheme.Modules.pullback x).map ψ).app ⊤ p) := rfl
        rw [e, ← hc]
        have hl := (moduleSpecΓFunctor.map σ).hom.map_smul c v
        have h0 : (moduleSpecΓFunctor.map σ).hom v = 0 := (hσ v).2 hℓ
        rw [h0, smul_zero] at hl
        exact hl
    have hd : (dualMap ((Scheme.Modules.pullback x).map ψ)).app ⊤ s = 0 :=
      eq_zero_of_dualPairing_eq_zero fun W' y => by
        change ((Scheme.Modules.pullback x).map ψ ≫ σ).val.app (Opposite.op W'.left) y = 0
        rw [hz]
        rfl
    have hnat := Stacks.Chow.pullbackDualMap_naturality x ψ
    let eP := Stacks.FundamentalGroup.pullbackDualSheafIso x P hP
    have hmap : (Scheme.Modules.pullback x).map (inv (toDoubleDual W)) ≫
        (Scheme.Modules.pullback x).map (toDoubleDual W ≫ dualMap ψ) =
        (Scheme.Modules.pullback x).map (dualMap ψ) := by
      rw [← Functor.map_comp, IsIso.inv_hom_id_assoc]
    refine app_top_eq_zero_of_iso eP _ ?_
    calc eP.hom.app ⊤ (((Scheme.Modules.pullback x).map
            (toDoubleDual W ≫ dualMap ψ)).app ⊤ t)
        = ((Scheme.Modules.pullback x).map (inv (toDoubleDual W)) ≫
            (Scheme.Modules.pullback x).map (toDoubleDual W ≫ dualMap ψ) ≫ eP.hom).app ⊤
            (e₁.inv.app ⊤ s) := rfl
      _ = ((Scheme.Modules.pullback x).map (dualMap ψ) ≫ eP.hom).app ⊤
            (e₁.inv.app ⊤ s) := by rw [← Category.assoc, hmap]
      _ = (e₁.inv ≫ e₁.hom ≫ dualMap ((Scheme.Modules.pullback x).map ψ)).app ⊤ s := by
            rw [show (Scheme.Modules.pullback x).map (dualMap ψ) ≫ eP.hom =
              e₁.hom ≫ dualMap ((Scheme.Modules.pullback x).map ψ) from hnat]
            rfl
      _ = (dualMap ((Scheme.Modules.pullback x).map ψ)).app ⊤ s := by
            rw [Iso.inv_hom_id_assoc]
      _ = 0 := hd

/-- `KillsLine` is preserved by an isomorphism of the target `Q ≅ Q'`. -/
theorem killsLine_comp_iso {x : Spec (.of ℂ) ⟶ X.left} {W : X.left.Modules}
    {v : fibreAt x (dualSheaf W)} {κ Q Q' : X.left.Modules}
    {w : κ ⟶ (tensorRightInvertible X.left W).obj Q} (e : Q ≅ Q') (h : KillsLine x W v w) :
    KillsLine x W v (w ≫ (tensorRightInvertible X.left W).map e.hom) := by
  intro P _ ψ hψ
  rw [Category.assoc, (tensorRightMap (toDoubleDual W ≫ dualMap ψ)).naturality e.hom,
    ← Category.assoc, h P ψ hψ, zero_comp]

variable (x₀ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)

/-- **(1) The duality bridge.** For `W` finite locally free and `v` in the fibre `W^∨(x₀)` with
`ℂ v ≠ W^∨(x₀)` there is `w : k(x₀) ⟶ k(x₀) ⊗ W`, `w ≠ 0`, killing the line `ℂ v`. -/
theorem exists_killsLine (W : X.left.Modules)
    [AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} W]
    (v : fibreAt x₀.left (dualSheaf W)) (hv : Submodule.span ℂ {v} ≠ ⊤) :
    ∃ w : pointSheaf X x₀ ⟶ (tensorRightInvertible X.left W).obj (pointSheaf X x₀),
      w ≠ 0 ∧ KillsLine x₀.left W v w := by
  obtain ⟨t, ht, hk⟩ := exists_fibre_kill x₀.left W v hv
  refine ⟨pointW x₀ W t, pointW_ne_zero x₀ W t ht, fun P _ ψ hfib => ?_⟩
  exact (pointW_comp x₀ (toDoubleDual W ≫ dualMap ψ) t).trans
    ((congrArg (pointW x₀ _) (hk P ψ hfib)).trans (pointW_zero x₀ _))

end Bridge

section Dual

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]

omit [GrpObj X] [IsAbelianVariety ℂ X] in
/-- **The transpose of a nonzero map is nonzero**: `ψ : P ⟶ W^∨` is recovered from
`θ = (W ⟶ W^∨∨ ⟶ P^∨)` as `P ⟶ P^∨∨ ⟶ W^∨`. -/
theorem transpose_ne_zero {W P : X.left.Modules} (ψ : P ⟶ dualSheaf W) (hψ : ψ ≠ 0) :
    toDoubleDual W ≫ dualMap ψ ≠ 0 := by
  intro h
  refine hψ ?_
  calc ψ = ψ ≫ toDoubleDual (dualSheaf W) ≫ dualMap (toDoubleDual W) := by
        rw [toDoubleDual_dualMap_comp, Category.comp_id]
    _ = toDoubleDual P ≫ dualMap (dualMap ψ) ≫ dualMap (toDoubleDual W) := by
        rw [← Category.assoc, toDoubleDual_naturality, Category.assoc]
        rfl
    _ = toDoubleDual P ≫ dualMap (toDoubleDual W ≫ dualMap ψ) := by rw [dualMap_comp]
    _ = 0 := by rw [h, dualMap_zero, comp_zero]

omit [GrpObj X] [IsAbelianVariety ℂ X] in
/-- `P^∨` is invertible. -/
theorem isInvertibleModule_dualSheaf (P : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left P] :
    Stacks.Ample.IsInvertibleModule X.left (dualSheaf P) :=
  isInvertibleModule_dualModule P

omit [GrpObj X] [IsAbelianVariety ℂ X] in
/-- `[P^∨] = -[P]`. -/
theorem cls_dualSheaf (P : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P] :
    haveI := isInvertibleModule_dualSheaf P
    cls (dualSheaf P) = -cls P :=
  cls_dualModule P

/-- **A nonzero map to an invertible sheaf on the surface is onto outside a curve**: for
`θ : W ⟶ M'`, `θ ≠ 0`, `W` coherent, `M'` invertible, `coker θ` has support of dimension
`≤ 1`. -/
theorem supp_cokernel_dim_le_one (hdim : topologicalKrullDim X.left = 2) {W M' : X.left.Modules}
    [Stacks.Ample.IsInvertibleModule X.left M'] (hW : W.IsCoherent) (θ : W ⟶ M') (hθ : θ ≠ 0) :
    topologicalKrullDim (_root_.SheafOfModules.supp (cokernel θ)) ≤ ((1 : ℕ) : WithBot ℕ∞) := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hM' : M'.IsCoherent :=
    Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible X.left M'
  have hQ : (cokernel θ).IsCoherent := @SheafOfModules.cokernel_isCoherent _ _ _ _ _ hW hM' θ
  have hI : (kernel (cokernel.π θ)).IsCoherent :=
    @SheafOfModules.kernel_isCoherent _ _ _ _ _ hM' hQ (cokernel.π θ)
  let S : ShortComplex X.left.Modules :=
    ShortComplex.mk (kernel.ι (cokernel.π θ)) (cokernel.π θ) (kernel.condition _)
  have hS : S.ShortExact := { exact := ShortComplex.exact_kernel _ }
  have hrk := rankAdditive X S hS hI hM' hQ
  change rk X M' = rk X (kernel (cokernel.π θ)) + rk X (cokernel θ) at hrk
  have h1 : rk X M' = 1 := ChiEnd.rk_of_rank M' 1
  have hne : rk X (kernel (cokernel.π θ)) ≠ 0 := fun h0 => by
    have hz := isZero_of_mono_torsionFree X (isTorsionFree_of_isInvertibleModule M')
      (kernel.ι (cokernel.π θ)) hI h0
    refine hθ ?_
    rw [← kernel.lift_ι (cokernel.π θ) θ (cokernel.condition θ),
      hz.eq_of_tgt (kernel.lift (cokernel.π θ) θ (cokernel.condition θ)) 0, zero_comp]
  have hr : rk X (cokernel θ) = 0 := by omega
  have hlt := supp_dim_lt_two_of_rk_eq_zero hdim hQ hr
  have h2 : ((2 : ℕ) : WithBot ℕ∞) = ((1 : ℕ) : WithBot ℕ∞) + 1 := by push_cast; rfl
  have h3 : topologicalKrullDim (_root_.SheafOfModules.supp (cokernel θ)) <
      ((1 : ℕ) : WithBot ℕ∞) + 1 := by rw [← h2]; exact hlt
  exact ENat.WithBot.lt_add_one_iff.mp h3

end Dual

section Count

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

omit [IsAbelianVariety ℂ X] [Stacks.Ample.IsInvertibleModule X.left L] in
/-- `P_a^∨` is invertible. -/
theorem isInvertibleModule_dualSheaf_fibreBundle (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    Stacks.Ample.IsInvertibleModule X.left (dualSheaf (fibreBundle L a)) :=
  have := isInvertibleModule_fibreBundle L a
  isInvertibleModule_dualSheaf (fibreBundle L a)

omit [IsAbelianVariety ℂ X] [Stacks.Ample.IsInvertibleModule X.left L] in
/-- **(4)** `[P_a^∨] = -φ_L(a)`. -/
theorem cls_dualSheaf_fibreBundle (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    haveI := isInvertibleModule_dualSheaf_fibreBundle L a
    cls (dualSheaf (fibreBundle L a)) = -KL.phi X L a := by
  have := isInvertibleModule_fibreBundle L a
  rw [cls_dualSheaf, cls_fibreBundle]

omit [Stacks.Ample.IsInvertibleModule X.left L] in
/-- **(4), the matching for `mem_supp_cokernel_of_comp_theta_eq_zero`**: `M' = P_a^∨` has
class in `Pic⁰` and `[M'] + φ_L(a) = 0`. -/
theorem dualSheaf_fibreBundle_matching (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    haveI := isInvertibleModule_dualSheaf_fibreBundle L a
    cls (dualSheaf (fibreBundle L a)) ∈ Faltings.picZero ℂ X ∧
      cls (dualSheaf (fibreBundle L a)) + KL.phi X L a = 0 := by
  rw [cls_dualSheaf_fibreBundle]
  exact ⟨(Faltings.picZero ℂ X).neg_mem (phi_mem_picZero L a), neg_add_cancel _⟩

/-- **The count for one section** (T3, T5, T5′ together). -/
theorem exists_points_supp_cokernel_sectionU (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    (h2 : h0 (curveOf X L t) D = 2)
    {m : ℕ} (j : trivialSheaf X.left m ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hq : q ≠ 0) (hφ : ∀ c : ℂ, φ ≠ c • q)
    (hdeg : divDeg D = n) (hg : IsSmoothCurveOfGenus X L t (n + 1))
    [(lmE _ s).IsQuasicoherent] [(pushedLineBundle L t (K - D)).IsQuasicoherent]
    (hQ : (pushedLineBundle L t (K - D)).IsFiniteType) (h : ∀ l : ℂ, Epi (φ - l • q))
    (h' : ∀ l : ℂ, Epi (q - l • φ))
    (x : Spec (.of ℂ) ⟶ X.left) (hx : x ≫ X.hom = 𝟙 _) (U : X.left.Opens)
    (hxU : Set.range x.base ⊆ U)
    (hU : IsZero ((Scheme.Modules.pullback U.ι).obj (pushedLineBundle L t (K - D))))
    (b₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily φ q))))
    (f : Polynomial ℂ) (h₀ : b₀ 0 = 1) (hf : b₀ 1 * b₀ 1 = f • (1 : End _))
    (b : Basis (Fin 2) ℂ (fibreAt x (lmE _ s))) (d : ℕ)
    (hN : IsLineMatrix f d
      (lineMatrix φ q x hx U hxU hU hQ h h' b (endLin (R := Polynomial ℂ) _ (b₀ 1))))
    (A₂ : Set (𝟙_ (Over (Spec (.of ℂ))) ⟶ X)) (hA₂ : A₂.Finite)
    (hA : ∀ a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X, KL.phi X L a ≠ 0 →
      2 ≤ Module.finrank ℂ (fibreBundle L a ⟶ lmE _ s) → a ∈ A₂)
    (N : X.left.Modules) [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} N 1]
    [SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} (lmDual _ s)]
    (E : TwoStep X.left.Modules) (e₁ : E.S₁.X₁ ≅ SheafOfModules.unit X.left.ringCatSheaf)
    (κ : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left ((Phi X (KL.mumfordBundle X L) N 0).obj κ)] :
    ∃ B : Finset ℂ, ∀ v : Fin 2 → ℂ, v 0 ≠ 0 → v 1 / v 0 ∉ B →
      ∀ w : κ ⟶ (tensorRightInvertible X.left (lmDual _ s)).obj E.S₂.X₃,
        KillsLine x (lmDual _ s) (b.equivFun.symm v) w →
        ∃ T : Finset X.left, T.card = (d + 1) * (KL.kernelSet X L).ncard ∧
          (T : Set X.left) ⊆ _root_.SheafOfModules.supp
            (cokernel (sectionU X (KL.mumfordBundle X L) N E e₁ (lmDual _ s) w)) := by
  classical
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  obtain ⟨B, hB⟩ := exists_points_of_direction hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 j q w
    hS φ hq hφ hdeg hg hQ h h' x hx U hxU hU b₀ f h₀ hf b d hN A₂ hA₂ hA ∅ Set.finite_empty
  refine ⟨B, fun v hv0 hvB w' hw => ?_⟩
  obtain ⟨T, hcard, hT⟩ := hB v hv0 hvB
  have hfinK : (KL.kernelSet X L).Finite := openKLFinite X hdim L hamp n hn hh0 hNS
  have hM := pushedCoherent X L t D
  have hW : (lmDual _ s).IsCoherent := isCoherent_lmDual hM s
  have hdisj : Disjoint T hfinK.toFinset := Finset.disjoint_left.2 fun a ha hk =>
    (hT a ha).1 ((KL.mem_kernelSet_iff X L a).1 (hfinK.mem_toFinset.1 hk))
  refine ⟨(T ∪ hfinK.toFinset).image (pointOf X), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (AbelianPetri.KL.pointOf_injective X),
      Finset.card_union_of_disjoint hdisj,
      hcard, ← Set.ncard_eq_toFinset_card _ hfinK]
    ring
  · intro y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    rcases Finset.mem_union.1 ha with ha | ha
    · obtain ⟨hφa, -, l, ψ, -, -, hψ, -, hfib⟩ := hT a ha
      have := isInvertibleModule_fibreBundle L a
      have := isInvertibleModule_dualSheaf (fibreBundle L a)
      have : SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} (dualSheaf (fibreBundle L a)) :=
        DualCurveInfinite.isFiniteLocallyFree_of_invertible _
      let θ : lmDual _ s ⟶ dualSheaf (fibreBundle L a) := toDoubleDual _ ≫ dualMap ψ
      have hθ : θ ≠ 0 := transpose_ne_zero ψ hψ
      have hu : sectionU X (KL.mumfordBundle X L) N E e₁ (lmDual _ s) w' ≫
          (thetaFunctor L N 2).map θ = 0 := by
        rw [sectionU_naturality, hw _ ψ hfib, sectionU_zero]
      have hcls : cls (dualSheaf (fibreBundle L a)) = -KL.phi X L a := by
        rw [cls_dualSheaf, cls_fibreBundle]
      exact mem_supp_cokernel_of_comp_theta_eq_zero hdim L N hamp hNS hW _
        (by rw [hcls]; exact (Faltings.picZero ℂ X).neg_mem (phi_mem_picZero L a)) θ
        (supp_cokernel_dim_le_one hdim hW θ hθ) _ hu a _ (by rw [hcls]; exact neg_add_cancel _)
    · have hφa : KL.phi X L a = 0 := (KL.mem_kernelSet_iff X L a).1 (hfinK.mem_toFinset.1 ha)
      exact mem_supp_cokernel_thetaSheaf_of_phi_eq_zero hdim L N
        (mumfordVanish hdim L hamp n hn hh0 hNS) hamp hNS hM h2.ge s hs.1
        (pushedSuppDim L t D) _ _ a _ hφa

omit [GrpObj X] [IsAbelianVariety ℂ X] in
/-- In a plane, the line `ℂ v` is not everything. -/
theorem span_singleton_ne_top_of_basis {V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : Basis (Fin 2) ℂ V) (u : V) : Submodule.span ℂ {u} ≠ ⊤ := by
  intro htop
  have h1 := finrank_span_le_card (R := ℂ) ({u} : Set V)
  rw [htop, finrank_top, Module.finrank_eq_card_basis b] at h1
  simp at h1

/-- **(5) The packaged count.** Under the block of `exists_points_of_direction` at the point
`x₀`, for every two-step extension `E` of `κ = k(x₀)` by `𝒪` (`exists_twoStep_point`): outside
finitely many directions `v = v₀ b₀ + v₁ b₁` of `E(x₀)` (`v₀ ≠ 0`, `v₁ / v₀ ∉ B`) there is
`w : k(x₀) ⟶ E.S₂.X₃ ⊗ W`, `W = lmDual _ s`, `w ≠ 0`, killing the line `ℂ v`, and the cokernel
of the section `u_W(w)` contains a set of `(d + 1) · |K(L)|` points of `X`. -/
theorem exists_points_supp_cokernel_sectionU_point (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    (h2 : h0 (curveOf X L t) D = 2)
    {m : ℕ} (j : trivialSheaf X.left m ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hq : q ≠ 0) (hφ : ∀ c : ℂ, φ ≠ c • q)
    (hdeg : divDeg D = n) (hg : IsSmoothCurveOfGenus X L t (n + 1))
    [(lmE _ s).IsQuasicoherent] [(pushedLineBundle L t (K - D)).IsQuasicoherent]
    (hQ : (pushedLineBundle L t (K - D)).IsFiniteType) (h : ∀ l : ℂ, Epi (φ - l • q))
    (h' : ∀ l : ℂ, Epi (q - l • φ))
    (x₀ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (U : X.left.Opens)
    (hxU : Set.range x₀.left.base ⊆ U)
    (hU : IsZero ((Scheme.Modules.pullback U.ι).obj (pushedLineBundle L t (K - D))))
    (b₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily φ q))))
    (f : Polynomial ℂ) (h₀ : b₀ 0 = 1) (hf : b₀ 1 * b₀ 1 = f • (1 : End _))
    (b : Basis (Fin 2) ℂ (fibreAt x₀.left (lmE _ s))) (d : ℕ)
    (hN : IsLineMatrix f d
      (lineMatrix φ q x₀.left (Over.w x₀) U hxU hU hQ h h' b
        (endLin (R := Polynomial ℂ) _ (b₀ 1))))
    (A₂ : Set (𝟙_ (Over (Spec (.of ℂ))) ⟶ X)) (hA₂ : A₂.Finite)
    (hA : ∀ a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X, KL.phi X L a ≠ 0 →
      2 ≤ Module.finrank ℂ (fibreBundle L a ⟶ lmE _ s) → a ∈ A₂)
    (N : X.left.Modules) [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} N 1]
    [SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} (lmDual _ s)]
    (E : TwoStep X.left.Modules) (e₁ : E.S₁.X₁ ≅ SheafOfModules.unit X.left.ringCatSheaf)
    (eκ : E.S₂.X₃ ≅ pointSheaf X x₀)
    [Stacks.Ample.IsInvertibleModule X.left
      ((Phi X (KL.mumfordBundle X L) N 0).obj (pointSheaf X x₀))] :
    ∃ B : Finset ℂ, ∀ v : Fin 2 → ℂ, v 0 ≠ 0 → v 1 / v 0 ∉ B →
      ∃ w : pointSheaf X x₀ ⟶ (tensorRightInvertible X.left (lmDual _ s)).obj E.S₂.X₃,
        w ≠ 0 ∧ KillsLine x₀.left (lmDual _ s) (b.equivFun.symm v) w ∧
        ∃ T : Set X.left, T.ncard = (d + 1) * (KL.kernelSet X L).ncard ∧
          T ⊆ _root_.SheafOfModules.supp
            (cokernel (sectionU X (KL.mumfordBundle X L) N E e₁ (lmDual _ s) w)) := by
  obtain ⟨B, hB⟩ := exists_points_supp_cokernel_sectionU hdim hamp n hn hh0 hNS t D K hKc s hD
    hs h2 j q w hS φ hq hφ hdeg hg hQ h h' x₀.left (Over.w x₀) U hxU hU b₀ f h₀ hf b d hN A₂
    hA₂ hA N E e₁ (pointSheaf X x₀)
  refine ⟨B, fun v hv0 hvB => ?_⟩
  obtain ⟨w₀, hw₀, hk⟩ := exists_killsLine x₀ (lmDual _ s) (b.equivFun.symm v)
    (span_singleton_ne_top_of_basis b _)
  let F := tensorRightInvertible X.left (lmDual _ s)
  have hk' := killsLine_comp_iso eκ.symm hk
  refine ⟨w₀ ≫ F.map eκ.inv, fun h0 => hw₀ ?_, hk', ?_⟩
  · have e : w₀ = (w₀ ≫ F.map eκ.inv) ≫ F.map eκ.hom := by
      rw [Category.assoc, ← CategoryTheory.Functor.map_comp, eκ.inv_hom_id,
        CategoryTheory.Functor.map_id, Category.comp_id]
    rw [e, h0, zero_comp]
  · obtain ⟨T, hcard, hT⟩ := hB v hv0 hvB _ hk'
    exact ⟨T, by rw [Set.ncard_coe_finset, hcard], hT⟩

end Count

end AbelianPetri.Spectral.Theta
