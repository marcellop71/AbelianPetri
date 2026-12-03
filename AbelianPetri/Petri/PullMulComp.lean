/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.KLFirstOrder
import StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.TensorSection
import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.PullbackTensorAlongAComposite
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackTensorComparison
import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.TensorProductCompatibility
import StacksFrontier.AlgebraicGeometry.Descent.SectionsPullbackComparison.PullbackSection

/-! # Multiplication of global sections commutes with pullback

For `f : Y' ⟶ Y`, modules `A, B` on `Y` and global sections `s, t`:
`c (f^*(s·t)) = f^*s · f^*t`, where `s·t = mulSec A B s t` (the image of `s ⊗ t` in
`Γ(A ⊗ B)`, as `PetriPairing.mulSec`), `f^*` on sections is
`pullbackSectionHom f _ ⊤ ⊤`, and `c : f^*(A ⊗ B) ≅ f^*A ⊗ f^*B` is Stacks' comparison of
Tag 01CD (`comparisonNatTrans`, `TorPart.pbTensor`). No hypothesis on `A, B`. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TensorProduct

namespace AbelianPetri
namespace PullMul

variable {Y' Y : Scheme.{0}} (f : Y' ⟶ Y)

/-- The product of two global sections (as `PetriPairing.mulSec`). -/
noncomputable def mulSec (L N : Y.Modules) (m : Γ(L, ⊤)) (n : Γ(N, ⊤)) :
    Γ(Scheme.Modules.tensorObj L N, ⊤) :=
  (PresheafOfModules.tensorSheafUnit L N).app (op ⊤) (m ⊗ₜ n)

/-- `f^*(A ⊗ B) ≅ f^*A ⊗ f^*B` (Stacks 01CD). -/
noncomputable def pbTensorObj (A B : Y.Modules) :
    (Scheme.Modules.pullback f).obj (Scheme.Modules.tensorObj A B) ≅
      Scheme.Modules.tensorObj ((Scheme.Modules.pullback f).obj A)
        ((Scheme.Modules.pullback f).obj B) :=
  @asIso _ _ _ _ ((Stacks.RingedSpace.comparisonNatTrans f.toLRSHom.toShHom).app
      ((A, B) : Y.Modules × Y.Modules)) (Stacks.RingedSpace.comparisonNatTrans_app_isIso _ _)

/-- The comparison on the image of a pure tensor, over any open `U` of `Y` (Stacks 01CD). -/
theorem comparison_unit_tmul (A B : Y.Modules) (U : Y.Opens) (x : Γ(A, U)) (y : Γ(B, U)) :
    (pbTensorObj f A B).hom.app (f ⁻¹ᵁ U)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        (Scheme.Modules.tensorObj A B)).app U
        ((PresheafOfModules.tensorSheafUnit A B).app (op U) (x ⊗ₜ y))) =
    (PresheafOfModules.tensorSheafUnit ((Scheme.Modules.pullback f).obj A)
        ((Scheme.Modules.pullback f).obj B)).app (op (f ⁻¹ᵁ U))
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app A).app U x ⊗ₜ
        ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app B).app U y) := by
  have h1 := Stacks.RingedSpace.comparisonNatTrans_homEquiv_unit_tmul f.toLRSHom.toShHom A B
    (op U) x y
  have h2 := Adjunction.homEquiv_unit
    (RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction f.toLRSHom.toShHom)
    ((Functor.uncurry.obj (Stacks.SheafOfModules.Tensor.sheafTensor
      ⟨Y.toRingedSpace.presheaf, Y.toRingedSpace.IsSheaf⟩)).obj (A, B))
    ((Functor.uncurry.obj (Stacks.SheafOfModules.Tensor.sheafTensor
      ⟨Y'.toRingedSpace.presheaf, Y'.toRingedSpace.IsSheaf⟩)).obj
      ((RingedSpaceModuleAdjunction.modulePullback f.toLRSHom.toShHom).obj A,
        (RingedSpaceModuleAdjunction.modulePullback f.toLRSHom.toShHom).obj B))
    ((Stacks.RingedSpace.comparisonNatTrans f.toLRSHom.toShHom).app (A, B))
  have h3 := (congrArg (fun k => k.val.app (op U)
    ((PresheafOfModules.tensorSheafUnit A B).app (op U) (x ⊗ₜ y))) h2).symm.trans h1
  exact h3

theorem map_top_self {Z : Scheme.{0}} (M : Z.Modules) (i : (⊤ : Z.Opens) ⟶ ⊤) (x : Γ(M, ⊤)) :
    M.presheaf.map i.op x = x := by
  rw [Subsingleton.elim i (𝟙 _), op_id, M.presheaf.map_id]
  rfl

/-- Pulling back a global section is the adjunction unit at `⊤`. -/
theorem pbs_top (M : Y.Modules) (h : (⊤ : Y'.Opens) ≤ f ⁻¹ᵁ ⊤) (x : Γ(M, ⊤)) :
    pullbackSectionHom f M ⊤ ⊤ h x =
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app ⊤ x :=
  map_top_self _ (homOfLE h) _

/-- **Multiplication of global sections commutes with pullback**: for `f : Y' ⟶ Y`, any modules
`A, B` on `Y` and `s ∈ Γ(A)`, `t ∈ Γ(B)`, the comparison `f^*(A ⊗ B) ≅ f^*A ⊗ f^*B` sends
`f^*(s·t)` to `f^*s · f^*t`. -/
theorem pullback_mulSec (A B : Y.Modules) (s : Γ(A, ⊤)) (t : Γ(B, ⊤))
    (h : (⊤ : Y'.Opens) ≤ f ⁻¹ᵁ ⊤) :
    (pbTensorObj f A B).hom.app ⊤
        (pullbackSectionHom f (Scheme.Modules.tensorObj A B) ⊤ ⊤ h (mulSec A B s t)) =
      mulSec ((Scheme.Modules.pullback f).obj A) ((Scheme.Modules.pullback f).obj B)
        (pullbackSectionHom f A ⊤ ⊤ h s) (pullbackSectionHom f B ⊤ ⊤ h t) := by
  rw [pbs_top, pbs_top, pbs_top]
  exact comparison_unit_tmul f A B ⊤ s t

/-! ### The comparison along a composite -/

section Comp

variable {X'' X' X : Scheme.{0}} (g'' : X'' ⟶ X') (g' : X' ⟶ X)

/-- Mathlib's composition law for pullback (`Scheme.Modules.pullbackComp`) is Stacks' (the one
`comparison_comp` is stated with): both are the conjugate of the pushforward composition law. -/
theorem pullbackComp_hom_eq :
    (Scheme.Modules.pullbackComp g'' g').hom =
      (Stacks.DerivedPullback.Composition.modulePullbackComp g''.toLRSHom.toShHom
        g'.toLRSHom.toShHom).hom := by
  have key : (Scheme.Modules.pullbackComp g'' g').inv =
      (Stacks.DerivedPullback.Composition.modulePullbackComp g''.toLRSHom.toShHom
        g'.toLRSHom.toShHom).inv := by
    apply (conjugateEquiv ((Scheme.Modules.pullbackPushforwardAdjunction g').comp
      (Scheme.Modules.pullbackPushforwardAdjunction g''))
      (Scheme.Modules.pullbackPushforwardAdjunction (g'' ≫ g'))).injective
    rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv]
    exact (Adjunction.conjugateEquiv_leftAdjointCompIso_inv _ _ _ _).symm
  exact (Iso.inv_eq_inv (Scheme.Modules.pullbackComp g'' g')
    (Stacks.DerivedPullback.Composition.modulePullbackComp g''.toLRSHom.toShHom
      g'.toLRSHom.toShHom)).mp key

/-- The tensor product of two morphisms of modules on a scheme. -/
noncomputable def tensorHom {Z : Scheme.{0}} {M M' N N' : Z.Modules} (a : M ⟶ M') (b : N ⟶ N') :
    Scheme.Modules.tensorObj M N ⟶ Scheme.Modules.tensorObj M' N' :=
  ((Stacks.SheafOfModules.Tensor.sheafTensor
    ⟨Z.toRingedSpace.presheaf, Z.toRingedSpace.IsSheaf⟩).map a).app N ≫
  ((Stacks.SheafOfModules.Tensor.sheafTensor
    ⟨Z.toRingedSpace.presheaf, Z.toRingedSpace.IsSheaf⟩).obj M').map b

/-- **The comparison of Stacks 01CD along a composite**, through `Scheme.Modules.pullbackComp`:
`pbTensorObj (g'' ≫ g')` is `g''^*(pbTensorObj g')`, then `pbTensorObj g''`, then the
composition law in each factor. -/
theorem pbTensorObj_comp (A B : X.Modules) :
    (Scheme.Modules.pullbackComp g'' g').hom.app (Scheme.Modules.tensorObj A B) ≫
        (pbTensorObj (g'' ≫ g') A B).hom =
      (Scheme.Modules.pullback g'').map (pbTensorObj g' A B).hom ≫
        (pbTensorObj g'' ((Scheme.Modules.pullback g').obj A)
          ((Scheme.Modules.pullback g').obj B)).hom ≫
        tensorHom ((Scheme.Modules.pullbackComp g'' g').hom.app A)
          ((Scheme.Modules.pullbackComp g'' g').hom.app B) := by
  rw [pullbackComp_hom_eq]
  exact Stacks.PullbackTensorComposition.comparison_comp g''.toLRSHom.toShHom
    g'.toLRSHom.toShHom A B

/-- The same, solved for `pbTensorObj (g'' ≫ g')`. -/
theorem pbTensorObj_comp_hom (A B : X.Modules) :
    (pbTensorObj (g'' ≫ g') A B).hom =
      (Scheme.Modules.pullbackComp g'' g').inv.app (Scheme.Modules.tensorObj A B) ≫
        (Scheme.Modules.pullback g'').map (pbTensorObj g' A B).hom ≫
        (pbTensorObj g'' ((Scheme.Modules.pullback g').obj A)
          ((Scheme.Modules.pullback g').obj B)).hom ≫
        tensorHom ((Scheme.Modules.pullbackComp g'' g').hom.app A)
          ((Scheme.Modules.pullbackComp g'' g').hom.app B) := by
  rw [← pbTensorObj_comp, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]

end Comp

end PullMul
end AbelianPetri
