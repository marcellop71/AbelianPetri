/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.Theta.EigenPointsDual
import AbelianPetri.Spectral.Theta.SecondCurve
import AbelianPetri.Spectral.Theta.Bound
import AbelianPetri.Spectral.Theta.A2Finite
import AbelianPetri.KLDualTop


/-!
# Route T, T6 (i) and the assembly of T7: `d ≤ n + 1`

Plan-J-v3 §2.3, route T. `d` is the exponent of the normal forms
(`Y₁ = T^{-d} Y₀`, `f.natDegree ≤ 2 d`, `IsLineMatrix f d`); it is the plan's `m`.

## Proved

* `supp_image_sectionU_infinite` (**T6 (i)**): at the point `x` off the curve, for a direction
  `v` with `p_v = det[v | N v] ≠ 0` and `w = w(t₀)` killing the line `ℂ b⁻¹ v` (in the strong,
  two-way form of `exists_fibre_kill_iff`), `supp (image u_𝒲(w))` is infinite. No finiteness of
  `A₂` is used: every `l` with `p_v(l) f(l) ≠ 0` yields, through the eigen-quotient of `N(l)`
  (`exists_point_supp_image_of_not_eigen`), a `ℂ`-point `b_l` of the support with
  `Hom(P_{b_l}, K_l) ≠ 0` and `φ_L(b_l) ≠ 0`, and each such point lies over finitely many `l`
  (`inZ_line_lmE`).
* `le_succ_of_normalForms_lmE` (**T7, assembled**): under the hypotheses of
  `exists_normalForms_lineMatrix_lmE`, every normal-form datum has `d ≤ n + 1`. The hypothesis
  `A₂` finite of `exists_points_supp_cokernel_sectionU` is discharged by `exists_A2_finite_lmE`
  applied to the section of an auxiliary direction; the real direction is then chosen off the
  finite sets that depend on `A₂`.
* Auxiliary: `exists_retraction_of_eigen` (an eigen-map onto the eigen-quotient splits),
  `mem_span_of_functional`, `isIso_unitHomOfTop_of_finrank_one`, `exists_fibre_kill_iff` (the
  fibre bridge of `exists_fibre_kill`, with its converse), `isIso_pointW`,
  `pv_eval_eq_zero_of_eigen`, `exists_pointOf_supp_of_ne_zero`.

## Not proved here

* Nothing in G2 / H6 (`FixedCurveCount`, `SplitThinPoint`): `d ≤ n + 1` is not yet combined with
  a lower bound on `d`.
* The hypotheses of `exists_normalForms_lineMatrix_lmE` (the genus-`n + 1` curve, `D` with
  `h⁰(D) = 2`, the Lazarsfeld–Mukai data, the epimorphism hypotheses `h`, `h'`) are taken as
  given, as there.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open Stacks.AlgebraicGeometry.ReflexiveModules Stacks.SheafOfModules.SheafHomStalk
open scoped CategoryTheory.MonObj

namespace AbelianPetri.Spectral.Theta

open FibreLine

attribute [local instance] tpModulesMonoidal

section Abstract

variable {C : Type*} [Category C] [Abelian C] [Linear ℂ C]

/-- **An eigen-map onto the eigen-quotient splits.** -/
theorem exists_retraction_of_eigen {K P : C} (Y : K ⟶ K) (c y₀ : ℂ) (hY : Y ≫ Y = c • 𝟙 K)
    (hy : y₀ ^ 2 = c) (hy0 : y₀ ≠ 0) [FiniteDimensional ℂ (P ⟶ P)]
    (h1 : Module.finrank ℂ (P ⟶ P) ≤ 1) (u : P ⟶ K) (hu : u ≠ 0)
    (huY : u ≫ (Y - y₀ • 𝟙 K) = 0) (e : cokernel (Y - y₀ • 𝟙 K) ≅ P) :
    ∃ r : K ⟶ P, u ≫ r = 𝟙 P := by
  have hWW : (Y - y₀ • 𝟙 K) ≫ (Y + y₀ • 𝟙 K) = 0 := by
    simp only [Preadditive.sub_comp, Preadditive.comp_add, hY, Linear.smul_comp,
      Linear.comp_smul, Category.id_comp, Category.comp_id, ← hy, sq]
    module
  have huY' : u ≫ Y = y₀ • u := by
    rw [Preadditive.comp_sub, Linear.comp_smul, Category.comp_id, sub_eq_zero] at huY
    exact huY
  have hg : u ≫ cokernel.π (Y - y₀ • 𝟙 K) ≠ 0 := by
    intro h
    have h2 : u ≫ (Y + y₀ • 𝟙 K) = 0 := by
      rw [← cokernel.π_desc _ _ hWW, ← Category.assoc, h, zero_comp]
    rw [Preadditive.comp_add, Linear.comp_smul, Category.comp_id, huY', ← two_smul ℂ,
      smul_smul] at h2
    exact hu ((smul_eq_zero.1 h2).resolve_left (mul_ne_zero two_ne_zero hy0))
  have hg' : u ≫ cokernel.π (Y - y₀ • 𝟙 K) ≫ e.hom ≠ 0 := fun h => hg (by
    rw [← Category.assoc] at h
    rw [← Category.comp_id (u ≫ _), ← e.hom_inv_id, ← Category.assoc, h, zero_comp])
  have := InfBN.DualTop.isIso_of_ne_zero_of_finrank_le_one h1 _ hg'
  refine ⟨cokernel.π _ ≫ e.hom ≫ inv (u ≫ cokernel.π (Y - y₀ • 𝟙 K) ≫ e.hom), ?_⟩
  rw [← Category.assoc (cokernel.π _), ← Category.assoc u]
  exact IsIso.hom_inv_id _

/-- In a plane, a functional vanishing on `v ≠ 0` has kernel `ℂ v`. -/
theorem mem_span_of_functional {V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis (Fin 2) ℂ V) (ℓ : V →ₗ[ℂ] ℂ) (hℓ : ℓ ≠ 0) (v : V) (hv : v ≠ 0)
    (hℓv : ℓ v = 0) (y : V) (hy : ℓ y = 0) : y ∈ Submodule.span ℂ {v} := by
  by_contra hn
  have : FiniteDimensional ℂ V := Module.Finite.of_basis b
  have hli : LinearIndependent ℂ ![v, y] := by
    rw [LinearIndependent.pair_iff' hv]
    intro a ha
    exact hn (Submodule.mem_span_singleton.2 ⟨a, ha⟩)
  have hfr : Module.finrank ℂ V = 2 := by simpa using Module.finrank_eq_card_basis b
  have hspan : Submodule.span ℂ (Set.range ![v, y]) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by simp [hfr])
  refine hℓ (LinearMap.ext_on_range hspan fun i => ?_)
  fin_cases i
  · simpa using hℓv
  · simpa using hy

end Abstract

section PointIso

/-- **A nonzero section of a line on the point gives an isomorphism `𝒪 ≅ F`.** -/
theorem isIso_unitHomOfTop_of_finrank_one (F : (Spec (.of ℂ)).Modules) [F.IsQuasicoherent]
    (hF : Module.finrank ℂ (fibreModule F) = 1) (t : F.val.obj (Opposite.op ⊤)) (ht : t ≠ 0) :
    IsIso (Stacks.Cohomology.LeftDualPerfect.unitHomOfTop F t) := by
  set σ := Stacks.Cohomology.LeftDualPerfect.unitHomOfTop F t
  let iR : ModuleCat.of (CommRingCat.of ℂ) (CommRingCat.of ℂ) ⟶
      moduleSpecΓFunctor.obj (SheafOfModules.unit (Spec (.of ℂ)).ringCatSheaf) :=
    (tilde.isoTop (ModuleCat.of (CommRingCat.of ℂ) (CommRingCat.of ℂ))).hom
  let φ : ℂ →ₗ[ℂ] fibreModule F := (iR ≫ moduleSpecΓFunctor.map σ).hom
  have hσ1 : (moduleSpecΓFunctor.map σ).hom
      (Stacks.Cohomology.LeftDualPerfect.oneS (Spec (.of ℂ)).ringCatSheaf) = t :=
    Stacks.Cohomology.LeftDualPerfect.unitHomOfTop_app_oneS F t
  have hsurjR : Function.Surjective iR.hom :=
    (ModuleCat.epi_iff_surjective _).1 (inferInstance : Epi (tilde.isoTop _).hom)
  have hinjR : Function.Injective iR.hom :=
    (ModuleCat.mono_iff_injective _).1 (inferInstance : Mono (tilde.isoTop _).hom)
  have hφ1 : φ 1 ≠ 0 := by
    intro h0
    obtain ⟨z, hz⟩ := hsurjR (Stacks.Cohomology.LeftDualPerfect.oneS _)
    have h2 : φ z = t := by
      change (moduleSpecΓFunctor.map σ).hom (iR.hom z) = t
      rw [hz, hσ1]
    have h3 : φ z = z • φ 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    exact ht (by rw [← h2, h3, h0, smul_zero]; rfl)
  have hinj : Function.Injective φ := fun a a' h => by
    have h3 : ∀ z, φ z = z • φ 1 := fun z => by rw [← map_smul, smul_eq_mul, mul_one]
    rw [h3 a, h3 a', ← sub_eq_zero, ← sub_smul] at h
    exact sub_eq_zero.1 ((smul_eq_zero.1 h).resolve_right hφ1)
  have hsurj : Function.Surjective φ := fun y => by
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (φ 1) hφ1).1 hF y
    exact ⟨c, by rw [← hc, ← map_smul, smul_eq_mul, mul_one]⟩
  have hγ : Function.Bijective (moduleSpecΓFunctor.map σ).hom := by
    refine ⟨fun a a' h => ?_, fun y => ?_⟩
    · obtain ⟨z, rfl⟩ := hsurjR a
      obtain ⟨z', rfl⟩ := hsurjR a'
      exact congrArg iR.hom (hinj h)
    · obtain ⟨z, hz⟩ := hsurj y
      exact ⟨iR.hom z, hz⟩
  have : Mono (moduleSpecΓFunctor.map σ) := (ModuleCat.mono_iff_injective _).2 hγ.1
  have : Epi (moduleSpecΓFunctor.map σ) := (ModuleCat.epi_iff_surjective _).2 hγ.2
  have : IsIso (moduleSpecΓFunctor.map σ) := isIso_of_mono_of_epi _
  have n := (Scheme.Modules.fromTildeΓNatTrans (R := CommRingCat.of ℂ)).naturality σ
  let U : (Spec (.of ℂ)).Modules := SheafOfModules.unit (Spec (.of ℂ)).ringCatSheaf
  have : IsIso ((Scheme.Modules.fromTildeΓNatTrans (R := CommRingCat.of ℂ)).app U) :=
    (inferInstance : IsIso U.fromTildeΓ)
  have : IsIso ((Scheme.Modules.fromTildeΓNatTrans (R := CommRingCat.of ℂ)).app F) :=
    (inferInstance : IsIso F.fromTildeΓ)
  have : IsIso ((moduleSpecΓFunctor ⋙ tilde.functor (CommRingCat.of ℂ)).map σ) :=
    show IsIso ((tilde.functor (CommRingCat.of ℂ)).map (moduleSpecΓFunctor.map σ)) from
      inferInstance
  have : IsIso ((Scheme.Modules.fromTildeΓNatTrans (R := CommRingCat.of ℂ)).app U ≫
      (𝟭 (Spec (.of ℂ)).Modules).map σ) := by
    rw [← n]; infer_instance
  have : IsIso ((Scheme.Modules.fromTildeΓNatTrans (R := CommRingCat.of ℂ)).app U ≫ σ) := this
  exact IsIso.of_isIso_comp_left
    ((Scheme.Modules.fromTildeΓNatTrans (R := CommRingCat.of ℂ)).app U) σ

end PointIso


section Bridge

variable {X : Over (Spec (.of ℂ))}

/-- **The bridge, both directions.** For `W` finite locally free with `W^∨(x)` a plane and
`v ≠ 0` in it, there is `t ∈ W(x)`, `t ≠ 0`, such that for every invertible `P` and every
`ψ : P ⟶ W^∨`: the fibre of `ψ` at `x` lands in `ℂ v` **if and only if** the fibre at `x` of the
transpose `θ = (W ⟶ W^∨∨ ⟶ P^∨)` kills `t`. -/
theorem exists_fibre_kill_iff (x : Spec (.of ℂ) ⟶ X.left) (W : X.left.Modules)
    [hW : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} W]
    (bW : Module.Basis (Fin 2) ℂ (fibreAt x (dualSheaf W)))
    (v : fibreAt x (dualSheaf W)) (hv : v ≠ 0) :
    ∃ t : Γ((Scheme.Modules.pullback x).obj W, ⊤), t ≠ 0 ∧
      ∀ (P : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P] (ψ : P ⟶ dualSheaf W),
        (∀ p : Γ((Scheme.Modules.pullback x).obj P, ⊤),
          ((Scheme.Modules.pullback x).map ψ).app ⊤ p ∈ Submodule.span ℂ {v}) ↔
        ((Scheme.Modules.pullback x).map (toDoubleDual W ≫ dualMap ψ)).app ⊤ t = 0 := by
  have hv' : Submodule.span ℂ {v} ≠ ⊤ := span_singleton_ne_top_of_basis bW v
  obtain ⟨ℓ, hℓ0, hℓv⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hv')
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
  · intro P _ ψ
    have hP := DualCurveInfinite.isFiniteLocallyFree_of_invertible P
    have : P.IsQuasicoherent := isQuasicoherent_of_isFiniteLocallyFree' P hP
    have hnat := Stacks.Chow.pullbackDualMap_naturality x ψ
    let eP := Stacks.FundamentalGroup.pullbackDualSheafIso x P hP
    have hmap : (Scheme.Modules.pullback x).map (inv (toDoubleDual W)) ≫
        (Scheme.Modules.pullback x).map (toDoubleDual W ≫ dualMap ψ) =
        (Scheme.Modules.pullback x).map (dualMap ψ) := by
      rw [← Functor.map_comp, IsIso.inv_hom_id_assoc]
    have key : eP.hom.app ⊤ (((Scheme.Modules.pullback x).map
            (toDoubleDual W ≫ dualMap ψ)).app ⊤ t) =
        (dualMap ((Scheme.Modules.pullback x).map ψ)).app ⊤ s :=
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
    constructor
    · intro hfib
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
      refine app_top_eq_zero_of_iso eP _ ?_
      rw [key, hd]
    · intro hθ p
      have hd : (dualMap ((Scheme.Modules.pullback x).map ψ)).app ⊤ s = 0 := by
        rw [← key, hθ, map_zero]
      have h0 : ((Scheme.Modules.pullback x).map ψ ≫ σ).val.app (Opposite.op ⊤) p = 0 := by
        have := congrArg (fun z => dualPairing _ z (Over.mk (𝟙 ⊤)) p) hd
        exact this
      have h1 : ℓ (((Scheme.Modules.pullback x).map ψ).app ⊤ p) = 0 := (hσ _).1 h0
      exact mem_span_of_functional bW ℓ hℓ0 v hv hℓ _ h1

/-- **`w` of a nonzero vector of an invertible sheaf is an isomorphism** `k(x₀) ≅ k(x₀) ⊗ H`. -/
theorem isIso_pointW (x₀ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (H : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left H]
    (t : ((Scheme.Modules.pullback x₀.left).obj H).val.obj (Opposite.op ⊤)) (ht : t ≠ 0) :
    IsIso (pointW x₀ H t) := by
  have hF := DualCurveInfinite.isFiniteLocallyFree_of_invertible H
  have : H.IsQuasicoherent := isQuasicoherent_of_isFiniteLocallyFree' H hF
  have hr := FibreMatrix.finrank_fibreAt x₀.left H 1 (KernelsDet.ofRank_one H)
  have h1 := isIso_unitHomOfTop_of_finrank_one _ hr t ht
  have e : pointW x₀ H t = ((Scheme.Modules.pushforward x₀.left).mapIso
      (@asIso _ _ _ _ (Stacks.Cohomology.LeftDualPerfect.unitHomOfTop _ t) h1 ≪≫
        (MonoidalCategory.leftUnitor (C := (Spec (.of ℂ)).Modules)
          ((Scheme.Modules.pullback x₀.left).obj H)).symm) ≪≫ (pointProjIso x₀ H).symm).hom :=
    rfl
  rw [e]
  exact Iso.isIso_hom _

end Bridge

section Vector

/-- An eigenvector `v` of `N(l)` makes `l` a root of `p_v = det [v | N v]`. -/
theorem pv_eval_eq_zero_of_eigen {V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis (Fin 2) ℂ V) (N : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) (v : Fin 2 → ℂ)
    (l y : ℂ) (h : Matrix.toLin b b (N.map (Polynomial.eval l)) (b.equivFun.symm v) =
      y • b.equivFun.symm v) : (pv N v).eval l = 0 := by
  set A := N.map (Polynomial.eval l) with hA
  have hmv : A.mulVec v = y • v := by
    have h1 := congrArg b.equivFun h
    rw [map_smul, LinearEquiv.apply_symm_apply] at h1
    have hr : ⇑(b.repr (b.equivFun.symm v)) = v := b.equivFun.apply_symm_apply v
    rw [← h1, Matrix.toLin_apply, hr, ← Module.Basis.equivFun_symm_apply,
      LinearEquiv.apply_symm_apply]
  have hdet : (pv N v).eval l = v 0 * (A.mulVec v) 1 - (A.mulVec v) 0 * v 1 := by
    rw [pv, Matrix.det_fin_two_of]
    simp [hA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hdet, hmv]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

end Vector

section Core

open LaurentPolynomial PencilEndAlgebra PencilFamily PencilChart PencilEndFibre
open PencilEnd PencilEndRestrict SpectralLine NotSquare FibreMatrix
open Stacks.Zeta KLVanish DegDiv ExceptionalCurveContraction EigenQuotient
open PencilIncidenceFibres
open Stacks.ProjectionFormula (tensorRightInvertible)

attribute [local instance] AlgebraicGeometry.modulesLinear famLinear famGmLinear
attribute [local instance] KL.Reduced.isInvertibleModule_mumfordBundle KernelsDet.ofRank_one

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

/-- **A nonzero map into a sheaf supported on finitely many points meets it at a `ℂ`-point.**
For `g : I ⟶ G` with `I`, `G` coherent and `g ≠ 0` there is a `ℂ`-point `b` with
`b ∈ supp I ∩ supp G`. -/
theorem exists_pointOf_supp_of_ne_zero {I G : X.left.Modules} (hI : I.IsCoherent)
    (hG : G.IsCoherent) (g : I ⟶ G) (hg : g ≠ 0) :
    ∃ b : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X, pointOf X b ∈ _root_.SheafOfModules.supp I ∧
      pointOf X b ∈ _root_.SheafOfModules.supp G := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hQ : (cokernel g).IsCoherent := @SheafOfModules.cokernel_isCoherent _ _ _ _ _ hI hG g
  let J : X.left.Modules := kernel (cokernel.π g)
  let p : I ⟶ J := kernel.lift (cokernel.π g) g (cokernel.condition g)
  have hp : Epi p := (inferInstance : Epi (Abelian.factorThruImage g))
  have hJ : J.IsCoherent :=
    @SheafOfModules.kernel_isCoherent _ _ _ _ _ hG hQ (cokernel.π g)
  have : J.IsFiniteType := SheafOfModules.IsCoherent.isFiniteType
  have hne : (_root_.SheafOfModules.supp J).Nonempty := by
    by_contra hc
    refine hg ?_
    have hz := KL.isZero_of_supp_eq_empty J (Set.not_nonempty_iff_eq_empty.1 hc)
    rw [← kernel.lift_ι (cokernel.π g) g (cokernel.condition g)]
    change p ≫ kernel.ι (cokernel.π g) = 0
    rw [hz.eq_of_tgt p 0, zero_comp]
  have hcl : IsClosed (_root_.SheafOfModules.supp J) := SheafOfModules.isClosed_supp _
  obtain ⟨z, hz, hzc⟩ := hcl.exists_closed_singleton hne
  obtain ⟨b, rfl⟩ := exists_pointOf X _ hzc
  refine ⟨b, supp_subset_of_epi p hz, ?_⟩
  obtain ⟨e, he⟩ := hz
  refine ⟨stalkHom (kernel.ι (cokernel.π g)) _ e, fun h0 => he ?_⟩
  exact injective_stalkHom _ inferInstance _ (h0.trans (map_zero _).symm)

/-- **T6 (i), one value of `l`.** Setting of `exists_points_supp_cokernel_sectionU_point` at the
`ℂ`-point `x₀` (with its two-step extension `E`, `E.S₂.X₃ ≅ k(x₀)`, and the nonvanishing `hE`
that `exists_twoStep_point` provides). Let `t₀ ∈ 𝒲(x₀)` be a vector of `exists_fibre_kill_iff`
for `vv ∈ E(x₀)`, and `w = w(t₀)`. For every `l` with `f(l) ≠ 0` at which `vv` is not an
eigenvector of `N(l)`, there is a `ℂ`-point `b` with `φ_L(b) ≠ 0`, `P_b ⟶ K_l` nonzero, and
`b ∈ supp (image u_𝒲(w))`. -/
theorem exists_point_supp_image_of_not_eigen (hdim : topologicalKrullDim X.left = 2)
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
    (b : Module.Basis (Fin 2) ℂ (fibreAt x₀.left (lmE _ s))) (d : ℕ)
    (hN : IsLineMatrix f d
      (lineMatrix φ q x₀.left (Over.w x₀) U hxU hU hQ h h' b
        (endLin (R := Polynomial ℂ) _ (b₀ 1))))
    (N : X.left.Modules) [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} N 1]
    [SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} (lmDual _ s)]
    (E : TwoStep X.left.Modules) (e₁ : E.S₁.X₁ ≅ SheafOfModules.unit X.left.ringCatSheaf)
    (eκ : E.S₂.X₃ ≅ pointSheaf X x₀)
    (hE : ∀ (M : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left M],
      cls M ∈ Faltings.picZero ℂ X →
      ∀ w' : pointSheaf X x₀ ⟶ (tensorRightInvertible X.left M).obj E.S₂.X₃,
        Epi ((Phi X (KL.mumfordBundle X L) N 0).map w') →
        ¬ IsZero ((Phi X (KL.mumfordBundle X L) N 2).obj M) →
        sectionU X (KL.mumfordBundle X L) N E e₁ M w' ≠ 0)
    (vv : fibreAt x₀.left (lmE _ s))
    (t₀ : Γ((Scheme.Modules.pullback x₀.left).obj (lmDual _ s), ⊤))
    (htiff : ∀ (P : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P]
      (ψ : P ⟶ dualSheaf (lmDual _ s)),
      (∀ p : Γ((Scheme.Modules.pullback x₀.left).obj P, ⊤),
        ((Scheme.Modules.pullback x₀.left).map ψ).app ⊤ p ∈ Submodule.span ℂ {vv}) ↔
      ((Scheme.Modules.pullback x₀.left).map (toDoubleDual _ ≫ dualMap ψ)).app ⊤ t₀ = 0)
    (l : ℂ) (hfl : f.eval l ≠ 0)
    (hl : ∀ y : ℂ, Matrix.toLin b b ((lineMatrix φ q x₀.left (Over.w x₀) U hxU hU hQ h h' b
      (endLin (R := Polynomial ℂ) _ (b₀ 1))).map (Polynomial.eval l)) vv ≠ y • vv) :
    ∃ a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X, KL.phi X L a ≠ 0 ∧ InZ L φ q a l ∧
      pointOf X a ∈ _root_.SheafOfModules.supp (Limits.image (sectionU X (KL.mumfordBundle X L)
        N E e₁ (lmDual _ s) (pointW x₀ (lmDual _ s) t₀ ≫
          (tensorRightInvertible X.left (lmDual _ s)).map eκ.inv)) : X.left.Modules) := by
  classical
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  let Nm := lineMatrix φ q x₀.left (Over.w x₀) U hxU hU hQ h h' b
    (endLin (R := Polynomial ℂ) _ (b₀ 1))
  have : FiniteDimensional ℂ (fibreAt x₀.left (lmE _ s)) := Module.Finite.of_basis b
  have : Nontrivial (fibreAt x₀.left (lmE _ s)) :=
    Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [Module.finrank_eq_card_basis b]; simp)
  -- an eigenvector `v'` of `N(l)`, not on the line `ℂ vv`
  obtain ⟨y₀, hy₀⟩ := Module.End.exists_eigenvalue (Matrix.toLin b b (Nm.map (Polynomial.eval l)))
  obtain ⟨v', hv'⟩ := hy₀.exists_hasEigenvector
  have hv'0 : v' ≠ 0 := hv'.2
  have hNv' : Matrix.toLin b b (Nm.map (Polynomial.eval l)) v' = y₀ • v' :=
    Module.End.mem_eigenspace_iff.1 hv'.1
  have hns : v' ∉ Submodule.span ℂ {vv} := by
    intro hm
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hm
    have hc0 : c ≠ 0 := by rintro rfl; exact hv'0 (by rw [← hc, zero_smul])
    refine hl y₀ ?_
    have h1 : c • Matrix.toLin b b (Nm.map (Polynomial.eval l)) vv = c • (y₀ • vv) := by
      rw [← map_smul, hc, hNv', ← hc, smul_comm]
    exact smul_right_injective _ hc0 h1
  have hy2 := sq_eq_eval_of_eigen b Nm f hN.2.1 l y₀ v' hv'0 hNv'
  have hy0 : y₀ ≠ 0 := fun h0 => hfl (by rw [← hy2, h0]; ring)
  -- the class `c` of the eigen-quotient and a point `a` over it
  obtain ⟨c, hc, hc0, hall⟩ := exists_class_of_eigen hdim hamp n hn hh0 hNS t D K hKc s hD hs h2
    j q w hS φ hq hφ hdeg hg hQ h h' x₀.left (Over.w x₀) U hxU hU b₀ f h₀ hf b d hN l y₀ v'
    hv'0 hNv'
  obtain ⟨a, ha⟩ := PicZeroFamily.exists_phi_eq_of_mem hdim L hamp hNS c hc
  obtain ⟨u, hu, huW, hfib⟩ := hall a ha
  have := isInvertibleModule_fibreBundle L a
  -- `u` is a split monomorphism
  obtain ⟨eP⟩ := EigenFibreClass.nonempty_cokernel_fibreEnd_iso hdim hamp n hn hh0 hNS t D K hKc
    s hD hs h2 q φ hq hφ hQ h b₀ h₀ l y₀ (fibreBundle L a)
    (by rw [cls_fibreBundle, ha]; exact hc) u hu huW
  have hfin1 := PencilEndFibre.finrank_end_invertible (fibreBundle L a)
  have : FiniteDimensional ℂ (fibreBundle L a ⟶ fibreBundle L a) :=
    Module.finite_of_finrank_eq_succ hfin1
  obtain ⟨r, hr⟩ := exists_retraction_of_eigen (fibreEnd hQ φ q h (endLin _ (b₀ 1)) l) (f.eval l)
    y₀ (EigenFibreClass.fibreEnd_comp_self hQ φ q h (b₀ 1) f hf l) hy2 hy0 hfin1.le u hu huW eP
  -- a nonzero vector of the fibre `P_a(x₀)`
  have hr1 : Module.finrank ℂ (fibreAt x₀.left (fibreBundle L a)) = 1 :=
    FibreMatrix.finrank_fibreAt x₀.left _ 1 (KernelsDet.ofRank_one _)
  obtain ⟨p, hp⟩ : ∃ p : fibreAt x₀.left (fibreBundle L a), p ≠ 0 :=
    by
      by_contra hc
      push Not at hc
      have : Subsingleton (fibreAt x₀.left (fibreBundle L a)) :=
        ⟨fun a b => (hc a).trans (hc b).symm⟩
      rw [Module.finrank_zero_of_subsingleton] at hr1
      exact zero_ne_one hr1
  have hup : ((Scheme.Modules.pullback x₀.left).map u).app ⊤ p ≠ 0 := by
    intro h0
    apply hp
    have e2 : ((Scheme.Modules.pullback x₀.left).map (u ≫ r)).app ⊤ p = p := by
      rw [hr, CategoryTheory.Functor.map_id]; rfl
    rw [CategoryTheory.Functor.map_comp] at e2
    exact e2.symm.trans ((congrArg (fun k => ((Scheme.Modules.pullback x₀.left).map r).app ⊤ k)
      h0).trans (map_zero _))
  let := specModule ℂ ((Scheme.Modules.pullback x₀.left).obj (kernel (φ - l • q))) ⊤
  have hιinj : ∀ k, ((Scheme.Modules.pullback x₀.left).map (kernel.ι (φ - l • q))).app ⊤ k = 0 →
      k = 0 := by
    intro k hk
    obtain ⟨v'', rfl⟩ := (kerPoint_bijective φ q x₀.left (Over.w x₀) U hxU hU hQ h l).2 k
    rw [ι_kerPoint] at hk
    rw [hk]
    exact LinearMap.map_zero _
  let ψ : fibreBundle L a ⟶ lmE _ s := u ≫ kernel.ι (φ - l • q)
  let z : fibreAt x₀.left (lmE _ s) := ((Scheme.Modules.pullback x₀.left).map ψ).app ⊤ p
  have e : z = ((Scheme.Modules.pullback x₀.left).map (kernel.ι (φ - l • q))).app ⊤
      (((Scheme.Modules.pullback x₀.left).map u).app ⊤ p) :=
    congrArg (fun g => (Scheme.Modules.Hom.app g ⊤) p)
      ((Scheme.Modules.pullback x₀.left).map_comp u (kernel.ι (φ - l • q)))
  have hψp : z ≠ 0 := fun h0 => hup (hιinj _ (e.symm.trans h0))
  have hzv' : z ∈ Submodule.span ℂ {v'} := hfib p
  have hψv : z ∉ Submodule.span ℂ {vv} := by
    intro hm
    obtain ⟨c', hc'⟩ := Submodule.mem_span_singleton.1 hzv'
    have hc'0 : c' ≠ 0 := by rintro rfl; exact hψp (by rw [← hc', zero_smul])
    refine hns ?_
    have : v' = c'⁻¹ • z := by
      rw [← hc', smul_smul, inv_mul_cancel₀ hc'0, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ hm
  let θ : lmDual _ s ⟶ dualSheaf (fibreBundle L a) := toDoubleDual _ ≫ dualMap ψ
  have hθt : ((Scheme.Modules.pullback x₀.left).map θ).app ⊤ t₀ ≠ 0 := fun h0 =>
    hψv ((htiff _ ψ).2 h0 p)
  -- the target `M = P_a^∨`
  let M := dualSheaf (fibreBundle L a)
  have := isInvertibleModule_dualSheaf_fibreBundle L a
  obtain ⟨hM0, hMa⟩ := dualSheaf_fibreBundle_matching L a
  have hMc : M.IsCoherent :=
    Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible X.left M
  let F := tensorRightInvertible X.left (lmDual _ s)
  let F' := tensorRightInvertible X.left M
  let w₀ := pointW x₀ (lmDual _ s) t₀ ≫ F.map eκ.inv
  have hw' : w₀ ≫ (tensorRightMap θ).app E.S₂.X₃ =
      pointW x₀ M (((Scheme.Modules.pullback x₀.left).map θ).app ⊤ t₀) ≫ F'.map eκ.inv := by
    have hc := pointW_comp x₀ θ t₀
    rw [Category.assoc, (tensorRightMap θ).naturality eκ.inv, ← Category.assoc, hc]
    rfl
  have hiso : IsIso (w₀ ≫ (tensorRightMap θ).app E.S₂.X₃) := by
    rw [hw']
    have := isIso_pointW x₀ M _ hθt
    exact IsIso.comp_isIso
  have hepi : Epi ((Phi X (KL.mumfordBundle X L) N 0).map
      (w₀ ≫ (tensorRightMap θ).app E.S₂.X₃)) := by
    have : IsIso ((Phi X (KL.mumfordBundle X L) N 0).map
        (w₀ ≫ (tensorRightMap θ).app E.S₂.X₃)) := Functor.map_isIso _ _
    infer_instance
  have hmem := (mem_supp_thetaFunctor_iff_of_picZero hdim L N hamp hNS M hM0 a
    (IsLocalRing.closedPoint ℂ)).2 hMa
  have hnz : ¬ IsZero ((Phi X (KL.mumfordBundle X L) N 2).obj M) := by
    intro hz
    obtain ⟨g, hg⟩ := hmem
    refine hg ?_
    have h1 : stalkHom (𝟙 ((Phi X (KL.mumfordBundle X L) N 2).obj M)) _ g =
        stalkHom (0 : (Phi X (KL.mumfordBundle X L) N 2).obj M ⟶ _) _ g := by
      rw [hz.eq_of_src (𝟙 _) 0]
    rw [stalkHom_id, stalkHom_zero] at h1
    exact h1
  have hsec := hE M hM0 _ hepi hnz
  rw [← sectionU_naturality] at hsec
  -- a `ℂ`-point in the support of the image and in the coset of `M`
  let uu := sectionU X (KL.mumfordBundle X L) N E e₁ (lmDual _ s) w₀
  have hκ : ((Phi X (KL.mumfordBundle X L) N 0).obj (pointSheaf X x₀)).IsCoherent :=
    isCoherent_Phi _ N (isCoherent_pointSheaf X x₀) 0
  have hW : (lmDual _ s).IsCoherent := isCoherent_lmDual (pushedCoherent X L t D) s
  have hT : ((Phi X (KL.mumfordBundle X L) N 2).obj (lmDual _ s)).IsCoherent :=
    isCoherent_Phi _ N hW 2
  have hcok : (cokernel uu).IsCoherent := @SheafOfModules.cokernel_isCoherent _ _ _ _ _ hκ hT uu
  have hIm : (Limits.image uu : X.left.Modules).IsCoherent :=
    AlgebraicGeometry.GroupoidScheme.isCoherent_of_iso (Abelian.imageIsoImage uu)
      (@SheafOfModules.kernel_isCoherent _ _ _ _ _ hT hcok (cokernel.π uu))
  have hg0 : Limits.image.ι uu ≫ (Phi X (KL.mumfordBundle X L) N 2).map θ ≠ 0 := fun h0 =>
    hsec (by
      change uu ≫ (Phi X (KL.mumfordBundle X L) N 2).map θ = 0
      rw [← Limits.image.fac uu, Category.assoc, h0, comp_zero])
  obtain ⟨b', hb1, hb2⟩ := exists_pointOf_supp_of_ne_zero hIm (isCoherent_Phi _ N hMc 2) _ hg0
  have hb' := (mem_supp_thetaFunctor_iff_of_picZero hdim L N hamp hNS M hM0 b'
    (IsLocalRing.closedPoint ℂ)).1 hb2
  have hphi : KL.phi X L b' = KL.phi X L a := by
    have := hMa
    rw [← this] at hb'
    exact add_left_cancel hb'
  refine ⟨b', by rw [hphi, ha]; exact hc0, inZ_of_phi_eq L φ q hphi ⟨u, hu⟩, hb1⟩

/-- **T6 (i): the image of `u_𝒲(w)` has infinite support** (plan-J-v3 §2.3, without `A₂`).
Setting of `exists_point_supp_image_of_not_eigen`, with the direction `vv = b⁻¹ v` such that
`p_v = det[v | N v] ≠ 0`. For each of the infinitely many `l` with `p_v(l) f(l) ≠ 0` the
previous lemma gives a `ℂ`-point `b_l ∈ supp (image u)` with `P_{b_l} ⟶ K_l` nonzero and
`φ_L(b_l) ≠ 0`; such a point lies over finitely many `l` (`inZ_line_lmE`), so the points are
infinitely many. -/
theorem supp_image_sectionU_infinite (hdim : topologicalKrullDim X.left = 2)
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
    (b : Module.Basis (Fin 2) ℂ (fibreAt x₀.left (lmE _ s))) (d : ℕ)
    (hN : IsLineMatrix f d
      (lineMatrix φ q x₀.left (Over.w x₀) U hxU hU hQ h h' b
        (endLin (R := Polynomial ℂ) _ (b₀ 1))))
    (N : X.left.Modules) [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} N 1]
    [SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} (lmDual _ s)]
    (E : TwoStep X.left.Modules) (e₁ : E.S₁.X₁ ≅ SheafOfModules.unit X.left.ringCatSheaf)
    (eκ : E.S₂.X₃ ≅ pointSheaf X x₀)
    (hE : ∀ (M : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left M],
      cls M ∈ Faltings.picZero ℂ X →
      ∀ w' : pointSheaf X x₀ ⟶ (tensorRightInvertible X.left M).obj E.S₂.X₃,
        Epi ((Phi X (KL.mumfordBundle X L) N 0).map w') →
        ¬ IsZero ((Phi X (KL.mumfordBundle X L) N 2).obj M) →
        sectionU X (KL.mumfordBundle X L) N E e₁ M w' ≠ 0)
    (v : Fin 2 → ℂ)
    (t₀ : Γ((Scheme.Modules.pullback x₀.left).obj (lmDual _ s), ⊤))
    (htiff : ∀ (P : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P]
      (ψ : P ⟶ dualSheaf (lmDual _ s)),
      (∀ p : Γ((Scheme.Modules.pullback x₀.left).obj P, ⊤),
        ((Scheme.Modules.pullback x₀.left).map ψ).app ⊤ p ∈ Submodule.span ℂ {b.equivFun.symm v}) ↔
      ((Scheme.Modules.pullback x₀.left).map (toDoubleDual _ ≫ dualMap ψ)).app ⊤ t₀ = 0)
    (hpv : pv (lineMatrix φ q x₀.left (Over.w x₀) U hxU hU hQ h h' b
      (endLin (R := Polynomial ℂ) _ (b₀ 1))) v ≠ 0) :
    (_root_.SheafOfModules.supp (Limits.image (sectionU X (KL.mumfordBundle X L)
        N E e₁ (lmDual _ s) (pointW x₀ (lmDual _ s) t₀ ≫
          (tensorRightInvertible X.left (lmDual _ s)).map eκ.inv)) : X.left.Modules)).Infinite := by
  classical
  intro hfin
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact hN.1 ⟨0, by simp⟩
  -- the admissible values of `l`
  have hΛ : {l : ℂ | ¬ ((pv (lineMatrix φ q x₀.left (Over.w x₀) U hxU hU hQ h h' b
      (endLin (R := Polynomial ℂ) _ (b₀ 1))) v).eval l ≠ 0 ∧ f.eval l ≠ 0)}.Finite := by
    refine ((pv (lineMatrix φ q x₀.left (Over.w x₀) U hxU hU hQ h h' b
      (endLin (R := Polynomial ℂ) _ (b₀ 1))) v * f).roots.toFinset.finite_toSet).subset
      fun l hl => ?_
    simp only [Set.mem_ofPred_eq, not_and_or, not_not] at hl
    simp only [Finset.mem_coe, Multiset.mem_toFinset]
    rw [Polynomial.mem_roots (mul_ne_zero hpv hf0), Polynomial.IsRoot, Polynomial.eval_mul]
    rcases hl with hl | hl <;> simp [hl]
  -- the points over the admissible `l`
  let A : Set (𝟙_ (Over (Spec (.of ℂ))) ⟶ X) := {a | pointOf X a ∈
    _root_.SheafOfModules.supp (Limits.image (sectionU X (KL.mumfordBundle X L)
        N E e₁ (lmDual _ s) (pointW x₀ (lmDual _ s) t₀ ≫
          (tensorRightInvertible X.left (lmDual _ s)).map eκ.inv)) : X.left.Modules)}
  have hA : A.Finite := hfin.preimage (KL.pointOf_injective X).injOn
  have hU' : (⋃ a ∈ A, {l : ℂ | KL.phi X L a ≠ 0 ∧ InZ L φ q a l}).Finite := by
    refine hA.biUnion fun a _ => ?_
    by_cases ha : KL.phi X L a = 0
    · simp [ha]
    · exact (inZ_line_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs j q w hS φ ha).1.subset
        fun l hl => hl.2
  refine Set.infinite_univ (α := ℂ) ((hΛ.union hU').subset fun l _ => ?_)
  by_cases hl : (pv (lineMatrix φ q x₀.left (Over.w x₀) U hxU hU hQ h h' b
      (endLin (R := Polynomial ℂ) _ (b₀ 1))) v).eval l ≠ 0 ∧ f.eval l ≠ 0
  · right
    obtain ⟨a, ha0, haZ, haS⟩ := exists_point_supp_image_of_not_eigen hdim hamp n hn hh0 hNS t D
      K hKc s hD hs h2 j q w hS φ hq hφ hdeg hg hQ h h' x₀ U hxU hU b₀ f h₀ hf b d hN N E e₁ eκ
      hE (b.equivFun.symm v) t₀ htiff l hl.2
      (fun y hy => hl.1 (pv_eval_eq_zero_of_eigen b _ v l y hy))
    exact Set.mem_biUnion haS ⟨ha0, haZ⟩
  · left
    exact hl

/-- **T7, assembled** (plan-J-v3 §2.3; the `d` of the normal forms is the plan's `m`). Under
the hypotheses of `exists_normalForms_lineMatrix_lmE` (`C` of genus `n + 1`, `D` of degree `n`
with `h⁰(D) = 2`), every normal-form datum `(1, Y₀)`, `(1, Y₁)` with
`Y₁ = T^{-d} Y₀` on the overlap has `d ≤ n + 1`.

Assembly: the twist `N = L⁻¹ ⊗ P_{x₀}⁻¹` of `exists_theta_numerics_degH_lmE` (`χ(𝒯) = 2n²`,
`rk 𝒯 = 0`, `deg_H 𝒯 ≤ 2n²`); the point `x` off the curve with its two-step extension
(`exists_point_off_curve_twoStep`); the line matrix at `x` (`exists_basis_lineMatrix_lmE`); an
auxiliary direction `v₀` gives a section `u₀` satisfying the hypotheses of
`exists_A2_finite_lmE` (support of the image infinite by `supp_image_sectionU_infinite`,
`K(L)`-stable by `translate_mem_supp_image_sectionU`), hence a finite `A₂`; a direction `v` off
the finite sets of `exists_points_supp_cokernel_sectionU` and `exists_vector_roots` gives
`(d + 1) |K(L)|` points in `supp (coker u)`, and `le_succ_of_kernelSet_ncard_le` concludes. -/
theorem le_succ_of_normalForms_lmE (hdim : topologicalKrullDim X.left = 2)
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
    (b₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily φ q))))
    (f : Polynomial ℂ)
    (b₁ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamilyInfty φ q))))
    (f₁ : Polynomial ℂ) (d : ℕ) (h₀ : b₀ 0 = 1) (hf : b₀ 1 * b₀ 1 = f • (1 : End _))
    (h₁ : b₁ 0 = 1) (hf₁ : b₁ 1 * b₁ 1 = f₁ • (1 : End _))
    (hrel : (glueIso hQ φ q h h').hom ≫ (Scheme.Modules.pullback (chart X (T (-1)))).map
          (endLin (R := Polynomial ℂ) _ (b₁ 1)) ≫ (glueIso hQ φ q h h').inv =
        (T (-(d : ℤ)) : LaurentPolynomial ℂ) • (Scheme.Modules.pullback (chart X (T 1))).map
          (endLin (R := Polynomial ℂ) _ (b₀ 1))) :
    d ≤ n + 1 := by
  classical
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have := isFiniteLocallyFree_lmDual_of_isLMData hdim L t D s hs
  -- the twist and the numerics of `𝒯`
  obtain ⟨x₀, -, hχ, hrk, hdegH⟩ := exists_theta_numerics_degH_lmE hdim hamp n hn hh0 hNS t D K
    hKc s hD hs h2 j q w hS φ hq hφ hdeg hg
  have := isInvertibleModule_twistN L x₀
  -- the point off the curve, its two-step extension and the line matrix there
  obtain ⟨x, hx, U, hxU, hU, E, e₁, eκ, hE⟩ :=
    exists_point_off_curve_twoStep hdim L hamp n hn hh0 hNS t
  let x' : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X := Over.homMk x hx
  obtain ⟨b, hN⟩ := exists_basis_lineMatrix_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 j q w
    hS φ hq hφ hdeg hg hQ h h' b₀ f b₁ f₁ d h₀ hf h₁ hf₁ hrel x hx U hxU (hU (K - D))
  have hE' : ∀ (M : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left M],
      cls M ∈ Faltings.picZero ℂ X →
      ∀ w' : pointSheaf X x' ⟶ (tensorRightInvertible X.left M).obj E.S₂.X₃,
        Epi ((Phi X (KL.mumfordBundle X L) (twistN L x₀) 0).map w') →
        ¬ IsZero ((Phi X (KL.mumfordBundle X L) (twistN L x₀) 2).obj M) →
        sectionU X (KL.mumfordBundle X L) (twistN L x₀) E e₁ M w' ≠ 0 :=
    fun M _ hM w' hw' => ((hE (twistN L x₀) M hM).2.2.2 w' hw').2
  -- directions with `p_v ≠ 0`
  obtain ⟨B₂, hB₂⟩ := exists_vector_roots _ f d hN.2.1 hN.1 hN.2.2.1 hN.2.2.2.2.2.2
    hN.2.2.2.2.2.1 ∅
  have hpv : ∀ v : Fin 2 → ℂ, v 0 ≠ 0 → v 1 / v 0 ∉ B₂ →
      pv (lineMatrix φ q x hx U hxU (hU (K - D)) hQ h h' b
        (endLin (R := Polynomial ℂ) _ (b₀ 1))) v ≠ 0 := by
    intro v hv0 hvB h0
    have := (hB₂ v hv0 hvB).1
    rw [h0, Polynomial.natDegree_zero] at this
    exact absurd hN.2.2.2.2.1 (by omega)
  -- the section attached to a direction
  have hcls : cls (twistN L x₀) - (-1 : ℤ) • cls L ∈ Faltings.picZero ℂ X := by
    rw [cls_twistN, neg_one_smul, sub_neg_eq_add, show -cls L - KL.phi X L x₀ + cls L =
      -KL.phi X L x₀ by abel]
    exact (Faltings.picZero ℂ X).neg_mem (phi_mem_picZero L x₀)
  have hκ : (pointSheaf X x').IsCoherent := isCoherent_pointSheaf X x'
  have key : ∀ v : Fin 2 → ℂ, v 0 ≠ 0 → v 1 / v 0 ∉ B₂ →
      ∃ w' : pointSheaf X x' ⟶ (tensorRightInvertible X.left (lmDual _ s)).obj E.S₂.X₃,
        KillsLine x (lmDual _ s) (b.equivFun.symm v) w' ∧
        (_root_.SheafOfModules.supp (Limits.image (sectionU X (KL.mumfordBundle X L)
          (twistN L x₀) E e₁ (lmDual _ s) w') : X.left.Modules)).Infinite ∧
        ∀ a ∈ KL.kernelSet X L, ∀ y : X.left,
          (translate X a).left y ∈ _root_.SheafOfModules.supp (Limits.image (sectionU X
            (KL.mumfordBundle X L) (twistN L x₀) E e₁ (lmDual _ s) w') : X.left.Modules) ↔
          y ∈ _root_.SheafOfModules.supp (Limits.image (sectionU X
            (KL.mumfordBundle X L) (twistN L x₀) E e₁ (lmDual _ s) w') : X.left.Modules) := by
    intro v hv0 hvB
    have hvv : b.equivFun.symm v ≠ 0 := by
      intro h0
      apply hv0
      have := congrArg b.equivFun h0
      rw [LinearEquiv.apply_symm_apply, map_zero] at this
      rw [this, Pi.zero_apply]
    obtain ⟨t₀, -, htiff⟩ := exists_fibre_kill_iff x (lmDual _ s) b (b.equivFun.symm v) hvv
    refine ⟨pointW x' (lmDual _ s) t₀ ≫ (tensorRightInvertible X.left (lmDual _ s)).map eκ.inv,
      ?_, ?_, fun a ha y => ?_⟩
    · refine killsLine_comp_iso eκ.symm fun P _ ψ hfib => ?_
      exact (pointW_comp x' (toDoubleDual _ ≫ dualMap ψ) t₀).trans
        ((congrArg (pointW x' _) ((htiff P ψ).1 hfib)).trans (pointW_zero x' _))
    · exact supp_image_sectionU_infinite hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 j q w hS φ
        hq hφ hdeg hg hQ h h' x' U hxU (hU (K - D)) b₀ f h₀ hf b d hN (twistN L x₀) E e₁ eκ hE'
        v t₀ htiff (hpv v hv0 hvB)
    · exact translate_mem_supp_image_sectionU L (twistN L x₀) a ha
        (nonempty_pullback_translate_iso_of_mem L (twistN L x₀) a ha (-1) hcls) E e₁ hκ _ y
  -- the section `u₀` of an auxiliary direction and the finite set `A₂`
  have := isInvertibleModule_phi_zero_pointSheaf x' L (twistN L x₀)
  have hP : cls ((thetaFunctor L (twistN L x₀) 0).obj (pointSheaf X x')) ∈
      Faltings.picZero ℂ X := by
    rw [cls_phi_zero_pointSheaf x' L (twistN L x₀), cls_twistN,
      show cls L + KL.phi X L x' + (-cls L - KL.phi X L x₀) =
        KL.phi X L x' - KL.phi X L x₀ by abel]
    exact sub_mem (phi_mem_picZero L x') (phi_mem_picZero L x₀)
  obtain ⟨s₀, hs₀⟩ := Infinite.exists_notMem_finset B₂
  obtain ⟨w₀, -, hinf₀, hinv₀⟩ := key ![1, s₀] one_ne_zero (by simpa using hs₀)
  obtain ⟨A₂, hA₂, hA⟩ := exists_A2_finite_lmE (twistN L x₀) hdim hamp n hn hh0 hNS t D s hs hP
    (sectionU X (KL.mumfordBundle X L) (twistN L x₀) E e₁ (lmDual _ s) w₀) hrk hdegH hinf₀
    hinv₀
  -- the real direction
  obtain ⟨B₁, hB₁⟩ := exists_points_supp_cokernel_sectionU hdim hamp n hn hh0 hNS t D K hKc s hD
    hs h2 j q w hS φ hq hφ hdeg hg hQ h h' x hx U hxU (hU (K - D)) b₀ f h₀ hf b d hN A₂ hA₂ hA
    (twistN L x₀) E e₁ (pointSheaf X x')
  obtain ⟨s₁, hs₁⟩ := Infinite.exists_notMem_finset (B₁ ∪ B₂)
  rw [Finset.mem_union, not_or] at hs₁
  obtain ⟨w₁, hk, hinf, hinv⟩ := key ![1, s₁] one_ne_zero (by simpa using hs₁.2)
  obtain ⟨T', hcard, hT⟩ := hB₁ ![1, s₁] one_ne_zero (by simpa using hs₁.1) w₁ hk
  exact le_succ_of_kernelSet_ncard_le hdim hamp n hn hh0 hNS
    (isCoherent_thetaSheaf L (twistN L x₀) (pushedCoherent X L t D) s) hP _ hrk hχ.le hdegH hinf
    hinv (T' : Set X.left) hT d (by rw [Set.ncard_coe_finset, hcard])

end Core

end AbelianPetri.Spectral.Theta
