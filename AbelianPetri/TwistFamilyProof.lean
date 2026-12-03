/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Koszul

/-!
# The family `φ_k : N → i^*L`, with the relation of `E^∨` by construction

`σ : L^∨ → 𝒪` (evaluation against `t`) kills every map to `i_*`; `μ_k = kernel.lift ev (σ ≫ e_k)`
and `φ̃_k = μ_k^∨ ≫ π`, where `coker σ^∨ ≅ i_*i^*L` (`nonempty_cokernel_dualMap_sig_iso`, Stacks
0C6K). Some `φ_k` is nonzero (stalkwise, `exists_transpose_eq`), and the relation
`Σ w_k μ_k^∨(ψ) ∈ im σ^∨` holds on stalks (`exists_dualMap_eq_sum`). From stalks to sheaves:
`StalkTwistRelation`, general sheaf bookkeeping. `twistFamily_of_stalkTwistRelation`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.AlgebraicGeometry.ReflexiveModules Stacks.SheafOfModules.SheafHomStalk

set_option synthInstance.maxHeartbeats 200000

namespace AbelianPetri
namespace CanSeq
namespace TwistFam

section Eval

variable {X : Scheme.{0}} (L : X.Modules) (t : Γ(L, ⊤))

/-- `σ : L^∨ → 𝒪_X`, evaluation at `t`. -/
noncomputable abbrev sig : dualSheaf L ⟶ structureModule X := dualEvalHom L t

/-- `1 ∈ Γ(𝒪_X, U)`, at the module spelling. -/
noncomputable abbrev oneU (X : Scheme.{0}) (U : X.Opens) : Γ(structureModule X, U) :=
  (1 : Γ(X, U))

theorem map_oneU (X : Scheme.{0}) {U V : X.Opens} (i : V ⟶ U) :
    (structureModule X).presheaf.map i.op (oneU X U) = oneU X V :=
  (X.presheaf.map i.op).hom.map_one

/-- `𝒪^∨ → 𝒪`, evaluation at `1`. -/
noncomputable abbrev ev1 (X : Scheme.{0}) : dualSheaf (structureModule X) ⟶ structureModule X :=
  dualEvalHom (structureModule X) (oneU X ⊤)

/-- The identity functional, a global section of `𝒪^∨`. -/
noncomputable def oneDual (X : Scheme.{0}) : Γ(dualSheaf (structureModule X), ⊤) := 𝟙 _

theorem ev1_oneDual (X : Scheme.{0}) :
    (ev1 X).app ⊤ (oneDual X) = (oneU X ⊤) := by
  have h : (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)) = 𝟙 ⊤ := rfl
  change ((oneDual X).app (op (Over.mk (𝟙 ⊤)))).hom
    ((structureModule X).presheaf.map (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op
      (oneU X ⊤)) = _
  rw [h, op_id, (structureModule X).presheaf.map_id]
  rfl

/-- `𝒪 → 𝒪^∨`, the identity functional; a section of `ev1`. -/
noncomputable def oneDualHom (X : Scheme.{0}) : structureModule X ⟶ dualSheaf (structureModule X) :=
  (dualSheaf (structureModule X)).unitHomEquiv.symm
    (Stacks.SheafOfModules.sectionsOfTop _ (oneDual X))

theorem oneDualHom_ev1 (X : Scheme.{0}) : oneDualHom X ≫ ev1 X = 𝟙 _ := by
  apply (structureModule X).unitHomEquiv.injective
  refine Scheme.Modules.sections_ext_of_eval_top ?_
  change (ev1 X).app ⊤ ((oneDualHom X).app ⊤ (oneU X ⊤)) =
    (oneU X ⊤)
  have h1 := Scheme.Modules.unitHomEquiv_symm_app_apply (dualSheaf (structureModule X))
    (Stacks.SheafOfModules.sectionsOfTop _ (oneDual X)) ⊤ 1
  erw [Stacks.SheafOfModules.sectionsOfTop_eval_top, one_smul] at h1
  have h : (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)) = 𝟙 ⊤ := rfl
  rw [h, op_id, (dualSheaf (structureModule X)).presheaf.map_id] at h1
  erw [h1]
  exact ev1_oneDual X

instance (X : Scheme.{0}) : Epi (ev1 X) := by
  haveI : IsSplitEpi (ev1 X) := IsSplitEpi.mk' ⟨oneDualHom X, oneDualHom_ev1 X⟩
  infer_instance

/-- **`dualMap σ` is multiplication by `t`**: `σ^∨ = ev₁ ≫ (t·) ≫ (L → L^∨∨)`. -/
theorem dualMap_sig (sL : L.sections) :
    dualMap (sig L (sL.eval (op ⊤))) =
      ev1 X ≫ L.unitHomEquiv.symm sL ≫ toDoubleDual L := by
  refine hom_ext_dualSheaf fun U l W y => ?_
  change dualPairing (structureModule X) l W ((sig L (sL.eval (op ⊤))).app W.left y) =
    evalAt L y (L.presheaf.map W.hom.op (((L.unitHomEquiv.symm sL).val.app (op U)).hom
      ((ev1 X).app U l)))
  have h1 := Scheme.Modules.unitHomEquiv_symm_app_apply L sL U ((ev1 X).app U l)
  erw [h1, Scheme.Modules.map_smul, evalAt_smul_right]
  have hr : L.presheaf.map W.hom.op (L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (sL.eval (op ⊤))) =
      L.presheaf.map (homOfLE (le_top : W.left ≤ ⊤)).op (sL.eval (op ⊤)) := by
    erw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  erw [hr]
  set r : Γ(X, W.left) := evalAt L y (L.presheaf.map (homOfLE (le_top : W.left ≤ ⊤)).op (sL.eval (op ⊤)))
  have hl : (ev1 X).app U l = evalAt (structureModule X) l (oneU X U) := by
    change evalAt (structureModule X) l ((structureModule X).presheaf.map
      (homOfLE (le_top : U ≤ ⊤)).op (oneU X ⊤)) = _
    rw [map_oneU]
  have hnat := dualPairing_naturality (structureModule X) l
    (Over.homMk W.hom (by simp) : W ⟶ Over.mk (𝟙 U)) (oneU X U)
  erw [map_oneU] at hnat
  have hlin : dualPairing (structureModule X) l W r =
      r * dualPairing (structureModule X) l W (oneU X W.left) := by
    have e : (r : Γ(structureModule X, W.left)) = r • oneU X W.left := (mul_one r).symm
    calc dualPairing (structureModule X) l W r
        = dualPairing (structureModule X) l W (r • oneU X W.left) :=
          congrArg (dualPairing (structureModule X) l W) e
      _ = r • dualPairing (structureModule X) l W (oneU X W.left) :=
          (l.app (op W)).hom.map_smul r _
      _ = r * dualPairing (structureModule X) l W (oneU X W.left) := rfl
  change dualPairing (structureModule X) l W r = _
  rw [hlin, hnat, hl]
  exact mul_comm _ _

theorem sig_comp_eq_zero [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (A' : (Stacks.RegularSectionSequence.zeroScheme X L t).subscheme.Modules)
    (g : structureModule X ⟶ (Scheme.Modules.pushforward
      (Stacks.RegularSectionSequence.zeroScheme X L t).subschemeι).obj A') :
    sig L t ≫ g = 0 := by
  let i := (Stacks.RegularSectionSequence.zeroScheme X L t).subschemeι
  have hT := (Stacks.ClosedImmersion.pushforward_essImage_iff i _).1
    ((Scheme.Modules.pushforward i).obj_mem_essImage A')
  refine Scheme.Modules.hom_ext _ _ fun U => ?_
  ext l
  change g.app U ((sig L t).app U l) = 0
  obtain ⟨y, hy⟩ := exists_idealSheafSection_evalAt L t U l
  have hi : (i.app U).hom ((sig L t).app U l) = 0 :=
    (Stacks.Divisors.subschemeι_app_eq_zero_iff_exists_idealSheafSection _ _).2 ⟨y, hy⟩
  let a : Γ(X, U) := (sig L t).app U l
  have e : (sig L t).app U l = a • (show Γ(structureModule X, U) from (1 : Γ(X, U))) :=
    (mul_one a).symm
  rw [e, Scheme.Modules.Hom.app_smul]
  exact hT U a hi _

theorem mono_sig [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (hreg : ∀ U : X.Opens, Function.Injective fun r : Γ(X, U) =>
      r • L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op t) : Mono (sig L t) := by
  refine ⟨fun {Z} f g hfg => Scheme.Modules.hom_ext _ _ fun U => ?_⟩
  ext z
  have h := congrArg (fun φ => (Scheme.Modules.Hom.app φ U) z) hfg
  change (sig L t).app U (f.app U z) = (sig L t).app U (g.app U z) at h
  refine sub_eq_zero.1 (eq_zero_of_evalAt_eq_zero L t hreg _ ?_)
  change (sig L t).app U (f.app U z - g.app U z) = 0
  rw [map_sub]
  exact sub_eq_zero.2 h

/-- **`coker(σ^∨) ≅ i_* i^* L`**: `σ^∨` is `t·` up to the isomorphisms `𝒪^∨ ↠ 𝒪` and `L ≅ L^∨∨`,
and `0 → 𝒪 →t L → i_* i^* L → 0` is exact (Stacks 0C6K). -/
theorem nonempty_cokernel_dualMap_sig_iso
    [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] (sL : L.sections)
    (hs : IsRegularSection X.sheaf.obj X.ringCatSheaf.property sL) :
    Nonempty (cokernel (dualMap (sig L (sL.eval (op ⊤)))) ≅
      (Scheme.Modules.pushforward
        (Stacks.RegularSectionSequence.zeroScheme X L (sL.eval (op ⊤))).subschemeι).obj
        ((Scheme.Modules.pullback
          (Stacks.RegularSectionSequence.zeroScheme X L (sL.eval (op ⊤))).subschemeι).obj L)) := by
  haveI : IsIso (toDoubleDual L) := isIso_toDoubleDual_of_isInvertible L
  haveI : Mono (L.unitHomEquiv.symm sL) := hs
  obtain ⟨w0, hS⟩ := Stacks.Tag0C6KSectionIdeal.shortExact_zeroScheme X L sL
  exact ⟨cokernelIsoOfEq (dualMap_sig L sL) ≪≫ cokernelEpiComp (ev1 X) _ ≪≫
    cokernelCompIsIso _ _ ≪≫ (cokernelIsCokernel _).coconePointUniqueUpToIso hS.gIsCokernel⟩

end Eval

section Stalk

variable {X : Scheme.{0}}

/-- `μ_k : M → ker ev`, the lift of `ρ` followed by the `k`-th coordinate inclusion. -/
noncomputable def muK {h : ℕ} {P M : X.Modules} (ev : trivialSheaf X h ⟶ P)
    (ρ : M ⟶ structureModule X) (hρ : ∀ g : structureModule X ⟶ P, ρ ≫ g = 0) (k : Fin h) :
    M ⟶ kernel ev :=
  kernel.lift ev (ρ ≫ freeι k) ((Category.assoc _ _ _).trans (hρ _))

theorem muK_ι {h : ℕ} {P M : X.Modules} (ev : trivialSheaf X h ⟶ P)
    (ρ : M ⟶ structureModule X) (hρ : ∀ g : structureModule X ⟶ P, ρ ≫ g = 0) (k : Fin h) :
    muK ev ρ hρ k ≫ kernel.ι ev = ρ ≫ freeι k :=
  kernel.lift_ι _ _ _

/-- The `k`-th coordinate on a stalk of `𝒪^h`. -/
noncomputable def coordK {h : ℕ} (x : X) (k : Fin h) :
    modStalk (trivialSheaf X h) x →ₗ[ringStalk X.sheaf x] ringStalk X.sheaf x :=
  (unitStalkEquiv X x).symm.toLinearMap ∘ₗ stalkHom (freeπ k) x

theorem stalk_decomp {h : ℕ} (x : X) (v : modStalk (trivialSheaf X h) x) :
    v = ∑ k, coordK x k v • stalkHom (freeι k) x (oneGerm X x) := by
  have hc : ∀ k, stalkHom (freeπ k) x v = coordK x k v • oneGerm X x := fun k =>
    ((unitStalkEquiv X x).apply_symm_apply _).symm
  calc v = stalkHom (𝟙 (trivialSheaf X h)) x v := (LinearMap.congr_fun (stalkHom_id _ x) v).symm
    _ = stalkHom (∑ k : Fin h, freeπ (X := X) k ≫ freeι k : trivialSheaf X h ⟶ trivialSheaf X h) x v :=
        congrArg (fun f => stalkHom f x v) (sum_freeπ_ιFree (X := X) (h := h)).symm
    _ = ∑ k : Fin h, stalkHom (freeπ (X := X) k ≫ freeι k) x v :=
        (LinearMap.congr_fun (stalkHom_sum _ _ x) v).trans (LinearMap.sum_apply _ _ _)
    _ = ∑ k, coordK x k v • stalkHom (freeι k) x (oneGerm X x) := Finset.sum_congr rfl fun k _ =>
        (LinearMap.congr_fun (stalkHom_comp _ _ x) v).trans
          ((congrArg (stalkHom (freeι k) x) (hc k)).trans (map_smul _ _ _))

/-- **`Σ_k w_k μ_k(y) = ρ(y) w`** on stalks, for `w ∈ (ker ev)_x` with coordinates `w_k`. -/
theorem sum_coordK_muK {h : ℕ} {P M : X.Modules} (ev : trivialSheaf X h ⟶ P)
    (ρ : M ⟶ structureModule X) (hρ : ∀ g : structureModule X ⟶ P, ρ ≫ g = 0) (x : X)
    (w : modStalk (kernel ev) x) (y : modStalk M x) :
    ∑ k, coordK x k (stalkHom (kernel.ι ev) x w) • stalkHom (muK ev ρ hρ k) x y =
      (unitStalkEquiv X x).symm (stalkHom ρ x y) • w := by
  apply injective_stalkHom (kernel.ι ev) (mono_kernel_ι' _) x
  set v := stalkHom (kernel.ι ev) x w
  set r := (unitStalkEquiv X x).symm (stalkHom ρ x y)
  have hrτ : stalkHom ρ x y = r • oneGerm X x := ((unitStalkEquiv X x).apply_symm_apply _).symm
  calc stalkHom (kernel.ι ev) x (∑ k, coordK x k v • stalkHom (muK ev ρ hρ k) x y)
      = ∑ k, stalkHom (kernel.ι ev) x (coordK x k v • stalkHom (muK ev ρ hρ k) x y) :=
        map_sum _ _ _
    _ = ∑ k, coordK x k v • (r • stalkHom (freeι k) x (oneGerm X x)) :=
        Finset.sum_congr rfl fun k _ => by
          rw [map_smul, ← stalkHom_comp_apply, muK_ι]
          erw [stalkHom_comp_apply ρ (freeι k) x y]
          rw [hrτ, map_smul]
    _ = r • ∑ k, coordK x k v • stalkHom (freeι k) x (oneGerm X x) := by
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _
    _ = r • v := by rw [← stalk_decomp x v]
    _ = stalkHom (kernel.ι ev) x (r • w) := (map_smul _ _ _).symm

/-- **If every `ψ ∘ μ_k` is a multiple of `ρ`, `ψ` extends to `𝒪^h`** (at a point where
`ρ` does not vanish): `r ψ(w) = ψ(Σ w_k μ_k(m₀)) = Σ w_k c_k(r)`, and `r ≠ 0` cancels. -/
theorem exists_transpose_eq [IsIntegral X] {h : ℕ} {P M : X.Modules}
    [M.IsFinitePresentation] (ev : trivialSheaf X h ⟶ P) [(kernel ev).IsFinitePresentation]
    [(structureModule X).IsFinitePresentation]
    (ρ : M ⟶ structureModule X) (hρ : ∀ g : structureModule X ⟶ P, ρ ≫ g = 0) (x : X)
    (m₀ : modStalk M x) (hm₀ : stalkHom ρ x m₀ ≠ 0)
    (ψ : Module.Dual (ringStalk X.sheaf x) (modStalk (kernel ev) x))
    (hk : ∀ k, ∃ c : modStalk (dualSheaf (structureModule X)) x,
      stalkHom (dualMap ρ) x c =
        stalkHom (dualMap (muK ev ρ hρ k)) x ((dualStalkEquiv (kernel ev) x).symm ψ)) :
    ∃ χ : Module.Dual (ringStalk X.sheaf x) (modStalk (trivialSheaf X h) x),
      ψ = Module.Dual.transpose (stalkHom (kernel.ι ev) x) χ := by
  choose c hc using hk
  let C : Fin h → Module.Dual (ringStalk X.sheaf x) (modStalk (structureModule X) x) :=
    fun k => dualStalkEquiv (structureModule X) x (c k)
  have hkey : ∀ k y, ψ (stalkHom (muK ev ρ hρ k) x y) = C k (stalkHom ρ x y) := by
    intro k y
    have h1 := dualStalkEquiv_stalkHom_dualMap ρ x (c k) y
    have h2 := dualStalkEquiv_stalkHom_dualMap (muK ev ρ hρ k) x
      ((dualStalkEquiv (kernel ev) x).symm ψ) y
    rw [hc k, h2] at h1
    erw [LinearEquiv.apply_symm_apply] at h1
    exact h1
  set r := (unitStalkEquiv X x).symm (stalkHom ρ x m₀)
  have hrτ : stalkHom ρ x m₀ = r • oneGerm X x := ((unitStalkEquiv X x).apply_symm_apply _).symm
  have hr : r ≠ 0 := fun h0 => hm₀ (by rw [hrτ, h0, zero_smul])
  refine ⟨∑ k, C k (oneGerm X x) • coordK x k, LinearMap.ext fun w => ?_⟩
  set v := stalkHom (kernel.ι ev) x w
  have hsum := sum_coordK_muK ev ρ hρ x w m₀
  have e1 : r * ψ w = ∑ k, coordK x k v * (r * C k (oneGerm X x)) := by
    rw [← smul_eq_mul]
    erw [← map_smul, ← hsum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    erw [map_smul, hkey, hrτ, map_smul]
    rfl
  change ψ w = (∑ k, C k (oneGerm X x) • coordK x k) v
  rw [LinearMap.sum_apply]
  let r' : X.presheaf.stalk x := r
  apply mul_left_cancel₀ (show r' ≠ 0 from hr)
  change r * ψ w = r * ∑ k, (C k (oneGerm X x) • coordK x k) v
  rw [e1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [LinearMap.smul_apply, smul_eq_mul]
  ring

/-- **`Σ_k w_k (ψ ∘ μ_k)` is a multiple of `ρ`**: it is `ψ(w) ρ`. -/
theorem exists_dualMap_eq_sum {h : ℕ} {P M : X.Modules}
    [M.IsFinitePresentation] (ev : trivialSheaf X h ⟶ P) [(kernel ev).IsFinitePresentation]
    [(structureModule X).IsFinitePresentation]
    (ρ : M ⟶ structureModule X) (hρ : ∀ g : structureModule X ⟶ P, ρ ≫ g = 0) (x : X)
    (w : modStalk (kernel ev) x) (ψ : modStalk (dualSheaf (kernel ev)) x) :
    ∃ c : modStalk (dualSheaf (structureModule X)) x, stalkHom (dualMap ρ) x c =
      ∑ k, coordK x k (stalkHom (kernel.ι ev) x w) • stalkHom (dualMap (muK ev ρ hρ k)) x ψ := by
  let ψ' : Module.Dual (ringStalk X.sheaf x) (modStalk (kernel ev) x) :=
    dualStalkEquiv (kernel ev) x ψ
  let c0 : modStalk (dualSheaf (structureModule X)) x := (dualStalkEquiv (structureModule X) x).symm
    (ψ' w • (unitStalkEquiv X x).symm.toLinearMap)
  refine ⟨c0, ?_⟩
  apply (dualStalkEquiv M x).injective
  refine LinearMap.ext fun y => ?_
  have hL : (dualStalkEquiv M x (stalkHom (dualMap ρ) x c0)) y =
      ψ' w * (unitStalkEquiv X x).symm (stalkHom ρ x y) := by
    erw [dualStalkEquiv_stalkHom_dualMap ρ x _ y, LinearEquiv.apply_symm_apply]
    rfl
  have hR : (dualStalkEquiv M x (∑ k, coordK x k (stalkHom (kernel.ι ev) x w) •
      stalkHom (dualMap (muK ev ρ hρ k)) x ψ)) y =
      ∑ k, coordK x k (stalkHom (kernel.ι ev) x w) * ψ' (stalkHom (muK ev ρ hρ k) x y) := by
    erw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine (LinearMap.congr_fun ((dualStalkEquiv M x).map_smul _ _) y).trans ?_
    exact congrArg (_ * ·) (dualStalkEquiv_stalkHom_dualMap _ x ψ y)
  have hsum := congrArg ψ' (sum_coordK_muK ev ρ hρ x w y)
  simp only [map_smul, smul_eq_mul] at hsum
  erw [hL, hR]
  calc ψ' w * (unitStalkEquiv X x).symm (stalkHom ρ x y)
      = (unitStalkEquiv X x).symm (stalkHom ρ x y) * ψ' w := mul_comm _ _
    _ = ψ' (∑ k, coordK x k (stalkHom (kernel.ι ev) x w) • stalkHom (muK ev ρ hρ k) x y) :=
        hsum.symm
    _ = ∑ k, ψ' (coordK x k (stalkHom (kernel.ι ev) x w) • stalkHom (muK ev ρ hρ k) x y) :=
        map_sum ψ' _ _
    _ = _ := Finset.sum_congr rfl fun k _ => ψ'.map_smul _ _

end Stalk

section Main

open Stacks.Zeta

/-- **The missing lemma, general form.** A family `φ_k : N → M` of maps from an invertible
module on a closed subscheme `i : C → Y` satisfies the relations of `g : F → 𝒪_Y^h`
(`g ≫ twistFamilyMap i φ = 0`) as soon as it does on stalks, read through an epimorphism
`π : E ↠ i_* N`: `Σ_k g(v)_k · (π ≫ i_*φ_k)(ψ) = 0` for all `v ∈ F_y`, `ψ ∈ E_y`. -/
def StalkTwistRelation : Prop :=
  ∀ {Y C : Scheme.{0}} (i : C ⟶ Y) [IsClosedImmersion i] (N M : C.Modules)
    [SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 N] {h : ℕ} (φ : Fin h → (N ⟶ M))
    (F E : Y.Modules) (g : F ⟶ trivialSheaf Y h) (π : E ⟶ (Scheme.Modules.pushforward i).obj N),
    Epi π →
    (∀ (y : Y) (v : modStalk F y) (ψ : modStalk E y),
      ∑ k, coordK y k (stalkHom g y v) •
        stalkHom (π ≫ (Scheme.Modules.pushforward i).map (φ k)) y ψ = 0) →
    g ≫ twistFamilyMap i φ = 0

/-- **`TwistFamily` from the stalkwise relation lemma.** `φ_k` is `σ^∨`-cokernel of
`(μ_k)^∨ : E → L^∨∨`, `μ_k = (σ ≫ e_k)` lifted to `E^∨` (`σ : L^∨ → 𝒪` evaluation at `t`):
it kills `ι`, so it factors through `coker ι ≅ i_* N`, and `coker σ^∨ ≅ i_* i^* L`. One of
them is nonzero: otherwise every functional on `E^∨_x` extends to `𝒪^h_x`
(`exists_transpose_eq`) and `coker ι` would vanish at a point of `C`. The relation holds on
stalks (`exists_dualMap_eq_sum`). -/
theorem twistFamily_of_stalkTwistRelation (X : Over (Spec (.of ℂ))) [GrpObj X]
    [IsAbelianVariety ℂ X] (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (H : StalkTwistRelation) : TwistFamily X L := by
  intro t _ _ _ _ D K s hKc hD hLM N _ hN
  obtain ⟨eN⟩ := hN
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have ht := ne_zero_of_isCurve X L hdim t
  have hepi : Epi (evalMap (pushedLineBundle L t D) s) := hLM.1
  obtain ⟨sL, hsL⟩ : ∃ sL : L.sections, sL.eval (op ⊤) = t :=
    ⟨_, Stacks.SheafOfModules.sectionsOfTop_eval_top L t⟩
  subst hsL
  have hreg := isRegularSection_of_eval_top_ne_zero L sL ht
  have hLag : AlgebraicGeometry.SheafOfModules.IsInvertible X.left.presheaf
      X.left.ringCatSheaf.2 L := inferInstance
  have hLst : Stacks.SheafOfModules.IsInvertible X.left.sheaf.obj
      X.left.ringCatSheaf.property L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).2 hLag
  let i := curveι L (sL.eval (op ⊤))
  let ev : trivialSheaf X.left (h0 (curveOf X L (sL.eval (op ⊤))) D) ⟶
      pushedLineBundle L (sL.eval (op ⊤)) D := evalMap _ s
  let σ := sig L (sL.eval (op ⊤))
  have hρ : ∀ g : structureModule X.left ⟶ pushedLineBundle L (sL.eval (op ⊤)) D, σ ≫ g = 0 :=
    fun g => sig_comp_eq_zero L _ _ g
  -- finiteness
  have hLc : L.IsCoherent := Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible X.left L
  have : L.IsFinitePresentation := _root_.isFinitePresentation_of_isCoherent L
  have hMc : (dualSheaf L).IsCoherent :=
    @Stacks.AlgebraicGeometry.ReflexiveEquivalence.isCoherent_dualSheaf _ _ _ hLc
  have : (dualSheaf L).IsFinitePresentation := _root_.isFinitePresentation_of_isCoherent _
  have hUc : (structureModule X.left).IsCoherent :=
    Stacks.AlgebraicGeometry.CoherentOfFiniteType.isCoherent_unit
  have : (structureModule X.left).IsFinitePresentation := _root_.isFinitePresentation_of_isCoherent _
  have hAc := pushedCoherent X L (sL.eval (op ⊤)) D
  have hTc := trivialSheaf_isCoherent X.left (h0 (curveOf X L (sL.eval (op ⊤))) D)
  have : (trivialSheaf X.left (h0 (curveOf X L (sL.eval (op ⊤))) D)).IsFinitePresentation :=
    _root_.isFinitePresentation_of_isCoherent _
  have hKc' : (kernel ev).IsCoherent := @SheafOfModules.kernel_isCoherent _ _ _ _ _ hTc hAc ev
  have : (kernel ev).IsFinitePresentation := _root_.isFinitePresentation_of_isCoherent _
  -- the maps
  let μ : Fin _ → (dualSheaf L ⟶ kernel ev) := fun k => muK ev σ hρ k
  obtain ⟨eP⟩ := nonempty_cokernel_dualMap_sig_iso L sL hreg
  let πP := cokernel.π (dualMap σ)
  let φt : Fin (h0 (curveOf X L (sL.eval (op ⊤))) D) → (lmE _ s ⟶ cokernel (dualMap σ)) :=
    fun k => dualMap (μ k) ≫ πP
  have hkill : ∀ k, lmIota _ s ≫ φt k = 0 := by
    intro k
    have h1 : dualMap (kernel.ι ev) ≫ φt k = 0 := by
      change dualMap (kernel.ι ev) ≫ dualMap (μ k) ≫ πP = 0
      rw [← Category.assoc, ← dualMap_comp, muK_ι]
      erw [dualMap_comp σ (freeι k)]
      rw [Category.assoc, cokernel.condition, comp_zero]
    exact (Category.assoc (dualSheafFreeIso X.left (Fin _)).inv (dualMap (kernel.ι ev))
      (φt k)).trans ((congrArg _ h1).trans comp_zero)
  let φbar : Fin (h0 (curveOf X L (sL.eval (op ⊤))) D) → (cokernel (lmIota _ s) ⟶ cokernel (dualMap σ)) :=
    fun k => cokernel.desc (lmIota _ s) (φt k) (hkill k)
  let ψk := fun k => eN.hom ≫ φbar k ≫ eP.hom
  let φ := fun k => (Stacks.ClosedImmersion.fullyFaithfulPushforward i).preimage (ψk k)
  have hφ : ∀ k, (Scheme.Modules.pushforward i).map (φ k) = ψk k := fun k =>
    (Stacks.ClosedImmersion.fullyFaithfulPushforward i).map_preimage _
  refine ⟨φ, ?_, ?_⟩
  · by_contra hall
    simp only [not_exists, not_not] at hall
    have hφt0 : ∀ k, φt k = 0 := by
      intro k
      have h1 : ψk k = 0 := by rw [← hφ, hall k, Functor.map_zero]
      have h2 : φbar k = 0 := by
        have h3 := congrArg (fun f => eN.inv ≫ f ≫ eP.inv) h1
        simpa [ψk] using h3
      have h4 : cokernel.π (lmIota _ s) ≫ φbar k = φt k := cokernel.π_desc _ _ _
      rw [← h4, h2, comp_zero]
    obtain ⟨z⟩ : Nonempty (Stacks.RegularSectionSequence.zeroScheme X.left L
      (sL.eval (op ⊤))).subscheme := inferInstance
    let x := curveι L (sL.eval (op ⊤)) z
    obtain ⟨wQ⟩ := nonempty_stalk_cokernel_lmIota L _ ht D s hepi z
    have hσm : Mono σ := mono_sig L _ (injective_smul_res_of_isRegularSection L sL hreg)
    obtain ⟨eL⟩ := Stacks.InvertibleStalk.nonempty_linearEquiv_stalk L x
    let m₀ : modStalk (dualSheaf L) x := (dualStalkEquiv L x).symm eL.toLinearMap
    have hm₀ : m₀ ≠ 0 := by
      intro h0
      have h1 : (eL.toLinearMap : Module.Dual _ _) = 0 := by
        rw [← LinearEquiv.apply_symm_apply (dualStalkEquiv L x) eL.toLinearMap]
        change dualStalkEquiv L x m₀ = 0
        rw [h0]
        exact map_zero _
      have h2 := LinearMap.congr_fun h1 (eL.symm 1)
      simp at h2
    have hσ0 : stalkHom σ x m₀ ≠ 0 := fun h0 =>
      hm₀ (injective_stalkHom σ hσm x (h0.trans (map_zero _).symm))
    have hzero : ∀ ψ' : Module.Dual (ringStalk X.left.sheaf x) (modStalk (kernel ev) x),
        stalkHom (cokernel.π (lmIota _ s)) x ((dualStalkEquiv (kernel ev) x).symm ψ') = 0 := by
      intro ψ'
      obtain ⟨χ, hχ⟩ := exists_transpose_eq ev σ hρ x m₀ hσ0 ψ' (fun k => by
        have h0 : stalkHom πP x (stalkHom (dualMap (μ k)) x
            ((dualStalkEquiv (kernel ev) x).symm ψ')) = 0 := by
          erw [← stalkHom_comp_apply (dualMap (μ k)) πP x]
          change stalkHom (φt k) x _ = 0
          rw [hφt0 k]
          exact stalkHom_eq_zero x _
        exact exists_stalkHom_eq_of_exact (dualMap σ) πP (cokernel.condition _)
          (ShortComplex.exact_cokernel _) x _ h0)
      rw [hχ]
      erw [← dualStalkEquiv_stalkHom_dualMap_symm (kernel.ι ev) x χ]
      erw [← stalkHom_comp_apply (dualMap (kernel.ι ev)) (cokernel.π (lmIota _ s)) x]
      rw [show dualMap (kernel.ι ev) ≫ cokernel.π (lmIota _ s) = 0 from
        dualMap_comp_cokernel_π _ s]
      exact stalkHom_eq_zero x _
    have hQ0 : ∀ q : modStalk (cokernel (lmIota _ s)) x, q = 0 := by
      intro q
      obtain ⟨e, rfl⟩ := surjective_stalkHom (cokernel.π (lmIota _ s)) (epi_cokernel_π' _) x q
      rw [← (dualStalkEquiv (kernel ev) x).symm_apply_apply e]
      exact hzero _
    have h1 : (1 : X.left.presheaf.stalk x ⧸
        RingHom.ker ((curveι L (sL.eval (op ⊤))).stalkMap z).hom) = 0 := by
      rw [← wQ.apply_symm_apply 1, hQ0 (wQ.symm 1)]
      exact map_zero _
    rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker,
      map_one] at h1
    exact one_ne_zero h1
  · have hπ : ∀ k, (cokernel.π (lmIota _ s) ≫ eN.inv) ≫ (Scheme.Modules.pushforward i).map (φ k)
        = dualMap (μ k) ≫ (πP ≫ eP.hom) := by
      intro k
      rw [hφ k]
      change (cokernel.π (lmIota _ s) ≫ eN.inv) ≫ eN.hom ≫ φbar k ≫ eP.hom = _
      rw [Category.assoc, Iso.inv_hom_id_assoc, cokernel.π_desc_assoc]
      exact Category.assoc _ _ _
    refine H i N _ φ _ _ (kernel.ι ev) (cokernel.π (lmIota _ s) ≫ eN.inv) inferInstance ?_
    intro y v ψ
    obtain ⟨c, hc⟩ := exists_dualMap_eq_sum ev σ hρ y v ψ
    let q := πP ≫ eP.hom
    calc ∑ k, coordK y k (stalkHom (kernel.ι ev) y v) •
          stalkHom ((cokernel.π (lmIota _ s) ≫ eN.inv) ≫
            (Scheme.Modules.pushforward i).map (φ k)) y ψ
        = ∑ k, coordK y k (stalkHom (kernel.ι ev) y v) •
            stalkHom q y (stalkHom (dualMap (μ k)) y ψ) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hπ k]
          erw [stalkHom_comp_apply (dualMap (μ k)) q y ψ]
      _ = stalkHom q y (∑ k, coordK y k (stalkHom (kernel.ι ev) y v) •
            stalkHom (dualMap (μ k)) y ψ) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_smul]
      _ = stalkHom q y (stalkHom (dualMap σ) y c) := by rw [← hc]
      _ = 0 := by
          erw [← stalkHom_comp_apply (dualMap σ) q y c]
          rw [show dualMap σ ≫ q = 0 by
            change dualMap σ ≫ πP ≫ eP.hom = 0
            rw [cokernel.condition_assoc, zero_comp]]
          exact stalkHom_eq_zero y _

end Main

end TwistFam
end CanSeq
end AbelianPetri
