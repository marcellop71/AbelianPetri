/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.ChiEndProof

/-!
# The cokernel of `𝒪^h → E_{C,A}` lives on the curve

`t` kills `coker ι` (`cokernel_lmIota_mem_essImage`), so `coker ι ≅ i_* N` for some `N` on `C`.
Stalkwise: `ι` has a lift `Λ` with `ι ∘ Λ = r · id` at every point, `r` the germ of `t` times a
generator of `L⁻¹` (`exists_stalkLift`), and every function vanishing on `C` is in the image of
`t : L⁻¹ → 𝒪` (`exists_mulSection_ideal`); a sheaf killed stalkwise by the ideal of a closed
subscheme is a direct image (`essImage_of_germ`, with Stacks 08KS). What is left of
`CokernelOnCurve` is that this `N` is invertible of class `[L|_C] - [A]` (`CokernelClass`).
`SurfaceBackground53`, `mainTheorem_of_53`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

set_option synthInstance.maxHeartbeats 200000

/-- The tensor product sheaf as a monoidal structure (as in `CanonicalMapProof.lean`). -/
noncomputable local instance cokImModulesMonoidal (X : Scheme.{0}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

namespace AbelianPetri
namespace CanSeq

open Stacks.AlgebraicGeometry.ReflexiveModules Stacks.SheafOfModules.SheafHomStalk

section EssImage

/-- **A module whose stalks are killed by the germs of the ideal of a closed subscheme is a direct
image** ([Stacks, Tag 08KS] read on stalks): if every function `a` on `U` vanishing on `Z` has
germs acting by `0` on the stalks of `Q`, then `Q ≅ i_* N` for some `N`. -/
theorem essImage_of_germ {X Z : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i] (Q : X.Modules)
    (h : ∀ (U : X.Opens) (a : Γ(X, U)), (i.app U).hom a = 0 →
      ∀ (x : X) (hx : x ∈ U) (q : modStalk Q x), ringGermAt X U x hx a • q = 0) :
    (Scheme.Modules.pushforward i).essImage Q := by
  refine (Stacks.ClosedImmersion.pushforward_essImage_iff i Q).2 fun U a ha m => ?_
  refine TopCat.Presheaf.section_ext ((SheafOfModules.toSheaf _).obj Q) U _ 0 fun y hy => ?_
  calc TopCat.Presheaf.germ (C := Ab.{0}) (commVal Q).presheaf U y hy (a • m)
      = germAt Q U y hy (a • m) := rfl
    _ = ringGermAt X U y hy a • germAt Q U y hy m := germAt_smul (Rc := X.sheaf) Q hy a m
    _ = 0 := h U a ha y hy _
    _ = TopCat.Presheaf.germ (C := Ab.{0}) (commVal Q).presheaf U y hy 0 :=
        (germAt_zero (Rc := X.sheaf) Q hy).symm

end EssImage


section StalkLift

variable {X : Scheme.{0}}

/-- **A uniform section of `r · (-)` through `ker ev`**: with `r` the germ of `ρ(m₀)`, there is an
`𝒪_{X,x}`-linear `Λ : (𝒪_X^h)_x → (ker ev)_x` with `ι ∘ Λ = r · id`. -/
theorem exists_stalkLift {h : ℕ} {P M : X.Modules} (ev : trivialSheaf X h ⟶ P)
    (ρ : M ⟶ SheafOfModules.unit X.ringCatSheaf)
    (hρ : ∀ g : SheafOfModules.unit X.ringCatSheaf ⟶ P, ρ ≫ g = 0) (x : X)
    (m₀ : modStalk M x) :
    ∃ Λ : modStalk (trivialSheaf X h) x →ₗ[ringStalk X.sheaf x] modStalk (kernel ev) x,
      ∀ v, stalkHom (kernel.ι ev) x (Λ v) = (unitStalkEquiv X x).symm (stalkHom ρ x m₀) • v := by
  let τ := stalkHom ρ x m₀
  let r : ringStalk X.sheaf x := (unitStalkEquiv X x).symm τ
  have hrτ : τ = r • oneGerm X x := ((unitStalkEquiv X x).apply_symm_apply τ).symm
  let μ : Fin h → (M ⟶ kernel ev) := fun k =>
    kernel.lift ev (ρ ≫ freeι k) ((Category.assoc _ _ _).trans (hρ _))
  let e : Fin h → modStalk (trivialSheaf X h) x := fun k =>
    stalkHom (freeι k) x (oneGerm X x)
  have hμ : ∀ k, stalkHom (kernel.ι ev) x (stalkHom (μ k) x m₀) = r • e k := by
    intro k
    have e1 : μ k ≫ kernel.ι ev = ρ ≫ freeι k := kernel.lift_ι _ _ _
    calc stalkHom (kernel.ι ev) x (stalkHom (μ k) x m₀)
        = stalkHom (μ k ≫ kernel.ι ev) x m₀ :=
          (LinearMap.congr_fun (stalkHom_comp (μ k) (kernel.ι ev) x) m₀).symm
      _ = stalkHom (ρ ≫ freeι k) x m₀ := congrArg (fun f => stalkHom f x m₀) e1
      _ = stalkHom (freeι k) x τ :=
          LinearMap.congr_fun (stalkHom_comp ρ (freeι k) x) m₀
      _ = stalkHom (freeι k) x (r • oneGerm X x) := congrArg _ hrτ
      _ = r • e k := map_smul _ _ _
  let c : Fin h → (modStalk (trivialSheaf X h) x →ₗ[ringStalk X.sheaf x] ringStalk X.sheaf x) :=
    fun k => (unitStalkEquiv X x).symm.toLinearMap ∘ₗ stalkHom (freeπ k) x
  have hc : ∀ k v, stalkHom (freeπ k) x v = c k v • oneGerm X x := fun k v =>
    ((unitStalkEquiv X x).apply_symm_apply _).symm
  have hv : ∀ v, v = ∑ k, c k v • e k := by
    intro v
    calc v = stalkHom (𝟙 (trivialSheaf X h)) x v := (LinearMap.congr_fun (stalkHom_id _ x) v).symm
      _ = stalkHom (∑ k : Fin h, freeπ (X := X) k ≫ freeι k : trivialSheaf X h ⟶ trivialSheaf X h) x v :=
          congrArg (fun f => stalkHom f x v) (sum_freeπ_ιFree (X := X) (h := h)).symm
      _ = ∑ k : Fin h, stalkHom (freeπ (X := X) k ≫ freeι k) x v :=
          (LinearMap.congr_fun (stalkHom_sum _ _ x) v).trans (LinearMap.sum_apply _ _ _)
      _ = ∑ k, c k v • e k := Finset.sum_congr rfl fun k _ =>
          (LinearMap.congr_fun (stalkHom_comp _ _ x) v).trans
            ((congrArg (stalkHom (freeι k) x) (hc k v)).trans (map_smul _ _ _))
  refine ⟨∑ k, (c k).smulRight (stalkHom (μ k) x m₀), fun v => ?_⟩
  calc stalkHom (kernel.ι ev) x ((∑ k, (c k).smulRight (stalkHom (μ k) x m₀)) v)
      = stalkHom (kernel.ι ev) x (∑ k, c k v • stalkHom (μ k) x m₀) := by
        rw [LinearMap.sum_apply]; rfl
    _ = ∑ k, stalkHom (kernel.ι ev) x (c k v • stalkHom (μ k) x m₀) := map_sum _ _ _
    _ = ∑ k, c k v • (r • e k) := Finset.sum_congr rfl fun k _ =>
        (map_smul _ _ _).trans (congrArg _ (hμ k))
    _ = r • ∑ k, c k v • e k := by
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _
    _ = r • v := congrArg _ (hv v).symm

/-- **Multiples of `r` extend**: if `ι ∘ Λ = r · id` at `x` for a monomorphism `j : F → V`, then
for every functional `e` on `F_x` and every `b`, `(b r) e` is the restriction of a functional on
`V_x`, i.e. lies in the image of the stalk of `dualMap j`. -/
theorem smul_mem_range_dualMap [IsIntegral X] {F V : X.Modules} [F.IsFinitePresentation]
    [V.IsFinitePresentation] (j : F ⟶ V) (hj : Mono j) (x : X) (r : ringStalk X.sheaf x)
    (Λ : modStalk V x →ₗ[ringStalk X.sheaf x] modStalk F x)
    (hΛ : ∀ v, stalkHom j x (Λ v) = r • v) (b : ringStalk X.sheaf x)
    (e : modStalk (dualSheaf F) x) :
    ∃ y : modStalk (dualSheaf V) x, stalkHom (dualMap j) x y = (b * r) • e := by
  let φ := dualStalkEquiv F x e
  have hΛj : ∀ m, Λ (stalkHom j x m) = r • m := fun m =>
    injective_stalkHom j hj x ((hΛ _).trans (map_smul (stalkHom j x) r m).symm)
  let b' : X.presheaf.stalk x := b
  let r' : X.presheaf.stalk x := r
  let ψ : Module.Dual (X.presheaf.stalk x) (V.presheaf.stalk x) :=
    { toFun := fun v => b' * φ (Λ v)
      map_add' := fun v w =>
        (congrArg (b' * ·) ((congrArg φ (Λ.map_add v w)).trans (φ.map_add _ _))).trans
          (mul_add _ _ _)
      map_smul' := fun c v => by
        have h1 : φ (Λ (c • v)) = c * φ (Λ v) := (congrArg φ (Λ.map_smul c v)).trans
          (φ.map_smul c (Λ v))
        change b' * φ (Λ (c • v)) = c * (b' * φ (Λ v))
        rw [h1]; ring }
  refine ⟨(dualStalkEquiv V x).symm ψ, ?_⟩
  apply (dualStalkEquiv F x).injective
  refine LinearMap.ext fun m => ?_
  refine (dualStalkEquiv_stalkHom_dualMap j x _ m).trans ?_
  refine Eq.trans ?_ (LinearMap.congr_fun ((dualStalkEquiv F x).map_smul (b * r) e) m).symm
  rw [LinearEquiv.apply_symm_apply]
  change b' * φ (Λ (stalkHom j x m)) = (b' * r') * φ m
  have h2 : φ (Λ (stalkHom j x m)) = r' * φ m :=
    (congrArg φ (hΛj m)).trans (φ.map_smul r' m)
  rw [h2, mul_assoc]

end StalkLift


section Ideal

theorem exact_comp_iso {C : Type*} [Category C] [Abelian C] {A B B' D : C} (f : A ⟶ B)
    (g : B ⟶ D) (w : f ≫ g = 0) (hex : (ShortComplex.mk f g w).Exact) (α : B ≅ B') :
    ∃ w' : (f ≫ α.hom) ≫ (α.inv ≫ g) = 0, (ShortComplex.mk (f ≫ α.hom) (α.inv ≫ g) w').Exact := by
  have w' : (f ≫ α.hom) ≫ (α.inv ≫ g) = 0 := by simp [w]
  refine ⟨w', ?_⟩
  let φ : ShortComplex.mk f g w ≅ ShortComplex.mk (f ≫ α.hom) (α.inv ≫ g) w' :=
    ShortComplex.isoMk (Iso.refl _) α (Iso.refl _) (by simp) (by simp)
  exact (ShortComplex.exact_iff_of_iso φ).1 hex

/-- **Multiplication by `t`, with the ideal it generates**: `ρ : L^{-1} → 𝒪_X` is mono, kills every
`𝒪_X → i_* A'`, its source has stalks generated by one element, and the germ of every function
vanishing on `C = Z(t)` lies in the image of the stalk of `ρ`. -/
theorem exists_mulSection_ideal (X : Over (Spec (.of ℂ))) [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] (t : Γ(L, ⊤)) (ht : t ≠ 0) :
    ∃ (M : X.left.Modules) (ρ : M ⟶ SheafOfModules.unit X.left.ringCatSheaf), Mono ρ ∧
      (∀ (A' : (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules)
        (g : SheafOfModules.unit X.left.ringCatSheaf ⟶ (Scheme.Modules.pushforward
          (Stacks.RegularSectionSequence.zeroScheme X.left L t).subschemeι).obj A'),
        ρ ≫ g = 0) ∧
      (∀ x : X.left, ∃ m₀ : modStalk M x, ∀ m : modStalk M x,
        ∃ c : ringStalk X.left.sheaf x, m = c • m₀) ∧
      ∀ (U : X.left.Opens) (a : Γ(X.left, U)),
        ((Stacks.RegularSectionSequence.zeroScheme X.left L t).subschemeι.app U).hom a = 0 →
        ∀ (x : X.left) (hx : x ∈ U), ∃ m : modStalk M x,
          stalkHom ρ x m = germAt (unitModule X.left) U x hx a := by
  obtain ⟨s, rfl⟩ : ∃ s : L.sections, s.eval (Opposite.op ⊤) = t :=
    ⟨_, Stacks.SheafOfModules.sectionsOfTop_eval_top L t⟩
  have hs := AlgebraicGeometry.isRegularSection_of_eval_top_ne_zero L s ht
  have hLag : AlgebraicGeometry.SheafOfModules.IsInvertible X.left.presheaf
      X.left.ringCatSheaf.2 L := inferInstance
  have hLst : Stacks.SheafOfModules.IsInvertible X.left.sheaf.obj
      X.left.ringCatSheaf.property L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).2 hLag
  have hIag : AlgebraicGeometry.SheafOfModules.IsInvertible X.left.presheaf
      X.left.ringCatSheaf.2 (invL X L) := inferInstance
  have hIst : Stacks.SheafOfModules.IsInvertible X.left.sheaf.obj
      X.left.ringCatSheaf.property (invL X L) :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 hIag
  obtain ⟨w0, hS⟩ := AlgebraicGeometry.shortExact_zeroScheme_twist_of_isRegularSection
    X.left L s hs (invL X L)
  obtain ⟨w1, hex⟩ := exact_comp_iso _ _ w0 hS.exact (invLTensorIso X L)
  refine ⟨invL X L, mulSection L s (invL X L) (invLTensorIso X L), ?_, ?_, ?_, ?_⟩
  · exact mono_comp' _ _ hS.mono_f (mono_iso_hom _)
  · intro A' g
    exact mulSection_comp_eq_zero L s hs (invL X L) (invLTensorIso X L) A' g
  · intro x
    obtain ⟨e⟩ := Stacks.InvertibleStalk.nonempty_linearEquiv_stalk (invL X L) x
    refine ⟨e.symm 1, fun m => ⟨e m, e.injective ?_⟩⟩
    have h1 := e.map_smul (e m) (e.symm 1)
    rw [LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one] at h1
    exact h1.symm
  · intro U a ha x hx
    let i := (Stacks.RegularSectionSequence.zeroScheme X.left L
      (s.eval (Opposite.op ⊤))).subschemeι
    refine exists_stalkHom_eq_of_exact _ _ w1 hex x _ ?_
    let g' : SheafOfModules.unit X.left.ringCatSheaf ⟶ _ :=
      (invLTensorIso X L).inv ≫ (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app _
    let a' : Γ(SheafOfModules.unit X.left.ringCatSheaf, U) := a
    refine (stalkHom_germAt g' x U hx a').trans ?_
    have hT := (Stacks.ClosedImmersion.pushforward_essImage_iff i _).1
      ((Scheme.Modules.pushforward i).obj_mem_essImage ((Scheme.Modules.pullback i).obj
        (MonoidalCategoryStruct.tensorObj (invL X L) L))) U a ha
    have h2 : (ConcreteCategory.hom (Scheme.Modules.Hom.app g' U)) a' = 0 := by
      have h3 := Scheme.Modules.Hom.app_smul
        ((invLTensorIso X L).inv ≫ (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app _)
        a (1 : Γ(X.left, U))
      have e : a' = a • (1 : Γ(X.left, U)) := (mul_one a).symm
      exact (congrArg (ConcreteCategory.hom (Scheme.Modules.Hom.app g' U)) e).trans
        (h3.trans (hT _))
    exact (congrArg (germAt _ U x hx) h2).trans (germAt_zero (Rc := X.left.sheaf) _ hx)

end Ideal


section CokernelImage

theorem mono_kernel_ι' {C : Type*} [Category C] [HasZeroMorphisms C] {A B : C} (f : A ⟶ B)
    [HasKernel f] : Mono (kernel.ι f) := inferInstance

theorem epi_cokernel_π' {C : Type*} [Category C] [HasZeroMorphisms C] {A B : C} (f : A ⟶ B)
    [HasCokernel f] : Epi (cokernel.π f) := inferInstance

theorem dualMap_comp_cokernel_π {X : Over (Spec (.of ℂ))} (M : X.left.Modules) {h : ℕ}
    (s : Fin h → M.sections) :
    dualMap (kernel.ι (evalMap M s)) ≫ cokernel.π (lmIota M s) = 0 := by
  have e : dualMap (kernel.ι (evalMap M s)) =
      (dualSheafFreeIso X.left (Fin h)).hom ≫ lmIota M s :=
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ dualMap (kernel.ι (evalMap M s)))
      (Iso.hom_inv_id _)).trans (Category.id_comp _))).symm
  exact (congrArg (· ≫ cokernel.π (lmIota M s)) e).trans ((Category.assoc _ _ _).trans
    ((congrArg ((dualSheafFreeIso X.left (Fin h)).hom ≫ ·) (cokernel.condition _)).trans
      comp_zero))

/-- **(a), first half: the cokernel of `ι` is a direct image from `C`**: every function vanishing
on `C` kills it ([Stacks, Tag 08KS], checked on stalks: at `x`, such a function is `b r` with `r`
the local equation, and `(b r) φ` extends from `(E^∨)_x` to `(𝒪_X^h)_x` through
`v ↦ b φ(Λ v)`). -/
theorem cokernel_lmIota_mem_essImage {X : Over (Spec (.of ℂ))} [IsIntegral X.left]
    [IsLocallyNoetherian X.left] (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
    (t : Γ(L, ⊤)) (ht : t ≠ 0)
    [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : Stacks.Zeta.ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme
      →₀ ℤ) {h : ℕ} (s : Fin h → (pushedLineBundle L t D).sections) :
    (Scheme.Modules.pushforward (curveι L t)).essImage (cokernel (lmIota _ s)) := by
  obtain ⟨M, ρ, -, hρ, hgen, hideal⟩ := exists_mulSection_ideal X L t ht
  have hMc := pushedCoherent X L t D
  have hT := trivialSheaf_isCoherent X.left h
  have hKc : (lmDual _ s).IsCoherent :=
    @SheafOfModules.kernel_isCoherent _ _ _ _ _ hT hMc (evalMap _ s)
  have : (kernel (evalMap (pushedLineBundle L t D) s)).IsFinitePresentation :=
    _root_.isFinitePresentation_of_isCoherent (lmDual _ s)
  refine essImage_of_germ (curveι L t) _ fun U a ha x hx q => ?_
  obtain ⟨e, rfl⟩ := surjective_stalkHom (cokernel.π (lmIota _ s))
    (epi_cokernel_π' _) x q
  obtain ⟨m₀, hm₀⟩ := hgen x
  obtain ⟨Λ, hΛ⟩ := exists_stalkLift (evalMap _ s) ρ (fun g => hρ _ g) x m₀
  obtain ⟨m, hm⟩ := hideal U a ha x hx
  obtain ⟨b, rfl⟩ := hm₀ m
  let r := (unitStalkEquiv X.left x).symm (stalkHom ρ x m₀)
  have hab : ringGermAt X.left U x hx a = b * r := by
    apply (unitStalkEquiv X.left x).injective
    refine ((germAt_eq_smul_oneGerm U hx a).symm.trans hm.symm).trans ?_
    refine (map_smul (stalkHom ρ x) b m₀).trans ?_
    exact (congrArg (b • ·) ((unitStalkEquiv X.left x).apply_symm_apply _).symm).trans
      (map_smul (unitStalkEquiv X.left x) b r).symm
  obtain ⟨y, hy⟩ := smul_mem_range_dualMap (kernel.ι (evalMap _ s)) (mono_kernel_ι' _) x r Λ
    hΛ b e
  rw [hab, ← map_smul]
  refine (congrArg (stalkHom (cokernel.π (lmIota _ s)) x) hy.symm).trans ?_
  refine (LinearMap.congr_fun (stalkHom_comp _ _ x) y).symm.trans ?_
  refine (congrArg (fun f => stalkHom f x y) (dualMap_comp_cokernel_π _ s)).trans ?_
  exact LinearMap.congr_fun (stalkHom_zero x) y

end CokernelImage


section Reduction2

open Stacks.Zeta

/-- **The remaining gap after (a)'s first half**: whatever `N` on `C` has `i_* N ≅ coker ι`, it is
invertible with `[N] + [A] = [L|_C]`. -/
def CokernelClass (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections),
    IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
    IsLMData L t D s →
    ∀ (N : (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules),
      Nonempty ((Scheme.Modules.pushforward (curveι L t)).obj N ≅ cokernel (lmIota _ s)) →
    ∃ (hN : Stacks.SheafOfModules.IsInvertible
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property N)
      (hM : Stacks.SheafOfModules.IsInvertible
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property
        ((Scheme.Modules.pullback (curveι L t)).obj L)),
      (Stacks.SheafOfModules.picardClass _ _ N hN :
          Stacks.Picard.ofScheme (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme) +
          divisorClass (curveOf X L t) D =
        (Stacks.SheafOfModules.picardClass _ _ _ hM :
          Stacks.Picard.ofScheme (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme)

/-- **`CokernelOnCurve` from `CokernelClass`**, on a surface (`coker ι` is a direct image,
`cokernel_lmIota_mem_essImage`). -/
theorem cokernelOnCurve_of_class (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]
    (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hc : CokernelClass X L) :
    CokernelOnCurve X L := by
  intro t _ _ _ _ D K s hKc hD hs
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have ht := ne_zero_of_isCurve X L hdim t
  obtain ⟨N, ⟨e⟩⟩ := cokernel_lmIota_mem_essImage L t ht D s
  obtain ⟨hN, hM, hcl⟩ := hc t D K s hKc hD hs N ⟨e⟩
  exact ⟨N, hN, hM, hcl, ⟨e.symm⟩⟩

/-- **`CanonicalSequence` from `CokernelClass`** in the setting. -/
theorem canonicalSequence_of_class (X : Over (Spec (.of ℂ))) [GrpObj X]
    [IsAbelianVariety ℂ X] (hdim : topologicalKrullDim X.left = 2)
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hc : CokernelClass X L) : P315.CanonicalSequence X L :=
  canonicalSequence_of_cokernelOnCurve X hdim L hamp n hh0 (cokernelOnCurve_of_class X hdim L hc)

end Reduction2

end CanSeq

/-- The 4 named statements left, the cokernel reduced to its class. -/
def SurfaceBackground53 (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ) : Prop :=
  CanSeq.CokernelClass X L ∧ InfBN.SmoothGenerically X L n ∧ InfBN.SardStep X L n ∧
    InfBN.Pareschi18 X L n

/-- **The thesis's theorem from 4 named statements**, the cokernel known to live on the curve. -/
theorem mainTheorem_of_53
    (hX : ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
      topologicalKrullDim X.left = 2 →
      ∀ (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L],
      Scheme.Modules.IsAmple X.left L →
      ∀ n : ℕ, 2 ≤ n → Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n →
      (∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) →
      SurfaceBackground53 X L n) :
    MainTheorem :=
  mainTheorem_of_52 fun X _ _ hdim L _ hamp n hn hh0 hNS => by
    obtain ⟨hc, hsm, hsard, hp⟩ := hX X hdim L hamp n hn hh0 hNS
    exact ⟨CanSeq.cokernelOnCurve_of_class X hdim L hc, hsm, hsard, hp⟩

end AbelianPetri
