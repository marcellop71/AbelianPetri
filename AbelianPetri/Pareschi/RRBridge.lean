/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.KLReduced
import StacksFrontier.AlgebraicGeometry.GradedAlgebraTwist.Basic

/-!
# `H⁰(C, 𝒪_C(D)) ≃ L(D)`, compatibly with products of sections

Standalone (imports only the project).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Stacks.Zeta
open scoped TensorProduct

universe u

set_option linter.unusedSectionVars false

namespace AbelianPetri
namespace RRBridge

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {C : Scheme.{u}} (g : C ⟶ Spec (.of Ω))
  [IsProper g] [Smooth g] [IsCurve Ω g] [IsLocallyNoetherian C]

section Section

variable (L : C.Modules)
  [AlgebraicGeometry.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property L]
  (s : MeromorphicSection C.sheaf L) (hs : IsRegularMeromorphicSection C.sheaf L s)
  {f : C.functionField} (hf : f ≠ 0)

/-- The coordinate against the frame `f • v` (`v` the generic value of `s`):
`t ↦ f⁻¹ ρ(t)`. -/
noncomputable def shiftedCoord :
    letI := ffAlg g
    (ModuleCat.restrictScalars (globalAlgebraMap g)).obj
        ((_root_.SheafOfModules.evaluation C.ringCatSheaf (op (⊤ : C.Opens))).obj L) →ₗ[Ω]
      C.functionField :=
  letI := ffAlg g
  LinearMap.mulLeft Ω f⁻¹ ∘ₗ coordLinear g L s hs

include hf in
theorem shiftedCoord_injective : Function.Injective (shiftedCoord g L s hs (f := f)) := by
  intro a b h
  apply coordLinear_injective g L s hs
  have h' : f⁻¹ * coordLinear g L s hs a = f⁻¹ * coordLinear g L s hs b := h
  exact mul_left_cancel₀ (inv_ne_zero hf) h'

theorem range_shiftedCoord :
    letI := ffAlg g
    LinearMap.range (shiftedCoord g L s hs (f := f)) =
      rrSpace g (sectionDivisor g L s hs + divOf g hf) := by
  let := ffAlg g
  ext a
  rw [mem_rrSpace_add_divOf_iff g hf, ← range_coordLinear]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨t, ?_⟩
    change coordLinear g L s hs t = f * (f⁻¹ * coordLinear g L s hs t)
    rw [mul_inv_cancel_left₀ hf]
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    change f⁻¹ * coordLinear g L s hs t = a
    rw [ht, inv_mul_cancel_left₀ hf]

/-- **`H⁰(C, L) ≃ L(div s + div f)`**, by the coordinate against `f • v`. -/
noncomputable def sectionsEquivRR :
    letI := ffAlg g
    (ModuleCat.restrictScalars (globalAlgebraMap g)).obj
        ((_root_.SheafOfModules.evaluation C.ringCatSheaf (op (⊤ : C.Opens))).obj L) ≃ₗ[Ω]
      rrSpace g (sectionDivisor g L s hs + divOf g hf) :=
  letI := ffAlg g
  (LinearEquiv.ofInjective _ (shiftedCoord_injective g L s hs hf)).trans
    (LinearEquiv.ofEq _ _ (range_shiftedCoord g L s hs hf))

theorem sectionsEquivRR_apply (t) :
    letI := ffAlg g
    (sectionsEquivRR g L s hs hf t : C.functionField) = f⁻¹ * genericCoord C L s hs t := rfl

/-- The frame `f • v` of `L_η`. -/
noncomputable abbrev frameVec (f : C.functionField) : L.presheaf.stalk (genericPoint C) :=
  f • genericValue C L s

include hf in
/-- `t_η = (f⁻¹ ρ(t)) • (f • v)`. -/
theorem germ_eq_smul_frameVec (t : Γ(L, ⊤)) :
    L.presheaf.germ ⊤ (genericPoint C) trivial t =
      (f⁻¹ * genericCoord C L s hs t) • frameVec g L s f := by
  rw [genericCoord_spec C L s hs t, frameVec, smul_smul]
  congr 1
  rw [mul_assoc, mul_comm (genericCoord C L s hs t) f, ← mul_assoc, inv_mul_cancel₀ hf, one_mul]

end Section

section Product

variable (M N : C.Modules)
  [AlgebraicGeometry.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property M]
  [AlgebraicGeometry.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property N]
  (sM : MeromorphicSection C.sheaf M) (hsM : IsRegularMeromorphicSection C.sheaf M sM)
  (sN : MeromorphicSection C.sheaf N) (hsN : IsRegularMeromorphicSection C.sheaf N sN)
  {fM fN : C.functionField} (hfM : fM ≠ 0) (hfN : fN ≠ 0)

include hfM hfN in
/-- **Products of sections in coordinates**: the generic germ of `σ ⊗ τ` is
`(β σ · β τ) • (frame ⊗ frame)`. -/
theorem tensorStalkEquiv_germ_tensorSectionsAt (σ : Γ(M, ⊤)) (τ : Γ(N, ⊤)) :
    tensorStalkEquiv M N (genericPoint C)
        ((Scheme.Modules.tensorObj M N).presheaf.germ ⊤ (genericPoint C) (by exact trivial)
          (Stacks.SheafOfModules.tensorSectionsAt C.sheaf.obj C.ringCatSheaf.property (op ⊤)
            M N σ τ)) =
      ((fM⁻¹ * genericCoord C M sM hsM σ) * (fN⁻¹ * genericCoord C N sN hsN τ)) •
        (frameVec g M sM fM ⊗ₜ[C.presheaf.stalk (genericPoint C)] frameVec g N sN fN) := by
  refine (Stacks.SectionProduct.tensorStalkEquiv_germ_tensorSectionsAt M N _ ⊤ trivial σ τ).trans
    ?_
  rw [germ_eq_smul_frameVec g M sM hsM hfM, germ_eq_smul_frameVec g N sN hsN hfN,
    TensorProduct.smul_tmul_smul]

omit [IsProper g] [Smooth g] [IsLocallyNoetherian C] in
/-- `M ⊗ N` is invertible, at the spelling `genericCoord` needs. -/
theorem isInvertible_tensorObj :
    AlgebraicGeometry.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property
      (Scheme.Modules.tensorObj M N) := by
  have := Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry C.presheaf _ M ‹_›
  have := Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry C.presheaf _ N ‹_›
  exact (Stacks.SheafOfModules.isInvertible_tensorSheaf C.presheaf _ M N).toAlgebraicGeometry

include g in
/-- The generic germ is injective on global sections of `M ⊗ N`. -/
theorem germ_tensorObj_injective :
    Function.Injective ((Scheme.Modules.tensorObj M N).presheaf.germ ⊤ (genericPoint C)
      (by exact trivial)) := by
  have := isInvertible_tensorObj M N
  obtain ⟨s, hs⟩ := exists_isRegularMeromorphicSection_of_isIntegral C (Scheme.Modules.tensorObj M N)
  intro a b h
  apply genericCoord_injective C _ s hs
  unfold genericCoord
  rw [h]

/-- `K ≃ L_η`, `a ↦ a • (f • v)`. -/
noncomputable def frameEquiv (L : C.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property L]
    (s : MeromorphicSection C.sheaf L) (hs : IsRegularMeromorphicSection C.sheaf L s)
    {f : C.functionField} (hf : f ≠ 0) :
    C.functionField ≃ₗ[C.functionField] L.presheaf.stalk (genericPoint C) :=
  LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton C.functionField _ (frameVec g L s f))
    (isStalkBasis_genericPoint_of_ne_zero C L (by
      rw [frameVec, ← genericBasisEquiv_apply C L s hs]
      exact (LinearEquiv.map_ne_zero_iff _).2 hf))

theorem frameEquiv_symm_frameVec (L : C.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property L]
    (s : MeromorphicSection C.sheaf L) (hs : IsRegularMeromorphicSection C.sheaf L s)
    {f : C.functionField} (hf : f ≠ 0) :
    (frameEquiv g L s hs hf).symm (frameVec g L s f) = 1 := by
  rw [LinearEquiv.symm_apply_eq]
  change frameVec g L s f = (1 : C.functionField) • frameVec g L s f
  rw [one_smul]

/-- The coordinate of `M_η ⊗ N_η` against `(f_M v_M) ⊗ (f_N v_N)`. -/
noncomputable def tensorFrameEquiv :
    (M.presheaf.stalk (genericPoint C) ⊗[C.presheaf.stalk (genericPoint C)]
      N.presheaf.stalk (genericPoint C)) ≃ₗ[C.presheaf.stalk (genericPoint C)]
      C.functionField :=
  (TensorProduct.congr (frameEquiv g M sM hsM hfM).symm (frameEquiv g N sN hsN hfN).symm).trans
    (TensorProduct.lid _ _)

/-- `ψ : Γ(M ⊗ N) → K`, the generic coordinate against the product frame. -/
noncomputable def productCoord
    (x : Γ(Scheme.Modules.tensorObj M N, ⊤)) : C.functionField :=
  tensorFrameEquiv g M N sM hsM sN hsN hfM hfN (tensorStalkEquiv M N (genericPoint C)
    ((Scheme.Modules.tensorObj M N).presheaf.germ ⊤ (genericPoint C) (by exact trivial) x))

theorem productCoord_injective :
    Function.Injective (productCoord g M N sM hsM sN hsN hfM hfN) := fun a b h =>
  germ_tensorObj_injective g M N
    ((tensorStalkEquiv M N _).injective ((tensorFrameEquiv g M N sM hsM sN hsN hfM hfN).injective h))

theorem productCoord_add (a b : Γ(Scheme.Modules.tensorObj M N, ⊤)) :
    productCoord g M N sM hsM sN hsN hfM hfN (a + b) =
      productCoord g M N sM hsM sN hsN hfM hfN a + productCoord g M N sM hsM sN hsN hfM hfN b := by
  unfold productCoord
  rw [map_add, map_add, map_add]

theorem productCoord_zero : productCoord g M N sM hsM sN hsN hfM hfN 0 = 0 := by
  unfold productCoord
  rw [map_zero, map_zero, map_zero]

/-- **Products of sections in coordinates**: `ψ(σ ⊗ τ) = β_M(σ) · β_N(τ)`. -/
theorem productCoord_tensorSectionsAt (σ : Γ(M, ⊤)) (τ : Γ(N, ⊤)) :
    productCoord g M N sM hsM sN hsN hfM hfN
        (Stacks.SheafOfModules.tensorSectionsAt C.sheaf.obj C.ringCatSheaf.property (op ⊤)
          M N σ τ) =
      (sectionsEquivRR g M sM hsM hfM σ : C.functionField) *
        (sectionsEquivRR g N sN hsN hfN τ : C.functionField) := by
  unfold productCoord
  rw [tensorStalkEquiv_germ_tensorSectionsAt g M N sM hsM sN hsN hfM hfN, map_smul]
  change _ * ((TensorProduct.lid _ _) ((frameEquiv g M sM hsM hfM).symm (frameVec g M sM fM) ⊗ₜ
    (frameEquiv g N sN hsN hfN).symm (frameVec g N sN fN))) = _
  rw [frameEquiv_symm_frameVec, frameEquiv_symm_frameVec, TensorProduct.lid_tmul, one_smul,
    mul_one]
  rfl

/-- Global sections of a module as an `Ω`-vector space. -/
noncomputable abbrev GammaΩ (F : C.Modules) :=
  (ModuleCat.restrictScalars (globalAlgebraMap g)).obj
    ((_root_.SheafOfModules.evaluation C.ringCatSheaf (op (⊤ : C.Opens))).obj F)

/-- **Kernels of products of sections are kernels of products of functions.** For an
`Ω`-linear `m : Γ(M) ⊗ Γ(N) → Γ(M ⊗ N)` with `m (σ ⊗ τ) = σ ⊗ τ`, `ker m` is the preimage of
the kernel of multiplication `L(D_M) ⊗ L(D_N) → K` under `β_M ⊗ β_N`. -/
theorem ker_eq_comap_ker_mul
    (m : GammaΩ g M ⊗[Ω] GammaΩ g N →ₗ[Ω] GammaΩ g (Scheme.Modules.tensorObj M N))
    (hm : ∀ σ τ, m (σ ⊗ₜ τ) =
      Stacks.SheafOfModules.tensorSectionsAt C.sheaf.obj C.ringCatSheaf.property (op ⊤) M N σ τ) :
    letI := ffAlg g
    LinearMap.ker m = (LinearMap.ker (TensorProduct.lift ((LinearMap.mul Ω C.functionField).compl₁₂
        (rrSpace g (sectionDivisor g M sM hsM + divOf g hfM)).subtype
        (rrSpace g (sectionDivisor g N sN hsN + divOf g hfN)).subtype))).comap
      (TensorProduct.congr (sectionsEquivRR g M sM hsM hfM)
        (sectionsEquivRR g N sN hsN hfN)).toLinearMap := by
  letI := ffAlg g
  have key : ∀ z, productCoord g M N sM hsM sN hsN hfM hfN (m z) =
      TensorProduct.lift ((LinearMap.mul Ω C.functionField).compl₁₂
        (rrSpace g (sectionDivisor g M sM hsM + divOf g hfM)).subtype
        (rrSpace g (sectionDivisor g N sN hsN + divOf g hfN)).subtype)
        (TensorProduct.congr (sectionsEquivRR g M sM hsM hfM)
          (sectionsEquivRR g N sN hsN hfN) z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero =>
      rw [map_zero m, LinearEquiv.map_zero, LinearMap.map_zero]
      exact productCoord_zero g M N sM hsM sN hsN hfM hfN
    | tmul σ τ =>
      rw [hm]
      refine (productCoord_tensorSectionsAt g M N sM hsM sN hsN hfM hfN σ τ).trans ?_
      rw [TensorProduct.congr_tmul, TensorProduct.lift.tmul]
      rfl
    | add a b ha hb =>
      rw [map_add m]
      refine (productCoord_add g M N sM hsM sN hsN hfM hfN (m a) (m b)).trans ?_
      rw [ha, hb, LinearEquiv.map_add, LinearMap.map_add]
  ext z
  rw [LinearMap.mem_ker, Submodule.mem_comap, LinearMap.mem_ker, LinearEquiv.coe_coe, ← key]
  constructor
  · intro h
    rw [h]
    exact productCoord_zero g M N sM hsM sN hsN hfM hfN
  · intro h
    exact productCoord_injective g M N sM hsM sN hsN hfM hfN
      (h.trans (productCoord_zero g M N sM hsM sN hsN hfM hfN).symm)

end Product

/-! ### Multiplication of global sections -/

section Mul

variable (M N : C.Modules)

theorem tensorSectionsAt_add_left (σ σ' : Γ(M, ⊤)) (τ : Γ(N, ⊤)) :
    Stacks.SheafOfModules.tensorSectionsAt C.sheaf.obj C.ringCatSheaf.property (op ⊤) M N
        (σ + σ') τ =
      Stacks.SheafOfModules.tensorSectionsAt C.sheaf.obj C.ringCatSheaf.property (op ⊤) M N σ τ +
      Stacks.SheafOfModules.tensorSectionsAt C.sheaf.obj C.ringCatSheaf.property (op ⊤) M N σ' τ := by
  exact Stacks.AlgebraicGeometry.GradedAlgebraTwist.tensorSectionsAt_add_left _ _ (op ⊤) M N σ σ' τ

theorem tensorSectionsAt_add_right (σ : Γ(M, ⊤)) (τ τ' : Γ(N, ⊤)) :
    Stacks.SheafOfModules.tensorSectionsAt C.sheaf.obj C.ringCatSheaf.property (op ⊤) M N
        σ (τ + τ') =
      Stacks.SheafOfModules.tensorSectionsAt C.sheaf.obj C.ringCatSheaf.property (op ⊤) M N σ τ +
      Stacks.SheafOfModules.tensorSectionsAt C.sheaf.obj C.ringCatSheaf.property (op ⊤) M N σ τ' := by
  exact Stacks.AlgebraicGeometry.GradedAlgebraTwist.tensorSectionsAt_add_right _ _ (op ⊤) M N σ τ τ'

/-- **Multiplication of global sections** `H⁰(M) ⊗_Ω H⁰(N) → H⁰(M ⊗ N)`, `σ ⊗ τ ↦ σ ⊗ τ`. -/
noncomputable def mulSections :
    GammaΩ g M ⊗[Ω] GammaΩ g N →ₗ[Ω] GammaΩ g (Scheme.Modules.tensorObj M N) :=
  TensorProduct.lift (LinearMap.mk₂ Ω
    (fun σ τ => Stacks.SheafOfModules.tensorSectionsAt C.sheaf.obj C.ringCatSheaf.property
      (op ⊤) M N σ τ)
    (fun σ σ' τ => tensorSectionsAt_add_left M N σ σ' τ)
    (fun c σ τ => Stacks.AlgebraicGeometry.GradedAlgebraTwist.tensorSectionsAt_smul_left _ _
      (op ⊤) M N (globalAlgebraMap g c) σ τ)
    (fun σ τ τ' => tensorSectionsAt_add_right M N σ τ τ')
    (fun c σ τ => Stacks.AlgebraicGeometry.GradedAlgebraTwist.tensorSectionsAt_smul_right _ _
      (op ⊤) M N (globalAlgebraMap g c) σ τ))

theorem mulSections_tmul (σ : GammaΩ g M) (τ : GammaΩ g N) :
    mulSections g M N (σ ⊗ₜ τ) =
      Stacks.SheafOfModules.tensorSectionsAt C.sheaf.obj C.ringCatSheaf.property (op ⊤) M N σ τ :=
  rfl

end Mul

/-! ### The chosen line bundle of a divisor -/

section Divisor

/-- `𝒪_C(D)`: the chosen invertible module of class `[D]`. -/
noncomputable abbrev rep (D : ClosedPoint C →₀ ℤ) : C.Modules :=
  (Stacks.Picard.picardRepresentative C.toRingedSpace (divisorClass g D)).obj

instance rep_isInvertible (D : ClosedPoint C →₀ ℤ) :
    AlgebraicGeometry.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property
      (rep g D) :=
  (Stacks.Picard.picardRepresentative C.toRingedSpace (divisorClass g D)).property.toAlgebraicGeometry

/-- A frame of `𝒪_C(D)`: a regular meromorphic section `s` and `f ≠ 0` with
`div s + div f = D`. -/
theorem exists_frame (D : ClosedPoint C →₀ ℤ) :
    ∃ (s : MeromorphicSection C.sheaf (rep g D)) (hs : IsRegularMeromorphicSection C.sheaf _ s)
      (f : C.functionField) (hf : f ≠ 0), sectionDivisor g (rep g D) s hs + divOf g hf = D := by
  have hL : Stacks.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property (rep g D) :=
    (Stacks.Picard.picardRepresentative C.toRingedSpace (divisorClass g D)).property
  obtain ⟨s, hs⟩ := exists_isRegularMeromorphicSection_of_isIntegral C (rep g D)
  have hcls : divisorClass g (sectionDivisor g (rep g D) s hs) = divisorClass g D :=
    (divisorClass_sectionDivisor g (rep g D) s hs hL).trans
      (Stacks.Picard.classOf_picardRepresentative C.toRingedSpace _)
  obtain ⟨f, hf, hfD⟩ := exists_divOf_eq_of_divisorClass_eq_zero g
    (D := D - sectionDivisor g (rep g D) s hs) (by rw [map_sub, hcls, sub_self])
  exact ⟨s, hs, f, hf, by rw [hfD]; abel⟩

/-- **`H⁰(C, 𝒪_C(D)) ≃ L(D)`.** -/
theorem nonempty_h0_equiv_rrSpace (D : ClosedPoint C →₀ ℤ) :
    letI := ffAlg g
    Nonempty (cohomologyOverField Ω g (rep g D) 0 ≃ₗ[Ω] rrSpace g D) := by
  letI := ffAlg g
  obtain ⟨s, hs, f, hf, hD⟩ := exists_frame g D
  exact ⟨(cohomologyOverFieldZeroIsoSections Ω g (rep g D)).toLinearEquiv.trans
    ((sectionsEquivRR g (rep g D) s hs hf).trans (LinearEquiv.ofEq _ _ (by rw [hD])))⟩

/-- Kernels of multiplication depend only on the divisors. -/
noncomputable def kerMulCongr {E E' D D' : ClosedPoint C →₀ ℤ} (hE : E = D) (hE' : E' = D') :
    letI := ffAlg g
    LinearMap.ker (TensorProduct.lift ((LinearMap.mul Ω C.functionField).compl₁₂
        (rrSpace g E).subtype (rrSpace g E').subtype)) ≃ₗ[Ω]
      LinearMap.ker (TensorProduct.lift ((LinearMap.mul Ω C.functionField).compl₁₂
        (rrSpace g D).subtype (rrSpace g D').subtype)) := by
  subst hE hE'
  exact LinearEquiv.refl _ _

/-- **The kernel of `μ₀` from sheaves** (the bridge for Osservazione 1.7): for any
`Ω`-linear `m : Γ(𝒪(D)) ⊗ Γ(𝒪(K - D)) → Γ(𝒪(D) ⊗ 𝒪(K - D))` sending `σ ⊗ τ` to the product
section, `ker m ≃ ker μ₀(C, D)`. -/
theorem nonempty_ker_equiv_ker_petriMap_of (D K : ClosedPoint C →₀ ℤ)
    (m : GammaΩ g (rep g D) ⊗[Ω] GammaΩ g (rep g (K - D)) →ₗ[Ω]
      GammaΩ g (Scheme.Modules.tensorObj (rep g D) (rep g (K - D))))
    (hm : ∀ σ τ, m (σ ⊗ₜ τ) =
      Stacks.SheafOfModules.tensorSectionsAt C.sheaf.obj C.ringCatSheaf.property (op ⊤)
        (rep g D) (rep g (K - D)) σ τ) :
    letI := ffAlg g
    Nonempty (LinearMap.ker m ≃ₗ[Ω] LinearMap.ker (petriMap g D K)) := by
  letI := ffAlg g
  obtain ⟨sM, hsM, fM, hfM, hD⟩ := exists_frame g D
  obtain ⟨sN, hsN, fN, hfN, hD'⟩ := exists_frame g (K - D)
  have h := ker_eq_comap_ker_mul g (rep g D) (rep g (K - D)) sM hsM sN hsN hfM hfN m hm
  let e := TensorProduct.congr (sectionsEquivRR g (rep g D) sM hsM hfM)
    (sectionsEquivRR g (rep g (K - D)) sN hsN hfN)
  refine ⟨(LinearEquiv.ofEq _ _ h).trans ((e.ofSubmodules _ _ ?_).trans (kerMulCongr g hD hD'))⟩
  exact Submodule.map_comap_eq_of_surjective e.surjective _

/-- **The kernel of `μ₀` is the kernel of multiplication of global sections**:
`ker (H⁰(𝒪(D)) ⊗ H⁰(𝒪(K - D)) → H⁰(𝒪(D) ⊗ 𝒪(K - D))) ≃ ker μ₀(C, D)`. -/
theorem nonempty_ker_mulSections_equiv_ker_petriMap (D K : ClosedPoint C →₀ ℤ) :
    letI := ffAlg g
    Nonempty (LinearMap.ker (mulSections g (rep g D) (rep g (K - D))) ≃ₗ[Ω]
      LinearMap.ker (petriMap g D K)) :=
  nonempty_ker_equiv_ker_petriMap_of g D K _ (mulSections_tmul g _ _)

end Divisor

end RRBridge
end AbelianPetri

