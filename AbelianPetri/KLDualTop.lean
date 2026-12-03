/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.MainReduction
import StacksFrontier.AlgebraicGeometry.Duality.ProperOverField.DualizingModule
import StacksFrontier.AlgebraicGeometry.Duality.ProperOverField.CohenMacaulay
import StacksFrontier.AlgebraicGeometry.Duality.AffinePushforwardQcohExact
import StacksFrontier.AlgebraicGeometry.CohomologyZeroLinear.UnitHom
import StacksFrontier.AlgebraicGeometry.AffineMorphismEuler.Basic
import StacksFrontier.AlgebraicGeometry.DeRham.RelativePoincareDuality.GlobalSectionsPointedConnected


/-!
# Line bundles on `X[ε]` with top cohomology of length 2 are trivial

On an abelian surface `X` over `ℂ`, an invertible module `P` on `X × Spec ℂ[ε]` whose `R²q_*P` has
length 2 is trivial (`KL.dualTopTrivial`). Length over `ℂ[ε]` is dimension over `ℂ`; Leray over
`Spec ℂ[ε]` gives `h²(X, p_*P) = 2`; Serre duality in top degree with `ω_X ≅ 𝒪_X` gives
`dim Hom(p_*P, 𝒪_X) = 2`; with `dim End 𝒪_X ≤ 1` and the sequence `0 → P₀ → P → P₀ → 0` (`ε`
times), a section restricting to an isomorphism on the closed fibre exists, and the five lemma
gives `P ≅ 𝒪`. (The statement needs `X` connected: on `A × (ℤ/2)` it fails.)
-/

/-! ## Length over `ℂ[ε]` is dimension over `ℂ` -/

namespace AbelianPetri
namespace InfBN
namespace DualTop

section Length

variable {R : Type*} [CommRing R] [Algebra ℂ R] (ε : R) (hε : ε * ε = 0)
  (hspan : ∀ r : R, ∃ a b : ℂ, r = algebraMap ℂ R a + algebraMap ℂ R b * ε)

include hspan in
/-- On a module killed by `ε`, the `R`-submodules are the `ℂ`-subspaces. -/
theorem length_eq_of_eps_smul_eq_zero (N : Type*) [AddCommGroup N] [Module R N] [Module ℂ N]
    [IsScalarTower ℂ R N] (h0 : ∀ n : N, ε • n = 0) :
    Module.length R N = Module.length ℂ N := by
  let e : Submodule R N ≃o Submodule ℂ N :=
    { toFun := fun S => S.restrictScalars ℂ
      invFun := fun S =>
        { carrier := S
          add_mem' := S.add_mem
          zero_mem' := S.zero_mem
          smul_mem' := fun r x hx => by
            obtain ⟨a, b, rfl⟩ := hspan r
            rw [add_smul, mul_smul, h0, smul_zero, add_zero, algebraMap_smul]
            exact S.smul_mem a hx }
      left_inv := fun S => rfl
      right_inv := fun S => rfl
      map_rel_iff' := Iff.rfl }
  unfold Module.length
  congr 1
  exact Order.krullDim_eq_of_orderIso e

include hε hspan in
/-- **Length over `R ≅ ℂ[ε]` is length over `ℂ`.** -/
theorem length_eq_length_complex (M : Type*) [AddCommGroup M] [Module R M] [Module ℂ M]
    [IsScalarTower ℂ R M] : Module.length R M = Module.length ℂ M := by
  let S : Submodule R M := LinearMap.range (LinearMap.lsmul R M ε)
  have hS : ∀ x ∈ S, ε • x = 0 := by
    rintro _ ⟨m, rfl⟩
    simp [← mul_smul, hε]
  have hQ : ∀ y : M ⧸ S, ε • y = 0 := by
    rintro ⟨m⟩
    show Submodule.Quotient.mk (ε • m) = 0
    exact (Submodule.Quotient.mk_eq_zero S).2 ⟨m, rfl⟩
  have h1 := Module.length_eq_add_of_exact S.subtype S.mkQ Subtype.val_injective
    (Submodule.mkQ_surjective S) (LinearMap.exact_subtype_mkQ S)
  have h2 := Module.length_eq_add_of_exact (S.subtype.restrictScalars ℂ) (S.mkQ.restrictScalars ℂ)
    Subtype.val_injective (Submodule.mkQ_surjective S) (LinearMap.exact_subtype_mkQ S)
  rw [h1, h2, length_eq_of_eps_smul_eq_zero ε hspan S (fun x => Subtype.ext (hS x.1 x.2)),
    length_eq_of_eps_smul_eq_zero ε hspan (M ⧸ S) hQ]

end Length

end DualTop
end InfBN
end AbelianPetri

/-! ## The `ε`-sequence of an invertible module on `Z[ε]` -/

namespace AbelianPetri
namespace InfBN
namespace DualTop

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

variable {Z : Scheme.{0}} (f : Z ⟶ Spec (.of ℂ))

/-- `ε` as a global function on `Z[ε]`. -/
noncomputable abbrev eps0 : Γ(pullback f dualStructure, ⊤) :=
  (pullback.snd f dualStructure).appTop.hom Sard.epsT

/-- Multiplication by `ε`. -/
noncomputable abbrev epsM (M : (pullback f dualStructure).Modules) : M ⟶ M :=
  (Stacks.RegularSequence.globalSmulCenter _ (eps0 f)).app M

/-- Restriction to the closed fibre, `M → j_* j^* M`. -/
noncomputable abbrev resM (M : (pullback f dualStructure).Modules) :
    M ⟶ (Scheme.Modules.pushforward (jF f)).obj ((Scheme.Modules.pullback (jF f)).obj M) :=
  (Scheme.Modules.pullbackPushforwardAdjunction (jF f)).unit.app M

theorem eps_mem_ker_gen (U : (pullback f dualStructure).Opens) :
    epsG f U ∈ RingHom.ker ((jF f).toLRSHom.c.app (Opposite.op U)).hom :=
  jF_app_eps f U

theorem ker_res_gen {U V : (pullback f dualStructure).Opens}
    (hVU : V ≤ U) (a : (pullback f dualStructure).ringCatSheaf.obj.obj (Opposite.op U))
    (ha : a ∈ RingHom.ker ((jF f).toLRSHom.c.app (Opposite.op U)).hom) :
    (pullback f dualStructure).ringCatSheaf.obj.map (homOfLE hVU).op a ∈
      RingHom.ker ((jF f).toLRSHom.c.app (Opposite.op V)).hom := by
  show ((jF f).toLRSHom.c.app (Opposite.op V)).hom _ = 0
  have ha' : ((jF f).toLRSHom.c.app (Opposite.op U)).hom a = 0 := ha
  refine (congrArg (fun φ => φ.hom a) ((jF f).toLRSHom.c.naturality (homOfLE hVU).op)).trans ?_
  simp only [CommRingCat.hom_comp, RingHom.comp_apply]
  exact (congrArg (CommRingCat.Hom.hom _) ha').trans (map_zero _)

theorem eps_zero_of_ann_gen (F : (pullback f dualStructure).Modules)
    (h : ∀ (U : (pullback f dualStructure).Opens)
      (a : (pullback f dualStructure).ringCatSheaf.obj.obj (Opposite.op U)),
      a ∈ RingHom.ker ((jF f).toLRSHom.c.app (Opposite.op U)).hom →
        ∀ m : F.val.obj (Opposite.op U), a • m = 0) :
    (Stacks.RegularSequence.globalSmulCenter _ (eps0 f)).app F = 0 := by
  ext U m
  exact h _ _ (eps_mem_ker_gen f _) m

/-- `ε`-torsion is `ε`-divisible on affine opens of `Z[ε]` (flatness over `ℂ[ε]`). -/
theorem torsEps_gen (V : (pullback f dualStructure).affineOpens)
    (a : Γ(pullback f dualStructure, V.1)) (ha : epsG f V.1 * a = 0) :
    ∃ b, a = epsG f V.1 * b := by
  let g := pullback.snd f dualStructure
  let φV := Stacks.Coherent.baseSectionHom (DualNumber ℂ) g V.1
  letI : Algebra (DualNumber ℂ) Γ(pullback f dualStructure, V.1) := φV.toAlgebra
  haveI : Module.Flat (DualNumber ℂ) Γ(pullback f dualStructure, V.1) :=
    Sard.EpsSeq.flat_baseSectionHom' g V
  have hφ : φV DualNumber.eps = epsG f V.1 := rfl
  have h0 : (DualNumber.eps : DualNumber ℂ) • a = 0 := by
    rw [Algebra.smul_def]
    exact (congrArg (· * a) hφ).trans ha
  obtain ⟨b, hb⟩ := Sard.EpsSeq.ker_eps_smul (M := Γ(pullback f dualStructure, V.1)) a h0
  refine ⟨b, ?_⟩
  rw [Algebra.smul_def] at hb
  exact hb.trans (congrArg (· * b) hφ)

variable (M : (pullback f dualStructure).Modules)
  [SheafOfModules.IsInvertible (pullback f dualStructure).sheaf.obj
    (pullback f dualStructure).ringCatSheaf.property M]

/-- **The `ε`-sequence of an invertible module on `Z[ε]`**: `M →ε M → j_* j^* M` is exact,
the restriction is an epimorphism, and `M →ε M →ε M` is exact. -/
theorem epsSeq_gen :
    (∃ hz : epsM f M ≫ resM f M = 0, (ShortComplex.mk _ _ hz).Exact) ∧ Epi (resM f M) ∧
      (∃ hz : epsM f M ≫ epsM f M = 0, (ShortComplex.mk _ _ hz).Exact) := by
  have hN := eps_zero_of_ann_gen f ((Scheme.Modules.pushforward (jF f)).obj
      ((Scheme.Modules.pullback (jF f)).obj M))
    ((Stacks.Tag08KS.essImage_pushforward_iff_of_isClosedImmersion (jF f) _).mp ⟨_, ⟨Iso.refl _⟩⟩)
  have hf : epsM f M ≫ resM f M = 0 := by
    have := (Stacks.RegularSequence.globalSmulCenter _ (eps0 f)).naturality (resM f M)
    erw [epsM, ← this, hN, comp_zero]
  have hQ : (Stacks.RegularSequence.globalSmulCenter _ (eps0 f)).app (cokernel (epsM f M)) = 0 := by
    rw [← cancel_epi (cokernel.π (epsM f M)), comp_zero]
    have := (Stacks.RegularSequence.globalSmulCenter _ (eps0 f)).naturality (cokernel.π (epsM f M))
    erw [this]
    exact cokernel.condition _
  have hannQ : ∀ (U : (pullback f dualStructure).Opens)
      (a : (pullback f dualStructure).ringCatSheaf.obj.obj (Opposite.op U)),
      a ∈ RingHom.ker ((jF f).toLRSHom.c.app (Opposite.op U)).hom →
        ∀ m : (cokernel (epsM f M)).val.obj (Opposite.op U), a • m = 0 := by
    intro U a ha m
    apply Scheme.Modules.eq_zero_of_locally_affine (cokernel (epsM f M)) (a • m)
    intro V hVU
    have hres := (cokernel (epsM f M)).val.map_smul (homOfLE hVU).op a m
    erw [hres]
    obtain ⟨b, hb⟩ := kerEps_gen f V _ (ker_res_gen f hVU a ha)
    rw [hb]
    erw [mul_smul]
    let b' : (pullback f dualStructure).ringCatSheaf.obj.obj (Opposite.op V.1) := b
    let m' : (cokernel (epsM f M)).val.obj (Opposite.op V.1) :=
      (cokernel (epsM f M)).val.map (homOfLE hVU).op m
    have h0 := congrArg (fun φ => φ.val.app (Opposite.op V.1) (b' • m')) hQ
    exact h0
  have : IsIso ((Scheme.Modules.pullbackPushforwardAdjunction (jF f)).unit.app
      (cokernel (epsM f M))) :=
    (Stacks.Tag08KS.isIso_unit_app_iff_of_isClosedImmersion (jF f) _).mpr hannQ
  obtain ⟨e, he⟩ := Stacks.RegularSectionSequence.exists_cokernelIso_of_isIso_unit_app
    (Scheme.Modules.pullbackPushforwardAdjunction (jF f)) (epsM f M) hf
  have hz2 : epsM f M ≫ epsM f M = 0 := by
    ext U m
    let εU : Γ(pullback f dualStructure, U) := epsG f U
    change εU • εU • m = 0
    rw [← mul_smul]
    have h0 : εU * εU = 0 := epsG_mul_self f U
    rw [h0, zero_smul]
  refine ⟨⟨hf, ?_⟩, ?_, ⟨hz2, ?_⟩⟩
  · let φ : ShortComplex.mk (epsM f M) (cokernel.π _) (cokernel.condition _) ⟶
        ShortComplex.mk _ _ hf :=
      { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := e.hom, comm₁₂ := by simp, comm₂₃ := by simp [he] }
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mp
      (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _))
  · have : resM f M = cokernel.π _ ≫ e.hom := he.symm
    rw [this]
    infer_instance
  · refine Scheme.Modules.exact_of_affinewise _
      (fun W => Nonempty (Γ(M, W.1) ≃ₗ[Γ(pullback f dualStructure, W.1)]
        Γ(pullback f dualStructure, W.1))) ?_ ?_
    · intro x U hx
      obtain ⟨W', hxW', hW'⟩ := Stacks.Tag0C6KZeroSchemeAnnihilation.exists_local_section_linearEquiv
        _ M x
      obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWU⟩ :=
        (pullback f dualStructure).isBasis_affineOpens.exists_subset_of_mem_open
          (show x ∈ (U ⊓ W' : TopologicalSpace.Opens _) from ⟨hx, hxW'⟩) (U ⊓ W').isOpen
      exact ⟨⟨W, hW⟩, hW' W (le_trans hWU inf_le_right), hxW, le_trans hWU inf_le_left⟩
    · rintro W ⟨e⟩ β hβ
      let εW : Γ(pullback f dualStructure, W.1) := epsG f W.1
      have hβ' : εW • β = 0 := hβ
      have h1 : εW * e β = 0 := by
        have := congrArg e hβ'
        rw [map_smul, map_zero] at this
        exact this
      obtain ⟨b, hb⟩ := torsEps_gen f W (e β) h1
      let b' : Γ(pullback f dualStructure, W.1) := b
      refine ⟨e.symm b', ?_⟩
      have h2 : e.symm (εW • b') = εW • e.symm b' := e.symm.map_smul εW b'
      have h3 : εW • b' = e β := by rw [hb]; rfl
      show εW • e.symm b' = β
      exact h2.symm.trans (by rw [h3, e.symm_apply_apply])

/-- `ε = res ≫ ι`: the factorisation of `ε` through the closed fibre. -/
noncomputable def iotaM : (Scheme.Modules.pushforward (jF f)).obj
    ((Scheme.Modules.pullback (jF f)).obj M) ⟶ M :=
  have h := (epsSeq_gen f M).1
  haveI := (epsSeq_gen f M).2.1
  h.2.gIsCokernel.desc (CokernelCofork.ofπ (epsM f M) (epsSeq_gen f M).2.2.1)

theorem res_iotaM : resM f M ≫ iotaM f M = epsM f M := by
  have h := (epsSeq_gen f M).1
  haveI := (epsSeq_gen f M).2.1
  exact h.2.gIsCokernel.fac (CokernelCofork.ofπ (epsM f M) (epsSeq_gen f M).2.2.1)
    WalkingParallelPair.one

theorem iotaM_res : iotaM f M ≫ resM f M = 0 := by
  haveI := (epsSeq_gen f M).2.1
  rw [← cancel_epi (resM f M), ← Category.assoc, res_iotaM, comp_zero]
  exact (epsSeq_gen f M).1.1

/-- **`0 → j_* j^* M →ι M →res j_* j^* M → 0` is short exact.** -/
theorem shortExact_gen : (ShortComplex.mk _ _ (iotaM_res f M)).ShortExact := by
  obtain ⟨⟨hz, hex⟩, hepi, ⟨hz2, hex2⟩⟩ := epsSeq_gen f M
  have hexact : (ShortComplex.mk _ _ (iotaM_res f M)).Exact := by
    let φ : ShortComplex.mk _ _ hz ⟶ ShortComplex.mk _ _ (iotaM_res f M) :=
      { τ₁ := resM f M, τ₂ := 𝟙 _, τ₃ := 𝟙 _,
        comm₁₂ := by simp [res_iotaM], comm₂₃ := by simp }
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mp hex
  have hmono : Mono (iotaM f M) := by
    rw [Preadditive.mono_iff_cancel_zero]
    intro A x hx
    obtain ⟨A', e, he, y, hy⟩ := (epi_iff_surjective_up_to_refinements (resM f M)).1 hepi x
    haveI := he
    have hy0 : y ≫ epsM f M = 0 := by
      rw [← res_iotaM, ← Category.assoc, ← hy, Category.assoc, hx, comp_zero]
    obtain ⟨A'', e', he', z, hz'⟩ := hex2.exact_up_to_refinements y hy0
    haveI := he'
    have : (e' ≫ e) ≫ x = 0 := by
      rw [Category.assoc, hy, ← Category.assoc, hz']
      simp only [Category.assoc]
      rw [show epsM f M ≫ resM f M = 0 from hz, comp_zero]
    exact (cancel_epi (e' ≫ e)).1 (this.trans (comp_zero).symm)
  exact { exact := hexact, mono_f := hmono, epi_g := hepi }

end DualTop
end InfBN
end AbelianPetri

/-! ## Abstract lemmas: splitting, and endomorphisms of a one-dimensional `End` -/

namespace AbelianPetri
namespace InfBN
namespace DualTop

open CategoryTheory CategoryTheory.Limits

section Abstract

variable {C : Type*} [Category C] [Preadditive C]

/-- A retraction of `ι` gives a section of a cokernel `π` of `ι`. -/
theorem exists_section_of_retraction {N E N' : C} (ι : N ⟶ E) (π : E ⟶ N') [Epi π]
    (hιπ : ι ≫ π = 0) (hcok : IsColimit (CokernelCofork.ofπ π hιπ)) (r : E ⟶ N)
    (hr : ι ≫ r = 𝟙 N) : ∃ σ : N' ⟶ E, σ ≫ π = 𝟙 N' := by
  have h : ι ≫ (𝟙 E - r ≫ ι) = 0 := by
    rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hr, Category.id_comp, sub_self]
  let σ := hcok.desc (CokernelCofork.ofπ (𝟙 E - r ≫ ι) h)
  have hσ : π ≫ σ = 𝟙 E - r ≫ ι := hcok.fac (CokernelCofork.ofπ (𝟙 E - r ≫ ι) h)
    WalkingParallelPair.one
  refine ⟨σ, ?_⟩
  rw [← cancel_epi π, ← Category.assoc, hσ, Preadditive.sub_comp, Category.id_comp,
    Category.assoc, hιπ, comp_zero, sub_zero, Category.comp_id]

/-- A morphism killing `ι` factors through a cokernel `π` of `ι`. -/
theorem exists_factor_of_comp_eq_zero {N E N' O : C} (ι : N ⟶ E) (π : E ⟶ N')
    (hιπ : ι ≫ π = 0) (hcok : IsColimit (CokernelCofork.ofπ π hιπ)) (φ : E ⟶ O)
    (hφ : ι ≫ φ = 0) : ∃ φ' : N' ⟶ O, φ = π ≫ φ' :=
  ⟨hcok.desc (CokernelCofork.ofπ φ hφ),
    (hcok.fac (CokernelCofork.ofπ φ hφ) WalkingParallelPair.one).symm⟩

variable [Linear ℂ C]

/-- **If `Hom(E, O)` has dimension `2` and `Hom(N', O)` dimension `≤ 1`, some `φ : E → O` does
not kill `ι`.** -/
theorem exists_comp_ne_zero {N E N' O : C} (ι : N ⟶ E) (π : E ⟶ N')
    (hιπ : ι ≫ π = 0) (hcok : IsColimit (CokernelCofork.ofπ π hιπ))
    [FiniteDimensional ℂ (N' ⟶ O)] (h2 : Module.finrank ℂ (E ⟶ O) = 2)
    (h1 : Module.finrank ℂ (N' ⟶ O) ≤ 1) : ∃ φ : E ⟶ O, ι ≫ φ ≠ 0 := by
  by_contra hne
  push_neg at hne
  let g : (N' ⟶ O) →ₗ[ℂ] (E ⟶ O) := Linear.leftComp ℂ O π
  have hsurj : Function.Surjective g := fun φ => by
    obtain ⟨φ', hφ'⟩ := exists_factor_of_comp_eq_zero ι π hιπ hcok φ (hne φ)
    exact ⟨φ', hφ'.symm⟩
  have := LinearMap.finrank_range_le g
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top] at this
  omega

/-- **A nonzero endomorphism is an isomorphism when `End A` has dimension `≤ 1`.** -/
theorem isIso_of_ne_zero_of_finrank_le_one {A : C} [FiniteDimensional ℂ (A ⟶ A)]
    (h1 : Module.finrank ℂ (A ⟶ A) ≤ 1) (f : A ⟶ A) (hf : f ≠ 0) : IsIso f := by
  obtain ⟨v, hv⟩ := finrank_le_one_iff.1 h1
  obtain ⟨c₁, hc₁⟩ := hv (𝟙 A)
  obtain ⟨c₂, hc₂⟩ := hv f
  have hc2 : c₂ ≠ 0 := by rintro rfl; exact hf (by rw [← hc₂, zero_smul])
  have hc1 : c₁ ≠ 0 := by
    rintro rfl
    apply hf
    rw [← Category.id_comp f, ← hc₁, zero_smul, zero_comp]
  have hfv : f = (c₂ / c₁) • 𝟙 A := by
    rw [← hc₁, smul_smul, div_mul_cancel₀ _ hc1, hc₂]
  refine ⟨⟨(c₁ / c₂) • 𝟙 A, ?_, ?_⟩⟩
  · rw [hfv, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul,
      show c₂ / c₁ * (c₁ / c₂) = 1 by field_simp, one_smul]
  · rw [hfv, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul,
      show c₁ / c₂ * (c₂ / c₁) = 1 by field_simp, one_smul]

end Abstract

end DualTop
end InfBN
end AbelianPetri

/-! ## `DualTopTrivial` on an abelian surface -/

namespace AbelianPetri
namespace KL

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits InfBN InfBN.DualTop
open scoped MonObj

section DualTopProof

attribute [local instance] HasDerivedCategory.standard

/-- `ℂ → Γ(Spec ℂ[ε], 𝒪)`. -/
noncomputable abbrev psiD : ℂ →+* Γ(Spec (.of (DualNumber ℂ)), ⊤) :=
  ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ dualStructure.appLE ⊤ ⊤ (by simp)).hom

theorem psiD_eq (a : ℂ) : psiD a = (Scheme.ΓSpecIso (.of (DualNumber ℂ))).inv.hom
    (algebraMap ℂ (DualNumber ℂ) a) := by
  have h := congrArg (fun φ => φ.hom a) (Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (algebraMap ℂ (DualNumber ℂ))))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h
  rw [h]
  exact congrArg (fun φ => φ.hom ((Scheme.ΓSpecIso (.of ℂ)).inv.hom a))
    (Scheme.Hom.appLE_eq_app dualStructure (U := ⊤))

/-- **Length over `Γ(Spec ℂ[ε])` is dimension over `ℂ`**, for a module whose `ℂ`-structure is
restriction of scalars along `ℂ → Γ(Spec ℂ[ε])`. -/
theorem finrank_eq_two_of_length (M : Type) [AddCommGroup M] [Module Γ(Spec (.of (DualNumber ℂ)), ⊤) M]
    (h : Module.length Γ(Spec (.of (DualNumber ℂ)), ⊤) M = 2) :
    letI := Module.compHom M psiD
    Module.finrank ℂ M = 2 := by
  letI : Algebra ℂ Γ(Spec (.of (DualNumber ℂ)), ⊤) := psiD.toAlgebra
  letI : Module ℂ M := Module.compHom M psiD
  haveI : IsScalarTower ℂ Γ(Spec (.of (DualNumber ℂ)), ⊤) M :=
    ⟨fun a r m => by
      show (psiD a * r) • m = psiD a • r • m
      rw [mul_smul]⟩
  let ε : Γ(Spec (.of (DualNumber ℂ)), ⊤) :=
    (Scheme.ΓSpecIso (.of (DualNumber ℂ))).inv.hom DualNumber.eps
  have hε : ε * ε = 0 := by
    rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
  have hspan : ∀ r : Γ(Spec (.of (DualNumber ℂ)), ⊤), ∃ a b : ℂ,
      r = algebraMap ℂ _ a + algebraMap ℂ _ b * ε := by
    intro r
    let x := (Scheme.ΓSpecIso (.of (DualNumber ℂ))).hom.hom r
    refine ⟨x.fst, x.snd, ?_⟩
    have hx : r = (Scheme.ΓSpecIso (.of (DualNumber ℂ))).inv.hom x := by
      change r = ((Scheme.ΓSpecIso (.of (DualNumber ℂ))).hom ≫
        (Scheme.ΓSpecIso (.of (DualNumber ℂ))).inv).hom r
      rw [Iso.hom_inv_id]
      rfl
    have hx' : x = algebraMap ℂ (DualNumber ℂ) x.fst + algebraMap ℂ (DualNumber ℂ) x.snd *
        DualNumber.eps := by
      ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]
    show r = psiD x.fst + psiD x.snd * ε
    rw [psiD_eq, psiD_eq, hx]
    conv_lhs => rw [hx']
    rw [map_add, map_mul]
  have hl := length_eq_length_complex ε hε hspan M
  rw [h] at hl
  have hfin : Module.length ℂ M ≠ ⊤ := by rw [← hl]; simp
  haveI : IsNoetherian ℂ M :=
    (isFiniteLength_iff_isNoetherian_isArtinian.1 (Module.length_ne_top_iff.1 hfin)).1
  haveI : Module.Finite ℂ M := Module.IsNoetherian.finite ℂ M
  have := Module.length_eq_finrank ℂ M
  rw [← hl] at this
  exact_mod_cast this.symm

instance : Module.Finite ℂ (DualNumber ℂ) := by
  classical
  refine ⟨⟨{1, DualNumber.eps}, ?_⟩⟩
  rw [eq_top_iff]
  intro x _
  have hx : x = x.fst • (1 : DualNumber ℂ) + x.snd • DualNumber.eps := by
    ext <;> simp
  rw [hx]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

instance : IsFinite (dualStructure : Spec (.of (DualNumber ℂ)) ⟶ Spec (.of ℂ)) := by
  rw [dualStructure, IsFinite.SpecMap_iff]
  exact RingHom.finite_algebraMap.2 inferInstance

instance : IsProper (dualStructure : Spec (.of (DualNumber ℂ)) ⟶ Spec (.of ℂ)) := inferInstance

instance : IsAffineHom (dualStructure : Spec (.of (DualNumber ℂ)) ⟶ Spec (.of ℂ)) := inferInstance

instance (X : Over (Spec (.of ℂ))) : IsAffineHom (pullback.fst X.hom dualStructure) :=
  MorphismProperty.of_isPullback (P := @IsAffineHom)
    (IsPullback.of_hasPullback X.hom dualStructure).flip inferInstance

instance (X : Over (Spec (.of ℂ))) : IsProper (pullback.fst X.hom dualStructure) :=
  MorphismProperty.of_isPullback (P := @IsProper)
    (IsPullback.of_hasPullback X.hom dualStructure).flip inferInstance

variable (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]

/-- **`h²(X, p_* P) = 2`** when `Γ(Spec ℂ[ε], R² q_* P)` has length `2`. -/
theorem finrank_H2_pushforward (P : (pullback X.hom dualStructure).Modules) [P.IsCoherent] [P.IsQuasicoherent]
    (hlen : Module.length Γ(Spec (.of (DualNumber ℂ)), ⊤)
        Γ(RPush (pullback.snd X.hom dualStructure) 2 P, ⊤) = 2) :
    Module.finrank ℂ (cohomologyOverField ℂ X.hom
      ((Scheme.Modules.pushforward (pullback.fst X.hom dualStructure)).obj P) 2) = 2 := by
  haveI : IsScalarTower ℂ (DualNumber ℂ) (DualNumber ℂ) :=
    ⟨fun a b c => by
      first
        | exact Algebra.smul_mul_assoc a b c
        | (ext <;> simp [mul_assoc, smul_add, mul_smul, smul_mul_assoc, mul_left_comm, mul_add])⟩
  haveI : IsArtinianRing (DualNumber ℂ) := IsArtinianRing.of_finite ℂ (DualNumber ℂ)
  haveI : IsNoetherianRing (DualNumber ℂ) := inferInstance
  haveI : IsProper (pullback.snd X.hom dualStructure) :=
    MorphismProperty.of_isPullback (P := @IsProper)
      (IsPullback.of_hasPullback X.hom dualStructure) inferInstance
  let q := pullback.snd X.hom dualStructure
  let g : Spec (.of (DualNumber ℂ)) ⟶ Spec (.of ℂ) := dualStructure
  have hRc : ∀ n : ℕ, (RPush q n P).IsCoherent := fun n =>
    ProperCoherenceWitness.higherDirectImageIsCoherent _ _ _ inferInstance inferInstance _
      inferInstance n
  have hdim0 : topologicalKrullDim (Spec (.of (DualNumber ℂ))) ≤ 0 := by
    change topologicalKrullDim (PrimeSpectrum (DualNumber ℂ)) ≤ 0
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact (Ring.krullDimLE_iff).1 inferInstance
  have hvan : ∀ p n : ℕ, 0 < p → IsZero (cohomologyOverField ℂ g (RPush q n P) p) :=
    fun p n hp => by
      have := hRc n
      exact isZero_cohomologyOverField_of_topologicalKrullDim_supp_le_zero ℂ g _
        ((topologicalKrullDim_subspace_le _ _).trans hdim0) p hp
  have hl := lerayEdgeLinear _ _ q g P hvan 2
  have hc : q ≫ g = pullback.fst X.hom dualStructure ≫ X.hom := pullback.condition.symm
  rw [hc, finrank_cohomologyOverField_pushforward_of_isAffineHom ℂ _ X.hom P 2] at hl
  rw [hl]
  let N := RPush q 2 P
  have e := (cohomologyOverFieldZeroIso ℂ g N).toLinearEquiv
  rw [e.finrank_eq]
  exact finrank_eq_two_of_length Γ(N, ⊤) hlen


/-- **Serre duality on the abelian surface, top degree**: `Hom(F, 𝒪_X) ≃ H²(X, F)^∨`
(`ω_X ≅ 𝒪_X`), `ℂ`-linearly for `Scheme.linearOver`. -/
noncomputable def homUnitEquiv (hdim : topologicalKrullDim X.left = 2) (F : X.left.Modules)
    [F.IsQuasicoherent] :
    letI := Scheme.linearOver X.hom
    (F ⟶ Stacks.Ample.unitModule X.left) ≃ₗ[ℂ]
      (cohomologyOverField ℂ X.hom F (ENat.toNat ((topologicalKrullDim X.left).getD 0)) →ₗ[ℂ] ℂ) :=
  letI := Scheme.linearOver X.hom
  haveI := smoothOfRelativeDimension_two X hdim
  haveI : Smooth X.hom := SmoothOfRelativeDimension.smooth 2 X.hom
  have hequi : TopologicalSpace.Equidimensional X.left := by
    intro Z hZ W hW
    rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at hZ hW
    rw [hZ, hW]
  have hCM := isCohenMacaulay_of_isRegular (isRegular_of_smooth_over_field X.hom)
  let eω :=
    (Stacks.Duality.nonempty_relativeDualizingComplex_iso_and_relativeDualizingModule_iso_of_smooth
      X.hom 2).2.some
  let eK := (canonical_iso_unit X hdim).some
  let eO : @Iso X.left.Modules _ (Stacks.Duality.dualizingModule X.hom)
      (Stacks.Ample.unitModule X.left) := (eK.symm ≪≫ eω.symm).symm
  (Linear.homCongr ℂ (Iso.refl F) eO).symm ≪≫ₗ
    Stacks.Duality.dualizingModuleHomEquiv X.hom
      (fun j hj => Stacks.Duality.isZero_homology_relativeDualizingComplex_of_ne_of_isProper X.hom
        hCM hequi j (by omega)) F

theorem topDim_eq_two (hdim : topologicalKrullDim X.left = 2) :
    ENat.toNat ((topologicalKrullDim X.left).getD 0) = 2 := by
  rw [hdim]
  rfl

/-- `dim Hom(F, 𝒪_X) = h²(F)` for `F` coherent. -/
theorem finrank_hom_unit (hdim : topologicalKrullDim X.left = 2) (F : X.left.Modules)
    [F.IsCoherent] [F.IsQuasicoherent] :
    letI := Scheme.linearOver X.hom
    Module.finrank ℂ (F ⟶ Stacks.Ample.unitModule X.left) =
      Module.finrank ℂ (cohomologyOverField ℂ X.hom F 2) ∧
      FiniteDimensional ℂ (F ⟶ Stacks.Ample.unitModule X.left) := by
  letI := Scheme.linearOver X.hom
  let e := homUnitEquiv X hdim F
  have hn := topDim_eq_two X hdim
  haveI : FiniteDimensional ℂ (cohomologyOverField ℂ X.hom F
      (ENat.toNat ((topologicalKrullDim X.left).getD 0))) := by
    rw [hn]
    exact finiteDimensional_cohomologyOverField_of_isProper ℂ X.hom F 2
  refine ⟨?_, LinearEquiv.finiteDimensional e.symm⟩
  rw [e.finrank_eq]
  change Module.finrank ℂ (Module.Dual ℂ _) = _
  rw [Subspace.dual_finrank_eq, hn]

/-- `ℂ → Γ(X, 𝒪_X)` through `X.hom.appTop`. -/
noncomputable abbrev psiX : ℂ →+* Γ(X.left, ⊤) :=
  ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ X.hom.appTop).hom

/-- **`End(𝒪_X)` has dimension `≤ 1`**: a morphism out of `𝒪_X` is its value on `1`, and
`Γ(X, 𝒪_X) = ℂ`. -/
theorem finrank_end_unit_le (hdim : topologicalKrullDim X.left = 2) :
    letI := Scheme.linearOver X.hom
    Module.finrank ℂ (Stacks.Ample.unitModule X.left ⟶ Stacks.Ample.unitModule X.left) ≤ 1 ∧
      FiniteDimensional ℂ (Stacks.Ample.unitModule X.left ⟶ Stacks.Ample.unitModule X.left) := by
  letI := Scheme.linearOver X.hom
  let M := Stacks.Ample.unitModule X.left
  letI : Module ℂ (M.val.obj (Opposite.op (⊤ : X.left.Opens))) :=
    Module.compHom _ (psiX X)
  let one : M.val.obj (Opposite.op (⊤ : X.left.Opens)) := by
    change X.left.ringCatSheaf.obj.obj (Opposite.op (⊤ : X.left.Opens))
    exact 1
  let ev : (M ⟶ M) →ₗ[ℂ] M.val.obj (Opposite.op (⊤ : X.left.Opens)) :=
    { toFun := fun g => (M.unitHomEquiv g).val (Opposite.op (⊤ : X.left.Opens))
      map_add' := fun _ _ => rfl
      map_smul' := fun a g => Scheme.smul_val_app_top X.left ℂ (psiX X) a g one }
  have hinj : Function.Injective ev := by
    intro g h hgh
    apply M.unitHomEquiv.injective
    apply Subtype.ext
    funext V
    have hg := (M.unitHomEquiv g).property (Limits.isTerminalTop.from V.unop).op
    have hh := (M.unitHomEquiv h).property (Limits.isTerminalTop.from V.unop).op
    exact hg.symm.trans ((congrArg _ hgh).trans hh)
  have h1 : Module.finrank ℂ (M.val.obj (Opposite.op (⊤ : X.left.Opens))) = 1 := by
    letI : Algebra ℂ Γ(X.left, ⊤) := (psiX X).toAlgebra
    haveI : IsProper X.hom := inferInstance
    haveI := smoothOfRelativeDimension_two X hdim
    haveI : Smooth X.hom := SmoothOfRelativeDimension.smooth 2 X.hom
    haveI : PreconnectedSpace X.left :=
      ⟨(IrreducibleSpace.isIrreducible_univ X.left).isPreirreducible.isPreconnected⟩
    exact finrank_globalSections_eq_one_of_section ℂ X.hom η[X].left (InfBN.eta_comp X)
  haveI : FiniteDimensional ℂ (M.val.obj (Opposite.op (⊤ : X.left.Opens))) :=
    Module.finite_of_finrank_eq_succ h1
  haveI : FiniteDimensional ℂ (M ⟶ M) := Module.Finite.of_injective ev hinj
  exact ⟨h1 ▸ LinearMap.finrank_le_finrank_of_injective hinj, inferInstance⟩

/-- **`DualTopTrivial` on an abelian surface.** `E = p_* P` has `h²(E) = 2`; Serre duality gives
`dim Hom(E, 𝒪_X) = 2`, so some `φ : E → 𝒪_X` restricts to an isomorphism on `ε P ≅ 𝒪_X`; the
sequence `0 → 𝒪_X → E → 𝒪_X → 0` splits, a section of `P` restricts to a generator of `P|_X`, and
the five lemma on `0 → j_* j^* → · → j_* j^* → 0` makes `𝒪 → P` an isomorphism. -/
theorem dualTopTrivial (hdim : topologicalKrullDim X.left = 2) : DualTopTrivial X := by
  intro P _ ⟨e0⟩ hlen
  letI := Scheme.linearOver X.hom
  -- invertibility, coherence
  haveI hPinv : SheafOfModules.IsInvertible (pullback X.hom dualStructure).sheaf.obj
      (pullback X.hom dualStructure).ringCatSheaf.property P :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ P).2
      (inferInstance : SheafOfModules.IsInvertible (pullback X.hom dualStructure).presheaf
        (pullback X.hom dualStructure).ringCatSheaf.2 P)
  haveI : IsLocallyNoetherian (pullback X.hom dualStructure) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst X.hom dualStructure ≫ X.hom)
  haveI : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  haveI : P.IsCoherent :=
    Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible _ P
  haveI : P.IsQuasicoherent := inferInstance
  let O' := structureModule (pullback X.hom dualStructure)
  haveI hOinv : SheafOfModules.IsInvertible (pullback X.hom dualStructure).sheaf.obj
      (pullback X.hom dualStructure).ringCatSheaf.property O' :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ O').2
      (Stacks.Ample.isInvertibleModule_unit _ : SheafOfModules.IsInvertible
        (pullback X.hom dualStructure).presheaf (pullback X.hom dualStructure).ringCatSheaf.2 O')
  let p := pullback.fst X.hom dualStructure
  let j := jF X.hom
  let E := (Scheme.Modules.pushforward p).obj P
  haveI : E.IsQuasicoherent := inferInstance
  haveI : E.IsCoherent := ProperCoherenceWitness.isCoherent_pushforward p P
  -- `h²(E) = 2`, so `dim Hom(E, 𝒪_X) = 2`
  have hH2 := finrank_H2_pushforward X P hlen
  obtain ⟨hE, -⟩ := finrank_hom_unit X hdim E
  rw [hH2] at hE
  -- the sequence on `X`
  obtain ⟨⟨hz, hex⟩, hepi, -⟩ := epsSeq_gen X.hom P
  haveI := hepi
  let ι' := (Scheme.Modules.pushforward p).map (iotaM X.hom P)
  let π' := (Scheme.Modules.pushforward p).map (resM X.hom P)
  haveI : ((Scheme.Modules.pushforward j).obj ((Scheme.Modules.pullback j).obj P)).IsQuasicoherent :=
    inferInstance
  haveI : Epi π' := Stacks.AlgebraicGeometry.AffineQcohExactness.epi_pushforward_map p _
  haveI := Stacks.AlgebraicGeometry.AffineQcohExactness.preservesColimit_parallelPair_zero p
    (epsM X.hom P)
  have hcok0 := isColimitCoforkMapOfIsColimit' (Scheme.Modules.pushforward p) hz hex.gIsCokernel
  have hιπ : ι' ≫ π' = 0 := by
    rw [← Functor.map_comp, iotaM_res, Functor.map_zero]
  have hfac : (Scheme.Modules.pushforward p).map (epsM X.hom P) = π' ≫ ι' := by
    rw [← Functor.map_comp, res_iotaM]
  -- `N = p_* j_* j^* P ≅ 𝒪_X`
  let N := (Scheme.Modules.pushforward p).obj
    ((Scheme.Modules.pushforward j).obj ((Scheme.Modules.pullback j).obj P))
  have hjp : j ≫ p = 𝟙 X.left := pullback.lift_fst _ _ _
  let eN : N ≅ Stacks.Ample.unitModule X.left :=
    (Scheme.Modules.pushforwardComp j p).app _ ≪≫ (Scheme.Modules.pushforwardCongr hjp).app _ ≪≫
      (Scheme.Modules.pushforwardId X.left).app _ ≪≫ e0
  obtain ⟨hEnd, hEndF⟩ := finrank_end_unit_le X hdim
  haveI := hEndF
  let eHN := Linear.homCongr ℂ eN (Iso.refl (Stacks.Ample.unitModule X.left))
  haveI : FiniteDimensional ℂ (N ⟶ Stacks.Ample.unitModule X.left) :=
    LinearEquiv.finiteDimensional eHN.symm
  have hN1 : Module.finrank ℂ (N ⟶ Stacks.Ample.unitModule X.left) ≤ 1 := by
    rw [eHN.finrank_eq]; exact hEnd
  -- factorisation through `π'`, from the cokernel of `p_* ε = π' ≫ ι'`
  have hcok : ∀ {O : X.left.Modules} (φ : E ⟶ O), ι' ≫ φ = 0 → ∃ φ', φ = π' ≫ φ' := by
    intro O φ hφ
    have h0 : (Scheme.Modules.pushforward p).map (epsM X.hom P) ≫ φ = 0 := by
      rw [hfac, Category.assoc, hφ, comp_zero]
    exact ⟨hcok0.desc (CokernelCofork.ofπ φ h0),
      (hcok0.fac (CokernelCofork.ofπ φ h0) WalkingParallelPair.one).symm⟩
  -- some `φ : E → 𝒪_X` does not kill `ι'`
  obtain ⟨φ, hφ⟩ : ∃ φ : E ⟶ Stacks.Ample.unitModule X.left, ι' ≫ φ ≠ 0 := by
    by_contra hne
    push_neg at hne
    let g : (N ⟶ Stacks.Ample.unitModule X.left) →ₗ[ℂ] (E ⟶ Stacks.Ample.unitModule X.left) :=
      Linear.leftComp ℂ (Stacks.Ample.unitModule X.left) π'
    have hsurj : Function.Surjective g := fun φ => by
      obtain ⟨φ', h⟩ := hcok φ (hne φ)
      exact ⟨φ', h.symm⟩
    have := LinearMap.finrank_range_le g
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, hE] at this
    omega
  -- `eN⁻¹ ≫ ι' ≫ φ` is an automorphism of `𝒪_X`
  let ρ := eN.inv ≫ ι' ≫ φ
  have hρ : ρ ≠ 0 := by
    intro h
    apply hφ
    have : ι' ≫ φ = eN.hom ≫ ρ := by simp [ρ]
    rw [this, h, comp_zero]
  haveI : IsIso ρ := isIso_of_ne_zero_of_finrank_le_one hEnd ρ hρ
  -- a retraction of `ι'`, hence a section `σ` of `π'`
  let r : E ⟶ N := φ ≫ inv ρ ≫ eN.inv
  have hr : ι' ≫ r = 𝟙 N := by
    have : ι' ≫ φ = eN.hom ≫ ρ := by simp [ρ]
    simp only [r, ← Category.assoc, this]
    simp only [Category.assoc, IsIso.hom_inv_id_assoc, Iso.hom_inv_id]
    rfl
  have h0' : ι' ≫ (𝟙 E - r ≫ ι') = 0 := by
    rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hr, Category.id_comp, sub_self]
  obtain ⟨σ, hσ⟩ := hcok _ h0'
  have hσπ : σ ≫ π' = 𝟙 N := by
    rw [← cancel_epi π', ← Category.assoc, ← hσ, Preadditive.sub_comp, Category.id_comp,
      Category.assoc, hιπ, comp_zero, sub_zero, Category.comp_id]
  -- the global section `s` of `P` and the map `st : 𝒪 → P`
  let oneX : (structureModule X.left).val.obj (Opposite.op (⊤ : X.left.Opens)) := by
    change X.left.ringCatSheaf.obj.obj (Opposite.op (⊤ : X.left.Opens))
    exact 1
  let s : P.val.obj (Opposite.op (⊤ : (pullback X.hom dualStructure).Opens)) :=
    (eN.inv ≫ σ).val.app (Opposite.op ⊤) oneX
  let sec : P.sections := PresheafOfModules.sectionsMk
      (fun V => P.val.map (Limits.isTerminalTop.from V.unop).op s) (fun V W g =>
        (PresheafOfModules.map_comp_apply P.val (Limits.isTerminalTop.from V.unop).op g s).symm.trans
          (PresheafOfModules.congr_map_apply P.val
            (Quiver.Hom.unop_inj (Limits.isTerminalTop.hom_ext _ _)) s))
  let st : O' ⟶ P := P.unitHomEquiv.symm sec
  have hst : (P.unitHomEquiv st).val (Opposite.op ⊤) = s := by
    refine Eq.trans (congrArg (fun z => (z : P.sections).val (Opposite.op ⊤))
      (Equiv.apply_symm_apply P.unitHomEquiv sec)) ?_
    exact (PresheafOfModules.congr_map_apply P.val
        (congrArg Quiver.Hom.op (Limits.isTerminalTop.hom_ext _ (𝟙 _))) s).trans
      (congrFun (congrArg (fun z => (ConcreteCategory.hom z).toFun) (P.val.map_id _)) s)
  have hsres : (resM X.hom P).val.app (Opposite.op ⊤) s = eN.inv.val.app (Opposite.op ⊤) oneX := by
    have h := congrArg (fun f => f.val.app (Opposite.op ⊤) oneX)
      (show (eN.inv ≫ σ) ≫ π' = eN.inv by rw [Category.assoc, hσπ, Category.comp_id])
    exact h
  haveI : Nonempty (⊤ : X.left.Opens) :=
    ⟨⟨(η[X].left).base (IsLocalRing.closedPoint ℂ), trivial⟩⟩
  have hone : eN.inv.val.app (Opposite.op ⊤) oneX ≠ 0 := by
    intro h
    have h3 : eN.hom.val.app (Opposite.op ⊤) (eN.inv.val.app (Opposite.op ⊤) oneX) = oneX :=
      congrArg (fun f => f.val.app (Opposite.op ⊤) oneX) eN.inv_hom_id
    rw [h, map_zero] at h3
    exact (one_ne_zero : (1 : Γ(X.left, ⊤)) ≠ 0) h3.symm
  -- `J = j_* j^* st` is nonzero
  let J := (Scheme.Modules.pushforward j).map ((Scheme.Modules.pullback j).map st)
  have hnat : st ≫ resM X.hom P = resM X.hom O' ≫ J :=
    (Scheme.Modules.pullbackPushforwardAdjunction j).unit.naturality st
  have hJ : J ≠ 0 := by
    intro h
    have h0 : st ≫ resM X.hom P = 0 := by rw [hnat, h, comp_zero]
    have h1 : (resM X.hom P).val.app (Opposite.op ⊤) ((P.unitHomEquiv st).val (Opposite.op ⊤)) =
        0 := by
      have := congrArg (fun f => (SheafOfModules.unitHomEquiv _ f).val (Opposite.op ⊤)) h0
      exact this.trans rfl
    rw [hst, hsres] at h1
    exact hone h1
  -- `j^* st` is an isomorphism: a nonzero endomorphism of `𝒪_X`
  let g := (Scheme.Modules.pullbackUnitIso j).inv ≫ (Scheme.Modules.pullback j).map st ≫ e0.hom
  have hgst : (Scheme.Modules.pullback j).map st =
      (Scheme.Modules.pullbackUnitIso j).hom ≫ g ≫ e0.inv := by
    simp only [g, Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc] <;> rfl
  have hg : g ≠ 0 := by
    intro h
    apply hJ
    show (Scheme.Modules.pushforward j).map ((Scheme.Modules.pullback j).map st) = 0
    rw [hgst, h, zero_comp, comp_zero]
    apply Functor.map_zero
  haveI : IsIso g := isIso_of_ne_zero_of_finrank_le_one hEnd g hg
  haveI : IsIso ((Scheme.Modules.pullback j).map st) := by
    have : (Scheme.Modules.pullback j).map st =
        ((Scheme.Modules.pullbackUnitIso j) ≪≫ asIso g ≪≫ e0.symm).hom := by
      rw [hgst]; rfl
    rw [this]
    exact Iso.isIso_hom _
  haveI : IsIso J := Functor.map_isIso (Scheme.Modules.pushforward j) _
  -- the five lemma
  haveI := (epsSeq_gen X.hom O').2.1
  have comm₁₂ : iotaM X.hom O' ≫ st = J ≫ iotaM X.hom P := by
    rw [← cancel_epi (resM X.hom O'), ← Category.assoc, res_iotaM, ← Category.assoc, ← hnat,
      Category.assoc, res_iotaM]
    exact ((Stacks.RegularSequence.globalSmulCenter _ (eps0 X.hom)).naturality st).symm
  let φ5 : ShortComplex.mk _ _ (iotaM_res X.hom O') ⟶ ShortComplex.mk _ _ (iotaM_res X.hom P) :=
    { τ₁ := J, τ₂ := st, τ₃ := J, comm₁₂ := comm₁₂.symm, comm₂₃ := hnat }
  haveI : IsIso J := inferInstance
  have : IsIso st := ShortComplex.isIso₂_of_shortExact_of_isIso₁₃ φ5 (shortExact_gen X.hom O')
    (shortExact_gen X.hom P)
  exact ⟨(asIso st).symm⟩

end DualTopProof

end KL
end AbelianPetri
