/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.TranslationNormal

/-!
# The two-parameter decomposition

Over `ℂ[ε₁, ε₂]`, for invertible `L`, the twist of the two-parameter translation decomposes
along `ε₁` and `ε₂` (`twoParamDecomp`, from flatness by the equational criterion); hence the
normal section of translations is additive (`nTransAdd`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AbelianPetri
namespace InfBN
namespace TPD

/-- Two-variable `ε`-factorisation in an abelian category. -/
theorem exists_eps2_factor {𝒜 : Type*} [Category 𝒜] [Abelian 𝒜] {M N : 𝒜}
    (e₁ e₂ : M ⟶ M) (r : M ⟶ N) [Epi r]
    (hz : biprod.desc e₁ e₂ ≫ r = 0) (hex : (ShortComplex.mk _ _ hz).Exact)
    (h11 : e₁ ≫ e₁ = 0) (h21 : e₂ ≫ e₁ = 0) (h12 : e₁ ≫ e₂ = 0) (h22 : e₂ ≫ e₂ = 0)
    (hT₁ : ∀ {Z : 𝒜} (a b : Z ⟶ M), a ≫ e₁ + b ≫ e₂ = 0 → a ≫ r = 0)
    (hT₂ : ∀ {Z : 𝒜} (a b : Z ⟶ M), a ≫ e₁ + b ≫ e₂ = 0 → b ≫ r = 0) :
    ∃ iota₁ iota₂ : N ⟶ M, r ≫ iota₁ = e₁ ∧ r ≫ iota₂ = e₂ ∧
      ∀ {Z : 𝒜} (σ : Z ⟶ M), σ ≫ r = 0 → ∃ k₁ k₂ : Z ⟶ N, k₁ ≫ iota₁ + k₂ ≫ iota₂ = σ := by
  have hc := hex.gIsCokernel
  obtain ⟨iota₁, hι₁⟩ := CokernelCofork.IsColimit.desc' hc e₁ (by ext <;> simp [h11, h21])
  obtain ⟨iota₂, hι₂⟩ := CokernelCofork.IsColimit.desc' hc e₂ (by ext <;> simp [h12, h22])
  have hι₁' : r ≫ iota₁ = e₁ := hι₁
  have hι₂' : r ≫ iota₂ = e₂ := hι₂
  let Iota : N ⊞ N ⟶ M := biprod.desc iota₁ iota₂
  have hRI : biprod.map r r ≫ Iota = biprod.desc e₁ e₂ := by
    ext <;> simp [Iota, hι₁', hι₂']
  have hIr : Iota ≫ r = 0 := by
    rw [← cancel_epi (biprod.map r r), ← Category.assoc, hRI, hz, comp_zero]
  have hmono : Mono Iota := by
    rw [Preadditive.mono_iff_cancel_zero]
    intro Z a ha
    obtain ⟨Z', π, hπ, b, hb⟩ := surjective_up_to_refinements_of_epi (biprod.map r r) a
    have hbE : b ≫ biprod.desc e₁ e₂ = 0 := by
      rw [← hRI, ← Category.assoc, ← hb, Category.assoc, ha, comp_zero]
    have hsplit : b ≫ biprod.desc e₁ e₂ = (b ≫ biprod.fst) ≫ e₁ + (b ≫ biprod.snd) ≫ e₂ := by
      rw [biprod.desc_eq, Preadditive.comp_add, Category.assoc, Category.assoc]
    rw [hsplit] at hbE
    have h0 : b ≫ biprod.map r r = 0 := by
      ext
      · simp only [Category.assoc, biprod.map_fst, zero_comp]
        rw [← Category.assoc]; exact hT₁ _ _ hbE
      · simp only [Category.assoc, biprod.map_snd, zero_comp]
        rw [← Category.assoc]; exact hT₂ _ _ hbE
    rw [← cancel_epi π, comp_zero, hb, h0]
  let φ : ShortComplex.mk _ _ hz ⟶ ShortComplex.mk Iota r hIr :=
    { τ₁ := biprod.map r r, τ₂ := 𝟙 _, τ₃ := 𝟙 _, comm₁₂ := by simp [hRI], comm₂₃ := by simp }
  have hex' : (ShortComplex.mk Iota r hIr).Exact :=
    (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mp hex
  refine ⟨iota₁, iota₂, hι₁', hι₂', fun σ hσ => ?_⟩
  obtain ⟨k, hk⟩ := KernelFork.IsLimit.lift' hex'.fIsKernel σ hσ
  refine ⟨k ≫ biprod.fst, k ≫ biprod.snd, ?_⟩
  have hk' : k ≫ Iota = σ := hk
  rw [← hk', Category.assoc, Category.assoc, ← Preadditive.comp_add]
  congr 1
  simp [Iota, biprod.desc_eq]

/-- `ε₁, ε₂ ∈ ℂ[ε₁, ε₂]`. -/
noncomputable abbrev ε₁ : DoubleDualNumber ℂ := TrivSqZeroExt.inr ((1 : ℂ), (0 : ℂ))
noncomputable abbrev ε₂ : DoubleDualNumber ℂ := TrivSqZeroExt.inr ((0 : ℂ), (1 : ℂ))

theorem inr_mul (v : ℂ × ℂ) (a : DoubleDualNumber ℂ) :
    (TrivSqZeroExt.inr v : DoubleDualNumber ℂ) * a = TrivSqZeroExt.inr (a.fst • v) := by
  ext <;> simp [mul_comm]

/-- An element with vanishing constant term is `c₁ ε₁ + c₂ ε₂`. -/
theorem eq_of_fst_eq_zero (a : DoubleDualNumber ℂ) (h : a.fst = 0) :
    a = TrivSqZeroExt.inl a.snd.1 * ε₁ + TrivSqZeroExt.inl a.snd.2 * ε₂ := by
  ext
  · simp [h]
  · simp
  · simp

/-- The kernel of `ℂ[ε₁, ε₂] → ℂ` is `(ε₁, ε₂)`. -/
theorem ker_fst :
    RingHom.ker (TrivSqZeroExt.fstHom ℂ ℂ (ℂ × ℂ)).toRingHom = Ideal.span {ε₁, ε₂} := by
  apply le_antisymm
  · intro a ha
    have h : a.fst = 0 := ha
    rw [eq_of_fst_eq_zero a h]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  · rw [Ideal.span_le]
    rintro x (rfl | rfl) <;> simp [RingHom.mem_ker]

/-- **Flatness over `ℂ[ε₁, ε₂]`**: `ε₁ m + ε₂ m' = 0` forces `m, m'` into `(ε₁, ε₂) P`. -/
theorem flat_relation {P : Type*} [AddCommGroup P] [Module (DoubleDualNumber ℂ) P]
    [Module.Flat (DoubleDualNumber ℂ) P] (m m' : P) (h : ε₁ • m + ε₂ • m' = 0) :
    ∃ (k : ℕ) (a b : Fin k → DoubleDualNumber ℂ) (y : Fin k → P),
      (∀ j, (a j).fst = 0) ∧ (∀ j, (b j).fst = 0) ∧
      m = ∑ j, a j • y j ∧ m' = ∑ j, b j • y j := by
  have h' : ∑ i, (![ε₁, ε₂] : Fin 2 → DoubleDualNumber ℂ) i • (![m, m'] : Fin 2 → P) i = 0 := by
    simpa [Fin.sum_univ_two] using h
  obtain ⟨k, a, y, hx, hf⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero h'
  have hfst : ∀ j, (a 0 j).fst = 0 ∧ (a 1 j).fst = 0 := by
    intro j
    have := congrArg TrivSqZeroExt.snd (hf j)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, inr_mul,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_zero] at this
    have h1 := congrArg Prod.fst this
    have h2 := congrArg Prod.snd this
    exact ⟨by simpa using h1, by simpa using h2⟩
  refine ⟨k, a 0, a 1, y, fun j => (hfst j).1, fun j => (hfst j).2, ?_, ?_⟩
  · simpa using hx 0
  · simpa using hx 1

end TPD
end InfBN
end AbelianPetri

namespace AbelianPetri
namespace InfBN
namespace TPD

section Geo

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [LocallyOfFiniteType X.hom] (L : X.left.Modules)
  (t : Γ(L, ⊤))

/-- The closed point of `Spec ℂ[ε₁, ε₂]`. -/
noncomputable abbrev ddClosedPoint : Spec (.of ℂ) ⟶ Spec (.of (DoubleDualNumber ℂ)) :=
  Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ (ℂ × ℂ)).toRingHom)

theorem ddClosedPoint_comp : ddClosedPoint ≫ ddStructure = 𝟙 _ := by
  rw [ddClosedPoint, ddStructure, ← Spec.map_comp, ← Spec.map_id]
  congr 1

theorem dualClosedPoint_ddMap' (f : ℂ × ℂ →ₗ[ℂ] ℂ) :
    dualClosedPoint ≫ ddMap f = ddClosedPoint := by
  rw [ddMap, dualClosedPoint, ddClosedPoint, ← Spec.map_comp]
  congr 1
  ext x
  exact TrivSqZeroExt.fst_map f x

instance : IsClosedImmersion ddClosedPoint :=
  IsClosedImmersion.spec_of_surjective _ fun x => ⟨TrivSqZeroExt.inl x, by simp⟩

omit [GrpObj X] [LocallyOfFiniteType X.hom] in
theorem closedC2_fst : closedC2 L t ≫ pullback.fst (curveOf X L t) ddStructure = 𝟙 _ := by
  simp [closedC2, closedC]

omit [GrpObj X] [LocallyOfFiniteType X.hom] in
theorem closedC2_snd : closedC2 L t ≫ pullback.snd (curveOf X L t) ddStructure =
    curveOf X L t ≫ ddClosedPoint := by
  simp only [closedC2, closedC, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
  rw [dualClosedPoint_ddMap']

omit [GrpObj X] [LocallyOfFiniteType X.hom] in
/-- The closed fibre of `C[ε₁, ε₂] → Spec ℂ[ε₁, ε₂]` is `C`. -/
theorem isPullback2 : IsPullback (closedC2 L t) (curveOf X L t)
    (pullback.snd (curveOf X L t) ddStructure) ddClosedPoint := by
  refine IsPullback.of_right ?_ (closedC2_snd L t)
    (IsPullback.of_hasPullback (curveOf X L t) ddStructure)
  rw [closedC2_fst, ddClosedPoint_comp]
  exact IsPullback.of_horiz_isIso ⟨by simp⟩

instance : IsClosedImmersion (closedC2 L t) :=
  (Sard.EpsSeq.ker_eq_baseIdealSheaf' (TrivSqZeroExt.fstHom ℂ ℂ (ℂ × ℂ)).toRingHom
    (fun z => ⟨TrivSqZeroExt.inl z, rfl⟩) (pullback.snd (curveOf X L t) ddStructure)
    (closedC2 L t) (curveOf X L t) (isPullback2 L t)).1

instance qc2 : QuasiCompact (closedC2 L t) := by
  have : IsAffineHom (closedC2 L t) := inferInstance
  exact quasiCompact_iff_forall_isAffineOpen.mpr fun _ hU => (hU.preimage (closedC2 L t)).isCompact

omit [GrpObj X] [LocallyOfFiniteType X.hom] in
theorem closedC2_appTop_eps2 (v : ℂ × ℂ) : (closedC2 L t).appTop (eps2 L t v) = 0 := by
  have h1 := closedC2_snd L t
  have h2 : ddClosedPoint.appTop
      ((Scheme.ΓSpecIso (.of (DoubleDualNumber ℂ))).inv.hom (TrivSqZeroExt.inr v)) = 0 := by
    have := congrArg (fun φ => φ.hom (TrivSqZeroExt.inr v : DoubleDualNumber ℂ))
      (Scheme.ΓSpecIso_inv_naturality
        (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ (ℂ × ℂ)).toRingHom))
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at this
    erw [← this]
    simp
  change ((pullback.snd (curveOf X L t) ddStructure).appTop ≫ (closedC2 L t).appTop).hom
    ((Scheme.ΓSpecIso (.of (DoubleDualNumber ℂ))).inv.hom (TrivSqZeroExt.inr v)) = 0
  rw [← Scheme.Hom.comp_appTop, h1, Scheme.Hom.comp_appTop, CommRingCat.hom_comp,
    RingHom.comp_apply, h2, map_zero]

/-- `v₁ε₁ + v₂ε₂` on an open of `C[ε₁, ε₂]`. -/
noncomputable abbrev epsAt2 (v : ℂ × ℂ) (U : (pullback (curveOf X L t) ddStructure).Opens) :
    (pullback (curveOf X L t) ddStructure).ringCatSheaf.obj.obj (Opposite.op U) :=
  (pullback (curveOf X L t) ddStructure).ringCatSheaf.obj.map (TopologicalSpace.Opens.leTop U).op
    (eps2 L t v)

omit [GrpObj X] [LocallyOfFiniteType X.hom] in
theorem eps2_mem_ker (v : ℂ × ℂ) (U : (pullback (curveOf X L t) ddStructure).Opens) :
    epsAt2 L t v U ∈ RingHom.ker ((closedC2 L t).toLRSHom.c.app (Opposite.op U)).hom := by
  change ((closedC2 L t).toLRSHom.c.app (Opposite.op U)).hom (epsAt2 L t v U) = 0
  have h := congrArg (fun φ => φ.hom (eps2 L t v))
    ((closedC2 L t).toLRSHom.c.naturality (TopologicalSpace.Opens.leTop U).op)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
  have h0 : ((closedC2 L t).toLRSHom.c.app (Opposite.op ⊤)).hom (eps2 L t v) = 0 :=
    closedC2_appTop_eps2 L t v
  erw [h, h0, map_zero]

omit [GrpObj X] [LocallyOfFiniteType X.hom] in
theorem epsAt2_mul (v w : ℂ × ℂ) (U : (pullback (curveOf X L t) ddStructure).Opens) :
    epsAt2 L t v U * epsAt2 L t w U = 0 := by
  have : eps2 L t v * eps2 L t w = 0 := by
    rw [eps2, eps2, ← map_mul, ← map_mul, TrivSqZeroExt.inr_mul_inr, map_zero, map_zero]
  change ((pullback (curveOf X L t) ddStructure).presheaf.map
      (TopologicalSpace.Opens.leTop U).op).hom (eps2 L t v) *
    ((pullback (curveOf X L t) ddStructure).presheaf.map
      (TopologicalSpace.Opens.leTop U).op).hom (eps2 L t w) = 0
  rw [← map_mul, this, map_zero]

set_option synthInstance.maxHeartbeats 400000 in
-- instance search for this declaration exceeds the default budget
omit [GrpObj X] [LocallyOfFiniteType X.hom] in
/-- **The kernel of `𝒪_{C[ε₁,ε₂]} → j_* 𝒪_C` is `(ε₁, ε₂)` on affine opens.** -/
theorem kerEps2 (V : (pullback (curveOf X L t) ddStructure).affineOpens)
    (a : (pullback (curveOf X L t) ddStructure).ringCatSheaf.obj.obj (Opposite.op V.1))
    (ha : a ∈ RingHom.ker ((closedC2 L t).toLRSHom.c.app (Opposite.op V.1)).hom) :
    ∃ b₁ b₂, a = epsAt2 L t (1, 0) V.1 * b₁ + epsAt2 L t (0, 1) V.1 * b₂ := by
  obtain ⟨-, hker⟩ := Sard.EpsSeq.ker_eq_baseIdealSheaf'
    (TrivSqZeroExt.fstHom ℂ ℂ (ℂ × ℂ)).toRingHom
    (fun z => ⟨TrivSqZeroExt.inl z, rfl⟩) (pullback.snd (curveOf X L t) ddStructure)
    (closedC2 L t) (curveOf X L t) (isPullback2 L t)
  have h1 : (closedC2 L t).ker.ideal V = RingHom.ker ((closedC2 L t).app V.1).hom :=
    Scheme.Hom.ker_apply _ V
  have h2 := congrArg (fun I => Scheme.IdealSheafData.ideal I V) hker
  simp only [pow_one] at h2
  rw [Stacks.Coherent.baseIdealSheaf_ideal_eq_map] at h2
  have hmem : a ∈ (closedC2 L t).ker.ideal V := by rw [h1]; exact ha
  rw [h2, ker_fst, Ideal.map_span, Set.image_pair] at hmem
  obtain ⟨b₁, b₂, hb⟩ := Ideal.mem_span_pair.mp hmem
  exact ⟨b₁, b₂, hb.symm.trans
    (by rw [mul_comm (epsAt2 L t (1, 0) V.1), mul_comm (epsAt2 L t (0, 1) V.1)]; rfl)⟩

omit [GrpObj X] [LocallyOfFiniteType X.hom] in
theorem eps2_zero_of_ann (F : (pullback (curveOf X L t) ddStructure).Modules)
    (h : ∀ (U : (pullback (curveOf X L t) ddStructure).Opens)
      (a : (pullback (curveOf X L t) ddStructure).ringCatSheaf.obj.obj (Opposite.op U)),
      a ∈ RingHom.ker ((closedC2 L t).toLRSHom.c.app (Opposite.op U)).hom →
        ∀ m : F.val.obj (Opposite.op U), a • m = 0) (v : ℂ × ℂ) :
    (Stacks.RegularSequence.globalSmulCenter _ (eps2 L t v)).app F = 0 := by
  ext U m
  exact h _ _ (eps2_mem_ker L t v _) m

/-- `epsAt2` as a section. -/
noncomputable abbrev epsG2 (v : ℂ × ℂ) (U : (pullback (curveOf X L t) ddStructure).Opens) :
    Γ(pullback (curveOf X L t) ddStructure, U) :=
  epsAt2 L t v U

theorem inv_hom_app' {Y : Scheme.{0}} {F G : Y.Modules} (e : F ≅ G) (U : Y.Opens)
    (y : Γ(F, U)) : e.inv.app U (e.hom.app U y) = y := by
  have := congrArg (fun f => f.app U y) e.hom_inv_id
  exact this

omit [GrpObj X] [LocallyOfFiniteType X.hom] in
/-- `ε_v · ε_w = 0` on any module. -/
theorem smul2_comp (v w : ℂ × ℂ) (F : (pullback (curveOf X L t) ddStructure).Modules) :
    (Stacks.RegularSequence.globalSmulCenter _ (eps2 L t v)).app F ≫
      (Stacks.RegularSequence.globalSmulCenter _ (eps2 L t w)).app F = 0 := by
  ext U m
  let εv : Γ(pullback (curveOf X L t) ddStructure, U) := epsAt2 L t v U
  let εw : Γ(pullback (curveOf X L t) ddStructure, U) := epsAt2 L t w U
  change εw • εv • m = 0
  rw [← mul_smul]
  have h0 : εw * εv = 0 := epsAt2_mul L t w v U
  rw [h0, zero_smul]

omit [GrpObj X] [LocallyOfFiniteType X.hom] in
/-- **Flatness on sections**: on an affine `V`, `ε₁ m + ε₂ m' = 0` gives `r m = r m' = 0` for the
restriction `r` to `C`. -/
theorem restr_zero_of_rel
    [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L]
    (G : pullback (curveOf X L t) ddStructure ⟶ X.left)
    (V : (pullback (curveOf X L t) ddStructure).affineOpens)
    (m m' : Γ((Scheme.Modules.pullback G).obj L, V.1))
    (h : epsG2 L t (1, 0) V.1 • m + epsG2 L t (0, 1) V.1 • m' = 0) :
    ((Scheme.Modules.pullbackPushforwardAdjunction (closedC2 L t)).unit.app
        ((Scheme.Modules.pullback G).obj L)).app V.1 m = 0 ∧
      ((Scheme.Modules.pullbackPushforwardAdjunction (closedC2 L t)).unit.app
        ((Scheme.Modules.pullback G).obj L)).app V.1 m' = 0 := by
  have : Stacks.SheafOfModules.IsInvertible X.left.presheaf X.left.ringCatSheaf.property L :=
    inferInstanceAs (SheafOfModules.IsInvertible X.left.sheaf.obj _ L)
  have : Stacks.SheafOfModules.IsInvertible (pullback (curveOf X L t) ddStructure).presheaf
      (pullback (curveOf X L t) ddStructure).ringCatSheaf.property
      ((Scheme.Modules.pullback G).obj L) :=
    Stacks.RingedSpace.modulePullback_isInvertible G.toLRSHom.toShHom L
  let M := (Scheme.Modules.pullback G).obj L
  let Y := pullback (curveOf X L t) ddStructure
  let r := (Scheme.Modules.pullbackPushforwardAdjunction (closedC2 L t)).unit.app M
  have hN := (Stacks.Tag08KS.essImage_pushforward_iff_of_isClosedImmersion (closedC2 L t)
    ((Scheme.Modules.pushforward (closedC2 L t)).obj
      ((Scheme.Modules.pullback (closedC2 L t)).obj M))).mp ⟨_, ⟨Iso.refl _⟩⟩
  let φV := Stacks.Coherent.baseSectionHom (DoubleDualNumber ℂ)
    (pullback.snd (curveOf X L t) ddStructure) V.1
  let : Module (DoubleDualNumber ℂ) Γ(M, V.1) := Module.compHom Γ(M, V.1) φV
  let : Algebra (DoubleDualNumber ℂ) Γ(Y, V.1) := φV.toAlgebra
  have : IsScalarTower (DoubleDualNumber ℂ) Γ(Y, V.1) Γ(M, V.1) :=
    ⟨fun x y m => by
      change (φV x * y) • m = φV x • y • m
      rw [mul_smul]⟩
  have : Module.Flat (DoubleDualNumber ℂ) Γ(Y, V.1) :=
    Sard.EpsSeq.flat_baseSectionHom' (pullback.snd (curveOf X L t) ddStructure) V
  have : Module.Flat Γ(Y, V.1) Γ(M, V.1) := Sard.EpsSeq.flat_sections_of_isInvertible' M V
  have : Module.Flat (DoubleDualNumber ℂ) Γ(M, V.1) :=
    Module.Flat.trans (DoubleDualNumber ℂ) Γ(Y, V.1) Γ(M, V.1)
  have h' : ε₁ • m + ε₂ • m' = 0 := h
  obtain ⟨k, a, b, y, ha, hb, rfl, rfl⟩ := flat_relation m m' h'
  have hz : ∀ c : DoubleDualNumber ℂ, c.fst = 0 →
      ∀ n : Γ((Scheme.Modules.pushforward (closedC2 L t)).obj
        ((Scheme.Modules.pullback (closedC2 L t)).obj M), V.1), φV c • n = 0 := by
    intro c hc n
    refine hN V.1 (φV c) ?_ n
    rw [eq_of_fst_eq_zero c hc, map_add, map_mul, map_mul]
    exact add_mem (Ideal.mul_mem_left _ _ (eps2_mem_ker L t (1, 0) V.1))
      (Ideal.mul_mem_left _ _ (eps2_mem_ker L t (0, 1) V.1))
  constructor
  · rw [map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    change r.app V.1 (φV (a j) • y j) = 0
    rw [Scheme.Modules.Hom.app_smul]
    exact hz _ (ha j) _
  · rw [map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    change r.app V.1 (φV (b j) • y j) = 0
    rw [Scheme.Modules.Hom.app_smul]
    exact hz _ (hb j) _

set_option maxHeartbeats 1600000 in
-- the elaboration of this proof is long
omit [GrpObj X] in
omit [LocallyOfFiniteType X.hom] in
/-- **`TwoParamDecomp`, for invertible `L`** (the two-variable `EpsExact`). -/
theorem twoParamDecomp
    [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L] :
    TwoParamDecomp L := by
  intro t G hG
  let M := (Scheme.Modules.pullback G).obj L
  let r := (Scheme.Modules.pullbackPushforwardAdjunction (closedC2 L t)).unit.app M
  let e₁ := (Stacks.RegularSequence.globalSmulCenter _ (eps2 L t (1, 0))).app M
  let e₂ := (Stacks.RegularSequence.globalSmulCenter _ (eps2 L t (0, 1))).app M
  let E : M ⊞ M ⟶ M := biprod.desc e₁ e₂
  have hN := (Stacks.Tag08KS.essImage_pushforward_iff_of_isClosedImmersion (closedC2 L t)
    ((Scheme.Modules.pushforward (closedC2 L t)).obj
      ((Scheme.Modules.pullback (closedC2 L t)).obj M))).mp ⟨_, ⟨Iso.refl _⟩⟩
  have her : ∀ v, (Stacks.RegularSequence.globalSmulCenter _ (eps2 L t v)).app M ≫ r = 0 := by
    intro v
    have := (Stacks.RegularSequence.globalSmulCenter _ (eps2 L t v)).naturality r
    erw [← this, eps2_zero_of_ann L t _ hN v, comp_zero]
  have hf : E ≫ r = 0 := by
    apply biprod.hom_ext'
    · rw [← Category.assoc, biprod.inl_desc, comp_zero]; exact her _
    · rw [← Category.assoc, biprod.inr_desc, comp_zero]; exact her _
  have hQ : ∀ v, v = ((1 : ℂ), (0 : ℂ)) ∨ v = ((0 : ℂ), (1 : ℂ)) →
      (Stacks.RegularSequence.globalSmulCenter _ (eps2 L t v)).app (cokernel E) = 0 := by
    intro v hv
    rw [← cancel_epi (cokernel.π E), comp_zero]
    have := (Stacks.RegularSequence.globalSmulCenter _ (eps2 L t v)).naturality (cokernel.π E)
    erw [this]
    rcases hv with rfl | rfl
    · change e₁ ≫ cokernel.π E = 0
      rw [← biprod.inl_desc e₁ e₂, Category.assoc, cokernel.condition, comp_zero]
    · change e₂ ≫ cokernel.π E = 0
      rw [← biprod.inr_desc e₁ e₂, Category.assoc, cokernel.condition, comp_zero]
  have hannQ : ∀ (U : (pullback (curveOf X L t) ddStructure).Opens)
      (a : (pullback (curveOf X L t) ddStructure).ringCatSheaf.obj.obj (Opposite.op U)),
      a ∈ RingHom.ker ((closedC2 L t).toLRSHom.c.app (Opposite.op U)).hom →
        ∀ m : (cokernel E).val.obj (Opposite.op U), a • m = 0 := by
    intro U a ha m
    apply Scheme.Modules.eq_zero_of_locally_affine (cokernel E) (a • m)
    intro V hVU
    have hres := (cokernel E).val.map_smul (homOfLE hVU).op a m
    erw [hres]
    have hker : (pullback (curveOf X L t) ddStructure).ringCatSheaf.obj.map (homOfLE hVU).op a ∈
        RingHom.ker ((closedC2 L t).toLRSHom.c.app (Opposite.op V.1)).hom := by
      change ((closedC2 L t).toLRSHom.c.app (Opposite.op V.1)).hom _ = 0
      have ha' : ((closedC2 L t).toLRSHom.c.app (Opposite.op U)).hom a = 0 := ha
      refine (congrArg (fun φ => φ.hom a)
        ((closedC2 L t).toLRSHom.c.naturality (homOfLE hVU).op)).trans ?_
      simp only [CommRingCat.hom_comp]
      exact (congrArg (CommRingCat.Hom.hom _) ha').trans (map_zero _)
    obtain ⟨b₁, b₂, hb⟩ := kerEps2 L t V _ hker
    rw [hb, add_smul, mul_smul, mul_smul]
    let m' := (cokernel E).val.map (homOfLE hVU).op m
    have h1 : epsAt2 L t (1, 0) V.1 • (b₁ • m') = 0 :=
      congrArg (fun f => f.val.app (Opposite.op V.1) (b₁ • m')) (hQ _ (Or.inl rfl))
    have h2 : epsAt2 L t (0, 1) V.1 • (b₂ • m') = 0 :=
      congrArg (fun f => f.val.app (Opposite.op V.1) (b₂ • m')) (hQ _ (Or.inr rfl))
    rw [h1, h2, add_zero]
    rfl
  have : IsIso ((Scheme.Modules.pullbackPushforwardAdjunction (closedC2 L t)).unit.app
      (cokernel E)) :=
    (Stacks.Tag08KS.isIso_unit_app_iff_of_isClosedImmersion (closedC2 L t) _).mpr hannQ
  obtain ⟨e, he⟩ := Stacks.RegularSectionSequence.exists_cokernelIso_of_isIso_unit_app
    (Scheme.Modules.pullbackPushforwardAdjunction (closedC2 L t)) E hf
  have hex : (ShortComplex.mk E r hf).Exact := by
    let φ : ShortComplex.mk E (cokernel.π _) (cokernel.condition _) ⟶ ShortComplex.mk E r hf :=
      { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := e.hom, comm₁₂ := by simp, comm₂₃ := by simp [he, r] }
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mp
      (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _))
  have hepi : Epi r := by
    have : r = cokernel.π _ ≫ e.hom := he.symm
    rw [this]
    infer_instance
  have hT : ∀ {Z : (pullback (curveOf X L t) ddStructure).Modules} (a b : Z ⟶ M),
      a ≫ e₁ + b ≫ e₂ = 0 → a ≫ r = 0 ∧ b ≫ r = 0 := by
    intro Z a b hab
    have key : ∀ (U : (pullback (curveOf X L t) ddStructure).Opens) (z : Γ(Z, U)),
        r.app U (a.app U z) = 0 ∧ r.app U (b.app U z) = 0 := by
      intro U z
      have hloc : ∀ (V : (pullback (curveOf X L t) ddStructure).affineOpens) (hVU : V.1 ≤ U),
          r.app V.1 (a.app V.1 (Z.presheaf.map (homOfLE hVU).op z)) = 0 ∧
            r.app V.1 (b.app V.1 (Z.presheaf.map (homOfLE hVU).op z)) = 0 := by
        intro V hVU
        apply restr_zero_of_rel L t G V
        exact congrArg (fun f => f.app V.1 (Z.presheaf.map (homOfLE hVU).op z)) hab
      have nat : ∀ (f : Z ⟶ _) (V : (pullback (curveOf X L t) ddStructure).affineOpens)
          (hVU : V.1 ≤ U),
          ((Scheme.Modules.pushforward (closedC2 L t)).obj
            ((Scheme.Modules.pullback (closedC2 L t)).obj M)).presheaf.map (homOfLE hVU).op
            (f.app U z) = f.app V.1 (Z.presheaf.map (homOfLE hVU).op z) :=
        fun f V hVU => (congrArg (fun φ => φ z) (f.mapPresheaf.naturality (homOfLE hVU).op)).symm
      refine ⟨Scheme.Modules.eq_zero_of_locally_affine _ _ fun V hVU => ?_,
        Scheme.Modules.eq_zero_of_locally_affine _ _ fun V hVU => ?_⟩
      · exact (nat (a ≫ r) V hVU).trans (hloc V hVU).1
      · exact (nat (b ≫ r) V hVU).trans (hloc V hVU).2
    constructor
    · refine Scheme.Modules.hom_ext _ _ fun U => ?_
      ext z
      exact (key U z).1.trans (by rfl)
    · refine Scheme.Modules.hom_ext _ _ fun U => ?_
      ext z
      exact (key U z).2.trans (by rfl)
  obtain ⟨iota₁, iota₂, hι₁, hι₂, hlift⟩ := exists_eps2_factor e₁ e₂ r hf hex
    (smul2_comp L t _ _ M) (smul2_comp L t _ _ M) (smul2_comp L t _ _ M) (smul2_comp L t _ _ M)
    (fun a b h => (hT a b h).1) (fun a b h => (hT a b h).2)
  refine ⟨hepi, iota₁, iota₂, hι₁, hι₂, ?_⟩
  set σ := pullbackGlobalSections G L t
  have hσ : r.app ⊤ σ = 0 := by
    have h : ((Scheme.Modules.pullbackCongr hG).hom.app L).app ⊤
        (((Scheme.Modules.pullbackComp (closedC2 L t) G).hom.app L).app ⊤
          (pullbackGlobalSections (closedC2 L t) _ σ)) = 0 := by
      rw [SectionsEqualizer.pullbackGlobalSections_comp,
        SectionsEqualizer.pullbackGlobalSections_congr, curveι_t_eq_zero]
    have h' := iso_app_top_eq_zero ((Scheme.Modules.pullbackComp (closedC2 L t) G).app L) _
      (iso_app_top_eq_zero ((Scheme.Modules.pullbackCongr hG).app L) _ h)
    rw [SectionsEqualizer.pullbackGlobalSections_unit] at h'
    exact h'
  obtain ⟨k₁, k₂, hk⟩ := hlift (homOfTop M σ)
    ((homOfTop_comp_eq _ _ σ r).trans (hom_ext_top _ _
      ((homOfTop_top _ _).trans (by rw [hσ]; rfl))))
  refine ⟨(Nat.phiIso (closedC2 L t) G (curveι L t) hG L).hom.app ⊤
      (k₁.val.app (Opposite.op ⊤) (oneTop _)),
    (Nat.phiIso (closedC2 L t) G (curveι L t) hG L).hom.app ⊤
      (k₂.val.app (Opposite.op ⊤) (oneTop _)), ?_⟩
  refine Eq.trans ?_
    ((congrArg (fun f => f.val.app (Opposite.op ⊤) (oneTop _)) hk).trans (homOfTop_top _ σ))
  exact congrArg₂ (· + ·)
    (congrArg (fun x => iota₁.app ⊤ x)
      (inv_hom_app' (Nat.phiIso (closedC2 L t) G (curveι L t) hG L) ⊤ _))
    (congrArg (fun x => iota₂.app ⊤ x)
      (inv_hom_app' (Nat.phiIso (closedC2 L t) G (curveι L t) hG L) ⊤ _))

/-- **`NTransAdd`, unconditionally for invertible `L`.** -/
theorem nTransAdd [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L] :
    NTransAdd L :=
  nTransAdd_of_decomp L (twoParamDecomp L)

end Geo

end TPD
end InfBN
end AbelianPetri
