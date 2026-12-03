/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.KLRiemannRoch
import StacksFrontier.AlgebraicGeometry.PullbackSections.Qcqs
import StacksFrontier.AlgebraicGeometry.Variety.SeparatingPointsTangentVectors.DegreeTwoClassification

/-!
# `H⁰` along `Spec ℂ[ε] → Spec ℂ`

`sectionsDualBaseChange`: for `C` quasi-compact and quasi-separated over `ℂ`, `F` quasi-coherent
and any cartesian square `Z → C`, `Z → Spec ℂ[ε]`, the canonical map
`Γ(Spec ℂ[ε]) ⊗_{Γ(Spec ℂ)} Γ(C, F) → Γ(Z, p^* F)`, `b ⊗ a ↦ b • p^* a`, is an isomorphism.
It is Stacks 02KH in degree zero (`exists_linearEquiv_sections_baseChange`), `ℂ → ℂ[ε]` flat.
`trivialH0` follows. Linear deformations are directions (`linearIsDirection_of`) and the
Brill–Noether pieces carry their tangent data (`existsPiecesWithTangents_of`) from named statements.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.AlgebraicGeometry.SectionsBaseChange
open scoped TensorProduct

namespace AbelianPetri
namespace Sard

open InfBN

/-- `Spec ℂ[ε] → Spec ℂ` is flat (`ℂ[ε]` is free over `ℂ`). -/
instance flat_dualStructure : Flat dualStructure := by
  rw [Flat.SpecMap_iff]
  exact RingHom.flat_algebraMap_iff.mpr inferInstance

/-- **Sections dual base change** (Stacks 02KH, degree 0, along `ℂ → ℂ[ε]`). -/
theorem sectionsDualBaseChange {C : Scheme.{0}} (fC : C ⟶ Spec (.of ℂ)) [CompactSpace C]
    [QuasiSeparatedSpace C] (F : C.Modules) [F.IsQuasicoherent] {Z : Scheme.{0}} {p : Z ⟶ C}
    {k : Z ⟶ Spec (.of (DualNumber ℂ))} (H : IsPullback p k fC dualStructure) :
    letI := baseAlgebra dualStructure
    letI := baseModule fC F ⊤
    letI := baseModule (p ≫ fC) ((Scheme.Modules.pullback p).obj F) ⊤
    letI := baseModule k ((Scheme.Modules.pullback p).obj F) ⊤
    letI := baseTower H ((Scheme.Modules.pullback p).obj F) ⊤
    ∃ e : Γ(Spec (.of (DualNumber ℂ)), ⊤) ⊗[Γ(Spec (.of ℂ), ⊤)] Γ(F, ⊤)
        ≃ₗ[Γ(Spec (.of (DualNumber ℂ)), ⊤)] Γ((Scheme.Modules.pullback p).obj F, ⊤),
      ∀ b a, e (b ⊗ₜ a) = b • pullbackGlobal p F a := by
  obtain ⟨e, he⟩ := exists_linearEquiv_sections_baseChange H F
  exact ⟨e, fun b a => by rw [he, pullbackSectionsHom_top]; rfl⟩

/-- `Γ(Spec ℂ, ⊤)` is a field. -/
theorem isField_ΓSpecℂ : IsField Γ(Spec (.of ℂ), ⊤) :=
  MulEquiv.isField (Field.toIsField ℂ)
    (Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv.toMulEquiv

/-- `h⁰` over `ℂ` is the dimension over `Γ(Spec ℂ, ⊤)` of the global sections, with the scalars
given by the structure morphism. -/
theorem finrank_h0 {Y : Scheme.{0}} (g : Y ⟶ Spec (.of ℂ)) (G : Y.Modules) :
    letI := baseModule g G ⊤
    Module.finrank ℂ (cohomologyOverField ℂ g G 0) =
      Module.finrank Γ(Spec (.of ℂ), ⊤) Γ(G, ⊤) := by
  letI := baseModule g G ⊤
  rw [(cohomologyOverFieldZeroIsoSections ℂ g G).toLinearEquiv.finrank_eq]
  exact congrArg Cardinal.toNat (rank_eq_of_equiv_equiv (Scheme.ΓSpecIso (.of ℂ)).inv.hom
    (AddEquiv.refl _) (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of ℂ)).inv)
    fun r m => by
      change ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ g.appTop).hom r • (show Γ(G, ⊤) from m) =
        (g.appLE ⊤ ⊤ (le_preimage_top g ⊤)).hom ((Scheme.ΓSpecIso (.of ℂ)).inv.hom r) •
          (show Γ(G, ⊤) from m)
      rw [appLE_top_top_eq_appTop]
      rfl)

/-- `Γ(Spec ℂ[ε], ⊤)` has dimension `2` over `Γ(Spec ℂ, ⊤)`. -/
theorem finrank_ΓSpecDual :
    letI := baseAlgebra dualStructure
    Module.finrank Γ(Spec (.of ℂ), ⊤) Γ(Spec (.of (DualNumber ℂ)), ⊤) = 2 := by
  letI := baseAlgebra dualStructure
  rw [← finrank_dualNumber ℂ]
  refine congrArg Cardinal.toNat (rank_eq_of_equiv_equiv (Scheme.ΓSpecIso (.of ℂ)).hom.hom
    (Scheme.ΓSpecIso (.of (DualNumber ℂ))).commRingCatIsoToRingEquiv.toAddEquiv
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of ℂ)).hom) fun r m => ?_)
  have hn := congrArg (fun φ => φ.hom r) (Scheme.ΓSpecIso_naturality
    (CommRingCat.ofHom (algebraMap ℂ (DualNumber ℂ))))
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
    CommRingCat.hom_ofHom] at hn
  change (Scheme.ΓSpecIso (.of (DualNumber ℂ))).hom.hom
      ((dualStructure.appLE ⊤ ⊤ (le_preimage_top dualStructure ⊤)).hom r * m) =
    (Scheme.ΓSpecIso (.of ℂ)).hom.hom r • (Scheme.ΓSpecIso (.of (DualNumber ℂ))).hom.hom m
  rw [appLE_top_top_eq_appTop, map_mul, hn]
  exact (Algebra.smul_def _ _).symm

/-- **`TrivialH0`**: `h⁰(C × Spec ℂ[ε], pr₁^* F) = 2 h⁰(C, F)`. -/
theorem trivialH0 : TrivialH0 := by
  intro C fC _ F _ Z e f hf
  haveI : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace fC
  haveI : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated fC
  haveI : F.IsQuasicoherent := Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule F
  have H : IsPullback (e.hom ≫ pullback.fst fC dualStructure)
      (e.hom ≫ pullback.snd fC dualStructure) fC dualStructure :=
    IsPullback.of_iso_pullback ⟨by simp [pullback.condition]⟩ e rfl rfl
  have hf' : f = (e.hom ≫ pullback.fst fC dualStructure) ≫ fC := by
    rw [hf, Category.assoc, pullback.condition]
  subst hf
  rw [hf', finrank_h0, finrank_h0]
  obtain ⟨E, -⟩ := sectionsDualBaseChange fC F H
  letI := baseAlgebra dualStructure
  letI := baseModule fC F ⊤
  letI := baseModule ((e.hom ≫ pullback.fst fC dualStructure) ≫ fC)
    ((Scheme.Modules.pullback (e.hom ≫ pullback.fst fC dualStructure)).obj F) ⊤
  letI := baseModule (e.hom ≫ pullback.snd fC dualStructure)
    ((Scheme.Modules.pullback (e.hom ≫ pullback.fst fC dualStructure)).obj F) ⊤
  haveI := baseTower H ((Scheme.Modules.pullback (e.hom ≫ pullback.fst fC dualStructure)).obj F) ⊤
  letI : Field Γ(Spec (.of ℂ), ⊤) := isField_ΓSpecℂ.toField
  rw [← (E.restrictScalars Γ(Spec (.of ℂ), ⊤)).finrank_eq, Module.finrank_tensorProduct,
    finrank_ΓSpecDual]

/-! ### Sections of `F[ε]` are `a + ε w` -/

/-- `ε` as a global function on `Spec ℂ[ε]`. -/
noncomputable abbrev epsT : Γ(Spec (.of (DualNumber ℂ)), ⊤) :=
  (Scheme.ΓSpecIso (.of (DualNumber ℂ))).inv.hom DualNumber.eps

theorem ΓSpecDual_hom_smul (r : Γ(Spec (.of ℂ), ⊤)) (m : Γ(Spec (.of (DualNumber ℂ)), ⊤)) :
    (Scheme.ΓSpecIso (.of (DualNumber ℂ))).hom.hom
      ((dualStructure.appLE ⊤ ⊤ (le_preimage_top dualStructure ⊤)).hom r * m) =
    algebraMap ℂ (DualNumber ℂ) ((Scheme.ΓSpecIso (.of ℂ)).hom.hom r) *
      (Scheme.ΓSpecIso (.of (DualNumber ℂ))).hom.hom m := by
  have hn := congrArg (fun φ => φ.hom r) (Scheme.ΓSpecIso_naturality
    (CommRingCat.ofHom (algebraMap ℂ (DualNumber ℂ))))
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
    CommRingCat.hom_ofHom] at hn
  rw [appLE_top_top_eq_appTop, map_mul, hn]

/-- Every function on `Spec ℂ[ε]` is `k₁ + k₂ ε` with `k₁, k₂` constants. -/
theorem ΓSpecDual_decomp (b : Γ(Spec (.of (DualNumber ℂ)), ⊤)) :
    ∃ k₁ k₂ : Γ(Spec (.of ℂ), ⊤),
      b = (dualStructure.appLE ⊤ ⊤ (le_preimage_top dualStructure ⊤)).hom k₁ +
        (dualStructure.appLE ⊤ ⊤ (le_preimage_top dualStructure ⊤)).hom k₂ * epsT := by
  set z := (Scheme.ΓSpecIso (.of (DualNumber ℂ))).hom.hom b
  refine ⟨(Scheme.ΓSpecIso (.of ℂ)).inv.hom z.fst, (Scheme.ΓSpecIso (.of ℂ)).inv.hom z.snd, ?_⟩
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of (DualNumber ℂ))).hom).1
  have hi : ∀ (R : CommRingCat.{0}) (x : R),
      (Scheme.ΓSpecIso R).hom.hom ((Scheme.ΓSpecIso R).inv.hom x) = x := fun R x => by
    rw [← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply]
  have h1 := ΓSpecDual_hom_smul ((Scheme.ΓSpecIso (.of ℂ)).inv.hom z.fst) 1
  have h2 := ΓSpecDual_hom_smul ((Scheme.ΓSpecIso (.of ℂ)).inv.hom z.snd) epsT
  rw [mul_one, map_one, mul_one] at h1
  change z = (Scheme.ΓSpecIso (.of (DualNumber ℂ))).hom.hom (_ + _)
  rw [map_add, h1, h2, hi, hi, epsT, hi]
  ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]

theorem pullbackGlobal_add {W Z : Scheme.{0}} (h : W ⟶ Z) (F : Z.Modules) (a b : Γ(F, ⊤)) :
    pullbackGlobal h F (a + b) = pullbackGlobal h F a + pullbackGlobal h F b :=
  (pullbackUnitSections h F ⊤).map_add a b

theorem pullbackGlobal_zero {W Z : Scheme.{0}} (h : W ⟶ Z) (F : Z.Modules) :
    pullbackGlobal h F 0 = 0 :=
  (pullbackUnitSections h F ⊤).map_zero

/-- **Sections of `F[ε]`**: every global section of `p^* F` on `Z = C × Spec ℂ[ε]` is
`p^* a + ε p^* w` (from `sectionsDualBaseChange`). -/
theorem exists_eps_decomp {C : Scheme.{0}} (fC : C ⟶ Spec (.of ℂ)) [CompactSpace C]
    [QuasiSeparatedSpace C] (F : C.Modules) [F.IsQuasicoherent] {Z : Scheme.{0}} {p : Z ⟶ C}
    {k : Z ⟶ Spec (.of (DualNumber ℂ))} (H : IsPullback p k fC dualStructure)
    (σ : Γ((Scheme.Modules.pullback p).obj F, ⊤)) :
    ∃ a w : Γ(F, ⊤), σ = pullbackGlobal p F a + k.appTop.hom epsT • pullbackGlobal p F w := by
  obtain ⟨E, hE⟩ := sectionsDualBaseChange fC F H
  letI := baseAlgebra dualStructure
  letI := baseModule fC F ⊤
  letI := baseModule (p ≫ fC) ((Scheme.Modules.pullback p).obj F) ⊤
  letI := baseModule k ((Scheme.Modules.pullback p).obj F) ⊤
  have hpg : ∀ a, pullbackGlobal p F a = pullbackUnitSections p F ⊤ a := fun _ => rfl
  -- the scalars of `Γ(Spec ℂ)` on `Γ(F)`, pulled back, are those of `Γ(Z)`
  have hsm : ∀ (r : Γ(Spec (.of ℂ), ⊤)) (m : Γ(F, ⊤)),
      pullbackGlobal p F (r • m) =
        (k.appTop.hom ((dualStructure.appLE ⊤ ⊤ (le_preimage_top dualStructure ⊤)).hom r)) •
          pullbackGlobal p F m := by
    intro r m
    rw [hpg, hpg]
    change pullbackUnitSections p F ⊤ ((fC.appLE ⊤ ⊤ (le_preimage_top fC ⊤)).hom r • m) = _
    rw [pullbackUnitSections_smul, appLE_top_top_eq_appTop, appLE_top_top_eq_appTop]
    congr 1
    change (fC.appTop ≫ p.appTop).hom r = (dualStructure.appTop ≫ k.appTop).hom r
    rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, H.w]
  have key : ∀ x, ∃ a w : Γ(F, ⊤),
      E x = pullbackGlobal p F a + k.appTop.hom epsT • pullbackGlobal p F w := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, 0, by rw [map_zero, pullbackGlobal_zero, smul_zero, add_zero]⟩
    | tmul b m =>
      obtain ⟨k₁, k₂, rfl⟩ := ΓSpecDual_decomp b
      refine ⟨k₁ • m, k₂ • m, ?_⟩
      rw [hE, hsm, hsm]
      change ((k.appLE ⊤ ⊤ (le_preimage_top k ⊤)).hom
        ((dualStructure.appLE ⊤ ⊤ (le_preimage_top dualStructure ⊤)).hom k₁ +
          (dualStructure.appLE ⊤ ⊤ (le_preimage_top dualStructure ⊤)).hom k₂ * epsT) : Γ(Z, ⊤)) •
          pullbackGlobal p F m = _
      rw [appLE_top_top_eq_appTop, map_add, map_mul, add_smul, mul_smul, smul_comm]
    | add x y hx hy =>
      obtain ⟨a, w, hxw⟩ := hx
      obtain ⟨a', w', hyw⟩ := hy
      refine ⟨a + a', w + w', ?_⟩
      rw [map_add, hxw, hyw, pullbackGlobal_add, pullbackGlobal_add, smul_add]
      abel
  obtain ⟨a, w, h⟩ := key (E.symm σ)
  exact ⟨a, w, by rw [← h, LinearEquiv.apply_symm_apply]⟩

/-- The zero scheme does not change under multiplication by a unit. -/
theorem span_le_of_smul {X : Scheme.{0}} (M : X.Modules) (r : Γ(X, ⊤)) (t : Γ(M, ⊤))
    (U : X.affineOpens) :
    Ideal.span {a : Γ(X, U.1) | ∃ φ : Γ(M, U.1) →ₗ[Γ(X, U.1)] Γ(X, U.1),
      a = φ (M.presheaf.map (homOfLE le_top).op (r • t))} ≤
    Ideal.span {a : Γ(X, U.1) | ∃ φ : Γ(M, U.1) →ₗ[Γ(X, U.1)] Γ(X, U.1),
      a = φ (M.presheaf.map (homOfLE le_top).op t)} := by
  rw [Ideal.span_le]
  rintro a ⟨φ, rfl⟩
  rw [Scheme.Modules.map_smul, φ.map_smul, smul_eq_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨φ, rfl⟩)

theorem zeroScheme_unit_smul {X : Scheme.{0}} (M : X.Modules) {r : Γ(X, ⊤)} (hr : IsUnit r)
    (t : Γ(M, ⊤)) :
    Stacks.RegularSectionSequence.zeroScheme X M (r • t) =
      Stacks.RegularSectionSequence.zeroScheme X M t := by
  unfold Stacks.RegularSectionSequence.zeroScheme
  congr 1
  funext U
  refine le_antisymm (span_le_of_smul M r t U) ?_
  have := span_le_of_smul M (↑hr.unit⁻¹) (r • t) U
  rwa [smul_smul, show (↑hr.unit⁻¹ : Γ(X, ⊤)) * r = 1 from hr.val_inv_mul, one_smul] at this

/-! ### Linear deformations are directions -/

/-- **The closed fibre of `V(a + ε w)` is `V(a)`**: if the zero scheme in `X[ε]` of
`p^* a + ε p^* w` is (over `X[ε]`) an embedded first-order deformation of `C_t`, then `a` and `t`
have the same zero scheme in `X` (true for `L` invertible: the zero scheme of an invertible
module's section commutes with the base change `X → X[ε]`, and `C_t = Z ×_{X[ε]} X` inside `X`
by `v.isPullback` and `v.compat`). -/
def ZeroSchemeClosedFibre : Prop :=
  ∀ (X : Over (Spec (.of ℂ))) (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
    (t : Γ(L, ⊤)) (v : EmbeddedFirstOrder X L t) (a w : Γ(L, ⊤)),
    (∃ e : v.Z ≅ (Stacks.RegularSectionSequence.zeroScheme (pullback X.hom dualStructure) (epsBundle X L)
        (pullbackGlobal (pullback.fst X.hom dualStructure) L a +
          epsFn X • pullbackGlobal (pullback.fst X.hom dualStructure) L w)).subscheme,
      e.hom ≫ (Stacks.RegularSectionSequence.zeroScheme (pullback X.hom dualStructure) (epsBundle X L)
        (pullbackGlobal (pullback.fst X.hom dualStructure) L a +
          epsFn X • pullbackGlobal (pullback.fst X.hom dualStructure) L w)).subschemeι = v.ι) →
    Stacks.RegularSectionSequence.zeroScheme X.left L a =
      Stacks.RegularSectionSequence.zeroScheme X.left L t

/-- **Sections of an invertible module with the same zero scheme differ by a unit**, on an
integral scheme (locally `a = u t` in a domain, `u` a unit since the ideals agree; if `t = 0` the
zero scheme is everything and `a = 0`). -/
def SameZeroSchemeUnit : Prop :=
  ∀ (Y : Scheme.{0}) [IsIntegral Y] (M : Y.Modules) [Stacks.Ample.IsInvertibleModule Y M]
    (a t : Γ(M, ⊤)), Stacks.RegularSectionSequence.zeroScheme Y M a =
      Stacks.RegularSectionSequence.zeroScheme Y M t → ∃ r : Γ(Y, ⊤), IsUnit r ∧ a = r • t

theorem pullbackGlobal_smul {W Z : Scheme.{0}} (h : W ⟶ Z) (F : Z.Modules) (r : Γ(Z, ⊤))
    (a : Γ(F, ⊤)) : pullbackGlobal h F (r • a) = h.appTop.hom r • pullbackGlobal h F a :=
  pullbackUnitSections_smul h F ⊤ r a

variable {X : Over (Spec (.of ℂ))} {L : X.left.Modules} {n : ℕ}

/-- **`LinearIsDirection` for `L` invertible**, from the two zero-scheme statements. -/
theorem linearIsDirection_of [Stacks.Ample.IsInvertibleModule X.left L]
    (h1 : ZeroSchemeClosedFibre) (h2 : SameZeroSchemeUnit) : LinearIsDirection X L n := by
  intro hi hp b hb c _ v ⟨s, e, he⟩
  haveI := hi
  haveI := hp
  haveI : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  haveI : QuasiSeparatedSpace X.left := quasiSeparatedSpace_of_quasiSeparated X.hom
  haveI : L.IsQuasicoherent := Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule L
  obtain ⟨a, w, rfl⟩ :=
    exists_eps_decomp X.hom L (IsPullback.of_hasPullback X.hom dualStructure) s
  have hz := h1 X L (comb X L b c) v a w ⟨e, he⟩
  obtain ⟨r, hr, rfl⟩ := h2 X.left L a (comb X L b c) hz
  obtain ⟨u, hu⟩ := hb.1 ((↑hr.unit⁻¹ : Γ(X.left, ⊤)) • w)
  refine ⟨u, ?_⟩
  set q := pullback.fst X.hom dualStructure
  have hr' : IsUnit (q.appTop.hom r) := hr.map _
  have hsec : pullbackGlobal q L (r • comb X L b c) +
      (pullback.snd X.hom dualStructure).appTop.hom epsT • pullbackGlobal q L w =
      q.appTop.hom r • sectionEps X L b c u := by
    rw [sectionEps, ← hu, pullbackGlobal_smul, pullbackGlobal_smul, smul_add, smul_comm _ (epsFn X),
      smul_smul (q.appTop.hom r), ← map_mul, hr.mul_val_inv, map_one, one_smul]
    rfl
  have hZ := zeroScheme_unit_smul (epsBundle X L) hr' (sectionEps X L b c u)
  rw [← hsec] at hZ
  rw [LinearDirection, ← hZ]
  exact ⟨e, he⟩

/-! ### Pieces with tangents: an upper bound and a lower bound -/

open Stacks.Zeta

/-- **`h⁰(A_ε) ≤ 2 h⁰(A)`** for an invertible `A_ε` on a first-order deformation restricting to
`A = 𝒪_C(D)` (from `0 → ε A_ε → A_ε → A → 0` and `ε A_ε ≅ A`, `Z` flat over `ℂ[ε]`). -/
def H0EpsUpperBound : Prop :=
  ∀ (X : Over (Spec (.of ℂ))) (L : X.left.Modules) (t : Γ(L, ⊤))
    [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (v : EmbeddedFirstOrder X L t)
    (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (Aε : v.Z.Modules), Stacks.Ample.IsInvertibleModule v.Z Aε →
    Nonempty ((Scheme.Modules.pullback v.j).obj Aε ≅ lineBundle L t D) →
    Module.finrank ℂ (cohomologyOverField ℂ (v.ι ≫ pullback.fst X.hom dualStructure ≫ X.hom)
      Aε 0) ≤ 2 * h0 (curveOf X L t) D

/-- **`A_ε` has at least the sections of `𝒪(D) ⊗ ℂ[ε]`**: an invertible extension with
`h⁰(A_ε) ≥ 2 h⁰(D)`. What a `ℂ[ε]`-point of the stratum `W^r_d` (rank of the pushforward
constant `= r + 1`) gives along its deformation. -/
def ExtendsAtLeast {t : Γ(L, ⊤)}
    [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (v : EmbeddedFirstOrder X L t)
    (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ) :
    Prop :=
  ∃ Aε : v.Z.Modules, Stacks.Ample.IsInvertibleModule v.Z Aε ∧
    Nonempty ((Scheme.Modules.pullback v.j).obj Aε ≅ lineBundle L t D) ∧
    2 * h0 (curveOf X L t) D ≤
      Module.finrank ℂ (cohomologyOverField ℂ (v.ι ≫ pullback.fst X.hom dualStructure ≫ X.hom)
        Aε 0)

theorem extendsWithSections_of_atLeast (hU : H0EpsUpperBound) {t : Γ(L, ⊤)}
    [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    {v : EmbeddedFirstOrder X L t}
    {D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ}
    (h : ExtendsAtLeast v D) : ExtendsWithSections v D := by
  obtain ⟨Aε, hA, hj, hle⟩ := h
  exact ⟨Aε, hA, hj, le_antisymm (hU X L t v D Aε hA hj) hle⟩

variable (X L n) in
/-- **A Brill–Noether stratum with tangent lower bounds**: `PieceWithTangents` with
`ExtendsWithSections` weakened to `ExtendsAtLeast` (the inequality the stratum's `ℂ[ε]`-points
give; the reverse inequality is `H0EpsUpperBound`). -/
structure PieceWithTangentBounds (b : Fin n → Γ(L, ⊤)) (r d : ℕ) where
  W : Scheme.{0}
  s : W ⟶ Spec (.of ℂ)
  ft : LocallyOfFiniteType s
  qc : QuasiCompact s
  p : W ⟶ affSp n
  hover : p ≫ affStr n = s
  cover : ∀ c, FailsWith X L n r d (comb X L b c) →
    ∃ w : Spec (.of ℂ) ⟶ W, w ≫ s = 𝟙 _ ∧ w ≫ p = evalPt c
  realize : ∀ (c : Fin n → ℂ) (w : Spec (.of ℂ) ⟶ W), w ≫ s = 𝟙 _ → w ≫ p = evalPt c →
    IsSmoothCurveOfGenus X L (comb X L b c) (n + 1) ∧
    ∃ (_ : IsProper (curveOf X L (comb X L b c))) (_ : Smooth (curveOf X L (comb X L b c)))
      (_ : IsCurve ℂ (curveOf X L (comb X L b c)))
      (_ : IsLocallyNoetherian
        (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme)
      (D K : ClosedPoint
        (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme →₀ ℤ),
      IsCanonicalDivisor (curveOf X L (comb X L b c)) K ∧
      IsBasePointFree (curveOf X L (comb X L b c)) D ∧
      2 ≤ h0 (curveOf X L (comb X L b c)) D ∧ divDeg D < n ∧
      ¬ Function.Injective (petriMap (curveOf X L (comb X L b c)) D K) ∧
      ∀ (u : Fin n → ℂ), (∃ ξ' : Spec (.of (DualNumber ℂ)) ⟶ W,
          dualClosedPoint ≫ ξ' = w ∧ ξ' ≫ p = dualPt c u) →
        ∀ v : EmbeddedFirstOrder X L (comb X L b c), LinearDirection b c u v →
          ExtendsAtLeast v D

variable (X L n) in
/-- Every stratum has a piece with tangent lower bounds. -/
def ExistsPiecesWithTangentBounds : Prop :=
  ∀ b : Fin n → Γ(L, ⊤), IsCoordBasis X L b → ∀ r d : ℕ, 1 ≤ r → d < n →
    Nonempty (PieceWithTangentBounds X L n b r d)

/-- A piece with tangent lower bounds is a piece with tangents. -/
noncomputable def pieceWithTangents_of (hU : H0EpsUpperBound) {b : Fin n → Γ(L, ⊤)} {r d : ℕ}
    (F : PieceWithTangentBounds X L n b r d) : PieceWithTangents X L n b r d where
  W := F.W
  s := F.s
  ft := F.ft
  qc := F.qc
  p := F.p
  hover := F.hover
  cover := F.cover
  realize c w hws hwp := by
    obtain ⟨hs, i1, i2, i3, i4, D, K, hK, hD, h2, hdeg, hni, hext⟩ := F.realize c w hws hwp
    exact ⟨hs, i1, i2, i3, i4, D, K, hK, hD, h2, hdeg, hni,
      fun u hl v hv => extendsWithSections_of_atLeast hU (hext u hl v hv)⟩

/-- **`ExistsPiecesWithTangents` = lower bounds from the strata + the upper bound.** -/
theorem existsPiecesWithTangents_of (hU : H0EpsUpperBound)
    (hB : ExistsPiecesWithTangentBounds X L n) : ExistsPiecesWithTangents X L n :=
  fun b hb r d hr hd =>
    let ⟨F⟩ := hB b hb r d hr hd
    ⟨pieceWithTangents_of hU F⟩

end Sard
end AbelianPetri
