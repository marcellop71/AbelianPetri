/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.LMDualFree
import StacksFrontier.AlgebraicGeometry.ClosedPushforward.Coherent
import StacksFrontier.AlgebraicGeometry.InvertibleModuleEndomorphismOverField
import StacksFrontier.AlgebraicGeometry.Modules.StalkMono
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.FreeNeighbourhood
import StacksFrontier.AlgebraicGeometry.TwistMapsInvertible.Local
import StacksFrontier.AlgebraicGeometry.AmpleDimensionOne.Basic
import StacksFrontier.AlgebraicGeometry.DevissageNoetherian.Support
import StacksFrontier.AlgebraicGeometry.Chow.ChernComponent.Trivialization

/-!
# `ImageOnCurve` (thesis, proof of Proposizione 3.1)

`imageOnCurve`: for `X` locally Noetherian, every nonzero `φ : E_{C,A} → i_*𝒪_C(K - D)` has
image `i_*𝒪_C(K - D - P)` for an effective `P`, and is onto when `deg P = 0`.

* `isInvertibleModule_of_mono`: a nonzero coherent subsheaf of an invertible module on a smooth
  curve is invertible (stalks: nonzero ideals of a DVR, or the function field);
* `exists_effective_class_of_mono`: an invertible `J ⊆ B` has class `[B] - [P]`, `P ≥ 0`
  (regular meromorphic sections, `P = div c + div s_B - div s_J`);
* `isIso_of_mono_of_iso_invertible`: `P = 0` forces `J = B` (`End(B) = ℂ`);
* `imageOnCurve_of`: the coimage of `φ` is killed by the ideal of `C`, hence `i_*` of a coherent
  subsheaf of `𝒪_C(K - D)` (Stacks 087T, 08KS).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Zeta Opposite TopologicalSpace

namespace AbelianPetri


/-- A nonzero module with an injective linear map into a principal ideal domain is free of rank
one. -/
theorem nonempty_linearEquiv_of_injective {R M : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [AddCommGroup M] [Module R M] (f : M →ₗ[R] R)
    (hf : Function.Injective f) {a : M} (ha : a ≠ 0) : Nonempty (M ≃ₗ[R] R) := by
  let I : Submodule R R := LinearMap.range f
  obtain ⟨b, hb⟩ := (IsPrincipalIdealRing.principal I).principal
  have hb0 : b ≠ 0 := by
    rintro rfl
    have : f a ∈ I := ⟨a, rfl⟩
    rw [hb, Submodule.span_singleton_eq_bot.2 rfl, Submodule.mem_bot] at this
    exact ha (hf (this.trans (map_zero f).symm))
  exact ⟨(LinearEquiv.ofInjective f hf).trans
    ((LinearEquiv.ofEq _ _ hb).trans (LinearEquiv.toSpanNonzeroSingleton R R b hb0).symm)⟩

/-- **A coherent module whose stalks are free of rank one is invertible** (copied from
`AlgebraicGeometry.Scheme.Modules.isInvertibleModule_of_forall_stalk_linearEquiv`, whose module
is not built). -/
theorem isInvertibleModule_of_forall_stalk_linearEquiv' {X : Scheme.{0}} [IsLocallyNoetherian X]
    (M : X.Modules) (hM : _root_.SheafOfModules.IsCoherent M)
    (e : ∀ x : X,
      letI : Module (X.presheaf.stalk x) (ToType (M.presheaf.stalk x)) :=
        PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
          (R := X.presheaf) M.val x
      Nonempty (ToType (M.presheaf.stalk x) ≃ₗ[X.presheaf.stalk x] X.presheaf.stalk x)) :
    Stacks.Ample.IsInvertibleModule X M := by
  open Stacks.AlgebraicGeometry.TwistMapsInvertible in
  refine isInvertibleModule_of_forall_exists_restrict_isoUnit M fun x => ?_
  classical
  let A := ToType (X.presheaf.stalk x)
  let B := ToType (TopCat.Presheaf.stalk (C := RingCat)
    (X.sheaf.obj ⋙ forget₂ CommRingCat RingCat) x)
  let N := ToType (M.presheaf.stalk x)
  let : Module A N :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) M.val x
  let : Module B N :=
    PresheafOfModules.instModuleCarrierStalkRingCatCarrierAbPresheafOpensCarrier M.val x
  let e : N ≃ₗ[A] A := (e x).some
  let eBA : B ≃+* A := SemilinearStalk.commStalkRingEquiv X.sheaf.obj x
  have hsmul (t : B) (n : N) : eBA t • n = t • n :=
    SemilinearStalk.comm_smul_eq X.sheaf.obj x M.val t n
  let eB : N ≃ₗ[B] B :=
    { toFun := fun n => eBA.symm (e n)
      invFun := fun t => e.symm (eBA t)
      left_inv := fun n => by simp
      right_inv := fun t => by simp
      map_add' := fun n n' => by simp
      map_smul' := fun t n => by
        rw [← hsmul, e.map_smul, smul_eq_mul, map_mul, RingEquiv.symm_apply_apply]
        rfl }
  have hstalk : Nonempty (N ≃ₗ[B] (ULift.{0} (Fin 1) →₀ B)) :=
    ⟨eB.trans (Finsupp.uniqueLinearEquiv B (α := ULift.{0} (Fin 1)) B default).symm⟩
  obtain ⟨W, hxW, ⟨eW⟩⟩ :=
    Stacks.SheafOfModules.exists_iso_free_over_of_stalk_iso_free M
      (isFinitePresentation_of_isCoherent M) x 1 hstalk
  exact ⟨W, hxW, ⟨Stacks.Modules.restrictIsoFree W M (ULift.{0} (Fin 1)) eW.symm ≪≫
    Limits.coproductUniqueIso (fun _ : ULift.{0} (Fin 1) => SheafOfModules.unit _)⟩⟩

/-- **A nonzero coherent subsheaf of an invertible module on a smooth curve is invertible**: each
stalk is a nonzero submodule of a free module of rank one over a discrete valuation ring (closed
points) or the function field (generic point). -/
theorem isInvertibleModule_of_mono {C : Scheme.{0}} (g : C ⟶ Spec (.of ℂ)) [Smooth g]
    [IsCurve ℂ g] [IsLocallyNoetherian C] (J B : C.Modules) [Stacks.Ample.IsInvertibleModule C B]
    (hJc : J.IsCoherent) (m : J ⟶ B) [Mono m] (hJ : ¬ IsZero J) :
    Stacks.Ample.IsInvertibleModule C J := by
  have hdim : topologicalKrullDim C = 1 := IsCurve.topologicalKrullDim_eq_one (f := g)
  have hBag : SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 B :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ B).1 ‹_›
  let := Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule B
  -- the generic stalk of `J` is nonzero
  obtain ⟨U, q, hq⟩ := exists_app_ne_zero (𝟙 J) (fun h => hJ ((IsZero.iff_id_eq_zero J).2 h))
  have hq0 : q ≠ 0 := hq
  have hU : U ≠ ⊥ := fun h => hq0 (eq_zero_of_eq_bot J h _)
  have hηU : genericPoint C ∈ U :=
    ((genericPoint_spec C).mem_open_set_iff U.isOpen).mpr
      (by rw [Set.univ_inter, Set.nonempty_iff_ne_empty]
          exact fun h => hU (SetLike.coe_injective h))
  have hmq : m.val.app (op U) q ≠ 0 := fun h =>
    hq0 (Scheme.Modules.injective_app_of_mono m U (h.trans (map_zero _).symm))
  have hgerm : J.presheaf.germ U (genericPoint C) hηU q ≠ 0 := by
    intro h0
    apply hmq
    apply AlgebraicGeometry.injective_generic_germ_of_isTorsionFree B
      (Stacks.AlgebraicGeometry.ReflexiveModules.isTorsionFree_of_isInvertibleModule B) hηU
    refine (stalkLinearMap_germ J B m U (genericPoint C) hηU q).symm.trans ?_
    rw [h0]
    exact (map_zero _).trans (map_zero (ConcreteCategory.hom (B.presheaf.germ U _ hηU))).symm
  refine isInvertibleModule_of_forall_stalk_linearEquiv' J hJc fun x => ?_
  -- every stalk of `J` is nonzero
  have hx0 : ∃ a : J.presheaf.stalk x, a ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hxs : x ∉ SheafOfModules.supp J := fun ⟨a, ha⟩ => ha (hcon a)
    have hcl := Stacks.AlgebraicGeometry.DevissageNoetherian.isClosed_supp_of_isCoherent J hJc
    have hη : genericPoint C ∉ SheafOfModules.supp J :=
      ((genericPoint_spec C).mem_open_set_iff hcl.isOpen_compl).mpr ⟨x, trivial, hxs⟩
    exact hη ⟨_, hgerm⟩
  obtain ⟨a, ha⟩ := hx0
  -- the stalk of `B` is free of rank one
  obtain ⟨W, hxW, t, ht⟩ := Stacks.Divisors.isTrivializedNear_of_isInvertible B x
  let eB := LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton (C.presheaf.stalk x) _ (B.presheaf.germ W x hxW t)) (ht x hxW)
  let f := eB.symm.toLinearMap ∘ₗ stalkLinearMap J B m x
  have hf : Function.Injective f :=
    eB.symm.injective.comp (Scheme.Modules.injective_stalkLinearMap_of_mono m inferInstance x)
  by_cases hxη : x = genericPoint C
  · subst hxη
    let : Field (C.presheaf.stalk (genericPoint C)) := inferInstanceAs (Field C.functionField)
    exact nonempty_linearEquiv_of_injective f hf ha
  · have := IsCurve.isDiscreteValuationRing_stalk_of_isClosed ℂ g
      (Stacks.AlgebraicGeometry.AmpleDimensionOne.isClosed_singleton_of_ne_genericPoint C hdim hxη)
    exact nonempty_linearEquiv_of_injective f hf ha



/-- **An invertible subsheaf `J ⊆ B` of an invertible module on a smooth proper curve has class
`[B] - [P]` for an effective divisor `P`.** With `v_J`, `v_B` the generic values of regular
meromorphic sections `s_J`, `s_B`, write `m_η(v_J) = c v_B`; then
`P = div c + div s_B - div s_J`, and `P ≥ 0` because a local generator of `J` at a closed point
maps into the stalk of `B` there. -/
theorem exists_effective_class_of_mono {C : Scheme.{0}} (g : C ⟶ Spec (.of ℂ)) [IsProper g]
    [Smooth g] [IsCurve ℂ g] [IsLocallyNoetherian C] (J B : C.Modules)
    [SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property J]
    [SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property B]
    (hJ : Stacks.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property J)
    (hB : Stacks.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property B)
    (m : J ⟶ B) [Mono m] (D' : ClosedPoint C →₀ ℤ)
    (hD' : divisorClass g D' = Stacks.SheafOfModules.picardClass C.sheaf.obj
      C.ringCatSheaf.property B hB) :
    ∃ P : ClosedPoint C →₀ ℤ, 0 ≤ P ∧ divisorClass g (D' - P) =
      Stacks.SheafOfModules.picardClass C.sheaf.obj C.ringCatSheaf.property J hJ := by
  obtain ⟨sJ, hsJ⟩ := exists_isRegularMeromorphicSection_of_isIntegral C J
  obtain ⟨sB, hsB⟩ := exists_isRegularMeromorphicSection_of_isIntegral C B
  have hinj := Scheme.Modules.injective_stalkLinearMap_of_mono m inferInstance (genericPoint C)
  set mη := stalkLinearMap J B m (genericPoint C) with hmη
  set c : C.functionField :=
    (genericBasisEquiv C B sB hsB).symm (mη (genericValue C J sJ)) with hcdef
  have hc : mη (genericValue C J sJ) = c • genericValue C B sB := by
    rw [hcdef, ← genericBasisEquiv_apply C B sB hsB, LinearEquiv.apply_symm_apply]
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hc
    exact genericValue_ne_zero C J sJ hsJ (hinj (hc.trans (map_zero mη).symm))
  refine ⟨divOf g hc0 + sectionDivisor g B sB hsB - sectionDivisor g J sJ hsJ, ?_, ?_⟩
  · intro x
    let Z := primeDivisorOfClosedPoint g x
    have hgp : Z.genericPoint = x.1 := PrimeDivisor.genericPoint_ofCoheightOne _ _
    have hdvr : IsDiscreteValuationRing (C.presheaf.stalk Z.genericPoint) :=
      Stacks.BombieriStepanov.isDiscreteValuationRing_stalk_of_coheight_eq_one g _
        (PrimeDivisor.coheight_genericPoint Z)
    obtain ⟨n, hn, b, hb⟩ := (orderOfVanishingMeromorphicData C J sJ hsJ Z).2.1
    have hval : genericValue C J sJ = b • J.presheaf.stalkSpecializes
        ((genericPoint_spec C).specializes (Set.mem_univ Z.genericPoint)) n :=
      meromorphicGenericValue_eq C J sJ _ hb
    have hord : orderOfVanishingMeromorphic C J sJ hsJ Z = C.ord b Z.genericPoint :=
      (orderOfVanishingMeromorphicData C J sJ hsJ Z).2.2 n hn b hb
    have hb0 : b ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hval
      exact genericValue_ne_zero C J sJ hsJ hval
    have ha0 : b⁻¹ * c ≠ 0 := mul_ne_zero (inv_ne_zero hb0) hc0
    have hmem : (b⁻¹ * c) • genericValue C B sB ∈ Set.range (B.presheaf.stalkSpecializes
        ((genericPoint_spec C).specializes (Set.mem_univ Z.genericPoint))) := by
      refine ⟨stalkLinearMap J B m Z.genericPoint n, ?_⟩
      rw [← stalkLinearMap_stalkSpecializes, mul_smul, ← hc, ← map_smul, hval, smul_smul,
        inv_mul_cancel₀ hb0, one_smul]
    have h := (mem_range_stalkSpecializes_iff C B sB hsB Z ha0).1 hmem
    have hmul : C.ord c Z.genericPoint =
        C.ord b Z.genericPoint + C.ord (b⁻¹ * c) Z.genericPoint := by
      rw [← Scheme.ord_mul hb0 ha0, ← mul_assoc, mul_inv_cancel₀ hb0, one_mul]
    simp only [Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply, Finsupp.coe_zero,
      Pi.zero_apply]
    rw [divOf_apply, sectionDivisor_apply, sectionDivisor_apply, ← hgp]
    change 0 ≤ C.ord c Z.genericPoint + orderOfVanishingMeromorphic C B sB hsB Z -
      orderOfVanishingMeromorphic C J sJ hsJ Z
    rw [hord, hmul]
    linarith
  · rw [← divisorClass_sectionDivisor g J sJ hsJ hJ, map_sub, map_sub, map_add, divisorClass_divOf,
      hD', ← divisorClass_sectionDivisor g B sB hsB hB]
    abel



/-- **A nonzero coherent subsheaf of `𝒪_C(D')` is `𝒪_C(D' - P)` for an effective `P`**, on a
smooth proper curve over `ℂ`. -/
def CurveSubLineBundle : Prop :=
  ∀ {C : Scheme.{0}} (g : C ⟶ Spec (.of ℂ)) [IsProper g] [Smooth g] [IsCurve ℂ g]
    [IsLocallyNoetherian C] (D' : ClosedPoint C →₀ ℤ) (J : C.Modules)
    (m : J ⟶ (Stacks.Picard.picardRepresentative _ (divisorClass g D')).obj), Mono m →
    J.IsCoherent → ¬ IsZero J →
    ∃ P, 0 ≤ P ∧
      Nonempty (J ≅ (Stacks.Picard.picardRepresentative _ (divisorClass g (D' - P))).obj) ∧
      (P = 0 → IsIso m)

theorem eq_zero_of_nonneg_of_divDeg {C : Scheme.{0}} {P : ClosedPoint C →₀ ℤ} (hP : 0 ≤ P)
    (h : divDeg P = 0) : P = 0 := by
  unfold divDeg at h
  rw [Finsupp.sum] at h
  have hnn : ∀ x ∈ P.support, 0 ≤ P x := fun x _ => hP x
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h
  ext x
  by_cases hx : x ∈ P.support
  · exact this x hx
  · simpa using hx

/-- The class part of `CurveSubLineBundle`: the subsheaf is `𝒪_C(D' - P)` up to isomorphism. -/
def CurveSubLineBundleClass : Prop :=
  ∀ {C : Scheme.{0}} (g : C ⟶ Spec (.of ℂ)) [IsProper g] [Smooth g] [IsCurve ℂ g]
    [IsLocallyNoetherian C] (D' : ClosedPoint C →₀ ℤ) (J : C.Modules)
    (m : J ⟶ (Stacks.Picard.picardRepresentative _ (divisorClass g D')).obj), Mono m →
    J.IsCoherent → ¬ IsZero J →
    ∃ P, 0 ≤ P ∧ Nonempty (J ≅ (Stacks.Picard.picardRepresentative _ (divisorClass g (D' - P))).obj)

/-- **A mono between isomorphic invertible modules on a proper integral scheme over `ℂ` is an
isomorphism**: up to the isomorphism it is an endomorphism, a nonzero scalar. -/
theorem isIso_of_mono_of_iso_invertible {C : Scheme.{0}} (g : C ⟶ Spec (.of ℂ)) [IsProper g]
    [IsIntegral C] (B : C.Modules)
    [SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 B]
    {J : C.Modules} (m : J ⟶ B) [Mono m] (f : J ≅ B) : IsIso m := by
  have : IsIso ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ g.appTop) := isIso_globalSections_of_isAlgClosed ℂ g
  let := modulesLinearOverField ℂ g
  obtain ⟨c, hc⟩ := exists_eq_smul_id_of_isInvertible ℂ g B (f.inv ≫ m)
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul ℂ (𝟙 B)] at hc
    have hm' : Mono (f.inv ≫ m) := mono_comp _ _
    rw [hc] at hm'
    have hz : IsZero B := IsZero.of_mono_zero B B
    exact id_ne_zero_of_isInvertible ℂ g B (hz.eq_of_src _ _)
  have hm : m = f.hom ≫ (c • 𝟙 B) := by rw [← hc, Iso.hom_inv_id_assoc]
  have : IsIso (c • 𝟙 B) := ⟨c⁻¹ • 𝟙 B, by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, mul_inv_cancel₀ hc0,
      one_smul],
    by rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, inv_mul_cancel₀ hc0,
      one_smul]⟩
  rw [hm]
  infer_instance

theorem curveSubLineBundle_of (h : CurveSubLineBundleClass) : CurveSubLineBundle := by
  intro C g _ _ _ _ D' J m hm hJc hJ
  obtain ⟨P, hP, ⟨f⟩⟩ := h g D' J m hm hJc hJ
  refine ⟨P, hP, ⟨f⟩, fun hP0 => ?_⟩
  subst hP0
  let A := Stacks.Picard.picardRepresentative _ (divisorClass g D')
  have hAst : Stacks.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property A.obj :=
    A.property
  have hAag : SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 A.obj :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A.obj).1 hAst
  rw [sub_zero] at f
  exact isIso_of_mono_of_iso_invertible g A.obj m f

/-- **`CurveSubLineBundleClass` holds.** -/
theorem curveSubLineBundleClass : CurveSubLineBundleClass := by
  intro C g _ _ _ _ D' J m hm hJc hJ
  let A := Stacks.Picard.picardRepresentative _ (divisorClass g D')
  have hAst : Stacks.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property A.obj :=
    A.property
  have : Stacks.Ample.IsInvertibleModule C A.obj := A.property
  have hJinv : Stacks.Ample.IsInvertibleModule C J := isInvertibleModule_of_mono g J A.obj hJc m hJ
  have hJst : Stacks.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property J := hJinv
  have : SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property J :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ J).1 hJst
  have : SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property A.obj :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A.obj).1 hAst
  obtain ⟨P, hP, hcl⟩ := exists_effective_class_of_mono g J A.obj hJst hAst m D'
    (Stacks.Picard.classOf_picardRepresentative _ _).symm
  let A' := Stacks.Picard.picardRepresentative _ (divisorClass g (D' - P))
  refine ⟨P, hP, ?_⟩
  exact (Stacks.SheafOfModules.picardClass_eq_iff _ _ J A'.obj hJst A'.property).1
    (hcl.symm.trans (Stacks.Picard.classOf_picardRepresentative _ _).symm)

variable (X : Over (Spec (.of ℂ))) (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- **`ImageOnCurve` from `CurveSubLineBundle`**, on a locally Noetherian `X`. -/
theorem imageOnCurve_of [IsLocallyNoetherian X.left] (hcore : CurveSubLineBundle) :
    ImageOnCurve X L := by
  intro t _ _ _ _ D K s hD hs φ hφ
  set i := curveι L t
  -- coherence of `E`
  have hM := pushedCoherent X L t D
  have hT := trivialSheaf_isCoherent X.left (h0 (curveOf X L t) D)
  have hKc : (lmDual _ s).IsCoherent :=
    @SheafOfModules.kernel_isCoherent _ _ _ _ _ hT hM (evalMap _ s)
  have hEc : (lmE _ s).IsCoherent :=
    @Stacks.AlgebraicGeometry.ReflexiveEquivalence.isCoherent_dualSheaf _ _ _ hKc
  have hB := pushedCoherent X L t (K - D)
  -- the image `Q` of `φ`
  have hKφ : (kernel φ).IsCoherent := @SheafOfModules.kernel_isCoherent _ _ _ _ _ hEc hB φ
  have hQc : (Abelian.coimage φ).IsCoherent :=
    @SheafOfModules.cokernel_isCoherent _ _ _ _ _ hKφ hEc (kernel.ι φ)
  let ι : Abelian.coimage φ ⟶ pushedLineBundle L t (K - D) :=
    Abelian.coimageImageComparison φ ≫ Abelian.image.ι φ
  have hfac : Abelian.coimage.π φ ≫ ι = φ := Abelian.coimage_image_factorisation φ
  have hQ : ¬ IsZero (Abelian.coimage φ) := fun h => hφ (by rw [← hfac, h.eq_of_src ι 0,
    comp_zero])
  -- `Q` is killed by the ideal of `C`
  have hann : ∀ (U : X.left.Opens) (a : Γ(X.left, U)), (i.app U).hom a = 0 →
      ∀ q : Γ(Abelian.coimage φ, U), a • q = 0 := by
    intro U a ha q
    have hpush := (Stacks.ClosedImmersion.pushforward_essImage_iff i
      (pushedLineBundle L t (K - D))).1 ((Scheme.Modules.pushforward i).obj_mem_essImage _)
    have : Mono ι := by
      change Mono (Abelian.coimageImageComparison φ ≫ Abelian.image.ι φ); infer_instance
    apply Scheme.Modules.injective_app_of_mono ι U
    rw [Scheme.Modules.Hom.app_smul, map_zero]
    exact hpush U a ha _
  obtain ⟨G, hGc, ⟨e⟩⟩ := @AlgebraicGeometry.exists_isCoherent_pushforward_iso_of_smul_eq_zero
    _ _ i _ _ (Abelian.coimage φ) hQc hann
  have hfull := Stacks.ClosedImmersion.full_pushforward i
  have hfaith := Stacks.ClosedImmersion.faithful_pushforward i
  let m : G ⟶ (Stacks.Picard.picardRepresentative _ (divisorClass (curveOf X L t) (K - D))).obj :=
    (Scheme.Modules.pushforward i).preimage (e.hom ≫ ι)
  have hm : (Scheme.Modules.pushforward i).map m = e.hom ≫ ι :=
    (Scheme.Modules.pushforward i).map_preimage _
  have hιm : Mono ι := by
    change Mono (Abelian.coimageImageComparison φ ≫ Abelian.image.ι φ); infer_instance
  have hmono : Mono m := by
    apply (Scheme.Modules.pushforward i).mono_of_mono_map
    rw [hm]; exact @mono_comp _ _ _ _ _ e.hom inferInstance ι hιm
  have hGz : ¬ IsZero G := fun h => hQ (by
    exact IsZero.of_iso (Functor.map_isZero _ h) e.symm)
  obtain ⟨P, hP, ⟨f⟩, hP0⟩ := hcore (curveOf X L t) (K - D) G m hmono hGc hGz
  have hπ : Epi (Abelian.coimage.π φ) := inferInstance
  have hiso : IsIso (e.symm ≪≫ (Scheme.Modules.pushforward i).mapIso f).hom := Iso.isIso_hom _
  refine ⟨P, hP, Abelian.coimage.π φ ≫ (e.symm ≪≫ (Scheme.Modules.pushforward i).mapIso f).hom,
    @epi_comp _ _ _ _ _ _ hπ _ (@IsIso.epi_of_iso _ _ _ _ _ hiso), fun hdeg => ?_⟩
  have := hP0 (eq_zero_of_nonneg_of_divDeg hP hdeg)
  have h0 : IsIso ((Scheme.Modules.pushforward i).map m) := Functor.map_isIso _ m
  rw [hm] at h0
  have h2 : IsIso ι := @IsIso.of_isIso_comp_left _ _ _ _ _ e.hom ι _ h0
  rw [← hfac]
  exact @epi_comp _ _ _ _ _ _ hπ _ (@IsIso.epi_of_iso _ _ _ _ _ h2)


/-- **`ImageOnCurve` holds** on a locally Noetherian `X` (as in the main theorem, where `X` is of
finite type over `ℂ`). -/
theorem imageOnCurve [IsLocallyNoetherian X.left] : ImageOnCurve X L :=
  imageOnCurve_of X L (curveSubLineBundle_of curveSubLineBundleClass)


end AbelianPetri
