/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.LMStable
import StacksFrontier.AlgebraicGeometry.Duality.LocallyFreeTwist
import StacksFrontier.AlgebraicGeometry.CohomologyZeroLinear.UnitHom
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.DualSectionsInfinitesimal
import StacksFrontier.AlgebraicGeometry.ProjectionFormula.HigherDirectImageFiniteLocallyFree
import StacksFrontier.AlgebraicGeometry.DerivedVarieties.ExternalTensor.Basic
import StacksFrontier.AlgebraicGeometry.TensorCoherence.Basic
import StacksFrontier.AlgebraicGeometry.InternalHomLocalKernel.Basic

/-!
# `HomCount` proved

`homTwist = h⁰(C, B ⊗ i^*E^∨) = dim Hom_X(E, i_*B)` for `E` a vector bundle
(`h0TwistLinearEquiv`: global sections as maps from `𝒪`, the twist adjunction
`- ⊗ G ⊣ - ⊗ G^∨`, and pullback ⊣ pushforward; `i^*(E^∨) ≅ (i^*E)^∨`), and that dimension is
`1` when every nonzero `φ` is `e ≫ can` and `End(E)` has only invertible nonzero elements
(`finrank_hom_eq_one`: a finite-dimensional ℂ-algebra in which every nonzero element is a unit is
`ℂ`). `E^∨_{C,A}` is reflexive (a vector bundle, `LMDualFree.lean`), so it is the dual of `E`
(`homCount`). `SurfaceBackground42`, `mainTheorem_of_42`: the theorem from 10 named statements.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace AbelianPetri
universe u

private lemma smul_congr_left' {A : Type*} [Semiring A] {N : Type*} [AddCommMonoid N]
    [Module A N] {a b : A} (h : a = b) (x : N) : a • x = b • x := by rw [h]

/-- Pushforward along `i : C ⟶ Y` is `k`-linear, for the linear structures over the base
`linearOverBase (i ≫ p)` on `C` and `linearOverBase p` on `Y`. -/
theorem pushforward_linear_overBase {k : Type u} [Field k] {C Y : Scheme.{u}} (i : C ⟶ Y)
    (p : Y ⟶ Spec (.of k)) :
    letI := Scheme.Modules.linearOverBase (i ≫ p)
    letI := Scheme.Modules.linearOverBase p
    (Scheme.Modules.pushforward i).Linear k := by
  let := Scheme.Modules.linearOverBase (i ≫ p)
  let := Scheme.Modules.linearOverBase p
  rw [Functor.linear_iff]
  intro M r
  have hbase (U : Y.Opensᵒᵖ) :
      ((i.toRingCatSheafHom.hom.app U).hom
          (Y.ringCatSheaf.obj.map (isTerminalTop.from U.unop).op
            (Stacks.LocalCohomology.baseScalars k p r)) :
          C.ringCatSheaf.obj.obj (op (i ⁻¹ᵁ U.unop))) =
        C.ringCatSheaf.obj.map (isTerminalTop.from (i ⁻¹ᵁ U.unop)).op
          (Stacks.LocalCohomology.baseScalars k (i ≫ p) r) := by
    change (i.app U.unop).hom ((Y.presheaf.map (isTerminalTop.from U.unop).op).hom
        ((p.appLE ⊤ ⊤ (le_of_eq p.preimage_top.symm)).hom ((Scheme.ΓSpecIso (.of k)).inv.hom r))) =
      (C.presheaf.map (isTerminalTop.from (i ⁻¹ᵁ U.unop)).op).hom
        (((i ≫ p).appLE ⊤ ⊤ (le_of_eq (i ≫ p).preimage_top.symm)).hom
            ((Scheme.ΓSpecIso (.of k)).inv.hom r))
    have heq : p.appLE ⊤ ⊤ (le_of_eq p.preimage_top.symm) ≫ Y.presheaf.map
        (isTerminalTop.from U.unop).op ≫
        i.app U.unop = (i ≫ p).appLE ⊤ ⊤ (le_of_eq (i ≫ p).preimage_top.symm) ≫
          C.presheaf.map (isTerminalTop.from (i ⁻¹ᵁ U.unop)).op := by
      rw [← Category.assoc, Scheme.Hom.appLE_map, i.app_eq_appLE, Scheme.Hom.appLE_comp_appLE,
        Scheme.Hom.appLE_map]
    exact congrArg (fun g : CommRingCat.Hom _ _ =>
      g.hom ((Scheme.ΓSpecIso (.of k)).inv.hom r)) heq
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  ext x
  exact (@smul_congr_left'
    ↥(C.ringCatSheaf.obj.obj (op (i ⁻¹ᵁ U.unop))) _ _ _ _ _ _
    (hbase U) (show M.val.obj (op (i ⁻¹ᵁ U.unop)) from x)).symm


/-- A finite-dimensional algebra over an algebraically closed field in which every nonzero
element is a unit is the field itself: dimension one. -/
theorem finrank_eq_one_of_units {K A : Type*} [Field K] [IsAlgClosed K] [Ring A] [Nontrivial A]
    [Algebra K A] [FiniteDimensional K A] (hu : ∀ a : A, a ≠ 0 → IsUnit a) :
    Module.finrank K A = 1 := by
  have hsurj : ∀ a : A, ∃ c : K, algebraMap K A c = a := by
    intro a
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (LinearMap.mulLeft K a)
    obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
    have hv0 : v ≠ 0 := hv.2
    refine ⟨c, ?_⟩
    by_contra hne
    have h1 : (a - algebraMap K A c) * v = 0 := by
      have := hv.apply_eq_smul
      simp only [LinearMap.mulLeft_apply] at this
      rw [sub_mul, this, Algebra.smul_def, sub_self]
    have hu' := hu _ (sub_ne_zero.2 (Ne.symm hne))
    exact hv0 ((hu'.mul_right_eq_zero).1 h1)
  have : Module.finrank K A ≤ 1 := by
    rw [finrank_le_one_iff]
    refine ⟨1, fun a => ?_⟩
    obtain ⟨c, rfl⟩ := hsurj a
    exact ⟨c, (Algebra.algebraMap_eq_smul_one c).symm⟩
  have h0 : 0 < Module.finrank K A := Module.finrank_pos
  omega

/-- **The count, in a `ℂ`-linear category.** If every nonzero `φ : E ⟶ P` is `e ≫ can`
with `can ≠ 0`, every nonzero endomorphism of `E` is an isomorphism, and `Hom(E, P)` is
finite dimensional, then `Hom(E, P)` is one dimensional. -/
theorem finrank_hom_eq_one {C : Type*} [Category C] [Preadditive C] [Linear ℂ C] {E P : C}
    (can : E ⟶ P) (hcan : can ≠ 0) (hfac : ∀ φ : E ⟶ P, φ ≠ 0 → ∃ e, φ = e ≫ can)
    (hsimple : ∀ e : E ⟶ E, e ≠ 0 → IsIso e) [FiniteDimensional ℂ (E ⟶ P)] :
    Module.finrank ℂ (E ⟶ P) = 1 := by
  let Φ : (E ⟶ E) →ₗ[ℂ] (E ⟶ P) :=
    { toFun := fun e => e ≫ can
      map_add' := fun a b => Preadditive.add_comp _ _ _ a b can
      map_smul' := fun c e => Linear.smul_comp _ _ _ c e can }
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro e he
    by_contra hne
    have := hsimple e hne
    apply hcan
    have : e ≫ can = 0 := he
    simpa using (cancel_epi e).1 (this.trans (comp_zero).symm)
  have hsurj : Function.Surjective Φ := by
    intro φ
    by_cases hφ : φ = 0
    · exact ⟨0, by simp [Φ, hφ]⟩
    · obtain ⟨e, he⟩ := hfac φ hφ
      exact ⟨e, he.symm⟩
  let eqv : End E ≃ₗ[ℂ] (E ⟶ P) :=
    End.linearEquiv.trans (LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩)
  have : FiniteDimensional ℂ (End E) := eqv.symm.finiteDimensional
  have : Nontrivial (End E) := by
    refine ⟨⟨1, 0, fun h => hcan ?_⟩⟩
    have h' : (𝟙 E : E ⟶ E) = 0 := congrArg End.asHom h
    have : (𝟙 E : E ⟶ E) ≫ can = 0 := by rw [h']; simp
    simpa using this
  rw [← eqv.finrank_eq]
  refine finrank_eq_one_of_units (K := ℂ) fun a ha => ?_
  rw [CategoryTheory.isUnit_iff_isIso]
  exact hsimple a.asHom fun h => ha (End.ext h)


/-- The hom-set bijection of an adjunction with a `k`-linear right adjoint, as a `k`-linear
equivalence. -/
def adjHomLinearEquiv {k : Type*} [CommRing k] {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟]
    [Preadditive 𝒞] [Preadditive 𝒟] [Linear k 𝒞] [Linear k 𝒟] {F : 𝒞 ⥤ 𝒟} {G : 𝒟 ⥤ 𝒞}
    (adj : F ⊣ G) [G.Additive] [G.Linear k] (A : 𝒞) (B : 𝒟) :
    (F.obj A ⟶ B) ≃ₗ[k] (A ⟶ G.obj B) :=
  { adj.homEquiv A B with
    map_add' := fun f g => by
      simp only [Equiv.toFun_as_coe, Adjunction.homEquiv_unit, Functor.map_add,
        Preadditive.comp_add]
    map_smul' := fun a f => by
      simp only [Equiv.toFun_as_coe, Adjunction.homEquiv_unit, Functor.map_smul,
        Linear.comp_smul, RingHom.id_apply] }

section Generic

attribute [local instance] Stacks.SheafOfModules.OnSpace.monoidal

variable {k : Type u} [Field k] {C Y : Scheme.{u}} (i : C ⟶ Y) (p : Y ⟶ Spec (.of k))

/-- `𝒪_C ⊗ G ≅ G`. -/
noncomputable def twistUnitIso' (G : C.Modules) :
    (Stacks.Duality.LocallyFreeTwist.twist C G).obj (Stacks.Ample.unitModule C) ≅ G :=
  MonoidalCategory.leftUnitor (C := Stacks.Duality.LocallyFreeTwist.Mod C) G

/-- **`H⁰(C, B ⊗ (i^*E)^∨) ≃ₗ[k] Hom_Y(E, i_* B)`** for `E` finite locally free on `Y`. -/
noncomputable def h0TwistLinearEquiv (E : Y.Modules)
    (hE : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E) (B : C.Modules) :
    letI := Scheme.Modules.linearOverBase p
    cohomologyOverField k (i ≫ p)
        ((Stacks.Duality.LocallyFreeTwist.twist C
            (Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf
          ((Scheme.Modules.pullback i).obj E))).obj B) 0 ≃ₗ[k]
      (E ⟶ (Scheme.Modules.pushforward i).obj B) :=
  by
    letI := Scheme.Modules.linearOverBase (i ≫ p)
    letI : Linear k (Stacks.Duality.LocallyFreeTwist.Mod C) := Scheme.Modules.linearOverBase (i ≫ p)
    letI := Scheme.Modules.linearOverBase p
    haveI hG : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
        (show Stacks.Duality.LocallyFreeTwist.Mod C from (Scheme.Modules.pullback i).obj E) :=
      AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.pullback_scheme i E hE
    let adj := @Stacks.Duality.LocallyFreeTwist.twistAdjunction C
      ((Scheme.Modules.pullback i).obj E) hG
    haveI hadd : (Stacks.Duality.LocallyFreeTwist.twist C
        (Stacks.Duality.LocallyFreeTwist.dual ((Scheme.Modules.pullback i).obj E))).Additive :=
      have := adj.isRightAdjoint
      Functor.additive_of_preserves_binary_products _
    letI hlin : (Stacks.Duality.LocallyFreeTwist.twist C
        (Stacks.Duality.LocallyFreeTwist.dual ((Scheme.Modules.pullback i).obj E))).Linear k :=
      Stacks.Duality.LocallyFreeTwist.twist_linear (i ≫ p) _
    letI : (Scheme.Modules.pushforward i).Linear k := pushforward_linear_overBase i p
    let G := (Scheme.Modules.pullback i).obj E
    let T : C.Modules := (Stacks.Duality.LocallyFreeTwist.twist C
        (Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf G)).obj B
    let TG : C.Modules :=
      (Stacks.Duality.LocallyFreeTwist.twist C G).obj (Stacks.Ample.unitModule C)
    let e1 : cohomologyOverField k (i ≫ p) T 0 ≃ₗ[k] (Stacks.Ample.unitModule C ⟶ T) :=
      (unitHomLinearEquivCohomologyOverFieldZero (i ≫ p) T).symm
    let e2 : (Stacks.Ample.unitModule C ⟶ T) ≃ₗ[k]
        (TG ⟶ B) :=
      (@adjHomLinearEquiv k _ C.Modules C.Modules _ _ _ _ (Scheme.Modules.linearOverBase (i ≫ p))
        (Scheme.Modules.linearOverBase (i ≫ p)) _ _ adj hadd hlin
            (Stacks.Ample.unitModule C) B).symm
    let e3 : (TG ⟶ B) ≃ₗ[k] (G ⟶ B) :=
      Linear.homCongr k (twistUnitIso' G : TG ≅ G) (Iso.refl B)
    let e4 : (G ⟶ B) ≃ₗ[k] (E ⟶ (Scheme.Modules.pushforward i).obj B) :=
      adjHomLinearEquiv (Scheme.Modules.pullbackPushforwardAdjunction i) E B
    exact e1.trans (e2.trans (e3.trans e4))

/-- `H⁰(C, B ⊗ G^∨)` is finite dimensional for `G` finite locally free and `B` invertible on a
proper locally Noetherian `C`. -/
theorem finiteDimensional_h0_twist (g : C ⟶ Spec (.of k)) [IsProper g] [IsLocallyNoetherian C]
    (G : C.Modules) (hG : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} G)
    (B : C.Modules)
        (hB : AlgebraicGeometry.SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 B) :
    FiniteDimensional k (cohomologyOverField k g
      ((Stacks.Duality.LocallyFreeTwist.twist C
        (Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf G)).obj B) 0) := by
  have hGc : G.IsCoherent :=
    @Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFiniteLocallyFree C _ G hG
  have hD : (Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf G).IsCoherent :=
    Stacks.AlgebraicGeometry.InternalHomLocalKernel.isCoherent_dualSheaf G hGc
  have hT := @AlgebraicGeometry.SheafOfModules.isCoherent_tensorSheaf_of_isInvertible C
    (Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf G) B hD hB
  have hfin := @finiteDimensional_cohomologyOverField_of_isProper k _ C g _ _ hT 0
  exact @Module.Finite.equiv k _ _ _ _ _ _ _ hfin (cohomologyOverFieldIso k g
    (AlgebraicGeometry.tensorSheafSwap C.toRingedSpace
      (Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf G) B) 0).toLinearEquiv

end Generic


/-- **The count, on a generic closed subscheme.** If every nonzero `φ : E ⟶ i_* B` is
`e ≫ can` with `can ≠ 0` and every nonzero endomorphism of `E` is invertible, then
`h⁰(C, B ⊗ (i^*E)^∨) = 1`. -/
theorem finrank_h0_twist_eq_one {C Y : Scheme.{0}} (i : C ⟶ Y) (p : Y ⟶ Spec (.of ℂ))
    [IsProper (i ≫ p)]
    [IsLocallyNoetherian C] (E : Y.Modules)
    (hE : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} E) (B : C.Modules)
    (hB : AlgebraicGeometry.SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 B)
    (can : E ⟶ (Scheme.Modules.pushforward i).obj B) (hcan : can ≠ 0)
    (hfac : ∀ φ : E ⟶ (Scheme.Modules.pushforward i).obj B, φ ≠ 0 → ∃ e, φ = e ≫ can)
    (hsimple : ∀ e : E ⟶ E, e ≠ 0 → IsIso e) :
    Module.finrank ℂ (cohomologyOverField ℂ (i ≫ p)
      ((Stacks.Duality.LocallyFreeTwist.twist C
        (Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf
          ((Scheme.Modules.pullback i).obj E))).obj B) 0) = 1 := by
  let := Scheme.Modules.linearOverBase p
  have hG : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0}
      ((Scheme.Modules.pullback i).obj E) :=
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.pullback_scheme i E hE
  have := finiteDimensional_h0_twist (i ≫ p) _ hG B hB
  let eqv := h0TwistLinearEquiv i p E hE B
  have : FiniteDimensional ℂ (E ⟶ (Scheme.Modules.pushforward i).obj B) :=
    eqv.finiteDimensional
  rw [eqv.finrank_eq]
  exact finrank_hom_eq_one can hcan hfac hsimple

/-- `finrank_h0_twist_eq_one` at the spelling of `homTwist`: `B ⊗ i^*E^∨` with `E^∨ ≅ dual(E)`
given. -/
theorem finrank_h0_tensor_pullback_eq_one {C Y : Scheme.{0}} (i : C ⟶ Y) (p : Y ⟶ Spec (.of ℂ))
    [IsProper (i ≫ p)] [IsLocallyNoetherian C] (E D' : Y.Modules)
    (hE : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} E)
    (e : D' ≅ Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf E) (B : C.Modules)
    [hB : AlgebraicGeometry.SheafOfModules.IsInvertible C.toRingedSpace.presheaf
      (structureSheafRing C.toRingedSpace).property B]
    (can : E ⟶ (Scheme.Modules.pushforward i).obj B) (hcan : can ≠ 0)
    (hfac : ∀ φ : E ⟶ (Scheme.Modules.pushforward i).obj B, φ ≠ 0 → ∃ e, φ = e ≫ can)
    (hsimple : ∀ e : E ⟶ E, e ≠ 0 → IsIso e) :
    Module.finrank ℂ (cohomologyOverField ℂ (i ≫ p)
      (Scheme.Modules.tensorProductModule _ B ((Scheme.Modules.pullback i).obj D')) 0) = 1 := by
  let f : (Scheme.Modules.pullback i).obj D' ≅
      Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf ((Scheme.Modules.pullback i).obj E) :=
    (Scheme.Modules.pullback i).mapIso e ≪≫ Stacks.FundamentalGroup.pullbackDualSheafIso i _ hE
  rw [finrank_cohomologyOverField_eq_of_iso ℂ (i ≫ p)
    (((Stacks.SheafOfModules.Tensor.sheafTensor _).obj B).mapIso f)]
  exact finrank_h0_twist_eq_one i p E hE B hB can hcan hfac hsimple

/-- `finrank_h0_tensor_pullback_eq_one` with the structure map and the pushforward given up to
equality (so that callers on a concrete curve need no unfolding). -/
theorem finrank_h0_tensor_pullback_eq_one' {C Y : Scheme.{0}} (i : C ⟶ Y) (p : Y ⟶ Spec (.of ℂ))
    (g : C ⟶ Spec (.of ℂ)) (hg : i ≫ p = g) [IsProper g] [IsLocallyNoetherian C] (E D' : Y.Modules)
    (hE : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} E)
    (e : D' ≅ Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf E) (B : C.Modules)
    [hB : AlgebraicGeometry.SheafOfModules.IsInvertible C.toRingedSpace.presheaf
      (structureSheafRing C.toRingedSpace).property B]
    (P : Y.Modules) (hP : (Scheme.Modules.pushforward i).obj B = P)
    (can : E ⟶ P) (hcan : can ≠ 0)
    (hfac : ∀ φ : E ⟶ P, φ ≠ 0 → ∃ e, φ = e ≫ can)
    (hsimple : ∀ e : E ⟶ E, e ≠ 0 → IsIso e) :
    Module.finrank ℂ (cohomologyOverField ℂ g
      (Scheme.Modules.tensorProductModule _ B ((Scheme.Modules.pullback i).obj D')) 0) = 1 := by
  subst hg hP
  exact finrank_h0_tensor_pullback_eq_one i p E D' hE e B can hcan hfac hsimple

section Project

open Stacks.Zeta

variable {X : Over (Spec (.of ℂ))} (L : X.left.Modules) (t : Γ(L, ⊤))
  [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]

/-- **`HomCount`, given that `lmDual` is the dual of the locally free `lmE`** (that is,
`lmDual` is reflexive). -/
theorem homTwist_eq_one
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hE : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} (lmE _ s))
    (e : lmDual _ s ≅ Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf (lmE _ s))
    (can : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hcan : can ≠ 0)
    (hfac : ∀ φ : lmE _ s ⟶ pushedLineBundle L t (K - D), φ ≠ 0 → ∃ e, φ = e ≫ can)
    (hsimple : ∀ e : lmE _ s ⟶ lmE _ s, e ≠ 0 → IsIso e) :
    homTwist L t D K s = 1 := by
  have hB := (Stacks.Picard.picardRepresentative _
      (divisorClass (curveOf X L t) (K - D))).property.toAlgebraicGeometry
  exact finrank_h0_tensor_pullback_eq_one' (curveι L t) X.hom (curveOf X L t) rfl
    (lmE _ s) (lmDual _ s) hE e (lineBundle L t (K - D)) (hB := hB)
    (pushedLineBundle L t (K - D)) rfl can hcan hfac hsimple

end Project

end AbelianPetri

namespace AbelianPetri

open Stacks.Zeta

/-- **`HomCount` from the reflexivity of `E^∨_{C,A}`**: if for LM data `lmE` is locally free and
`lmDual ≅ lmE^∨`, the named statement `HomCount` holds. -/
theorem homCount_of_reflexive (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
    (h : ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)]
      [IsCurve ℂ (curveOf X L t)]
      [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
      (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
      (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections),
      IsLMData L t D s →
      AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} (lmE _ s) ∧
        Nonempty (lmDual _ s ≅ Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf (lmE _ s))) :
    HomCount X L := by
  intro t _ _ _ _ D K s hs can hcan hfac hsimple
  obtain ⟨hE, ⟨e⟩⟩ := h t D s hs
  exact homTwist_eq_one L t D K s hE e can hcan hfac hsimple

/-- **`HomCount` holds on an abelian surface** (dimension two): `lmDual` is locally free
(`isFiniteLocallyFree_lmDual_of_isLMData`), hence reflexive (Stacks 0B3N on the regular surface),
so `lmDual ≅ lmE^∨`; and `lmE` is locally free (`isFiniteLocallyFree_lmE`). -/
theorem homCount (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
    (hdim : topologicalKrullDim X.left = 2) : HomCount X L := by
  apply homCount_of_reflexive
  intro t _ _ _ _ D s hs
  have : Smooth X.hom := smooth_hom X
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hF := isFiniteLocallyFree_lmDual_of_isLMData hdim L t D s hs
  have hc : (lmDual _ s).IsCoherent :=
    @Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFiniteLocallyFree X.left _ _ hF
  have hr : Stacks.AlgebraicGeometry.ReflexiveModules.IsReflexive (lmDual _ s) :=
    (@isReflexive_iff_isFiniteLocallyFree_of_isRegular_of_dim_le_two X.left
      (isRegular_of_smooth_over_field X.hom) hdim.le _ hc).2 hF
  refine ⟨isFiniteLocallyFree_lmE X hdim s hc, ⟨?_⟩⟩
  exact @asIso _ _ _ _ (Stacks.AlgebraicGeometry.ReflexiveModules.toDoubleDual (lmDual _ s)) hr

/-- The 10 named statements left: `SurfaceBackground41` without `HomCount`. -/
def SurfaceBackground42 (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ) : Prop :=
  DegreeDivisible X L ∧ BogomolovSemistable X L ∧ FlatInTrivial X L ∧
    LMStability X L ∧ MukaiKernelHomogeneous X L ∧ CanonicalMap X L ∧
    Prop314 X L ∧ ExtensionStable X L ∧ Prop315 X L ∧ InfinitesimalCriterion X L n

/-- **The thesis's theorem from 10 named statements.** -/
theorem mainTheorem_of_42
    (hX : ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
      topologicalKrullDim X.left = 2 →
      ∀ (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L],
      Scheme.Modules.IsAmple X.left L →
      ∀ n : ℕ, 2 ≤ n → Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n →
      (∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) →
      SurfaceBackground42 X L n) :
    MainTheorem :=
  mainTheorem_of_41 fun X _ _ hdim L _ hamp n hn hh0 hNS => by
    obtain ⟨hdiv, hBog, hF, hS, hM, hcan, h314, hext, h315, h1⟩ :=
      hX X hdim L hamp n hn hh0 hNS
    exact ⟨hdiv, hBog, hF, hS, hM, hcan, h314, hext, h315, homCount X L hdim, h1⟩

end AbelianPetri
