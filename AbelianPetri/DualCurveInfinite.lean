/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.DegreeGMinusOne
import AbelianPetri.PicZeroFamily

/-!
# (G0): the dual curve of a pencil of degree `g - 1` is infinite

For a smooth `C ∈ |L|` of genus `n + 1` on the abelian surface `X`, a pencil `D` of degree `n` on
`C` and `K` canonical, the dual locus is
`S = {x ∈ X(ℂ) | h⁰(C, 𝒪_C(K - D) ⊗ (P_x|_C)^∨) ≠ 0}`, `P_x = t_x^* L ⊗ L⁻¹`, and
`DegreeGMinusOne.dualCurve` is `S` off `K(L) = ker φ_L`. This file proves
`DegreeGMinusOne.GlobalDualCurveInfinite` **(G0)**.

## The argument (no determinant, no Krull)

On `Y = X × C` take the invertible sheaf `G = pr_C^* 𝒪_C(K - D) ⊗ M⁻¹|_Y ⊗ pr_X^* t_{a₀}^* L`,
`M = μ^* L ⊗ pr₂^* L⁻¹`. Its restriction to `{a} × C` is `𝒪_C(K - D) ⊗ (P_a|_C)^∨`; its
restriction to `X × {y}` has class `φ_L(a₀) - φ_L(y)`, a nontrivial class of `Pic⁰(X)` when
`a₀ ∉ C + K(L)`, hence has no cohomology (`KLVanish.hi_eq_zero`). So `R pr_{C*} G = 0` and
`H^*(Y, G) = 0`. On `C`, `χ(𝒪_C(K - D) ⊗ (P_a|_C)^∨) = 0`, so off `S` the restriction to
`{a} × C` has no cohomology. If `S` were finite, every `R^q pr_{X*} G` would have finite support,
so the Leray spectral sequence along `pr_X` degenerates and `H⁰(X, R^q pr_{X*} G) = H^q(Y, G) = 0`,
so `R^q pr_{X*} G = 0` for all `q`, and base change gives no cohomology on `{1} × C`: but
`h⁰(K - D) = 2`.

## Proved

* `isZero_cohomology_fibre_of_finite`: the abstract statement, for an invertible sheaf on a
  product `Z₁ × Z₂` of proper flat `ℂ`-schemes (`KL.isZero_cohomology_of_baseVanishing`,
  `KL.cohomologyOverFieldEdgeIso`, `KL.isZero_of_supp_le_zero_of_isZero_h0`, and the base
  change of `not_mem_supp_RPush_of_fibre`, `isZero_cohomology_fibre_of_isZero_RPush`).
* `chiOn_pullback_picZero`, `h0_sub_h1_dualTwist`, `finrank_lineBundle_residual`,
  `isZero_cohomology_dualTwist`: on the curve, `deg(P|_C) = 0` for `P ∈ Pic⁰(X)`,
  `h⁰(K - D) = h¹(K - D) = 2`, and `h⁰ = 0 ⇒` no cohomology.
* `dualFamily`, `nonempty_fibre₁_iso`, `cls_fibre₂`: the family and its two restrictions.
* `exists_phi_ne`: a point `a₀` off `C + K(L)`.
* `dualLocus`, `dualCurve_eq`, `one_mem_dualLocus` (the origin lies in `S`),
  `dualLocus_infinite` (`S` is infinite), `infinite_image_dualCurve_of_infinite` (the reduction).
* `globalDualCurveInfinite_of_finite`: (G0) from `K(L)` finite; `globalDualCurveInfinite`: (G0)
  on the setting of the paper (`OpenPoints.openKLFinite`).

## Not proved

* That `S` is closed, and that it is a curve (dimension one): neither is needed for (G0), which
  only asks for infinitely many classes. Base-point-freeness of `D` is not used.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

namespace AbelianPetri.DualCurveInfinite

open ExceptionalCurveContraction DegDiv LengthBoundProof BasePointsClosedProof KLVanish

section General

variable {Y Z : Scheme.{0}} (f : Y ⟶ Z) (g : Z ⟶ Spec (.of ℂ)) [LocallyOfFiniteType g]

/-- The point of `Z` underlying a `ℂ`-point. -/
noncomputable abbrev pt {Z : Scheme.{0}} (a : Spec (.of ℂ) ⟶ Z) : Z :=
  a.base (IsLocalRing.closedPoint ℂ : Spec (.of ℂ))

omit [LocallyOfFiniteType g] in
/-- A `ℂ`-point is a closed point. -/
theorem isClosed_pt (a : Spec (.of ℂ) ⟶ Z) (ha : a ≫ g = 𝟙 _) : IsClosed ({pt a} : Set Z) :=
  isClosed_pointOf (Over.mk g) (Over.homMk a ha)

/-- A `ℂ`-point is `Spec κ(x) ⟶ Z` after `Spec ℂ ≅ Spec κ(x)`. -/
theorem eq_residue (a : Spec (.of ℂ) ⟶ Z) (ha : a ≫ g = 𝟙 _) :
    a = Spec.map (residueFieldIsoBase g (pt a) (isClosed_pt g a ha)).hom ≫
      Z.fromSpecResidueField (pt a) :=
  ext_of_apply_closedPoint_eq g ha
    (pointOfClosedPoint_comp g (pt a) (isClosed_pt g a ha))
    (pointOfClosedPoint_apply g (pt a) (isClosed_pt g a ha) _).symm

/-- The fibre square of a `ℂ`-point, over `Spec κ(x)`. -/
theorem isPullback_residue {F₀ : Scheme.{0}} (h : F₀ ⟶ Spec (.of ℂ)) (j : F₀ ⟶ Y)
    (a : Spec (.of ℂ) ⟶ Z) (ha : a ≫ g = 𝟙 _) (hsq : IsPullback j h f a) :
    IsPullback j (h ≫ Spec.map (residueFieldIsoBase g (pt a) (isClosed_pt g a ha)).hom) f
      (Z.fromSpecResidueField (pt a)) := by
  set s := Spec.map (residueFieldIsoBase g (pt a) (isClosed_pt g a ha)).hom
  have hr := hsq
  rw [eq_residue g a ha] at hr
  have : IsIso (𝟙 F₀) := IsIso.id _
  have hl : IsPullback (𝟙 F₀) (h ≫ s) h (inv s) := IsPullback.of_horiz_isIso ⟨by simp⟩
  have := hl.paste_horiz hr
  rwa [Category.id_comp, IsIso.inv_hom_id_assoc] at this

end General

section BaseChange

/-- A left adjoint between preadditive categories sends zero objects to zero objects. -/
theorem isZero_obj_of_adjunction {C D : Type*} [Category C] [Category D] [Preadditive D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) {K : C} (hK : IsZero K) : IsZero (F.obj K) :=
  (IsZero.iff_id_eq_zero _).2 ((adj.homEquiv K _).injective (hK.eq_of_src _ _))

variable {Y Z : Scheme.{0}} (f : Y ⟶ Z) (g : Z ⟶ Spec (.of ℂ)) [LocallyOfFiniteType g]

/-- **Cohomology and base change, vanishing form**, for a proper flat `f : Y ⟶ Z` of finite
presentation, an invertible `G` on `Y` and the fibre `j : F₀ ⟶ Y` over a `ℂ`-point `a` of `Z`:
if `j^* G` has no cohomology, `a` is outside the support of every `Rᵠ f_* G`
(the proof of `PicZeroFamily.not_mem_supp_RPush_of_fibre`, for any such family). -/
theorem not_mem_supp_RPush_of_fibre [IsProper f] [Flat f] (hfP : FinitePresentation f)
    (G : Y.Modules) [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} G 1]
    {F₀ : Scheme.{0}} (h : F₀ ⟶ Spec (.of ℂ)) [IsProper h] (j : F₀ ⟶ Y)
    (a : Spec (.of ℂ) ⟶ Z) (ha : a ≫ g = 𝟙 _) (hsq : IsPullback j h f a)
    (hvan : ∀ i : ℕ, IsZero (cohomologyOverField ℂ h ((Scheme.Modules.pullback j).obj G) i))
    (q : ℕ) : pt a ∉ SheafOfModules.supp (KL.RPush f q G) := by
  set x := pt a with hx
  set s := Spec.map (residueFieldIsoBase g x (isClosed_pt g a ha)).hom
  have hsq' : IsPullback j (h ≫ s) f (Z.fromSpecResidueField x) :=
    isPullback_residue f g h j a ha hsq
  have hlf : SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} G :=
    SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree G 1
  have hfp : G.IsFinitePresentation :=
    Stacks.ModuleDescent.isFinitePresentation_of_isFiniteLocallyFreeOfRank_one _ G inferInstance
  have hflat : IsFlatOver f.toLRSHom.toShHom G :=
    VectorBundleCodimensionOne.isFlatOver_of_isFiniteLocallyFree f G
  have hperf := ProperFlatDirectImage.isPerfect_derivedPushforwardModule f hfP inferInstance G
    hfp hflat
  obtain ⟨φ⟩ := ProperFlatDirectImage.nonempty_derivedPullback_derivedPushforwardModule_iso f hfP
    G hfp hflat (Z.fromSpecResidueField x) (h ≫ s) j hsq'
  set H := (Scheme.Modules.pullback j).obj G with hH
  have hGH : ∀ n : ℤ, IsZero (((moduleGlobalSections F₀).rightDerivedPlus n).obj H) := by
    intro n
    rcases lt_or_ge n 0 with hn | hn
    · exact isZero_moduleGlobalSections_rightDerivedPlus_of_neg F₀ H n hn
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m := ⟨n.toNat, (Int.toNat_of_nonneg hn).symm⟩
      have hsub := ModuleCat.isZero_iff_subsingleton.1 (hvan m)
      have hz : IsZero (((moduleGlobalSections F₀).rightDerived m).obj H) :=
        ModuleCat.isZero_iff_subsingleton.2 hsub
      exact hz.of_iso ((Stacks.DerivedIndexing.rightDerivedIso _ m).app _).symm
  have hz : IsZero (ProperFlatFibreEulerCharacteristic.derivedPushforwardModule (h ≫ s) H) := by
    rw [DerivedCategory.isZero_iff_forall_isZero_homology]
    intro n
    refine IsZero.of_iso ?_
        (Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.homologyDerivedPushforwardSingleIso
      (h ≫ s).toLRSHom.toShHom n H)
    open Stacks.AlgebraicGeometry.TopDegreeBaseChange in
    exact isZero_rightDerivedPlus_pushforward_of_isZero_cohomology
      (h ≫ s) n H (hGH n)
  have hst := isZero_derivedStalkFunctor_obj_of_isZero_derivedPullback _ hperf x (hz.of_iso φ)
  have hmod : IsZero ((Stacks.ModuleSkyscraper.modulesStalkFunctor Z x).obj
      ((DerivedCategory.homologyFunctor _ (q : ℤ)).obj
        (ProperFlatFibreEulerCharacteristic.derivedPushforwardModule f G))) :=
    (Functor.map_isZero (DerivedCategory.homologyFunctor _ (q : ℤ)) hst).of_iso
      (((Stacks.ModuleSkyscraper.modulesStalkFunctor Z x).mapDerivedCategoryHomologyIso
        (q : ℤ)).app _).symm
  have hmod' : IsZero ((Stacks.ModuleSkyscraper.modulesStalkFunctor Z x).obj
      (KL.RPush f q G)) :=
    hmod.of_iso ((Stacks.ModuleSkyscraper.modulesStalkFunctor Z x).mapIso
      (Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.homologyDerivedPushforwardSingleIso
        f.toLRSHom.toShHom q G)).symm
  have hres := hmod'.of_iso ((restrictScalarsStalkFunctorIso x).app (KL.RPush f q G))
  rw [Scheme.Modules.notMem_supp_iff_isZero_stalk]
  rw [ModuleCat.isZero_iff_subsingleton] at hres ⊢
  exact hres

/-- **The converse, globally**: if every `Rᵠ f_* G` vanishes, no fibre over a `ℂ`-point has
cohomology (`R f_* G = 0`, base change, Leray over `Spec κ(x)`). -/
theorem isZero_cohomology_fibre_of_isZero_RPush [IsProper f] [Flat f]
    (hfP : FinitePresentation f)
    (G : Y.Modules) [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} G 1]
    {F₀ : Scheme.{0}} (h : F₀ ⟶ Spec (.of ℂ)) [IsProper h] (j : F₀ ⟶ Y)
    (a : Spec (.of ℂ) ⟶ Z) (ha : a ≫ g = 𝟙 _) (hsq : IsPullback j h f a)
    (hR : ∀ q : ℕ, IsZero (KL.RPush f q G)) (n : ℕ) :
    IsZero (cohomologyOverField ℂ h ((Scheme.Modules.pullback j).obj G) n) := by
  set x := pt a with hx
  set s := Spec.map (residueFieldIsoBase g x (isClosed_pt g a ha)).hom
  have hsq' : IsPullback j (h ≫ s) f (Z.fromSpecResidueField x) :=
    isPullback_residue f g h j a ha hsq
  have hfp : G.IsFinitePresentation :=
    Stacks.ModuleDescent.isFinitePresentation_of_isFiniteLocallyFreeOfRank_one _ G inferInstance
  have hflat : IsFlatOver f.toLRSHom.toShHom G :=
    VectorBundleCodimensionOne.isFlatOver_of_isFiniteLocallyFree f G
  obtain ⟨φ⟩ := ProperFlatDirectImage.nonempty_derivedPullback_derivedPushforwardModule_iso f hfP
    G hfp hflat (Z.fromSpecResidueField x) (h ≫ s) j hsq'
  set H := (Scheme.Modules.pullback j).obj G with hH
  have hK : IsZero (ProperFlatFibreEulerCharacteristic.derivedPushforwardModule f G) := by
    rw [DerivedCategory.isZero_iff_forall_isZero_homology]
    intro m
    refine IsZero.of_iso ?_
        (Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.homologyDerivedPushforwardSingleIso
      f.toLRSHom.toShHom m G)
    rcases lt_or_ge m 0 with hm | hm
    · exact (Scheme.Modules.pushforward f).isZero_rightDerivedPlus_of_neg G m hm
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k := ⟨m.toNat, (Int.toNat_of_nonneg hm).symm⟩
      exact hR k
  have hz : IsZero (ProperFlatFibreEulerCharacteristic.derivedPushforwardModule (h ≫ s) H) :=
    (isZero_obj_of_adjunction
      (Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction _) hK).of_iso φ.symm
  have hRn : ∀ m : ℕ, IsZero (KL.RPush (h ≫ s) m H) := fun m =>
    (Functor.map_isZero (DerivedCategory.homologyFunctor _ (m : ℤ)) hz).of_iso
      (Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.homologyDerivedPushforwardSingleIso
        (h ≫ s).toLRSHom.toShHom m H).symm
  have key := KL.isZero_cohomology_of_baseVanishing (h ≫ s) (inv s) H
    (fun p q _ => KL.isZero_cohomologyOverField_of_isZero (inv s) (hRn q) p) n (hRn n)
  have e : (h ≫ s) ≫ inv s = h := by rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rwa [e] at key

end BaseChange

section Support

variable {Z : Scheme.{0}} (g : Z ⟶ Spec (.of ℂ)) [LocallyOfFiniteType g]

/-- A module of finite type whose support misses every `ℂ`-point outside a finite set `T` is
supported on the points of `T` (Jacobson: a closed set is the closure of its closed points). -/
theorem supp_subset_image_pt (F : Z.Modules) [F.IsFiniteType]
    (T : Set (Spec (.of ℂ) ⟶ Z)) (hT : T.Finite)
    (h : ∀ a : Spec (.of ℂ) ⟶ Z, a ≫ g = 𝟙 _ → a ∉ T → pt a ∉ SheafOfModules.supp F) :
    SheafOfModules.supp F ⊆ pt '' {a | a ∈ T ∧ a ≫ g = 𝟙 _} ∧
      topologicalKrullDim (SheafOfModules.supp F) ≤ 0 := by
  classical
  have hZ : IsClosed (SheafOfModules.supp F) := SheafOfModules.isClosed_supp _
  have : JacobsonSpace Z := LocallyOfFiniteType.jacobsonSpace g
  set S : Set Z := pt '' {a | a ∈ T ∧ a ≫ g = 𝟙 _} with hS
  have hSf : S.Finite := (hT.subset fun a ha => ha.1).image _
  have hSc : ∀ y ∈ S, IsClosed ({y} : Set Z) := by
    rintro y ⟨a, ⟨-, ha⟩, rfl⟩
    exact isClosed_pt g a ha
  have hScl : IsClosed S := by
    rw [← Set.biUnion_of_singleton S]
    exact hSf.isClosed_biUnion hSc
  have hcp : SheafOfModules.supp F ∩ closedPoints Z ⊆ S := by
    rintro x ⟨hx, hxc⟩
    have hxc' := mem_closedPoints_iff.1 hxc
    have hpt : pt (pointOfClosedPoint g x hxc') = x := pointOfClosedPoint_apply g x hxc' _
    by_contra hxS
    refine h (pointOfClosedPoint g x hxc') (pointOfClosedPoint_comp g x hxc')
      (fun hT' => hxS ⟨_, ⟨hT', pointOfClosedPoint_comp g x hxc'⟩, hpt⟩) ?_
    rw [hpt]
    exact hx
  have hsub : SheafOfModules.supp F ⊆ S :=
    calc SheafOfModules.supp F = closure (SheafOfModules.supp F) := hZ.closure_eq.symm
      _ = closure (SheafOfModules.supp F ∩ closedPoints Z) :=
        (JacobsonSpace.closure_inter_closedPoints_eq_closure hZ.isLocallyClosed).symm
      _ ⊆ S := hScl.closure_subset_iff.2 hcp
  refine ⟨hsub, ?_⟩
  refine topologicalKrullDim_le_zero_of_subset (Over.mk g) hSf.toFinset
    (fun x hx => hSc x (hSf.mem_toFinset.1 hx)) ?_
  rw [hSf.coe_toFinset]
  exact hsub

end Support

section Product

variable {Z₁ Z₂ : Scheme.{0}} (g₁ : Z₁ ⟶ Spec (.of ℂ)) (g₂ : Z₂ ⟶ Spec (.of ℂ))

/-- The section `Z₂ ⟶ Z₁ × Z₂`, `c ↦ (a, c)`, of a `ℂ`-point `a` of `Z₁`. -/
noncomputable def sec₁ (a : Spec (.of ℂ) ⟶ Z₁) (ha : a ≫ g₁ = 𝟙 _) : Z₂ ⟶ pullback g₁ g₂ :=
  pullback.lift (g₂ ≫ a) (𝟙 Z₂) (by rw [Category.assoc, ha, Category.comp_id, Category.id_comp])

/-- The section `Z₁ ⟶ Z₁ × Z₂`, `x ↦ (x, y)`, of a `ℂ`-point `y` of `Z₂`. -/
noncomputable def sec₂ (y : Spec (.of ℂ) ⟶ Z₂) (hy : y ≫ g₂ = 𝟙 _) : Z₁ ⟶ pullback g₁ g₂ :=
  pullback.lift (𝟙 Z₁) (g₁ ≫ y) (by rw [Category.assoc, hy, Category.comp_id, Category.id_comp])

@[reassoc (attr := simp)]
theorem sec₁_fst (a : Spec (.of ℂ) ⟶ Z₁) (ha : a ≫ g₁ = 𝟙 _) :
    sec₁ g₁ g₂ a ha ≫ pullback.fst g₁ g₂ = g₂ ≫ a := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem sec₁_snd (a : Spec (.of ℂ) ⟶ Z₁) (ha : a ≫ g₁ = 𝟙 _) :
    sec₁ g₁ g₂ a ha ≫ pullback.snd g₁ g₂ = 𝟙 Z₂ := pullback.lift_snd _ _ _

@[reassoc (attr := simp)]
theorem sec₂_fst (y : Spec (.of ℂ) ⟶ Z₂) (hy : y ≫ g₂ = 𝟙 _) :
    sec₂ g₁ g₂ y hy ≫ pullback.fst g₁ g₂ = 𝟙 Z₁ := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem sec₂_snd (y : Spec (.of ℂ) ⟶ Z₂) (hy : y ≫ g₂ = 𝟙 _) :
    sec₂ g₁ g₂ y hy ≫ pullback.snd g₁ g₂ = g₁ ≫ y := pullback.lift_snd _ _ _

/-- The fibre of `pr₁` over `a` is `Z₂`. -/
theorem isPullback_sec₁ (a : Spec (.of ℂ) ⟶ Z₁) (ha : a ≫ g₁ = 𝟙 _) :
    IsPullback (sec₁ g₁ g₂ a ha) g₂ (pullback.fst g₁ g₂) a := by
  have hr : IsPullback (pullback.snd g₁ g₂) (pullback.fst g₁ g₂) g₂ g₁ :=
    (IsPullback.of_hasPullback g₁ g₂).flip
  refine IsPullback.of_right ?_ (sec₁_fst g₁ g₂ a ha) hr
  rw [sec₁_snd, ha]
  have : IsIso (𝟙 (Spec (CommRingCat.of ℂ))) := IsIso.id _
  have : IsIso (𝟙 Z₂) := IsIso.id _
  exact IsPullback.of_horiz_isIso ⟨by simp⟩

/-- The fibre of `pr₂` over `y` is `Z₁`. -/
theorem isPullback_sec₂ (y : Spec (.of ℂ) ⟶ Z₂) (hy : y ≫ g₂ = 𝟙 _) :
    IsPullback (sec₂ g₁ g₂ y hy) g₁ (pullback.snd g₁ g₂) y := by
  have hr : IsPullback (pullback.fst g₁ g₂) (pullback.snd g₁ g₂) g₁ g₂ :=
    IsPullback.of_hasPullback g₁ g₂
  refine IsPullback.of_right ?_ (sec₂_snd g₁ g₂ y hy) hr
  rw [sec₂_fst, hy]
  have : IsIso (𝟙 (Spec (CommRingCat.of ℂ))) := IsIso.id _
  have : IsIso (𝟙 Z₁) := IsIso.id _
  exact IsPullback.of_horiz_isIso ⟨by simp⟩

variable [IsProper g₁] [IsProper g₂] [Flat g₁] [Flat g₂]

/-- **No isolated jumps.** Let `G` be invertible on `Z₁ × Z₂` (proper flat `ℂ`-schemes). If the
restriction of `G` to every fibre `Z₁ × {y}` has no cohomology, and the restriction to
`{a} × Z₂` has no cohomology for `a` outside a finite set `T` of `ℂ`-points, then it has none for
any `a`. Leray along `pr₂` gives `Hⁿ(Z₁ × Z₂, G) = 0`; along `pr₁` every `Rⁿ pr₁_* G` has
support in `T`, so `H⁰(Z₁, Rⁿ pr₁_* G) = Hⁿ(Z₁ × Z₂, G) = 0` and `Rⁿ pr₁_* G = 0`; then
`R pr₁_* G = 0` and base change gives the fibres. -/
theorem isZero_cohomology_fibre_of_finite
    (hP₁ : FinitePresentation (pullback.fst g₁ g₂)) (hP₂ : FinitePresentation (pullback.snd g₁ g₂))
    (G : (pullback g₁ g₂).Modules) [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} G 1]
    (h₂ : ∀ (y : Spec (.of ℂ) ⟶ Z₂) (hy : y ≫ g₂ = 𝟙 _) (i : ℕ), IsZero
      (cohomologyOverField ℂ g₁ ((Scheme.Modules.pullback (sec₂ g₁ g₂ y hy)).obj G) i))
    (T : Set (Spec (.of ℂ) ⟶ Z₁)) (hT : T.Finite)
    (h₁ : ∀ (a : Spec (.of ℂ) ⟶ Z₁) (ha : a ≫ g₁ = 𝟙 _), a ∉ T → ∀ i : ℕ, IsZero
      (cohomologyOverField ℂ g₂ ((Scheme.Modules.pullback (sec₁ g₁ g₂ a ha)).obj G) i))
    (a : Spec (.of ℂ) ⟶ Z₁) (ha : a ≫ g₁ = 𝟙 _) (i : ℕ) :
    IsZero (cohomologyOverField ℂ g₂ ((Scheme.Modules.pullback (sec₁ g₁ g₂ a ha)).obj G) i) := by
  set p := pullback.fst g₁ g₂ with hp
  set r := pullback.snd g₁ g₂ with hr
  have : IsLocallyNoetherian Z₁ := LocallyOfFiniteType.isLocallyNoetherian g₁
  have : IsLocallyNoetherian Z₂ := LocallyOfFiniteType.isLocallyNoetherian g₂
  have : IsLocallyNoetherian (pullback g₁ g₂) := LocallyOfFiniteType.isLocallyNoetherian (p ≫ g₁)
  have hGc : G.IsCoherent := AlgebraicGeometry.isCoherent_of_isFiniteLocallyFreeOfRank _ 1
  have hcoh₁ : ∀ q, (KL.RPush p q G).IsCoherent := fun q =>
    ProperCoherenceWitness.higherDirectImageIsCoherent _ _ _ inferInstance inferInstance _ hGc q
  have hcoh₂ : ∀ q, (KL.RPush r q G).IsCoherent := fun q =>
    ProperCoherenceWitness.higherDirectImageIsCoherent _ _ _ inferInstance inferInstance _ hGc q
  -- along `pr₂`
  have s1 : ∀ q, IsZero (KL.RPush r q G) := fun q => by
    have := hcoh₂ q
    have : (KL.RPush r q G).IsFiniteType := SheafOfModules.IsCoherent.isFiniteType
    refine KL.isZero_of_supp_eq_empty _ (Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_)
    obtain ⟨y, ⟨hy, -⟩, -⟩ := (supp_subset_image_pt g₂ (KL.RPush r q G) ∅ Set.finite_empty
      fun y hy _ => not_mem_supp_RPush_of_fibre r g₂ hP₂ G g₁ (sec₂ g₁ g₂ y hy) y hy
        (isPullback_sec₂ g₁ g₂ y hy) (h₂ y hy) q).1 hx
    exact hy
  have s2 : ∀ n, IsZero (cohomologyOverField ℂ (p ≫ g₁) G n) := fun n => by
    have := KL.isZero_cohomology_of_baseVanishing r g₂ G
      (fun p q _ => KL.isZero_cohomologyOverField_of_isZero g₂ (s1 q) p) n (s1 n)
    rwa [← pullback.condition] at this
  -- along `pr₁`
  have s3 : ∀ q, topologicalKrullDim (SheafOfModules.supp (KL.RPush p q G)) ≤ 0 := fun q => by
    have := hcoh₁ q
    have : (KL.RPush p q G).IsFiniteType := SheafOfModules.IsCoherent.isFiniteType
    exact (supp_subset_image_pt g₁ (KL.RPush p q G) T hT
      fun a ha haT => not_mem_supp_RPush_of_fibre p g₁ hP₁ G g₂ (sec₁ g₁ g₂ a ha) a ha
        (isPullback_sec₁ g₁ g₂ a ha) (h₁ a ha haT) q).2
  have hvan' : ∀ p' q : ℕ, 0 < p' →
      IsZero (((Stacks.Cohomology.AffineBase.moduleGlobalSections Z₁).rightDerived p').obj
        (((Scheme.Modules.pushforward p).rightDerived q).obj G)) :=
    fun p' q hp' => by
      have := hcoh₁ q
      have h2 : IsZero (cohomologyOverField ℂ g₁
          (((Scheme.Modules.pushforward p).rightDerived q).obj G) p') :=
        (isZero_cohomologyOverField_of_topologicalKrullDim_supp_le_zero ℂ g₁ _ (s3 q) p'
            hp').of_iso
          (cohomologyOverFieldIso ℂ g₁
            ((Stacks.DerivedIndexing.rightDerivedIso (Scheme.Modules.pushforward p) q).app _) p')
      rw [ModuleCat.isZero_iff_subsingleton] at h2 ⊢
      exact h2
  have s4 : ∀ n, IsZero (KL.RPush p n G) := fun n => by
    have hr0 : IsZero (cohomologyOverField ℂ g₁ (KL.RPush p n G) 0) :=
      ((s2 n).of_iso (KL.cohomologyOverFieldEdgeIso p G g₁ hvan' n).symm).of_iso
        (cohomologyOverFieldIso ℂ g₁
          ((Stacks.DerivedIndexing.rightDerivedIso (Scheme.Modules.pushforward p) n).app _)
          0).symm
    have := hcoh₁ n
    exact KL.isZero_of_supp_le_zero_of_isZero_h0 g₁ _ (s3 n) hr0
  exact isZero_cohomology_fibre_of_isZero_RPush p g₁ hP₁ G g₂ (sec₁ g₁ g₂ a ha) a ha
    (isPullback_sec₁ g₁ g₂ a ha) s4 i

end Product

section Curve

open Stacks.AlgebraicGeometry.ReflexiveModules Stacks.Zeta

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  (hdim : topologicalKrullDim X.left = 2)
  (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
  (hamp : Scheme.Modules.IsAmple X.left L)
  (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)
  (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]

omit [GrpObj X] [IsAbelianVariety ℂ X] [Stacks.Ample.IsInvertibleModule X.left L] in
/-- An invertible module is finite locally free. -/
theorem isFiniteLocallyFree_of_invertible {Y : Scheme.{0}} (A : Y.Modules)
    [Stacks.Ample.IsInvertibleModule Y A] :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} A :=
  have := KernelsDet.ofRank_one A
  AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree.{0, 0, 0} A 1

omit [IsProper (curveOf X L t)] [Smooth (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme] in
include hdim hamp hNS in
/-- **`deg(P|_C) = 0` for `P ∈ Pic⁰(X)`**, as `χ(C, P|_C) = χ(C, 𝒪_C)`: the degree is the
intersection number `(P · L)` (`C` is the zero scheme of a section of `L`), which vanishes
(`β_cls_picZero`). -/
theorem chiOn_pullback_picZero (P : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P]
    (hp : cls P ∈ Faltings.picZero ℂ X) :
    chiOn (curveOf X L t) ((Scheme.Modules.pullback (curveι L t)).obj P) =
      chiOn (curveOf X L t) (SheafOfModules.unit
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf) := by
  have hdim' : topologicalKrullDim X.left = ((2 : ℕ) : WithBot ℕ∞) := by rw [hdim]; rfl
  have ht := ne_zero_of_isCurve X L hdim t
  have hE : Stacks.Divisors.IsEffectiveCartierDivisor
      (Stacks.RegularSectionSequence.zeroScheme X.left L t) :=
    isEffectiveCartierDivisor_zeroScheme_of_ne_zero L t ht
  let σ := Stacks.SheafOfModules.sectionsOfTop L t
  have hev : σ.eval (op ⊤) = t := Stacks.SheafOfModules.sectionsOfTop_eval_top _ _
  obtain ⟨e, -⟩ := (existsUnique_invertibleSheafIso_zeroScheme X.left L σ
    (isRegularSection_of_eval_top_ne_zero L σ (by rw [hev]; exact ht))).exists
  rw [hev] at e
  have h2 := Faltings.intersectionNumber_eq_invertibleCurveDegree_of_isEffectiveCartierDivisor
    ℂ X.hom hdim P L (Stacks.RegularSectionSequence.zeroScheme X.left L t) e.symm
  have h3 := β_cls hdim'.le P L
  have h5 := β_cls_picZero hdim' L hamp hNS hp
  rw [β_comm, h3, h2] at h5
  change chiOn (curveOf X L t) ((Scheme.Modules.pullback (curveι L t)).obj P) -
    chiOn (curveOf X L t) (SheafOfModules.unit _) = 0 at h5
  exact sub_eq_zero.1 h5

omit [GrpObj X] [IsAbelianVariety ℂ X] [Stacks.Ample.IsInvertibleModule X.left L]
  [Smooth (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme] in
/-- On the curve, `h⁰(F) - h¹(F) = χ(F) - χ(𝒪_C) + h⁰(𝒪_C) - g` for `F` invertible. -/
theorem h0_sub_h1_eq (F : (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules)
    [Stacks.Ample.IsInvertibleModule _ F] :
    (Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t) F 0) : ℤ) -
        Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t) F 1) =
      chiOn (curveOf X L t) F - chiOn (curveOf X L t) (SheafOfModules.unit _) +
        Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t) (SheafOfModules.unit _) 0) -
        genus (curveOf X L t) := by
  have hF : SheafOfModules.IsInvertible
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.presheaf
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.2 F :=
    inferInstance
  exact finrank_cohomologyOverField_zero_sub_one_eq ℂ (curveOf X L t)
    (IsCurve.topologicalKrullDim_eq_one (curveOf X L t)).le F
    ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ F).2 hF)

omit [GrpObj X] [IsAbelianVariety ℂ X] [Stacks.Ample.IsInvertibleModule X.left L] in
/-- `(j^* P)^∨ ≅ j^*(P⁻¹)` for `P` invertible on `X`. -/
theorem nonempty_dual_pullback_iso {Z : Scheme.{0}} (j : Z ⟶ X.left) (P : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left P] :
    Nonempty (dualSheaf ((Scheme.Modules.pullback j).obj P) ≅
      (Scheme.Modules.pullback j).obj (invL X P)) :=
  ⟨(Stacks.FundamentalGroup.pullbackDualSheafIso j P
      (isFiniteLocallyFree_of_invertible P)).symm ≪≫
    (Scheme.Modules.pullback j).mapIso
      (invLIsoDual X P (isFiniteLocallyFree_of_invertible P)).symm⟩

omit [GrpObj X] [IsAbelianVariety ℂ X] [Stacks.Ample.IsInvertibleModule X.left L] in
/-- `(j^* P)^∨` is invertible. -/
theorem isInvertibleModule_dual_pullback {Z : Scheme.{0}} (j : Z ⟶ X.left) (P : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left P] :
    Stacks.Ample.IsInvertibleModule Z (dualSheaf ((Scheme.Modules.pullback j).obj P)) := by
  obtain ⟨e⟩ := nonempty_dual_pullback_iso j P
  have := isInvertibleModule_invL P
  have : Stacks.Ample.IsInvertibleModule Z ((Scheme.Modules.pullback j).obj (invL X P)) :=
    isInvertible_pullbackObj _ _
  exact KernelsDet.isInvertibleModule_of_iso e.symm

omit [GrpObj X] [IsAbelianVariety ℂ X] [Stacks.Ample.IsInvertibleModule X.left L] in
/-- `[(j^* P)^∨] = -j^*[P]`. -/
theorem cls_dual_pullback {Z : Scheme.{0}} (j : Z ⟶ X.left) (P : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left P] :
    haveI := isInvertibleModule_dual_pullback j P
    cls (dualSheaf ((Scheme.Modules.pullback j).obj P)) =
      -Stacks.Picard.schemePullbackClassHom j (cls P) := by
  obtain ⟨e⟩ := nonempty_dual_pullback_iso j P
  have := isInvertibleModule_invL P
  have : Stacks.Ample.IsInvertibleModule Z ((Scheme.Modules.pullback j).obj (invL X P)) :=
    isInvertible_pullbackObj _ _
  have := isInvertibleModule_dual_pullback j P
  rw [KernelsDet.cls_congr e, ← schemePullbackClass_cls j (invL X P), cls_invL, ← map_neg]
  rfl

omit [Smooth (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme] in
include hdim hamp hNS in
/-- **`h⁰ - h¹` of `B ⊗ (P|_C)^∨` is that of `B`**, for `P ∈ Pic⁰(X)` and `B` invertible on
`C`: the degree is additive on a curve (Stacks 0AYX) and `deg(P|_C) = 0`. -/
theorem h0_sub_h1_dualTwist (P : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P]
    (hp : cls P ∈ Faltings.picZero ℂ X)
    (B : (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules)
    [Stacks.Ample.IsInvertibleModule _ B] :
    (Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t)
        ((Stacks.Duality.LocallyFreeTwist.twist _
          (dualSheaf ((Scheme.Modules.pullback (curveι L t)).obj P))).obj B) 0) : ℤ) -
      Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t)
        ((Stacks.Duality.LocallyFreeTwist.twist _
          (dualSheaf ((Scheme.Modules.pullback (curveι L t)).obj P))).obj B) 1) =
    (Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t) B 0) : ℤ) -
      Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t) B 1) := by
  set ξ := dualSheaf ((Scheme.Modules.pullback (curveι L t)).obj P) with hξ
  change (Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t) (tens _ B ξ) 0) : ℤ) -
      Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t) (tens _ B ξ) 1) = _
  obtain ⟨e⟩ := nonempty_dual_pullback_iso (curveι L t) P
  have hinv := isInvertibleModule_invL P
  have := isInvertibleModule_dual_pullback (curveι L t) P
  have := KernelsDet.ofRank_one B
  have := KernelsDet.ofRank_one ξ
  have hdimC : topologicalKrullDim (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme
      ≤ 1 := (IsCurve.topologicalKrullDim_eq_one (curveOf X L t)).le
  have hχ := chiOn_tensor_sub_on_curve (curveOf X L t) hdimC B ξ 1
  have hξχ := (chiOn_congr (curveOf X L t) e).trans
    (chiOn_pullback_picZero hdim L hamp hNS t (invL X P) (by rw [cls_invL]; exact neg_mem hp))
  have hF := h0_sub_h1_eq L t (tens _ B ξ)
  have hB := h0_sub_h1_eq L t B
  change chiOn (curveOf X L t) (tens _ B ξ) - chiOn (curveOf X L t) ξ = _ at hχ
  push_cast at hχ
  linarith

end Curve

section Residual

open Stacks.AlgebraicGeometry.ReflexiveModules Stacks.Zeta

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  (hdim : topologicalKrullDim X.left = 2)
  (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
  (hamp : Scheme.Modules.IsAmple X.left L)
  (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)
  (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
  (n : ℕ) (hg : genus (curveOf X L t) = n + 1)
  (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
  (hKc : IsCanonicalDivisor (curveOf X L t) K) (h2 : h0 (curveOf X L t) D = 2)
  (hdeg : divDeg D = n)

omit [GrpObj X] [IsAbelianVariety ℂ X] [Stacks.Ample.IsInvertibleModule X.left L]
  [IsProper (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme] in
/-- `𝒪_C(E)` is invertible. -/
theorem isInvertibleModule_lineBundle
    (E : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ) :
    Stacks.Ample.IsInvertibleModule _ (lineBundle L t E) :=
  (Stacks.Picard.picardRepresentative _
    (divisorClass (curveOf X L t) E)).property.toAlgebraicGeometry

omit [GrpObj X] [IsAbelianVariety ℂ X] [Stacks.Ample.IsInvertibleModule X.left L] in
include hg hKc h2 hdeg in
/-- **`h⁰(K - D) = h¹(K - D) = 2`** for a pencil `D` of degree `g - 1` (Riemann–Roch). -/
theorem finrank_lineBundle_residual :
    Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t) (lineBundle L t (K - D)) 0) = 2 ∧
      Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t) (lineBundle L t (K - D)) 1) = 2 := by
  have hrep := h0_eq_finrank_rep (curveOf X L t) (K - D)
  have hres := Sanity.h0_residual (curveOf X L t) hKc D
  have hrr := Sanity.riemann_roch_sheaf (curveOf X L t) (K - D)
  have hK := hKc.1
  rw [divDeg_sub, hK, hdeg, hg] at hrr
  rw [h2, hdeg, hg] at hres
  push_cast at hres hrr
  have h0' : h0 (curveOf X L t) (K - D) = 2 := by omega
  rw [h0'] at hrep hrr
  refine ⟨hrep.symm, ?_⟩
  change (2 : ℤ) - (Module.finrank ℂ
    (cohomologyOverField ℂ (curveOf X L t) (lineBundle L t (K - D)) 1) : ℤ) = _ at hrr
  omega

include hdim hamp hNS hg hKc h2 hdeg in
/-- **On the curve, `h⁰ = 0` gives no cohomology** for `B ⊗ (P|_C)^∨`, `B = 𝒪_C(K - D)`,
`P ∈ Pic⁰(X)`: `χ = 0` (`h0_sub_h1_dualTwist`, `finrank_lineBundle_residual`) and `C` is a
curve. -/
theorem isZero_cohomology_dualTwist (P : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left P] (hp : cls P ∈ Faltings.picZero ℂ X)
    (hz : Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t)
      ((Stacks.Duality.LocallyFreeTwist.twist _
        (dualSheaf ((Scheme.Modules.pullback (curveι L t)).obj P))).obj
          (lineBundle L t (K - D))) 0) = 0) (i : ℕ) :
    IsZero (cohomologyOverField ℂ (curveOf X L t)
      ((Stacks.Duality.LocallyFreeTwist.twist _
        (dualSheaf ((Scheme.Modules.pullback (curveι L t)).obj P))).obj
          (lineBundle L t (K - D))) i) := by
  have hB := isInvertibleModule_lineBundle L t (K - D)
  have hξ := isInvertibleModule_dual_pullback (curveι L t) P
  have hd := h0_sub_h1_dualTwist hdim L hamp hNS t P hp (lineBundle L t (K - D))
  obtain ⟨hb0, hb1⟩ := finrank_lineBundle_residual L t n hg D K hKc h2 hdeg
  rw [hz, hb0, hb1] at hd
  change IsZero (cohomologyOverField ℂ (curveOf X L t) (tens _ (lineBundle L t (K - D))
    (dualSheaf ((Scheme.Modules.pullback (curveι L t)).obj P))) i)
  change Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t) (tens _ (lineBundle L t (K - D))
    (dualSheaf ((Scheme.Modules.pullback (curveι L t)).obj P))) 0) = 0 at hz
  change ((0 : ℕ) : ℤ) - (Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t)
    (tens _ (lineBundle L t (K - D))
      (dualSheaf ((Scheme.Modules.pullback (curveι L t)).obj P))) 1) : ℤ) = _ at hd
  set F := tens _ (lineBundle L t (K - D))
    (dualSheaf ((Scheme.Modules.pullback (curveι L t)).obj P)) with hF
  have hFinv : Stacks.Ample.IsInvertibleModule _ F :=
    KernelsDet.isInvertibleModule_tens (lineBundle L t (K - D))
      (dualSheaf ((Scheme.Modules.pullback (curveι L t)).obj P))
  have hFc : F.IsCoherent :=
    Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible _ F
  have hfd := fun m => finiteDimensional_cohomologyOverField_of_isProper ℂ (curveOf X L t) F m
  have hdimC : topologicalKrullDim (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme
      ≤ ((1 : ℕ) : WithBot ℕ∞) := (IsCurve.topologicalKrullDim_eq_one (curveOf X L t)).le
  rcases i with _ | _ | i
  · exact ModuleCat.isZero_iff_subsingleton.2 (Module.finrank_zero_iff.1 hz)
  · have h1 : Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t) F 1) = 0 := by
      push_cast at hd
      omega
    exact ModuleCat.isZero_iff_subsingleton.2 (Module.finrank_zero_iff.1 h1)
  · exact isZero_cohomologyOverField_of_topologicalKrullDim_le ℂ (curveOf X L t) F hdimC
      (by omega)

end Residual

section Family

open Stacks.AlgebraicGeometry.ReflexiveModules Stacks.Zeta

attribute [local instance] isInvertible_pullbackObj isInvertibleModule_invL
  isInvertibleModule_lineBundle isInvertibleModule_dual_pullback

variable {X : Over (Spec (.of ℂ))} (L : X.left.Modules) (t : Γ(L, ⊤))

/-- The two maps `X × C → X` agree over `Spec ℂ`. -/
theorem prod_cond : (pullback.snd X.hom (curveOf X L t) ≫ curveι L t) ≫ X.hom =
    pullback.fst X.hom (curveOf X L t) ≫ X.hom := by
  rw [Category.assoc]
  exact (pullback.condition (f := X.hom) (g := curveOf X L t)).symm

/-- `X × C → X × X`, `(x, c) ↦ (x, c)`. -/
noncomputable def prodMap : pullback X.hom (curveOf X L t) ⟶ (X ⊗ X).left :=
  (lift (Over.homMk (U := Over.mk (pullback.fst X.hom (curveOf X L t) ≫ X.hom))
      (pullback.fst X.hom (curveOf X L t)))
    (Over.homMk (U := Over.mk (pullback.fst X.hom (curveOf X L t) ≫ X.hom))
      (pullback.snd X.hom (curveOf X L t) ≫ curveι L t) (prod_cond L t))).left

@[reassoc (attr := simp)]
theorem prodMap_fst : prodMap L t ≫ (fst X X).left = pullback.fst X.hom (curveOf X L t) := by
  rw [prodMap, ← Over.comp_left, lift_fst]
  rfl

@[reassoc (attr := simp)]
theorem prodMap_snd : prodMap L t ≫ (snd X X).left =
    pullback.snd X.hom (curveOf X L t) ≫ curveι L t := by
  rw [prodMap, ← Over.comp_left, lift_snd]
  rfl

/-- The restriction of the family to `{a} × C` goes through `(a, 𝟙) : X → X × X`. -/
theorem sec₁_prodMap (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    sec₁ X.hom (curveOf X L t) a.left (Over.w a) ≫ prodMap L t =
      curveι L t ≫ (fibreSection X a).left := by
  refine (KL.isPullback_fst_snd X).hom_ext ?_ ?_
  · rw [Category.assoc, prodMap_fst, sec₁_fst, Category.assoc, ← Over.comp_left, lift_fst,
      Over.comp_left, KLBaseChange.toUnit_left]
    rfl
  · rw [Category.assoc, prodMap_snd, sec₁_snd_assoc, Category.assoc, fibreSection_snd,
      Category.comp_id]

/-- The `ℂ`-point of `X` under a `ℂ`-point of `C`. -/
noncomputable def ptX (y : Spec (.of ℂ) ⟶ (Stacks.RegularSectionSequence.zeroScheme X.left L
    t).subscheme) (hy : y ≫ curveOf X L t = 𝟙 _) : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X :=
  Over.homMk (y ≫ curveι L t) (by rw [Category.assoc]; exact hy)

/-- The restriction of the family to `X × {y}` goes through `(𝟙, y) : X → X × X`. -/
theorem sec₂_prodMap (y : Spec (.of ℂ) ⟶ (Stacks.RegularSectionSequence.zeroScheme X.left L
    t).subscheme) (hy : y ≫ curveOf X L t = 𝟙 _) :
    sec₂ X.hom (curveOf X L t) y hy ≫ prodMap L t =
      (lift (𝟙 X) (toUnit X ≫ ptX L t y hy)).left := by
  refine (KL.isPullback_fst_snd X).hom_ext ?_ ?_
  · rw [Category.assoc, prodMap_fst, sec₂_fst, ← Over.comp_left, lift_fst, Over.id_left]
  · rw [Category.assoc, prodMap_snd, sec₂_snd_assoc, ← Over.comp_left, lift_snd,
      Over.comp_left, KLBaseChange.toUnit_left]
    rfl

variable [GrpObj X] [IsAbelianVariety ℂ X] [Stacks.Ample.IsInvertibleModule X.left L]
  [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]

/-- `μ^* L⁻¹ ⊗ pr₂^* L` on `X × X`, of class `-[M]`, `M` the Mumford bundle. -/
noncomputable def mumfordInv : (X ⊗ X).left.Modules :=
  tens _ ((Scheme.Modules.pullback μ[X].left).obj (invL X L))
    ((Scheme.Modules.pullback (snd X X).left).obj L)

/-- **The family on `X × C`**: `pr_C^* B ⊗ M⁻¹|_{X × C} ⊗ pr_X^* N`. Over `a ∈ X` it restricts to
`B ⊗ (P_a|_C)^∨` (up to isomorphism), over `y ∈ C` to `t_y^* L⁻¹ ⊗ N`. -/
noncomputable def dualFamily
    (B : (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules)
    (N : X.left.Modules) : (pullback X.hom (curveOf X L t)).Modules :=
  tens _ (tens _ ((Scheme.Modules.pullback (pullback.snd X.hom (curveOf X L t))).obj B)
      ((Scheme.Modules.pullback (prodMap L t)).obj (mumfordInv L)))
    ((Scheme.Modules.pullback (pullback.fst X.hom (curveOf X L t))).obj N)

omit [IsAbelianVariety ℂ X] in
/-- `mumfordInv` is invertible. -/
theorem isInvertibleModule_mumfordInv :
    Stacks.Ample.IsInvertibleModule (X ⊗ X).left (mumfordInv L) := by
  unfold mumfordInv
  infer_instance

attribute [local instance] isInvertibleModule_mumfordInv

omit [IsAbelianVariety ℂ X] [IsProper (curveOf X L t)] [Smooth (curveOf X L t)]
  [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme] in
/-- `dualFamily` is invertible. -/
theorem isInvertibleModule_dualFamily
    (B : (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules)
    [Stacks.Ample.IsInvertibleModule _ B] (N : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left N] :
    Stacks.Ample.IsInvertibleModule _ (dualFamily L t B N) := by
  unfold dualFamily
  infer_instance

attribute [local instance] isInvertibleModule_dualFamily

/-- `f^*(-x) = -f^* x` on Picard classes. -/
theorem spc_neg {Y Z : Scheme.{0}} (f : Y ⟶ Z) (x : Stacks.Picard.ofScheme Z) :
    Stacks.Picard.schemePullbackClass f (-x) = -Stacks.Picard.schemePullbackClass f x :=
  map_neg (Stacks.Picard.schemePullbackClassHom f) x

/-- The pullback of a class through a `ℂ`-point is trivial. -/
theorem spc_point {X' : Over (Spec (.of ℂ))} (A : X'.left.Modules)
    [Stacks.Ample.IsInvertibleModule X'.left A] {B' : Over (Spec (.of ℂ))}
    (x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X') (b : B' ⟶ 𝟙_ (Over (Spec (.of ℂ))))
    {f : B'.left ⟶ X'.left} (hf : f = (b ≫ x).left) :
    Stacks.Picard.schemePullbackClass f (cls A) = 0 := by
  subst hf
  have h := KL.pullbackPicardClass_comp_point_eq_zero X' A x b
  rw [ppc_eq] at h
  exact h

omit [IsAbelianVariety ℂ X] in
/-- `[μ^* L⁻¹ ⊗ pr₂^* L] = -μ^*[L] + pr₂^*[L]`. -/
theorem cls_mumfordInv : cls (mumfordInv L) =
    -Stacks.Picard.schemePullbackClass μ[X].left (cls L) +
      Stacks.Picard.schemePullbackClass (snd X X).left (cls L) := by
  unfold mumfordInv
  rw [KernelsDet.cls_tens, ← schemePullbackClass_cls μ[X].left (invL X L),
    ← schemePullbackClass_cls (snd X X).left L, cls_invL, spc_neg]

omit [IsAbelianVariety ℂ X] [IsProper (curveOf X L t)] [Smooth (curveOf X L t)]
  [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme] in
/-- The class of a restriction of the family. -/
theorem cls_pullback_dualFamily {Z : Scheme.{0}} (j : Z ⟶ pullback X.hom (curveOf X L t))
    (B : (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules)
    [Stacks.Ample.IsInvertibleModule _ B] (N : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left N] :
    cls ((Scheme.Modules.pullback j).obj (dualFamily L t B N)) =
      Stacks.Picard.schemePullbackClass (j ≫ pullback.snd X.hom (curveOf X L t)) (cls B) -
        Stacks.Picard.schemePullbackClass ((j ≫ prodMap L t) ≫ μ[X].left) (cls L) +
        Stacks.Picard.schemePullbackClass ((j ≫ prodMap L t) ≫ (snd X X).left) (cls L) +
        Stacks.Picard.schemePullbackClass (j ≫ pullback.fst X.hom (curveOf X L t)) (cls N) := by
  have hcls : cls (dualFamily L t B N) =
      Stacks.Picard.schemePullbackClass (pullback.snd X.hom (curveOf X L t)) (cls B) +
        Stacks.Picard.schemePullbackClass (prodMap L t) (cls (mumfordInv L)) +
        Stacks.Picard.schemePullbackClass (pullback.fst X.hom (curveOf X L t)) (cls N) := by
    unfold dualFamily
    rw [KernelsDet.cls_tens, KernelsDet.cls_tens,
      ← schemePullbackClass_cls (pullback.snd X.hom (curveOf X L t)) B,
      ← schemePullbackClass_cls (prodMap L t) (mumfordInv L),
      ← schemePullbackClass_cls (pullback.fst X.hom (curveOf X L t)) N]
  rw [← schemePullbackClass_cls j (dualFamily L t B N), hcls, cls_mumfordInv]
  simp only [Stacks.Picard.schemePullbackClass_add, spc_neg,
    Stacks.Picard.schemePullbackClass_comp, Category.assoc]
  abel

attribute [local instance] isInvertibleModule_fibreBundle

omit [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme] in
/-- **The fibre over `a ∈ X`** is `B ⊗ (P_a|_C)^∨`, the sheaf in `DegreeGMinusOne.dualCurve`
(same Picard class: `[B] - [t_a^* L|_C] + [L|_C]`). -/
theorem nonempty_fibre₁_iso (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (B : (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules)
    [Stacks.Ample.IsInvertibleModule _ B] (N : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left N] :
    Nonempty ((Scheme.Modules.pullback (sec₁ X.hom (curveOf X L t) a.left (Over.w a))).obj
        (dualFamily L t B N) ≅
      (Stacks.Duality.LocallyFreeTwist.twist _
        (dualSheaf ((Scheme.Modules.pullback (curveι L t)).obj (fibreBundle L a)))).obj B) := by
  change Nonempty (_ ≅ tens _ B
    (dualSheaf ((Scheme.Modules.pullback (curveι L t)).obj (fibreBundle L a))))
  refine KernelsDet.nonempty_iso_of_cls_eq ?_
  have hpt : Stacks.Picard.schemePullbackClass (curveOf X L t ≫ a.left) (cls N) = 0 :=
    spc_point (X' := X) N a (toUnit (Over.mk (curveOf X L t)))
      (by rw [Over.comp_left, KLBaseChange.toUnit_left]; rfl)
  rw [cls_pullback_dualFamily, sec₁_snd, sec₁_fst, sec₁_prodMap, Category.assoc, Category.assoc,
    fibreSection_mu, fibreSection_snd, Category.comp_id, hpt,
    Stacks.Picard.schemePullbackClass_id, KernelsDet.cls_tens, cls_dual_pullback,
    cls_fibreBundle, phi_eq, map_sub]
  change _ = cls B - (Stacks.Picard.schemePullbackClass (curveι L t)
    (Stacks.Picard.schemePullbackClass (translate X a).left (cls L)) -
      Stacks.Picard.schemePullbackClass (curveι L t) (cls L))
  rw [Stacks.Picard.schemePullbackClass_comp]
  abel

omit [IsAbelianVariety ℂ X] [IsProper (curveOf X L t)] [Smooth (curveOf X L t)]
  [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme] in
/-- **The fibre over `y ∈ C`** has class `φ_L(a₀) - φ_L(y)` when `N = t_{a₀}^* L`. -/
theorem cls_fibre₂ (y : Spec (.of ℂ) ⟶ (Stacks.RegularSectionSequence.zeroScheme X.left L
    t).subscheme) (hy : y ≫ curveOf X L t = 𝟙 _)
    (B : (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules)
    [Stacks.Ample.IsInvertibleModule _ B] (a₀ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    cls ((Scheme.Modules.pullback (sec₂ X.hom (curveOf X L t) y hy)).obj
        (dualFamily L t B ((Scheme.Modules.pullback (translate X a₀).left).obj L))) =
      KL.phi X L a₀ - KL.phi X L (ptX L t y hy) := by
  have hptB : Stacks.Picard.schemePullbackClass (X.hom ≫ y) (cls B) = 0 :=
    spc_point (X' := Over.mk (curveOf X L t)) B (Over.homMk y hy) (toUnit X)
      (by rw [Over.comp_left, KLBaseChange.toUnit_left]; rfl)
  have hptL : Stacks.Picard.schemePullbackClass (toUnit X ≫ ptX L t y hy).left (cls L) = 0 :=
    spc_point (X' := X) L (ptX L t y hy) (toUnit X) rfl
  have hμ : (lift (𝟙 X) (toUnit X ≫ ptX L t y hy)).left ≫ μ[X].left =
      (translate X (ptX L t y hy)).left := by
    rw [← Over.comp_left]; rfl
  have hs : (lift (𝟙 X) (toUnit X ≫ ptX L t y hy)).left ≫ (snd X X).left =
      (toUnit X ≫ ptX L t y hy).left := by
    rw [← Over.comp_left, lift_snd]
  rw [cls_pullback_dualFamily, sec₂_snd, sec₂_fst, sec₂_prodMap, hμ, hs, hptB, hptL,
    Stacks.Picard.schemePullbackClass_id,
    ← schemePullbackClass_cls (translate X a₀).left L, phi_eq, phi_eq]
  change _ = Stacks.Picard.schemePullbackClass (translate X a₀).left (cls L) - cls L -
    (Stacks.Picard.schemePullbackClass (translate X (ptX L t y hy)).left (cls L) - cls L)
  abel

end Family

section Avoid

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  (hdim : topologicalKrullDim X.left = 2)
  (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
  (t : Γ(L, ⊤)) [IsCurve ℂ (curveOf X L t)]

include hdim in
/-- **A point off `C + K(L)`**: for `K(L)` finite there is `a₀ ∈ X(ℂ)` with
`φ_L(a₀) ≠ φ_L(y)` for every `y ∈ C(ℂ)`. The translates of `C` by `K(L)` are finitely many
proper closed subsets of the irreducible `X`, and `X` is Jacobson. -/
theorem exists_phi_ne (hfin : (KL.kernelSet X L).Finite) :
    ∃ a₀ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X, ∀ (y : Spec (.of ℂ) ⟶
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme)
      (hy : y ≫ curveOf X L t = 𝟙 _), KL.phi X L a₀ ≠ KL.phi X L (ptX L t y hy) := by
  have hC : IsClosed (Set.range (curveι L t).base) :=
    (curveι L t).isClosedEmbedding.isClosed_range
  have hS : ∀ k : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X,
      IsClosed ((translate X k).left.base ⁻¹' Set.range (curveι L t).base) :=
    fun k => hC.preimage (translate X k).left.continuous
  have hZ : IsClosed (⋃ k ∈ KL.kernelSet X L,
      (translate X k).left.base ⁻¹' Set.range (curveι L t).base) :=
    hfin.isClosed_biUnion fun k _ => hS k
  have hgen : genericPoint X.left ∉ ⋃ k ∈ KL.kernelSet X L,
      (translate X k).left.base ⁻¹' Set.range (curveι L t).base := by
    intro h
    obtain ⟨k, -, hk⟩ := Set.mem_iUnion₂.1 h
    have huniv : (translate X k).left.base ⁻¹' Set.range (curveι L t).base = Set.univ :=
      Set.eq_univ_of_univ_subset ((genericPoint_spec X.left).def ▸
        (hS k).closure_subset_iff.2 (Set.singleton_subset_iff.2 hk))
    obtain ⟨x, hx⟩ := (translate X k).left.surjective (genericPoint X.left)
    have hx' : x ∈ (translate X k).left.base ⁻¹' Set.range (curveι L t).base := by
      rw [huniv]; trivial
    rw [Set.mem_preimage] at hx'
    exact genericPoint_not_mem_curve L hdim t (hx ▸ hx')
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  obtain ⟨x, hxZ, hxcl⟩ := nonempty_inter_closedPoints (Z := (⋃ k ∈ KL.kernelSet X L,
      (translate X k).left.base ⁻¹' Set.range (curveι L t).base)ᶜ) ⟨_, hgen⟩
    hZ.isOpen_compl.isLocallyClosed
  obtain ⟨a₀, rfl⟩ := exists_pointOf (X := X) x hxcl
  refine ⟨a₀, fun y hy he => hxZ (Set.mem_iUnion₂.2 ⟨a₀⁻¹ * ptX L t y hy, ?_, ?_⟩)⟩
  · rw [KL.mem_kernelSet_iff, KL.phi_mul, PencilIncidenceFibres.phi_inv, he, neg_add_cancel]
  · rw [Set.mem_preimage, KL.translate_pointOf, mul_inv_cancel_left]
    exact ⟨y.base (IsLocalRing.closedPoint ℂ), (Scheme.Hom.comp_apply y (curveι L t) _).symm⟩

end Avoid

section Main

open Stacks.AlgebraicGeometry.ReflexiveModules Stacks.Zeta DegreeGMinusOne

attribute [local instance] isInvertible_pullbackObj isInvertibleModule_invL
  isInvertibleModule_lineBundle isInvertibleModule_dual_pullback isInvertibleModule_fibreBundle
  isInvertibleModule_dualFamily

/-- Vanishing of a cohomology group passes along an isomorphism of sheaves. -/
theorem isZero_cohomologyOverField_of_iso {Y : Scheme.{0}} (g : Y ⟶ Spec (.of ℂ)) [IsProper g]
    {F G : Y.Modules} [G.IsCoherent] (e : F ≅ G) (i : ℕ)
    (h : IsZero (cohomologyOverField ℂ g F i)) : IsZero (cohomologyOverField ℂ g G i) := by
  have := finiteDimensional_cohomologyOverField_of_isProper ℂ g G i
  have := ModuleCat.isZero_iff_subsingleton.1 h
  have hz : Module.finrank ℂ (cohomologyOverField ℂ g G i) = 0 := by
    rw [← finrank_cohomologyOverField_eq_of_iso ℂ g e i]
    exact Module.finrank_zero_of_subsingleton
  exact ModuleCat.isZero_iff_subsingleton.2 (Module.finrank_zero_iff.1 hz)

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  (hdim : topologicalKrullDim X.left = 2)
  (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
  (hamp : Scheme.Modules.IsAmple X.left L)
  (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)
  (hfin : (KL.kernelSet X L).Finite)
  (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
  (n : ℕ) (hg : genus (curveOf X L t) = n + 1)
  (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
  (hKc : IsCanonicalDivisor (curveOf X L t) K) (h2 : h0 (curveOf X L t) D = 2)
  (hdeg : divDeg D = n)

/-- **The dual locus** `S = {x ∈ X(ℂ) | h⁰(C, 𝒪_C(K - D) ⊗ (P_x|_C)^∨) ≠ 0}`: the dual curve of
`DegreeGMinusOne.dualCurve` without the condition `φ_L(x) ≠ 0`. -/
def dualLocus : Set (𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :=
  {x | Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t)
    ((Stacks.Duality.LocallyFreeTwist.twist _
      (dualSheaf ((Scheme.Modules.pullback (curveι L t)).obj (fibreBundle L x)))).obj
        (lineBundle L t (K - D))) 0) ≠ 0}

omit [IsAbelianVariety ℂ X] [IsProper (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme] in
/-- The dual curve is the dual locus off `K(L) = ker φ_L`. -/
theorem dualCurve_eq : dualCurve X L t D K = {x | KL.phi X L x ≠ 0} ∩ dualLocus L t D K := rfl

include hg hKc h2 hdeg in
/-- **The origin lies in the dual locus**: `P_1` is trivial and `h⁰(K - D) = 2`. -/
theorem one_mem_dualLocus : (1 : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) ∈ dualLocus L t D K := by
  change Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t)
    (tens _ (lineBundle L t (K - D))
      (dualSheaf ((Scheme.Modules.pullback (curveι L t)).obj (fibreBundle L 1)))) 0) ≠ 0
  have hc : cls (tens _ (lineBundle L t (K - D))
      (dualSheaf ((Scheme.Modules.pullback (curveι L t)).obj (fibreBundle L 1)))) =
      cls (lineBundle L t (K - D)) := by
    rw [KernelsDet.cls_tens, cls_dual_pullback, cls_fibreBundle, PencilIncidenceFibres.phi_one,
      map_zero, neg_zero, add_zero]
  obtain ⟨e⟩ := KernelsDet.nonempty_iso_of_cls_eq hc
  rw [finrank_cohomologyOverField_eq_of_iso ℂ _ e 0,
    (finrank_lineBundle_residual L t n hg D K hKc h2 hdeg).1]
  norm_num

include hdim hamp hNS hfin hg hKc h2 hdeg in
/-- **The dual locus is infinite.** Were it finite, the family `dualFamily` on `X × C` would have
no cohomology on `{a} × C` for `a` off a finite set (`isZero_cohomology_dualTwist`) and none on
`X × {y}` for every `y ∈ C` (a nontrivial class of `Pic⁰(X)`, `KLVanish.hi_eq_zero`,
`exists_phi_ne`); then it has none on `{1} × C` (`isZero_cohomology_fibre_of_finite`), against
`one_mem_dualLocus`. -/
theorem dualLocus_infinite : (dualLocus L t D K).Infinite := by
  intro hS
  obtain ⟨a₀, ha₀⟩ := exists_phi_ne hdim L t hfin
  have hGr := KernelsDet.ofRank_one (dualFamily L t (lineBundle L t (K - D))
    ((Scheme.Modules.pullback (translate X a₀).left).obj L))
  have key := isZero_cohomology_fibre_of_finite X.hom (curveOf X L t)
    ⟨inferInstance, inferInstance, inferInstance⟩ ⟨inferInstance, inferInstance, inferInstance⟩
    (dualFamily L t (lineBundle L t (K - D))
      ((Scheme.Modules.pullback (translate X a₀).left).obj L)) ?_
    ((fun a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X => a.left) '' dualLocus L t D K) (hS.image _) ?_
    (1 : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X).left (Over.w _) 0
  · obtain ⟨e⟩ := nonempty_fibre₁_iso L t (1 : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
      (lineBundle L t (K - D)) ((Scheme.Modules.pullback (translate X a₀).left).obj L)
    have := ModuleCat.isZero_iff_subsingleton.1 key
    refine one_mem_dualLocus L t n hg D K hKc h2 hdeg ?_
    rw [← finrank_cohomologyOverField_eq_of_iso ℂ _ e 0]
    exact Module.finrank_zero_of_subsingleton
  · intro y hy i
    have hc := cls_fibre₂ L t y hy (lineBundle L t (K - D)) a₀
    have hz := hi_eq_zero hdim L hamp hNS _
      (hc ▸ sub_mem (phi_mem_picZero L a₀) (phi_mem_picZero L _))
      (hc ▸ sub_ne_zero.2 (ha₀ y hy)) i
    have hcoh := Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible _
      ((Scheme.Modules.pullback (sec₂ X.hom (curveOf X L t) y hy)).obj
        (dualFamily L t (lineBundle L t (K - D))
          ((Scheme.Modules.pullback (translate X a₀).left).obj L)))
    have := finiteDimensional_cohomologyOverField_of_isProper ℂ X.hom
      ((Scheme.Modules.pullback (sec₂ X.hom (curveOf X L t) y hy)).obj
        (dualFamily L t (lineBundle L t (K - D))
          ((Scheme.Modules.pullback (translate X a₀).left).obj L))) i
    exact ModuleCat.isZero_iff_subsingleton.2 (Module.finrank_zero_iff.1 hz)
  · intro a ha haT i
    have hz : Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t)
        ((Stacks.Duality.LocallyFreeTwist.twist _
          (dualSheaf ((Scheme.Modules.pullback (curveι L t)).obj
            (fibreBundle L (Over.homMk a ha : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X))))).obj
              (lineBundle L t (K - D))) 0) = 0 := by
      by_contra h
      exact haT ⟨Over.homMk a ha, h, rfl⟩
    have h0 := isZero_cohomology_dualTwist hdim L hamp hNS t n hg D K hKc h2 hdeg
      (fibreBundle L (Over.homMk a ha : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X))
      (by rw [cls_fibreBundle]; exact phi_mem_picZero L _) hz i
    obtain ⟨e⟩ := nonempty_fibre₁_iso L t (Over.homMk a ha : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
      (lineBundle L t (K - D)) ((Scheme.Modules.pullback (translate X a₀).left).obj L)
    have hcoh := Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible _
      ((Scheme.Modules.pullback (sec₁ X.hom (curveOf X L t) a ha)).obj
        (dualFamily L t (lineBundle L t (K - D))
          ((Scheme.Modules.pullback (translate X a₀).left).obj L)))
    exact isZero_cohomologyOverField_of_iso (curveOf X L t) e.symm i h0

omit [IsProper (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme] in
include hfin in
/-- **The reduction**: an infinite dual locus has infinitely many classes `φ_L(x) ≠ 0`
(`K(L)` finite: `φ_L` has finite fibres). -/
theorem infinite_image_dualCurve_of_infinite (h : (dualLocus L t D K).Infinite) :
    (KL.phi X L '' dualCurve X L t D K).Infinite := by
  intro himg
  refine h ((hfin.union (himg.biUnion
    fun c _ => (PencilIncidenceFibres.finite_phi_fibre L hfin c).1)).subset fun x hx => ?_)
  by_cases h0 : KL.phi X L x = 0
  · exact Or.inl ((KL.mem_kernelSet_iff X L x).2 h0)
  · exact Or.inr (Set.mem_iUnion₂.2 ⟨_, ⟨x, ⟨h0, hx⟩, rfl⟩, rfl⟩)

end Main

section Global

open DegreeGMinusOne

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]

/-- **(G0) from `K(L)` finite.** -/
theorem globalDualCurveInfinite_of_finite (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)
    (hfin : (KL.kernelSet X L).Finite) (n : ℕ) : GlobalDualCurveInfinite X L n := by
  intro t ht _ _ _ _ D K hKc _ h2 hdeg
  exact infinite_image_dualCurve_of_infinite L hfin t D K
    (dualLocus_infinite hdim L hamp hNS hfin t n ht.2 D K hKc h2 hdeg)

/-- **(G0)**: on the generic-setting surface (`dim X = 2`, `L` ample with `h⁰(L) = n ≥ 2`,
`NS(X) = ℤ[L]`), for every smooth `C ∈ |L|` of genus `n + 1` and every base-point-free pencil
`D` of degree `n` on `C`, the dual curve has infinitely many classes. -/
theorem globalDualCurveInfinite (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X) :
    GlobalDualCurveInfinite X L n :=
  globalDualCurveInfinite_of_finite L hdim hamp hNS (openKLFinite X hdim L hamp n hn hh0 hNS) n

end Global

end AbelianPetri.DualCurveInfinite
