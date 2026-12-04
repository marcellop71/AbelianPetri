/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.SardGrauert
import StacksFrontier.AlgebraicGeometry.Perfect.DerivedNakayama
import StacksFrontier.AlgebraicGeometry.Perfect.ProperFlatDirectImagePerfectBaseChange
import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPushforward.HigherDirectImageModels
import StacksFrontier.AlgebraicGeometry.Modules.StalkSupport
import StacksFrontier.AlgebraicGeometry.Descent.VectorBundleCodimensionOne
import StacksFrontier.AlgebraicGeometry.ModuleDescent.InvertibleInput
import StacksFrontier.AlgebraicGeometry.Perfect.DerivedStalk.StalkSpellingBridge
import StacksFrontier.AlgebraicGeometry.Modules.GlobalSectionsOverGamma
import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.DerivedPullbackTopDegree
import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.ContractingRationalCurves
import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.FibreDimensionStalkVanishing
import StacksFrontier.AlgebraicGeometry.Cohomology.ZeroDimensionalSupport.Vanishing

/-!
# Cohomology and base change along `pr₁`

`M = μ^*L ⊗ pr₂^*L^∨` is flat over `pr₁`, so `R pr₁_* M` is perfect and commutes with base change
to `Spec κ(a)`; where the fibre has no cohomology, derived Nakayama kills every stalk
(`mumfordBaseChange`). `Rᵠ pr₁_* M = 0` for `q ≥ 3` (Stacks 0E7D, `isZero_RPush_of_two_lt`); then
`R² pr₁_* M` commutes with base change in the top degree, and its support is exactly `K(L)` given
zero-dimensional support (`mumfordRTwoSuppSub`, `mumfordRTwoSuppSuper`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

attribute [local instance] HasDerivedCategory.standard

namespace AbelianPetri.KLBaseChange

open KLVanish

section Square

variable (X : Over (Spec (.of ℂ))) [GrpObj X]

omit [GrpObj X] in
theorem toUnit_left : (toUnit X).left = X.hom := by
  simp

omit [GrpObj X] in
/-- **The fibre of `pr₁` over a `ℂ`-point `a` is `X`**, through `(a, 𝟙)`. -/
theorem isPullback_fibreSection (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    IsPullback (fibreSection X a).left X.hom (fst X X).left a.left := by
  have hr : IsPullback (snd X X).left (fst X X).left X.hom X.hom :=
    (IsPullback.of_hasPullback X.hom X.hom).flip
  have h1 : (fibreSection X a).left ≫ (fst X X).left = X.hom ≫ a.left := by
    rw [← Over.comp_left, lift_fst, Over.comp_left, toUnit_left]
  refine IsPullback.of_right ?_ h1 hr
  have h2 : (fibreSection X a).left ≫ (snd X X).left = 𝟙 X.left := by
    rw [← Over.comp_left, lift_snd, Over.id_left]
  have h3 : a.left ≫ X.hom = 𝟙 _ := Over.w a
  rw [h2, h3]
  have : IsIso (𝟙 (𝟙_ (Over (Spec (.of ℂ)))).left) := IsIso.id _
  have : IsIso (𝟙 X.left) := IsIso.id _
  exact IsPullback.of_horiz_isIso ⟨by simp⟩

end Square

section Main

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]

/-- A `ℂ`-point is `Spec κ(x) ⟶ X` after `Spec ℂ ≅ Spec κ(x)`. -/
theorem left_eq_residue (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    a.left = Spec.map (residueFieldIsoBase X.hom (pointOf X a) (isClosed_pointOf X a)).hom ≫
      X.left.fromSpecResidueField (pointOf X a) :=
  ext_of_apply_closedPoint_eq X.hom (Over.w a)
    (pointOfClosedPoint_comp X.hom (pointOf X a) (isClosed_pointOf X a))
    (pointOfClosedPoint_apply X.hom (pointOf X a) (isClosed_pointOf X a) _).symm

/-- The fibre square over `Spec κ(x)`. -/
theorem isPullback_residue (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    IsPullback (fibreSection X a).left
      (X.hom ≫ Spec.map (residueFieldIsoBase X.hom (pointOf X a) (isClosed_pointOf X a)).hom)
      (fst X X).left (X.left.fromSpecResidueField (pointOf X a)) := by
  set s := Spec.map (residueFieldIsoBase X.hom (pointOf X a) (isClosed_pointOf X a)).hom
  have hr := isPullback_fibreSection X a
  rw [left_eq_residue a] at hr
  have : IsIso (𝟙 X.left) := IsIso.id _
  have hl : IsPullback (𝟙 X.left) (X.hom ≫ s) X.hom (inv s) :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  have := hl.paste_horiz hr
  rwa [Category.id_comp, IsIso.inv_hom_id_assoc] at this

variable (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]

/-- **`MumfordBaseChange` holds** (cohomology and base change, vanishing form, along `pr₁`):
`Rpr₁_* M` is perfect (`M` is flat over `X`, `pr₁` proper flat of finite presentation), its
derived fibre at `x = a` is `RΓ` of the fibre `(a,𝟙)^*M` (flat base change), which vanishes,
so the derived stalk vanishes (derived Nakayama) and so does every `(Rᵠ pr₁_* M)_x`. -/
theorem mumfordBaseChange : MumfordBaseChange X L := by
  intro a hvan q
  set f := (fst X X).left with hf
  set M := KL.mumfordBundle X L with hM
  set x := pointOf X a with hx
  set g' := (fibreSection X a).left
  set s := Spec.map (residueFieldIsoBase X.hom x (isClosed_pointOf X a)).hom
  have hsq : IsPullback g' (X.hom ≫ s) f (X.left.fromSpecResidueField x) := isPullback_residue a
  have hrk := KL.mumfordBundle_rank_one X L
  have hlf : SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} M :=
    SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree M 1
  have hcoh : M.IsCoherent := KL.mumfordBundle_isCoherent X L
  have hqc : M.IsQuasicoherent :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent M).1
  have hfp : M.IsFinitePresentation :=
    Stacks.ModuleDescent.isFinitePresentation_of_isFiniteLocallyFreeOfRank_one _ M hrk
  have : Flat f := inferInstance
  have hflat : IsFlatOver f.toLRSHom.toShHom M :=
    VectorBundleCodimensionOne.isFlatOver_of_isFiniteLocallyFree f M
  have hfP : FinitePresentation f := ⟨inferInstance, inferInstance, inferInstance⟩
  have hperf := ProperFlatDirectImage.isPerfect_derivedPushforwardModule f hfP inferInstance M
    hfp hflat
  obtain ⟨φ⟩ := ProperFlatDirectImage.nonempty_derivedPullback_derivedPushforwardModule_iso f hfP
    M hfp hflat (X.left.fromSpecResidueField x) (X.hom ≫ s) g' hsq
  -- the fibre `G = (a,𝟙)^*M` has no cohomology
  set G := (Scheme.Modules.pullback g').obj M with hG
  have hGrk := isFiniteLocallyFreeOfRank_pullback g' M 1
  have hGcoh : G.IsCoherent := AlgebraicGeometry.isCoherent_of_isFiniteLocallyFreeOfRank _ 1
  have hGqc : G.IsQuasicoherent :=
    Stacks.AlgebraicGeometry.AffineBaseChange.isQuasicoherent_pullback g' M
  have hGH : ∀ n : ℤ, IsZero (((moduleGlobalSections X.left).rightDerivedPlus n).obj G) := by
    intro n
    rcases lt_or_ge n 0 with hn | hn
    · exact isZero_moduleGlobalSections_rightDerivedPlus_of_neg X.left G n hn
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m := ⟨n.toNat, (Int.toNat_of_nonneg hn).symm⟩
      have hfd := finiteDimensional_cohomologyOverField_of_isProper ℂ X.hom G m
      have h := hvan m
      unfold hi at h
      have hsub := Module.finrank_zero_iff.1 h
      have hz : IsZero (((moduleGlobalSections X.left).rightDerived m).obj G) :=
        ModuleCat.isZero_iff_subsingleton.2 hsub
      exact hz.of_iso ((Stacks.DerivedIndexing.rightDerivedIso _ m).app _).symm
  have hz : IsZero (ProperFlatFibreEulerCharacteristic.derivedPushforwardModule (X.hom ≫ s) G) := by
    rw [DerivedCategory.isZero_iff_forall_isZero_homology]
    intro n
    refine IsZero.of_iso ?_
        (Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.homologyDerivedPushforwardSingleIso
      (X.hom ≫ s).toLRSHom.toShHom n G)
    open Stacks.AlgebraicGeometry.TopDegreeBaseChange in
    exact isZero_rightDerivedPlus_pushforward_of_isZero_cohomology
      (X.hom ≫ s) n G (hGH n)
  have hst := isZero_derivedStalkFunctor_obj_of_isZero_derivedPullback _ hperf x (hz.of_iso φ)
  have hmod : IsZero ((Stacks.ModuleSkyscraper.modulesStalkFunctor X.left x).obj
      ((DerivedCategory.homologyFunctor _ (q : ℤ)).obj
        (ProperFlatFibreEulerCharacteristic.derivedPushforwardModule f M))) :=
    (Functor.map_isZero (DerivedCategory.homologyFunctor _ (q : ℤ)) hst).of_iso
      (((Stacks.ModuleSkyscraper.modulesStalkFunctor X.left x).mapDerivedCategoryHomologyIso
        (q : ℤ)).app _).symm
  have hmod' : IsZero ((Stacks.ModuleSkyscraper.modulesStalkFunctor X.left x).obj
      (KL.RPush f q M)) :=
    hmod.of_iso ((Stacks.ModuleSkyscraper.modulesStalkFunctor X.left x).mapIso
      (Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.homologyDerivedPushforwardSingleIso
        f.toLRSHom.toShHom q M)).symm
  have hres := hmod'.of_iso ((restrictScalarsStalkFunctorIso x).app (KL.RPush f q M))
  rw [Scheme.Modules.notMem_supp_iff_isZero_stalk]
  rw [ModuleCat.isZero_iff_subsingleton] at hres ⊢
  exact hres

end Main

end AbelianPetri.KLBaseChange

namespace AbelianPetri.KLBaseChange

open KLVanish
open ExceptionalCurveContraction DegDiv LengthBoundProof BasePointsClosedProof

/-- The top-degree step of Stacks 0EX3: if `K` has no cohomology above `2` and `f^* H²(K) = 0`,
then `H²(Lf^* K) = 0`. -/
theorem isZero_homology_derivedPullback_of_isLE {X Y : Scheme.{0}} (f : X ⟶ Y)
    (K : DerivedCategory Y.Modules) (hK : DerivedCategory.TStructure.t.IsLE K 2)
    (hz : IsZero ((Scheme.Modules.pullback f).obj
      ((DerivedCategory.homologyFunctor Y.Modules 2).obj K))) :
    IsZero ((DerivedCategory.homologyFunctor X.Modules 2).obj
      ((Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f.toLRSHom.toShHom).obj
        K)) :=
  hz.of_iso (Stacks.AlgebraicGeometry.TopDegreeBaseChange.derivedPullbackTopDegreeIsoPullback
    f.toLRSHom.toShHom K 2 hK)

section Support

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
  (hdim : topologicalKrullDim X.left = 2)
  (hamp : Scheme.Modules.IsAmple X.left L)
  (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)

include hdim hamp hNS in
/-- **`MumfordRTwoSuppSub`** (`R2` unfolded), given `MumfordRTwoSuppDim`:
the support is finite, so (Jacobson) it consists of closed points, i.e. of `ℂ`-points, and these
lie in `K(L)` by `mem_kernelSet_of_mem_supp` and `mumfordBaseChange`. -/
theorem mumfordRTwoSuppSub (hs : KL.MumfordRTwoSuppDim X L) :
    ∀ x ∈ _root_.SheafOfModules.supp (KL.RPush (fst X X).left 2 (KL.mumfordBundle X L)),
      ∃ a ∈ KL.kernelSet X L, ∃ p, a.left p = x := by
  intro x hx
  set F := KL.RPush (fst X X).left 2 (KL.mumfordBundle X L)
  have : F.IsCoherent := KL.isCoherent_RPush_mumford X L 2
  have : F.IsFiniteType := SheafOfModules.IsCoherent.isFiniteType
  have hfin : (_root_.SheafOfModules.supp F).Finite := finite_supp_of_supp_le_zero ℂ X.hom F hs
  have hZ : IsClosed (_root_.SheafOfModules.supp F) := SheafOfModules.isClosed_supp F
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  set S := _root_.SheafOfModules.supp F ∩ closedPoints X.left
  have hSf : S.Finite := hfin.subset Set.inter_subset_left
  have hScl : IsClosed S := by
    rw [← Set.biUnion_of_singleton S]
    exact hSf.isClosed_biUnion fun y hy => mem_closedPoints_iff.1 hy.2
  have hsub : _root_.SheafOfModules.supp F ⊆ S :=
    calc _root_.SheafOfModules.supp F = closure (_root_.SheafOfModules.supp F) :=
          hZ.closure_eq.symm
      _ = closure S := (JacobsonSpace.closure_inter_closedPoints_eq_closure hZ.isLocallyClosed).symm
      _ ⊆ S := hScl.closure_subset_iff.2 subset_rfl
  obtain ⟨a, rfl⟩ := exists_pointOf X x (mem_closedPoints_iff.1 (hsub hx).2)
  have hdim' : topologicalKrullDim X.left = ((2 : ℕ) : WithBot ℕ∞) := by rw [hdim]; rfl
  exact ⟨a, mem_kernelSet_of_mem_supp L hdim' hamp hNS (mumfordBaseChange L) a 2 hx,
    IsLocalRing.closedPoint ℂ, rfl⟩

include hdim in
/-- **`Rᵠ pr₁_* M = 0` for `q ≥ 3`**: its support is closed, and at a closed point `x` the fibre of
`pr₁` is `X`, of dimension `2` (Stacks 0E7D). -/
theorem isZero_RPush_of_two_lt (q : ℕ) (hq : 2 < q) :
    IsZero (KL.RPush (fst X X).left q (KL.mumfordBundle X L)) := by
  set F := KL.RPush (fst X X).left q (KL.mumfordBundle X L)
  have : F.IsCoherent := KL.isCoherent_RPush_mumford X L q
  have : F.IsFiniteType := SheafOfModules.IsCoherent.isFiniteType
  have := KL.mumfordBundle_isCoherent X L
  have hM : (KL.mumfordBundle X L).IsQuasicoherent :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent
      (KL.mumfordBundle X L)).1
  refine KL.isZero_of_supp_eq_empty F (Set.eq_empty_iff_forall_notMem.2 fun y hy => ?_)
  obtain ⟨z, hz, hzc⟩ := (isClosed_closure (s := ({y} : Set X.left))).exists_closed_singleton
    ⟨y, subset_closure rfl⟩
  have hzs : z ∈ _root_.SheafOfModules.supp F :=
    (SheafOfModules.isClosed_supp F).closure_subset_iff.mpr (Set.singleton_subset_iff.2 hy) hz
  obtain ⟨a, rfl⟩ := exists_pointOf X z hzc
  have hfib : topologicalKrullDim ((fst X X).left.fiber (pointOf X a)) ≤
      ((2 : ℕ) : WithBot ℕ∞) := by
    have e := (isPullback_residue a).isoPullback
    change topologicalKrullDim (Limits.pullback (fst X X).left
      (X.left.fromSpecResidueField (pointOf X a)) : Scheme) ≤ _
    rw [← IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph, hdim]
    rfl
  exact (Stacks.AlgebraicGeometry.TopDegreeBaseChange.notMem_supp_iff_isZero_stalk F _).2
    (open Stacks.AlgebraicGeometry.TopDegreeBaseChange in
      isZero_stalk_rightDerivedPlus_of_topologicalKrullDim_fiber_le
      (fst X X).left (pointOf X a) 2 hfib _ (q : ℤ) (by exact_mod_cast hq)) hzs

include hdim hamp in
/-- **`MumfordRTwoSuppSuper`** (`R2` unfolded): every `a ∈ K(L)` is in the
support of `R² pr₁_* M`. Top-degree base change: `Rpr₁_* M` has no cohomology above `2`
(`isZero_RPush_of_two_lt`), so `H²(L i_x^* Rpr₁_* M) = i_x^* R² pr₁_* M` (Stacks 0EX3 step), while
by flat base change the left side is `H²(X, (a,𝟙)^*M) = H²(X, 𝒪_X) ≅ ℂ` (`a ∈ K(L)`). A zero
stalk at `x = a` would kill `i_x^* R² pr₁_* M`. -/
theorem mumfordRTwoSuppSuper :
    ∀ a ∈ KL.kernelSet X L, ∀ p, a.left p ∈
      _root_.SheafOfModules.supp (KL.RPush (fst X X).left 2 (KL.mumfordBundle X L)) := by
  intro a ha p
  have hs : ∀ u v : Spec (.of ℂ), u = v := fun u v => Subsingleton.elim u v
  obtain rfl : p = IsLocalRing.closedPoint ℂ := hs _ _
  by_contra hx
  change pointOf X a ∉ _ at hx
  set f := (fst X X).left with hf
  set M := KL.mumfordBundle X L with hM
  set x := pointOf X a with hxdef
  set g' := (fibreSection X a).left
  set s := Spec.map (residueFieldIsoBase X.hom x (isClosed_pointOf X a)).hom
  set r := X.left.fromSpecResidueField x
  have hsq : IsPullback g' (X.hom ≫ s) f r := isPullback_residue a
  have hrk := KL.mumfordBundle_rank_one X L
  have hlf : SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} M :=
    SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree M 1
  have hcoh : M.IsCoherent := KL.mumfordBundle_isCoherent X L
  have hqc : M.IsQuasicoherent :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent M).1
  have hfp : M.IsFinitePresentation :=
    Stacks.ModuleDescent.isFinitePresentation_of_isFiniteLocallyFreeOfRank_one _ M hrk
  have hflat : IsFlatOver f.toLRSHom.toShHom M :=
    VectorBundleCodimensionOne.isFlatOver_of_isFiniteLocallyFree f M
  have hfP : FinitePresentation f := ⟨inferInstance, inferInstance, inferInstance⟩
  obtain ⟨φ⟩ := ProperFlatDirectImage.nonempty_derivedPullback_derivedPushforwardModule_iso f hfP
    M hfp hflat r (X.hom ≫ s) g' hsq
  set G := (Scheme.Modules.pullback g').obj M with hG
  have hGqc : G.IsQuasicoherent :=
    Stacks.AlgebraicGeometry.AffineBaseChange.isQuasicoherent_pullback g' M
  set K := ProperFlatFibreEulerCharacteristic.derivedPushforwardModule f M
  have hLE : DerivedCategory.TStructure.t.IsLE K 2 := by
    have : K.IsLE 2 := (DerivedCategory.isLE_iff K 2).2 fun i hi => by
      obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n := ⟨i.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
      exact (isZero_RPush_of_two_lt L hdim n (by omega)).of_iso
        (Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.homologyDerivedPushforwardSingleIso
          f.toLRSHom.toShHom n M)
    exact this
  have hR2 : (KL.RPush f 2 M).IsFiniteType :=
    have : (KL.RPush f 2 M).IsCoherent := KL.isCoherent_RPush_mumford X L 2
    SheafOfModules.IsCoherent.isFiniteType
  have hpb : IsZero ((Scheme.Modules.pullback r).obj (KL.RPush f 2 M)) :=
    Stacks.AlgebraicGeometry.TopDegreeBaseChange.isZero_pullback_fromSpecResidueField_of_notMem_supp
      _ hR2 x hx
  have h1 : IsZero ((Scheme.Modules.pullback r).obj
      ((DerivedCategory.homologyFunctor X.left.Modules 2).obj K)) :=
    hpb.of_iso ((Scheme.Modules.pullback r).mapIso
      (Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.homologyDerivedPushforwardSingleIso
        f.toLRSHom.toShHom 2 M))
  have h2 : IsZero ((DerivedCategory.homologyFunctor _ 2).obj
      (ProperFlatFibreEulerCharacteristic.derivedPushforwardModule (X.hom ≫ s) G)) :=
    (isZero_homology_derivedPullback_of_isLE r K hLE h1).of_iso
      ((DerivedCategory.homologyFunctor _ 2).mapIso φ.symm)
  have h3 : IsZero (((Scheme.Modules.pushforward (X.hom ≫ s)).rightDerivedPlus 2).obj G) :=
    h2.of_iso (Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.homologyDerivedPushforwardSingleIso
      (X.hom ≫ s).toLRSHom.toShHom 2 G).symm
  have h4 := (Stacks.Cohomology.AffineBase.cohomologyIsoGlobalSectionsRightDerivedPushforward
    (X.hom ≫ s) 2).app ⟨G, hGqc⟩
  have h5 : IsZero (((moduleGlobalSections X.left).rightDerivedPlus 2).obj G) := by
    have h6 := (Functor.map_isZero (moduleGlobalSections _) h3).of_iso h4
    rw [ModuleCat.isZero_iff_subsingleton] at h6 ⊢
    exact h6
  have h8 : hi X G 2 = 0 := by
    have hz2 : IsZero (((moduleGlobalSections X.left).rightDerived 2).obj G) :=
      h5.of_iso ((Stacks.DerivedIndexing.rightDerivedIso _ 2).app _)
    have hsub : Subsingleton (((moduleGlobalSections X.left).rightDerived 2).obj G) :=
      ModuleCat.isZero_iff_subsingleton.1 hz2
    have : Subsingleton (cohomologyOverField ℂ X.hom G 2) := hsub
    exact Module.finrank_zero_of_subsingleton
  have := isInvertibleModule_fibreBundle L a
  have hc : cls (fibreBundle L a) = 0 := by
    rw [cls_fibreBundle]; exact (KL.mem_kernelSet_iff X L a).1 ha
  obtain ⟨e0⟩ := (Stacks.SheafOfModules.picardClass_eq_zero_iff _ _ _ _).1 hc
  obtain ⟨eG⟩ := mumfordFibreIso X L a
  have h9 : hi X G 2 = hi X (structureModule X.left) 2 := by
    unfold hi; exact finrank_cohomologyOverField_eq_of_iso ℂ X.hom (eG ≪≫ e0) 2
  rw [h9, hi_unit_two X L hamp hdim] at h8
  exact one_ne_zero h8

end Support

end AbelianPetri.KLBaseChange
