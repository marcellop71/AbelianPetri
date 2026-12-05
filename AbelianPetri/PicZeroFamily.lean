/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.KLBaseChange

/-!
# Every class of `Pic⁰(X)` is `t_x^* L ⊗ L⁻¹`

Part of the second proof for pencils in degree `g - 1` (`paper/degree-g-1.pdf`, Remark
`rem:eigen`): the first step of the global part. The project has no dual abelian surface, so the
classes `P ∈ Pic⁰(X)` are parametrized by `X` itself, `x ↦ P_x = t_x^* L ⊗ L⁻¹ = φ_L(x)`; this file
proves that the parametrization is onto (Mumford, *Abelian Varieties*, §8, Theorem 1).

## Proved here

* `exists_phi_eq`, `exists_phi_eq_of_mem`: for `L` ample (with the project's Néron–Severi
  hypothesis `hNS`), every `P ∈ Pic⁰(X)` (the classes `c` with `μ^* c = pr₁^* c + pr₂^* c`,
  `Faltings.picZero`) is `φ_L(a)` for a `ℂ`-point `a`.

The proof is Mumford's. Let `N = L⁻¹ ⊗ P⁻¹` and `F = μ^* L ⊗ pr₂^* N` on `X × X`. If `P` were not
some `φ_L(a)`, the fibre `t_a^* L ⊗ N` of `F` over every `a` (first factor) would be a nontrivial
element of `Pic⁰`, without cohomology (`KLVanish.hi_eq_zero`); by cohomology and base change in its
vanishing form (`not_mem_supp_RPush_of_fibre`, the proof of `KLBaseChange.mumfordBaseChange` for any
invertible `F`) every `Rᵠ pr₁_* F` would vanish, hence `Hⁿ(X × X, F) = 0`. The shear turns `F` into
`pr₁^* L ⊗ pr₂^* N`, whose `Hⁿ` is `h⁰(L) · hⁿ(N)` (Leray along `pr₂`, `hi_prodTens`), so
`χ(N) = 0`; but `χ(N) = χ(L) > 0` (`chi_tens_inv`, `chi_pos`, intersection numbers).

## Not proved here

* That `x ↦ P_x` is a family (the Mumford bundle restricted to `{x} × X` is `P_x`:
  `KLVanish.mumfordFibreIso`, already in the project) good enough for the incidence
  `{(x, l) : Hom(P_x, ker(φ - l q)) ≠ 0}` to be closed; that `λ` is regular on the dual curve.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

namespace AbelianPetri.PicZeroFamily

open ExceptionalCurveContraction DegDiv LengthBoundProof BasePointsClosedProof KLVanish

/-! ### `Hⁿ(X × X, pr₁^* L ⊗ pr₂^* N) = h⁰(L) · hⁿ(N)` -/

section Product

variable (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]
  (N : X.left.Modules) [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} N 1]

/-- `pr₁^* L ⊗ pr₂^* N` on `X × X`. -/
noncomputable abbrev prodTens : (X ⊗ X).left.Modules :=
  tens _ ((Scheme.Modules.pullback (fst X X).left).obj L)
    ((Scheme.Modules.pullback (snd X X).left).obj N)

variable (hdim : topologicalKrullDim X.left = 2) (hamp : Scheme.Modules.IsAmple X.left L)

include hdim hamp in
/-- `Rᵠ pr₂_*(pr₁^* L ⊗ pr₂^* N) = 0` for `q > 0` (ℕ-indexed): projection formula for the finite
locally free `N` (Stacks 01E8) and `Rᵠ pr₂_*(pr₁^* L) = 0` (`KL.isZero_rightDerived_snd`). -/
theorem isZero_rightDerived_snd_prodTens (q : ℕ) (hq : 0 < q) :
    IsZero (((Scheme.Modules.pushforward (snd X X).left).rightDerived q).obj (prodTens X L N)) := by
  let := Scheme.Modules.hasDerivedCategory (X ⊗ X).left
  let := Scheme.Modules.hasDerivedCategory X.left
  have e := Stacks.ProjectionFormula.higherDirectImageProjectionFormulaFiniteLocallyFreeIso
    (snd X X).left N ((Scheme.Modules.pullback (fst X X).left).obj L) q
  have h2 := (KL.isZero_rightDerived_snd X L hdim hamp q hq).of_iso
      ((Stacks.DerivedIndexing.rightDerivedIso (Scheme.Modules.pushforward (snd X X).left) q).app
        ((Scheme.Modules.pullback (fst X X).left).obj L)).symm
  have h3 := (((Stacks.SheafOfModules.Tensor.sheafTensor.{0, 0, 0, 0, 0} X.left.sheaf).flip.obj
      N).map_isZero h2).of_iso e
  exact h3.of_iso ((Stacks.DerivedIndexing.rightDerivedIso
    (Scheme.Modules.pushforward (snd X X).left) q).app _)

include hdim hamp in
/-- `Rᵠ pr₂_*(pr₁^* L ⊗ pr₂^* N) = 0` for `q > 0`. -/
theorem isZero_RPush_snd_prodTens (q : ℕ) (hq : 0 < q) :
    IsZero (KL.RPush (snd X X).left q (prodTens X L N)) :=
  (isZero_rightDerived_snd_prodTens X L N hdim hamp q hq).of_iso
    ((Stacks.DerivedIndexing.rightDerivedIso (Scheme.Modules.pushforward (snd X X).left) q).app
      _).symm

include hdim hamp in
/-- `hⁿ(X, pr₂_*(pr₁^* L ⊗ pr₂^* N)) = h⁰(L) · hⁿ(N)`: `pr₂_*(pr₁^* L) ≅ 𝒪^{h⁰(L)}` (flat base
change) and the degree-`0` projection formula. -/
theorem hi_push_snd_prodTens (n : ℕ) :
    hi X ((Scheme.Modules.pushforward (snd X X).left).obj (prodTens X L N)) n =
      hi X L 0 * hi X N n := by
  obtain ⟨c, ⟨e⟩⟩ := KL.exists_pushforward_iso_trivial X L
  rw [KL.hi_zero_eq_of_iso X L hdim hamp c e]
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hEc : N.IsCoherent := AlgebraicGeometry.isCoherent_of_isFiniteLocallyFreeOfRank _ 1
  let A := (Scheme.Modules.pullback (fst X X).left).obj L
  have e1 := (Stacks.ProjectionFormula.pushforwardTensorRightFiniteLocallyFreeNatIso
    (snd X X).left N).app A
  have := Stacks.AlgebraicGeometry.HigherDirectImageSections.isIso_baseChange X.hom X.hom
    (fst X X).left (snd X X).left (KL.isPullback_fst_snd X) L 0
  have e2 : (Scheme.Modules.pushforward (snd X X).left).obj A ≅
      (Scheme.Modules.pullback X.hom).obj ((Scheme.Modules.pushforward X.hom).obj L) :=
    ((Scheme.Modules.pushforward (snd X X).left).rightDerivedZeroIsoSelf.app A).symm ≪≫
      (asIso (Stacks.AlgebraicGeometry.HigherDirectImageSections.baseChange X.hom X.hom
        (fst X X).left (snd X X).left (KL.isPullback_fst_snd X).w L 0)).symm ≪≫
      (Scheme.Modules.pullback X.hom).mapIso
        ((Scheme.Modules.pushforward X.hom).rightDerivedZeroIsoSelf.app L)
  have e3 : (Scheme.Modules.pullback X.hom).obj ((Scheme.Modules.pushforward X.hom).obj L) ≅
      trivialSheaf X.left c :=
    (Scheme.Modules.pullback X.hom).mapIso e ≪≫
      SheafOfModules.pullbackObjFreeIso X.hom.toRingCatSheafHom (Fin c)
  have e1' : (Scheme.Modules.pushforward (snd X X).left).obj (prodTens X L N) ≅
      tens X.left ((Scheme.Modules.pushforward (snd X X).left).obj A) N := e1
  have e5 : tens X.left ((Scheme.Modules.pushforward (snd X X).left).obj A) N ≅
      tens X.left (trivialSheaf X.left c) N :=
    ((Stacks.SheafOfModules.Tensor.sheafTensor
      ⟨X.left.toRingedSpace.presheaf, X.left.toRingedSpace.IsSheaf⟩).mapIso (e2 ≪≫ e3)).app N
  have e4 := e1' ≪≫ e5
  have h4 := finrank_cohomologyOverField_eq_of_iso ℂ X.hom e4 n
  have h5 := (KL.finrank_tens_trivialSheaf X.hom N n c).2
  unfold hi
  rw [h4, h5]

include hdim hamp in
/-- **Künneth with one factor ample**: `hⁿ(X × X, pr₁^* L ⊗ pr₂^* N) = h⁰(L) · hⁿ(N)` (Leray along
`pr₂`, one row at `q = 0`). -/
theorem hi_prodTens (n : ℕ) : hi (X ⊗ X) (prodTens X L N) n = hi X L 0 * hi X N n := by
  have h := KL.leray_row_zero (snd X X).left X.hom (prodTens X L N)
    (fun q hq => isZero_RPush_snd_prodTens X L N hdim hamp q hq) n
  rw [KL.snd_left_comp] at h
  change hi (X ⊗ X) (prodTens X L N) n = _ at h
  rw [h]
  exact hi_push_snd_prodTens X L N hdim hamp n

end Product

/-! ### The family `μ^* L ⊗ pr₂^* N` -/

section Family

variable (X : Over (Spec (.of ℂ))) [GrpObj X] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]
  (N : X.left.Modules) [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} N 1]

/-- `μ^* L ⊗ pr₂^* N` on `X × X`; its fibre over a `ℂ`-point `a` of the first factor is
`t_a^* L ⊗ N` (`familyFibreIso`). -/
noncomputable abbrev family : (X ⊗ X).left.Modules :=
  tens _ ((Scheme.Modules.pullback μ[X].left).obj L)
    ((Scheme.Modules.pullback (snd X X).left).obj N)

/-- `shear^*(pr₁^* L ⊗ pr₂^* N) ≅ μ^* L ⊗ pr₂^* N`. -/
noncomputable def shearFamilyIso :
    (Scheme.Modules.pullback (KL.shear X).left).obj (prodTens X L N) ≅ family X L N :=
  KL.pullbackTensIso (KL.shear X).left _ _ ≪≫
    ((Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨(X ⊗ X).left.toRingedSpace.presheaf, (X ⊗ X).left.toRingedSpace.IsSheaf⟩).mapIso
        ((Scheme.Modules.pullbackComp (KL.shear X).left (fst X X).left).app L ≪≫
          eqToIso (congrArg (fun h => (Scheme.Modules.pullback h).obj L)
            (KL.shear_fst X)))).app _ ≪≫
    ((Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨(X ⊗ X).left.toRingedSpace.presheaf, (X ⊗ X).left.toRingedSpace.IsSheaf⟩).obj _).mapIso
        ((Scheme.Modules.pullbackComp (KL.shear X).left (snd X X).left).app _ ≪≫
          eqToIso (congrArg (fun h => (Scheme.Modules.pullback h).obj N) (KL.shear_snd X)))

/-- The family is invertible. -/
theorem family_rank_one :
    SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} (family X L N) 1 := by
  have hLag : SheafOfModules.IsInvertible X.left.presheaf X.left.ringCatSheaf.2 L := inferInstance
  have hLst : Stacks.SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).2 hLag
  have : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} L 1 :=
    (Stacks.SheafOfModules.Scheme.isInvertible_iff_isFiniteLocallyFreeOfRank_one X.left L).1 hLst
  have := isFiniteLocallyFreeOfRank_pullback μ[X].left L 1
  have := isFiniteLocallyFreeOfRank_pullback (snd X X).left N 1
  exact SheafOfModules.isFiniteLocallyFreeOfRank_tensorSheaf _ _ _ 1 1

variable [IsAbelianVariety ℂ X]

/-- **The fibre over `a`**: `(a, 𝟙)^*(μ^* L ⊗ pr₂^* N) ≅ t_a^* L ⊗ N`. -/
noncomputable def familyFibreIso (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    (Scheme.Modules.pullback (fibreSection X a).left).obj (family X L N) ≅
      tens X.left ((Scheme.Modules.pullback (translate X a).left).obj L) N :=
  KL.pullbackTensIso (fibreSection X a).left _ _ ≪≫
    ((Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨X.left.toRingedSpace.presheaf, X.left.toRingedSpace.IsSheaf⟩).mapIso
        ((Scheme.Modules.pullbackComp (fibreSection X a).left μ[X].left).app L ≪≫
          eqToIso (congrArg (fun h => (Scheme.Modules.pullback h).obj L)
            (fibreSection_mu X a)))).app _ ≪≫
    ((Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨X.left.toRingedSpace.presheaf, X.left.toRingedSpace.IsSheaf⟩).obj _).mapIso
        ((Scheme.Modules.pullbackComp (fibreSection X a).left (snd X X).left).app _ ≪≫
          eqToIso (congrArg (fun h => (Scheme.Modules.pullback h).obj N)
            (fibreSection_snd X a)) ≪≫
          (Scheme.Modules.pullbackId X.left).app _)

variable (hdim : topologicalKrullDim X.left = 2) (hamp : Scheme.Modules.IsAmple X.left L)

include hdim hamp in
/-- `hⁿ(X × X, μ^* L ⊗ pr₂^* N) = h⁰(L) · hⁿ(N)`, through the shear. -/
theorem hi_family (n : ℕ) : hi (X ⊗ X) (family X L N) n = hi X L 0 * hi X N n := by
  rw [← hi_prodTens X L N hdim hamp n,
    ← hi_pullback_of_isIso (X ⊗ X) (KL.shear X) (prodTens X L N)]
  unfold hi
  exact (finrank_cohomologyOverField_eq_of_iso ℂ _ (shearFamilyIso X L N) n).symm

end Family

/-! ### Cohomology and base change along `pr₁`, for any invertible module -/

section BaseChange

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  (G : (X ⊗ X).left.Modules) [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} G 1]

/-- **Cohomology and base change, vanishing form, along `pr₁`**: if the fibre `(a, 𝟙)^* G` of an
invertible `G` on `X × X` has no cohomology, then `a` is outside the support of every
`Rᵠ pr₁_* G`. The proof of `KLBaseChange.mumfordBaseChange`, for any invertible `G`. -/
theorem not_mem_supp_RPush_of_fibre (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (hvan : ∀ i, hi X ((Scheme.Modules.pullback (fibreSection X a).left).obj G) i = 0) (q : ℕ) :
    pointOf X a ∉ SheafOfModules.supp (KL.RPush (fst X X).left q G) := by
  set f := (fst X X).left with hf
  set x := pointOf X a with hx
  set g' := (fibreSection X a).left
  set s := Spec.map (residueFieldIsoBase X.hom x (isClosed_pointOf X a)).hom
  have hsq : IsPullback g' (X.hom ≫ s) f (X.left.fromSpecResidueField x) :=
    KLBaseChange.isPullback_residue a
  have hlf : SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} G :=
    SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree G 1
  have hfp : G.IsFinitePresentation :=
    Stacks.ModuleDescent.isFinitePresentation_of_isFiniteLocallyFreeOfRank_one _ G inferInstance
  have : Flat f := inferInstance
  have hflat : IsFlatOver f.toLRSHom.toShHom G :=
    VectorBundleCodimensionOne.isFlatOver_of_isFiniteLocallyFree f G
  have hfP : FinitePresentation f := ⟨inferInstance, inferInstance, inferInstance⟩
  have hperf := ProperFlatDirectImage.isPerfect_derivedPushforwardModule f hfP inferInstance G
    hfp hflat
  obtain ⟨φ⟩ := ProperFlatDirectImage.nonempty_derivedPullback_derivedPushforwardModule_iso f hfP
    G hfp hflat (X.left.fromSpecResidueField x) (X.hom ≫ s) g' hsq
  set H := (Scheme.Modules.pullback g').obj G with hH
  have hGH : ∀ n : ℤ, IsZero (((moduleGlobalSections X.left).rightDerivedPlus n).obj H) := by
    intro n
    rcases lt_or_ge n 0 with hn | hn
    · exact isZero_moduleGlobalSections_rightDerivedPlus_of_neg X.left H n hn
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m := ⟨n.toNat, (Int.toNat_of_nonneg hn).symm⟩
      have hGrk := isFiniteLocallyFreeOfRank_pullback g' G 1
      have hGcoh : H.IsCoherent := AlgebraicGeometry.isCoherent_of_isFiniteLocallyFreeOfRank _ 1
      have hfd := finiteDimensional_cohomologyOverField_of_isProper ℂ X.hom H m
      have h := hvan m
      unfold hi at h
      have hsub := Module.finrank_zero_iff.1 h
      have hz : IsZero (((moduleGlobalSections X.left).rightDerived m).obj H) :=
        ModuleCat.isZero_iff_subsingleton.2 hsub
      exact hz.of_iso ((Stacks.DerivedIndexing.rightDerivedIso _ m).app _).symm
  have hz : IsZero (ProperFlatFibreEulerCharacteristic.derivedPushforwardModule (X.hom ≫ s) H) := by
    rw [DerivedCategory.isZero_iff_forall_isZero_homology]
    intro n
    refine IsZero.of_iso ?_
        (Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.homologyDerivedPushforwardSingleIso
      (X.hom ≫ s).toLRSHom.toShHom n H)
    open Stacks.AlgebraicGeometry.TopDegreeBaseChange in
    exact isZero_rightDerivedPlus_pushforward_of_isZero_cohomology
      (X.hom ≫ s) n H (hGH n)
  have hst := isZero_derivedStalkFunctor_obj_of_isZero_derivedPullback _ hperf x (hz.of_iso φ)
  have hmod : IsZero ((Stacks.ModuleSkyscraper.modulesStalkFunctor X.left x).obj
      ((DerivedCategory.homologyFunctor _ (q : ℤ)).obj
        (ProperFlatFibreEulerCharacteristic.derivedPushforwardModule f G))) :=
    (Functor.map_isZero (DerivedCategory.homologyFunctor _ (q : ℤ)) hst).of_iso
      (((Stacks.ModuleSkyscraper.modulesStalkFunctor X.left x).mapDerivedCategoryHomologyIso
        (q : ℤ)).app _).symm
  have hmod' : IsZero ((Stacks.ModuleSkyscraper.modulesStalkFunctor X.left x).obj
      (KL.RPush f q G)) :=
    hmod.of_iso ((Stacks.ModuleSkyscraper.modulesStalkFunctor X.left x).mapIso
      (Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.homologyDerivedPushforwardSingleIso
        f.toLRSHom.toShHom q G)).symm
  have hres := hmod'.of_iso ((restrictScalarsStalkFunctorIso x).app (KL.RPush f q G))
  rw [Scheme.Modules.notMem_supp_iff_isZero_stalk]
  rw [ModuleCat.isZero_iff_subsingleton] at hres ⊢
  exact hres

/-- If no fibre of `G` over a `ℂ`-point has cohomology, every `Rᵠ pr₁_* G` vanishes: its support is
closed and contains no closed point (Jacobson). -/
theorem isZero_RPush_of_fibres
    (hvan : ∀ (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (i : ℕ),
      hi X ((Scheme.Modules.pullback (fibreSection X a).left).obj G) i = 0) (q : ℕ) :
    IsZero (KL.RPush (fst X X).left q G) := by
  apply KL.isZero_of_supp_eq_empty
  have hGc : G.IsCoherent := AlgebraicGeometry.isCoherent_of_isFiniteLocallyFreeOfRank _ 1
  have : (KL.RPush (fst X X).left q G).IsCoherent :=
    ProperCoherenceWitness.higherDirectImageIsCoherent _ _ _ inferInstance inferInstance _ hGc q
  have : (KL.RPush (fst X X).left q G).IsFiniteType := SheafOfModules.IsCoherent.isFiniteType
  have hZ : IsClosed (SheafOfModules.supp (KL.RPush (fst X X).left q G)) :=
    SheafOfModules.isClosed_supp _
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  have hcp : SheafOfModules.supp (KL.RPush (fst X X).left q G) ∩ closedPoints X.left = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun x ⟨hx, hxc⟩ => ?_
    obtain ⟨a, rfl⟩ := exists_pointOf X x (mem_closedPoints_iff.1 hxc)
    exact not_mem_supp_RPush_of_fibre G a (hvan a) q hx
  rw [← hZ.closure_eq, ← JacobsonSpace.closure_inter_closedPoints_eq_closure hZ.isLocallyClosed,
    hcp, closure_empty]

/-- If no fibre of `G` over a `ℂ`-point has cohomology, neither has `G` (Leray along `pr₁`). -/
theorem hi_eq_zero_of_fibres
    (hvan : ∀ (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (i : ℕ),
      hi X ((Scheme.Modules.pullback (fibreSection X a).left).obj G) i = 0) (n : ℕ) :
    hi (X ⊗ X) G n = 0 := by
  have hz := KL.isZero_cohomology_of_baseVanishing (fst X X).left X.hom G
    (fun p q _ => KL.isZero_cohomologyOverField_of_isZero X.hom
      (isZero_RPush_of_fibres G hvan q) p) n (isZero_RPush_of_fibres G hvan n)
  rw [KL.fst_left_comp X] at hz
  unfold hi
  have : Subsingleton (cohomologyOverField ℂ (X ⊗ X).hom G n) :=
    ModuleCat.isZero_iff_subsingleton.1 hz
  exact Module.finrank_zero_of_subsingleton

end BaseChange

/-! ### Euler characteristics -/

section Chi

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  (hdim : topologicalKrullDim X.left = ((2 : ℕ) : WithBot ℕ∞))
  (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
  (hamp : Scheme.Modules.IsAmple X.left L)
  (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)

include hdim hamp in
/-- **`χ(L) > 0`** for `L` ample: `χ(L) = (L · L) / 2` (`(L · L⁻¹) = χ(𝒪) - χ(L) - χ(L⁻¹) + χ(𝒪)`,
`χ(𝒪) = 0`, `χ(L⁻¹) = χ(L)`). -/
theorem chi_pos : 0 < chi X L := by
  have hdim2 : topologicalKrullDim X.left = 2 := hdim
  have := isInvertibleModule_invL L
  have hχ : chi X (SheafOfModules.unit X.left.ringCatSheaf) = 0 :=
    chiStructureZero X hdim2 L hamp
  have hpos := β_cls_pos hdim L L hamp hamp
  have hβ : β X hdim.le (cls L) (cls (invL X L)) = -β X hdim.le (cls L) (cls L) := by
    rw [cls_invL, β_neg_right]
  rw [β_cls, intersectionNumber_two_eq_eulerCharacteristic ℂ X.hom hdim.le] at hβ
  change chi X (tens X.left L (invL X L)) - chi X L - chi X (invL X L) +
    chi X (SheafOfModules.unit X.left.ringCatSheaf) = _ at hβ
  have e : tens X.left L (invL X L) ≅ tens X.left (invL X L) L :=
    Stacks.SheafOfModules.TensorPresentations.tensorSheafSwap X.left.toRingedSpace L (invL X L)
  rw [chi_congr X (e ≪≫ invLTensorIso X L), chi_invL' hdim L hamp L, hχ] at hβ
  linarith

include hdim hamp hNS in
/-- **`χ(L⁻¹ ⊗ P⁻¹) = χ(L)`** for `P ∈ Pic⁰`: `(L⁻¹ · P⁻¹) = (L · P) = 0`, `χ(P⁻¹) = 0`. -/
theorem chi_tens_inv (P : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P]
    (hp : cls P ∈ Faltings.picZero ℂ X)
    [Stacks.Ample.IsInvertibleModule X.left (invL X L)]
    [Stacks.Ample.IsInvertibleModule X.left (invL X P)] :
    chi X (tens X.left (invL X L) (invL X P)) = chi X L := by
  have hdim2 : topologicalKrullDim X.left = 2 := hdim
  have hχ : chi X (SheafOfModules.unit X.left.ringCatSheaf) = 0 :=
    chiStructureZero X hdim2 L hamp
  have hβ : β X hdim.le (cls (invL X L)) (cls (invL X P)) = 0 := by
    rw [cls_invL, cls_invL, β_neg_left, β_neg_right, neg_neg,
      β_cls_picZero hdim L hamp hNS hp]
  rw [β_cls, intersectionNumber_two_eq_eulerCharacteristic ℂ X.hom hdim.le] at hβ
  change chi X (tens X.left (invL X L) (invL X P)) - chi X (invL X L) - chi X (invL X P) +
    chi X (SheafOfModules.unit X.left.ringCatSheaf) = 0 at hβ
  rw [chi_invL' hdim L hamp L, chi_invL' hdim L hamp P, chi_picZero hdim L hamp P hp, hχ] at hβ
  linarith

end Chi

/-! ### Surjectivity of `φ_L` onto `Pic⁰` -/

section Main

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  (hdim : topologicalKrullDim X.left = ((2 : ℕ) : WithBot ℕ∞))
  (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
  (hamp : Scheme.Modules.IsAmple X.left L)
  (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)

include hdim hamp hNS in
/-- **`φ_L` is onto `Pic⁰`** (Mumford, *Abelian Varieties*, §8, Theorem 1): every invertible `P`
with class in `Pic⁰(X)` has the class of `t_a^* L ⊗ L⁻¹` for some `ℂ`-point `a`. -/
theorem exists_phi_eq (P : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P]
    (hp : cls P ∈ Faltings.picZero ℂ X) :
    ∃ a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X, KL.phi X L a = cls P := by
  by_contra hne
  push Not at hne
  have hdim2 : topologicalKrullDim X.left = 2 := hdim
  have := isInvertibleModule_invL L
  have := isInvertibleModule_invL P
  set N := tens X.left (invL X L) (invL X P) with hNdef
  have hNinv : Stacks.Ample.IsInvertibleModule X.left N :=
    Stacks.SheafOfModules.isInvertible_tensorSheaf _ _ _ _
  have hNst : Stacks.SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property N :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ N).2 hNinv
  have hN1 : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} N 1 :=
    (Stacks.SheafOfModules.Scheme.isInvertible_iff_isFiniteLocallyFreeOfRank_one X.left N).1 hNst
  have hcN : cls N = -cls L - cls P := by
    have h := Stacks.SheafOfModules.picardClass_tensorSheaf X.left.presheaf
      (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) (invL X L) (invL X P)
      (Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ inferInstance)
      (Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ inferInstance)
      (Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ hNinv)
    change cls (invL X L) + cls (invL X P) = cls N at h
    rw [← h, cls_invL, cls_invL, sub_eq_add_neg]
  -- every fibre `t_a^* L ⊗ N` is a nontrivial element of `Pic⁰`, without cohomology
  have hfib : ∀ (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (i : ℕ),
      hi X ((Scheme.Modules.pullback (fibreSection X a).left).obj (family X L N)) i = 0 := by
    intro a i
    have hT : Stacks.Ample.IsInvertibleModule X.left
        ((Scheme.Modules.pullback (translate X a).left).obj L) := isInvertible_pullbackObj _ L
    have hTN : Stacks.Ample.IsInvertibleModule X.left
        (tens X.left ((Scheme.Modules.pullback (translate X a).left).obj L) N) :=
      Stacks.SheafOfModules.isInvertible_tensorSheaf _ _ _ _
    have hc : cls (tens X.left ((Scheme.Modules.pullback (translate X a).left).obj L) N) =
        KL.phi X L a - cls P := by
      have h := Stacks.SheafOfModules.picardClass_tensorSheaf X.left.presheaf
        (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace)
        ((Scheme.Modules.pullback (translate X a).left).obj L) N
        (Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ hT)
        (Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ hNinv)
        (Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ hTN)
      change cls _ + cls N = cls _ at h
      have hpb : Stacks.Picard.schemePullbackClassHom (translate X a).left (cls L) =
          Stacks.Picard.schemePullbackClass (translate X a).left (cls L) := rfl
      rw [← h, hcN, phi_eq, hpb, schemePullbackClass_cls]
      abel
    unfold hi
    rw [finrank_cohomologyOverField_eq_of_iso ℂ X.hom (familyFibreIso X L N a)]
    refine hi_eq_zero hdim L hamp hNS _ ?_ ?_ i
    · rw [hc]; exact sub_mem (phi_mem_picZero L a) hp
    · rw [hc]; exact sub_ne_zero.2 (hne a)
  -- so `X × X` has no cohomology, and `h⁰(L) · hⁿ(N) = 0`
  have hFr := family_rank_one X L N
  have hN0 : ∀ n, hi X N n = 0 := by
    intro n
    have h := hi_family X L N hdim2 hamp n
    rw [hi_eq_zero_of_fibres (family X L N) hfib n] at h
    have hL0 : hi X L 0 ≠ 0 := by
      have h0 := chi_eq_h0 X hdim2 L hamp
      have := chi_pos hdim L hamp
      intro h'
      change chi X L = (hi X L 0 : ℤ) at h0
      rw [h', Nat.cast_zero] at h0
      omega
    exact (mul_eq_zero.1 h.symm).resolve_left hL0
  have hχN : chi X N = 0 := by
    unfold chi
    simp [hN0]
  have h1 := chi_tens_inv hdim L hamp hNS P hp
  rw [← hNdef, hχN] at h1
  have h2 := chi_pos hdim L hamp
  omega

include hdim hamp hNS in
/-- **`φ_L` is onto `Pic⁰`**, on classes: every `c ∈ Pic⁰(X)` is `φ_L(a) = [t_a^* L] - [L]`. -/
theorem exists_phi_eq_of_mem (c : Stacks.Picard.ofScheme X.left)
    (hc : c ∈ Faltings.picZero ℂ X) :
    ∃ a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X, KL.phi X L a = c := by
  obtain ⟨P, hP, rfl⟩ := Stacks.SheafOfModules.exists_picardClass_eq _ _ c
  have : Stacks.Ample.IsInvertibleModule X.left P :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ P).1 hP
  exact exists_phi_eq hdim L hamp hNS P hc

end Main

end AbelianPetri.PicZeroFamily
