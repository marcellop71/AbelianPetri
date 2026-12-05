/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.Theta.Degree
import AbelianPetri.Spectral.Theta.GenericPoint
import AbelianPetri.Spectral.FiniteSupportCount

/-!
# The transform of a sheaf of finite length, and `deg_H 𝒯 ≤ 2n²` with no hypothesis

Setting of `Theta/Degree.lean`: `X` an abelian surface over `ℂ`, `L` invertible,
`Λ = μ^* L ⊗ pr₂^* L^∨` the Mumford bundle, `Φ^q(M) = R^q pr₁_* ((pr₂^* M ⊗ Λ) ⊗ pr₁^* N)`
(`thetaFunctor L N q`).

## Proved here

* `phiPointIso`: for a `ℂ`-point `y` of `X` and a quasi-coherent `A` on `Spec ℂ`,
  `Φ⁰_{K,N}(y_* A) ≅ (π^* A ⊗ K|_{X × {y}}) ⊗ (pr₁^* N)|_{X × {y}}` (`pointFamily`), any kernel
  `K`. The family of `y_* A` is the direct image along the closed immersion
  `(𝟙, y) : X ⟶ X × X` (`secPt`, affine base change and the projection formula,
  `pointFamilyIso`), and `pr₁ ∘ (𝟙, y) = 𝟙`. No base change theorem for `pr₁` is used.
* `nonempty_thetaFunctor_point_iso`, `cls_pointBundle`: `Φ⁰(a_* 𝒪) ≅ Λ|_{X × {a}} ⊗ N`
  (`pointBundle`), an invertible sheaf of class `[N] + [L] + φ_L(a)`.
* `rk_degH_of_mono_picZero`: a coherent subsheaf of an invertible sheaf of class in `Pic⁰` has
  rank at most one and `deg_H ≤ 0`.
* `exists_hom_point_ne_zero`: a nonzero coherent sheaf `T` has a nonzero map to the skyscraper
  `a_* 𝒪` at a `ℂ`-point `a` of its support (`a^* T` is free and not zero, Stacks 056J).
* **`finiteLengthTransform`**: `FiniteLengthTransform L N` for `[N] + [L] ∈ Pic⁰`: for `T`
  coherent with zero-dimensional support, `rk Φ⁰(T) ≤ χ(T)` and `deg_H Φ⁰(T) ≤ 0`. Induction on
  `χ(T)`: with `I` the image of a nonzero `T ⟶ a_* 𝒪` and `T'` its kernel, `χ(T') < χ(T)`
  (`χ(I) > 0`), `0 ⟶ Φ⁰(T') ⟶ Φ⁰(T) ⟶ Φ⁰(I)` is exact, and the image of the last map is a
  subsheaf of `Φ⁰(I) ⊆ Φ⁰(a_* 𝒪)`, invertible of class in `Pic⁰`. Only left exactness of `Φ⁰`
  is used; the epimorphism `T ⟶ a_* 𝒪` and `χ(a_* 𝒪) = 1` are not needed.
* `degH_thetaSheaf_twistN_le_of_eq`, **`degH_thetaSheaf_lmE_le`**: `deg_H 𝒯 ≤ 2n²` for the
  pencil, `N = L⁻¹ ⊗ P_{x₀}⁻¹` and any `ℂ`-point `x₀`, with no hypothesis beyond the standing
  block of `Theta/GenericPoint.exists_theta_numerics_lmE`.
* **`exists_theta_numerics_degH_lmE`**: there is `x₀` off `C + K(L)` with `χ(𝒯) = 2n²`,
  `rk 𝒯 = 0` and `deg_H 𝒯 ≤ 2n²`.

## NOT proved here

* `FiniteLengthTransform L N` without `[N] + [L] ∈ Pic⁰` (in general
  `deg_H Φ⁰(a_* 𝒪) = deg_H (L ⊗ N)`, not `0`).
* That `Φ⁰(T)` is locally free of rank `χ(T)`, or `deg_H Φ⁰(T) = 0`: only the two inequalities.
* The equality `deg_H 𝒯 = 2n²`: only the upper bound.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

namespace AbelianPetri.Spectral.Theta

open Stacks.ProjectionFormula (tensorRightInvertible)
open KLVanish ExceptionalCurveContraction DegDiv LengthBoundProof BasePointsClosedProof
open DualCurveInfinite
open Stacks.Zeta

section Point

variable {X : Over (Spec (.of ℂ))} (y : Spec (.of ℂ) ⟶ X.left) (hy : y ≫ X.hom = 𝟙 _)

/-- The section `(𝟙, y) : X ⟶ X × X` of a `ℂ`-point `y`. -/
noncomputable def secPt : X.left ⟶ (X ⊗ X).left := sec₂ X.hom X.hom y hy

/-- `pr₁ ∘ (𝟙, y) = 𝟙`. -/
theorem secPt_fst : secPt y hy ≫ (fst X X).left = 𝟙 X.left := sec₂_fst X.hom X.hom y hy

/-- `pr₂ ∘ (𝟙, y)` is the constant map `y`. -/
theorem secPt_snd : secPt y hy ≫ (snd X X).left = X.hom ≫ y := sec₂_snd X.hom X.hom y hy

/-- The square `X ⟶ Spec ℂ`, `(𝟙, y) : X ⟶ X × X` over `y`, `pr₂` is cartesian. -/
theorem isPullback_secPoint :
    IsPullback X.hom (secPt y hy) y (snd X X).left :=
  (isPullback_sec₂ X.hom X.hom y hy).flip



include hy in
/-- A `ℂ`-point is a closed immersion. -/
theorem isClosedImmersion_point_fl : IsClosedImmersion y :=
  isClosedImmersion_of_comp_eq_id (Y := Spec (.of ℂ)) X.hom y hy

include hy in
/-- `(𝟙, y)` is a closed immersion. -/
theorem isClosedImmersion_secPoint : IsClosedImmersion (secPt y hy) :=
  haveI := isClosedImmersion_point_fl y hy
  MorphismProperty.of_isPullback (P := @IsClosedImmersion) (isPullback_secPoint y hy) inferInstance

variable (K : (X ⊗ X).left.Modules) (N : X.left.Modules) (A : (Spec (.of ℂ)).Modules)

/-- The family on `X = X × {y}`. -/
noncomputable def pointFamily : X.left.Modules :=
  tens _ (tens _ ((Scheme.Modules.pullback X.hom).obj A)
      ((Scheme.Modules.pullback (secPt y hy)).obj K))
    ((Scheme.Modules.pullback (secPt y hy)).obj
      ((Scheme.Modules.pullback (fst X X).left).obj N))

/-- The family of `y_* A` on `X × X` is the direct image of `pointFamily` along `(𝟙, y)`. -/
noncomputable def pointFamilyIso [A.IsQuasicoherent] :
    (family X K N).obj ((Scheme.Modules.pushforward y).obj A) ≅
      (Scheme.Modules.pushforward (secPt y hy)).obj (pointFamily y hy K N A) :=
  haveI := isClosedImmersion_point_fl y hy
  haveI := isClosedImmersion_secPoint y hy
  haveI := Stacks.AlgebraicGeometry.AffineBaseChangeIso.isIso_baseChangeNatTrans_of_isAffineHom
    (isPullback_secPoint y hy) A
  tensMapIso (tensMapIso (asIso ((Stacks.AlgebraicGeometry.AffinePushforward.baseChangeNatTrans
    (isPullback_secPoint y hy).w).app A)) K ≪≫
      Stacks.AffineProjectionFormula.closedImmersionProjectionFormulaIso _ _ K) _ ≪≫
    Stacks.AffineProjectionFormula.closedImmersionProjectionFormulaIso _ _ _

/-- `Φ⁰(y_* A)` is the family on `X × {y}`. -/
noncomputable def phiPointIso [A.IsQuasicoherent] :
    (Phi X K N 0).obj ((Scheme.Modules.pushforward y).obj A) ≅ pointFamily y hy K N A :=
  (Stacks.RightDerivedPlus.rightDerivedPlusZeroIso
      (Scheme.Modules.pushforward (fst X X).left)).app _ ≪≫
    (Scheme.Modules.pushforward (fst X X).left).mapIso (pointFamilyIso y hy K N A) ≪≫
    (Scheme.Modules.pushforwardComp (secPt y hy) (fst X X).left).app _ ≪≫
    (Scheme.Modules.pushforwardCongr (secPt_fst y hy)).app _ ≪≫
    (Scheme.Modules.pushforwardId X.left).app _

end Point


section PointClass

attribute [local instance] isInvertible_pullbackObj isInvertibleModule_invL
  KL.Reduced.isInvertibleModule_mumfordBundle KernelsDet.ofRank_one

variable {X : Over (Spec (.of ℂ))} [GrpObj X] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]
  (N : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left N]
  (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)

omit [GrpObj X] in
/-- `(𝟙, a)` in the cartesian structure of `Over (Spec ℂ)`. -/
theorem secPoint_eq : secPt a.left (Over.w a) = (lift (𝟙 X) (toUnit X ≫ a)).left := by
  refine (KL.isPullback_fst_snd X).hom_ext ?_ ?_
  · rw [← Over.comp_left, lift_fst, Over.id_left]
    exact secPt_fst a.left (Over.w a)
  · rw [← Over.comp_left, lift_snd, Over.comp_left, KLBaseChange.toUnit_left]
    exact secPt_snd a.left (Over.w a)

/-- The invertible sheaf `Λ|_{X × {a}} ⊗ N`. -/
noncomputable def pointBundle : X.left.Modules :=
  tens _ ((Scheme.Modules.pullback (secPt a.left (Over.w a))).obj (KL.mumfordBundle X L))
    ((Scheme.Modules.pullback (secPt a.left (Over.w a))).obj
      ((Scheme.Modules.pullback (fst X X).left).obj N))

/-- `pointBundle` is invertible. -/
theorem isInvertibleModule_pointBundle :
    Stacks.Ample.IsInvertibleModule X.left (pointBundle L N a) := by
  unfold pointBundle
  infer_instance

attribute [local instance] isInvertibleModule_pointBundle

/-- `[Λ|_{X × {a}} ⊗ N] = [N] + [L] + φ_L(a)`. -/
theorem cls_pointBundle : cls (pointBundle L N a) = cls N + cls L + KL.phi X L a := by
  have hptL : Stacks.Picard.schemePullbackClass (toUnit X ≫ a).left (cls L) = 0 :=
    spc_point (X' := X) L a (toUnit X) rfl
  have hμ : (lift (𝟙 X) (toUnit X ≫ a)).left ≫ μ[X].left = (translate X a).left := by
    rw [← Over.comp_left]; rfl
  have hs : (lift (𝟙 X) (toUnit X ≫ a)).left ≫ (snd X X).left = (toUnit X ≫ a).left := by
    rw [← Over.comp_left, lift_snd]
  have hf : (lift (𝟙 X) (toUnit X ≫ a)).left ≫ (fst X X).left = 𝟙 X.left := by
    rw [← Over.comp_left, lift_fst, Over.id_left]
  unfold pointBundle
  rw [KernelsDet.cls_tens,
    ← schemePullbackClass_cls (secPt a.left (Over.w a)) (KL.mumfordBundle X L),
    ← schemePullbackClass_cls (secPt a.left (Over.w a))
      ((Scheme.Modules.pullback (fst X X).left).obj N),
    ← schemePullbackClass_cls (fst X X).left N, cls_mumfordBundle, sub_eq_add_neg, secPoint_eq]
  simp only [Stacks.Picard.schemePullbackClass_add, spc_neg,
    Stacks.Picard.schemePullbackClass_comp]
  rw [hμ, hs, hf, hptL, Stacks.Picard.schemePullbackClass_id, phi_eq]
  change _ = cls N + cls L +
    (Stacks.Picard.schemePullbackClass (translate X a).left (cls L) - cls L)
  abel

/-- The skyscraper `a_* 𝒪` at a `ℂ`-point `a`. -/
noncomputable def skyscraperAt : X.left.Modules :=
  (Scheme.Modules.pushforward (show Spec (.of ℂ) ⟶ X.left from a.left)).obj
    (structureModule (Spec (.of ℂ)))

omit [Stacks.Ample.IsInvertibleModule X.left L] [Stacks.Ample.IsInvertibleModule X.left N] in
/-- **`Φ⁰(a_* 𝒪) ≅ Λ|_{X × {a}} ⊗ N`.** -/
theorem nonempty_thetaFunctor_point_iso :
    Nonempty ((thetaFunctor L N 0).obj (skyscraperAt a) ≅ pointBundle L N a) := by
  have : (structureModule (Spec (.of ℂ))).IsQuasicoherent := inferInstance
  exact ⟨phiPointIso a.left (Over.w a) (KL.mumfordBundle X L) N (structureModule _) ≪≫
    tensMapIso (tensMapIso (Scheme.Modules.pullbackUnitIso X.hom) _ ≪≫ KL.unitTensIso _ _) _⟩

omit [GrpObj X] in
/-- The skyscraper is coherent. -/
theorem isCoherent_skyscraperAt [IsLocallyNoetherian X.left] : (skyscraperAt a).IsCoherent := by
  have hcl : IsClosedImmersion (show Spec (.of ℂ) ⟶ X.left from a.left) :=
    isClosedImmersion_point_fl a.left (Over.w a)
  have hUc : (structureModule (Spec (.of ℂ))).IsCoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent _
  exact ProperCoherenceWitness.isCoherent_pushforward
    (show Spec (.of ℂ) ⟶ X.left from a.left) _

end PointClass

section Sub

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  (hdim : topologicalKrullDim X.left = 2)
  (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]

include hdim in
/-- A coherent subsheaf of an invertible sheaf of class in `Pic⁰` has rank at most one and
`deg_H ≤ 0`. -/
theorem rk_degH_of_mono_picZero (hamp : Scheme.Modules.IsAmple X.left L)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)
    (P : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P]
    (hP : cls P ∈ Faltings.picZero ℂ X) {B : X.left.Modules} (hB : B.IsCoherent) (m : B ⟶ P)
    [Mono m] : rk X B ≤ 1 ∧ degH X L B ≤ 0 := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  obtain ⟨hPc, hPtf, hP1⟩ := KernelsPicZero.invertible_basics P
  have hPd : degH X L P = 0 := by
    have h := degH_eq_of_cls hdim L hamp hNS P 0 (by simpa using hP)
    simpa using h
  have hQc : (cokernel m).IsCoherent := @SheafOfModules.cokernel_isCoherent _ _ _ _ _ hB hPc m
  have hS : (ShortComplex.mk m (cokernel.π m) (cokernel.condition m)).ShortExact :=
    { exact := ShortComplex.exact_cokernel m }
  have r := rankAdditive X _ hS hB hPc hQc
  have d := degH_add_of_shortExact L hS hB hPc hQc r
  dsimp only at r d
  by_cases h0 : rk X B = 0
  · have hz := ExtMin.isZero_of_mono_of_rk_zero m hPc hPtf hB h0
    exact ⟨by omega, (degH_eq_zero_of_isZero L hz hB).le⟩
  · have hQ0 : rk X (cokernel m) = 0 := by omega
    have := torsionDegreeNonneg L hdim hamp _ hQc hQ0
    exact ⟨by omega, by linarith⟩

end Sub

section Devissage

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]

/-- **A nonzero coherent sheaf maps nontrivially to the skyscraper at a `ℂ`-point of its
support.** -/
theorem exists_hom_point_ne_zero {T : X.left.Modules} (hT : T.IsCoherent) (hne : ¬ IsZero T) :
    ∃ (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (f : T ⟶ skyscraperAt a), f ≠ 0 := by
  have : T.IsFiniteType := SheafOfModules.IsCoherent.isFiniteType
  have : T.IsQuasicoherent :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent T).1
  obtain ⟨x, hx⟩ : (_root_.SheafOfModules.supp T).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    exact fun h => hne (KL.isZero_of_supp_eq_empty T h)
  obtain ⟨z, hz, hzc⟩ := (isClosed_closure (s := ({x} : Set X.left))).exists_closed_singleton
    ⟨x, subset_closure rfl⟩
  have hzs : z ∈ _root_.SheafOfModules.supp T :=
    (SheafOfModules.isClosed_supp T).closure_subset_iff.mpr (Set.singleton_subset_iff.2 hx) hz
  obtain ⟨a, rfl⟩ := exists_pointOf X z hzc
  refine ⟨a, ?_⟩
  let y : Spec (.of ℂ) ⟶ X.left := a.left
  set M := (Scheme.Modules.pullback y).obj T with hM
  have hMs : (IsLocalRing.closedPoint ℂ : Spec (.of ℂ)) ∈ _root_.SheafOfModules.supp M := by
    rw [hM, Stacks.Modules.supp_pullback y T]
    exact hzs
  have hMc : M.IsCoherent := isCoherent_pullback y T
  have : M.IsQuasicoherent :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent M).1
  obtain ⟨I, ⟨e₀⟩⟩ := GroupSchemeDifferentials.exists_free_iso_of_isQuasicoherent_spec_field ℂ M
  have hI : (SheafOfModules.free (R := (Spec (.of ℂ)).ringCatSheaf) I).IsCoherent := by
    have := isWeakSerreClass_coherentModules (Spec (.of ℂ))
    exact ObjectProperty.prop_of_iso (P := fun P : (Spec (.of ℂ)).Modules => P.IsCoherent) e₀ hMc
  have : Finite I := AlgebraicGeometry.VectorBundleCodimensionOne.finite_of_isFiniteType_free
    (genericPoint (Spec (.of ℂ))) I hI.isFiniteType
  let _ := Fintype.ofFinite I
  obtain ⟨c, ⟨e⟩⟩ : ∃ c : ℕ, Nonempty (M ≅ trivialSheaf (Spec (.of ℂ)) c) :=
    ⟨Fintype.card I, ⟨e₀ ≪≫ SheafOfModules.freeFunctor.mapIso (Fintype.equivFin I).toIso⟩⟩
  have hMne : ¬ IsZero M := fun hz =>
    (AlgebraicGeometry.Scheme.Modules.notMem_supp_iff_isZero_stalk M _).2
      (Functor.map_isZero _ hz) hMs
  by_contra hall
  push Not at hall
  let adj := Scheme.Modules.pullbackPushforwardAdjunction y
  have hg : ∀ g : M ⟶ structureModule (Spec (.of ℂ)), g = 0 := by
    intro g
    have h1 := hall (adj.homEquiv _ _ g)
    have h2 : adj.homEquiv T (structureModule (Spec (.of ℂ)))
        (0 : M ⟶ structureModule (Spec (.of ℂ))) = 0 := by
      rw [Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]
    exact (adj.homEquiv _ _).injective (h1.trans h2.symm)
  refine hMne (IsZero.of_iso ?_ e)
  obtain _ | k := c
  · exact isZero_trivialSheaf_zero _
  · let e' := trivialSheafSuccIso (Spec (.of ℂ)) k
    have h1 := hg (e.hom ≫ e'.hom ≫ biprod.fst)
    have h2 : (biprod.fst : structureModule (Spec (.of ℂ)) ⊞ trivialSheaf (Spec (.of ℂ)) k ⟶ _)
        = 0 := by
      have h3 : (biprod.fst : structureModule (Spec (.of ℂ)) ⊞ trivialSheaf (Spec (.of ℂ)) k ⟶ _)
          = e'.inv ≫ e.inv ≫ e.hom ≫ e'.hom ≫ biprod.fst := by simp
      rw [h3, h1, comp_zero, comp_zero]
    have h4 : 𝟙 (structureModule (Spec (.of ℂ))) = 0 := by
      rw [← biprod.inl_fst (Y := trivialSheaf (Spec (.of ℂ)) k), h2, comp_zero]
    exact isZero_obj_free' (𝟭 (Spec (.of ℂ)).Modules) (k + 1) ((IsZero.iff_id_eq_zero _).2 h4)

end Devissage

section Main

attribute [local instance] isInvertibleModule_pointBundle KernelsDet.ofRank_one

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  (hdim : topologicalKrullDim X.left = 2)
  (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
  (N : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left N]

include hdim in
/-- **The transform of a sheaf of finite length** (`FiniteLengthTransform L N` of
`Theta/Degree.lean`), for `[N] + [L] ∈ Pic⁰`. -/
theorem finiteLengthTransform (hamp : Scheme.Modules.IsAmple X.left L)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)
    (hN : cls N + cls L ∈ Faltings.picZero ℂ X) : FiniteLengthTransform L N := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hc : ∀ {F : X.left.Modules}, F.IsCoherent → ((thetaFunctor L N 0).obj F).IsCoherent :=
    fun hF => isCoherent_Phi _ N hF 0
  have zero : ∀ T : X.left.Modules, T.IsCoherent →
      topologicalKrullDim (_root_.SheafOfModules.supp T) ≤ 0 → IsZero T →
      (rk X ((thetaFunctor L N 0).obj T) : ℤ) ≤ chi X T ∧
        degH X L ((thetaFunctor L N 0).obj T) ≤ 0 := by
    intro T hT hd hz
    have hz' : IsZero ((thetaFunctor L N 0).obj T) := Functor.map_isZero _ hz
    rw [rk_eq_zero_of_isZero hz', degH_eq_zero_of_isZero L hz' (hc hT)]
    exact ⟨by simpa using chi_nonneg_of_supp_le_zero hT hd, le_rfl⟩
  have key : ∀ (n : ℕ) (T : X.left.Modules), T.IsCoherent →
      topologicalKrullDim (_root_.SheafOfModules.supp T) ≤ 0 → chi X T ≤ n →
      (rk X ((thetaFunctor L N 0).obj T) : ℤ) ≤ chi X T ∧
        degH X L ((thetaFunctor L N 0).obj T) ≤ 0 := by
    intro n
    induction n with
    | zero =>
      intro T hT hd hχ
      refine zero T hT hd ?_
      by_contra h
      have := chi_pos_of_supp_le_zero hT hd h
      omega
    | succ n ih =>
      intro T hT hd hχ
      by_cases hz : IsZero T
      · exact zero T hT hd hz
      obtain ⟨a, f, hf⟩ := exists_hom_point_ne_zero hT hz
      have hκc := isCoherent_skyscraperAt a
      -- the image `I` of `f`, and `0 ⟶ T' ⟶ T ⟶ I ⟶ 0`
      set p := Abelian.factorThruImage f with hp
      have hIc : (Abelian.image f).IsCoherent := isCoherent_image f hT hκc
      have hIne : ¬ IsZero (Abelian.image f) := fun h => hf (by
        rw [← Abelian.image.fac f, h.eq_of_tgt (Abelian.factorThruImage f) 0, zero_comp])
      have hS₁ : (ShortComplex.mk (kernel.ι p) p (kernel.condition p)).ShortExact :=
        { exact := ShortComplex.exact_kernel p }
      have hS₂ : (ShortComplex.mk (Abelian.image.ι f) (cokernel.π (Abelian.image.ι f))
          (cokernel.condition _)).ShortExact :=
        { exact := ShortComplex.exact_cokernel _ }
      have hKc : (kernel p).IsCoherent := @SheafOfModules.kernel_isCoherent _ _ _ _ _ hT hIc p
      have hId : topologicalKrullDim (_root_.SheafOfModules.supp (Abelian.image f)) ≤ 0 :=
        ((Topology.IsEmbedding.inclusion
          (Stacks.AlgebraicGeometry.IrreducibleDevissage.supp_subset_of_epi p
            inferInstance)).isInducing.topologicalKrullDim_le).trans hd
      have hKd : topologicalKrullDim (_root_.SheafOfModules.supp (kernel p)) ≤ 0 :=
        ((Topology.IsEmbedding.inclusion
          (Bogo.supp_subset_of_mono (kernel.ι p))).isInducing.topologicalKrullDim_le).trans hd
      have hχ₁ := chi_add_of_shortExact hS₁ hKc hT hIc
      dsimp only at hχ₁
      have hIpos := chi_pos_of_supp_le_zero hIc hId hIne
      obtain ⟨ihr, ihd⟩ := ih (kernel p) hKc hKd (by omega)
      -- the transform
      have hm₁ := mono_Phi_zero_map X (KL.mumfordBundle X L) N hS₁
      have hm₂ := mono_Phi_zero_map X (KL.mumfordBundle X L) N hS₂
      dsimp only at hm₁ hm₂
      have hw : (thetaFunctor L N 0).map (kernel.ι p) ≫ (thetaFunctor L N 0).map p = 0 := by
        rw [← Functor.map_comp, kernel.condition, Functor.map_zero]
      have hex : (ShortComplex.mk _ _ hw).Exact := Phi_exact X (KL.mumfordBundle X L) N hS₁ 0
      obtain ⟨r₁, d₁⟩ := rk_degH_of_exact_of_mono L _ _ hw hex (hc hKc) (hc hT) (hc hIc)
      obtain ⟨e⟩ := nonempty_thetaFunctor_point_iso L N a
      have hJc := isCoherent_image ((thetaFunctor L N 0).map p) (hc hT) (hc hIc)
      have hP : cls (pointBundle L N a) ∈ Faltings.picZero ℂ X := by
        rw [cls_pointBundle]
        exact add_mem hN (phi_mem_picZero L a)
      have hmono : Mono (Abelian.image.ι ((thetaFunctor L N 0).map p) ≫
          (thetaFunctor L N 0).map (Abelian.image.ι f) ≫ e.hom) :=
        mono_comp _ _
      obtain ⟨rJ, dJ⟩ := rk_degH_of_mono_picZero hdim L hamp hNS (pointBundle L N a) hP hJc
        (Abelian.image.ι ((thetaFunctor L N 0).map p) ≫
          (thetaFunctor L N 0).map (Abelian.image.ι f) ≫ e.hom)
      refine ⟨?_, ?_⟩
      · rw [r₁, hχ₁]
        push_cast
        omega
      · rw [d₁]
        linarith
  intro T hT hd
  exact key (chi X T).toNat T hT hd (Int.self_le_toNat _)

end Main

section Pencil

open PencilFamily PencilIncidence DegreeGMinusOne IncidenceScheme PencilIncidenceFibres

attribute [local instance] isInvertibleModule_twistN AlgebraicGeometry.modulesLinear

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

/-- **`deg_H 𝒯 ≤ 2n²`** for the pencil and the twist `N = L⁻¹ ⊗ P_{x₀}⁻¹`, any `x₀`, from one
`ℂ`-point `a₀` off `K(L)` with `H²(X, 𝒲 ⊗ P_{a₀}) = 0`. Sections indexed by `Fin h`, `h = 2`. -/
theorem degH_thetaSheaf_twistN_le_of_eq (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hg : genus (curveOf X L t) = n + 1) (hd : divDeg D = n)
    (hKc : IsCanonicalDivisor (curveOf X L t) K) (h2 : h0 (curveOf X L t) D = 2)
    (x₀ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    {h : ℕ} (hh : h = 2) (s : Fin h → (pushedLineBundle L t D).sections)
    (hepi : Epi (evalMap _ s)) (a₀ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (hφ : KL.phi X L a₀ ≠ 0)
    (ha : hi X (tens X.left (lmDual _ s) (fibreBundle L a₀)) 2 = 0) :
    degH X L (thetaSheaf L (twistN L x₀) _ s) ≤ 2 * (n : ℤ) ^ 2 := by
  subst hh
  have hA := isInvertibleModule_lineBundle L t D
  have hN : cls (twistN L x₀) + cls L ∈ Faltings.picZero ℂ X := by
    have hc : cls (twistN L x₀) + cls L = -KL.phi X L x₀ := by rw [cls_twistN]; abel
    rw [hc]
    exact (Faltings.picZero ℂ X).neg_mem (phi_mem_picZero L x₀)
  have h0 : IsZero ((Phi0 X (KL.mumfordBundle X L) 0).obj (pushedLineBundle L t D)) :=
    isZero_Phi0_zero_of_point L t (lineBundle L t D) a₀
      (hi_pushedLineBundle_tens_fibreBundle hdim L hamp hNS t D n hg hd s hepi a₀ hφ ha)
  exact degH_thetaSheaf_pencil_le hdim L (twistN L x₀) hamp n hn hh0 hNS hN t hg D K hd hKc h2 s
    hepi h0 a₀ ha (finiteLengthTransform hdim L (twistN L x₀) hamp hNS hN)

/-- **`deg_H 𝒯 ≤ 2n²` for the pencil, with no hypothesis beyond the standing block** of
`exists_theta_numerics_lmE`; `N = L⁻¹ ⊗ P_{x₀}⁻¹` for any `ℂ`-point `x₀`. -/
theorem degH_thetaSheaf_lmE_le (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    (h2 : h0 (curveOf X L t) D = 2)
    {m : ℕ} (j : trivialSheaf X.left m ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hq : q ≠ 0) (hφ : ∀ c : ℂ, φ ≠ c • q)
    (hdeg : divDeg D = n) (hg : IsSmoothCurveOfGenus X L t (n + 1))
    (x₀ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    degH X L (thetaSheaf L (twistN L x₀) _ s) ≤ 2 * (n : ℤ) ^ 2 := by
  obtain ⟨a₀, hφa, ha⟩ := exists_point_hi_two_eq_zero hdim hamp n hn hh0 hNS t D K hKc s hD hs
    h2 j q w hS φ hq hφ
  exact degH_thetaSheaf_twistN_le_of_eq hdim hamp n hn hh0 hNS t D K hg.2 hdeg hKc h2 x₀ h2 s
    hs.1 a₀ hφa ha

/-- **The numbers of `𝒯` for the pencil, packaged**: in the setting of
`exists_theta_numerics_lmE` there is a `ℂ`-point `x₀` off `C + K(L)` such that, for
`N = L⁻¹ ⊗ P_{x₀}⁻¹`, `χ(𝒯) = 2n²`, `rk 𝒯 = 0` and `deg_H 𝒯 ≤ 2n²`. -/
theorem exists_theta_numerics_degH_lmE (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    (h2 : h0 (curveOf X L t) D = 2)
    {m : ℕ} (j : trivialSheaf X.left m ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hq : q ≠ 0) (hφ : ∀ c : ℂ, φ ≠ c • q)
    (hdeg : divDeg D = n) (hg : IsSmoothCurveOfGenus X L t (n + 1)) :
    ∃ x₀ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X,
      (∀ (y : Spec (.of ℂ) ⟶ (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme)
        (hy : y ≫ curveOf X L t = 𝟙 _), KL.phi X L x₀ ≠ KL.phi X L (ptX L t y hy)) ∧
      chi X (thetaSheaf L (twistN L x₀) _ s) = 2 * (n : ℤ) ^ 2 ∧
      rk X (thetaSheaf L (twistN L x₀) _ s) = 0 ∧
      degH X L (thetaSheaf L (twistN L x₀) _ s) ≤ 2 * (n : ℤ) ^ 2 := by
  obtain ⟨x₀, hx₀, hχ, hr⟩ := exists_theta_numerics_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs
    h2 j q w hS φ hq hφ hdeg hg
  exact ⟨x₀, hx₀, hχ, hr, degH_thetaSheaf_lmE_le hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 j q
    w hS φ hq hφ hdeg hg x₀⟩

end Pencil

end AbelianPetri.Spectral.Theta
