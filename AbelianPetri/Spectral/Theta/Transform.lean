/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.NoSections
import AbelianPetri.KLFirstOrder
import AbelianPetri.PicZeroFamily
import AbelianPetri.ChiEndProof
import StacksFrontier.Topology.Sheaves.Cohomology.CechDerived.DerivedDeltaFunctor
import StacksFrontier.AlgebraicGeometry.Modules.CoherentPullbackPushforward
import StacksFrontier.AlgebraicGeometry.CoherentPullback.Basic
import StacksFrontier.AlgebraicGeometry.TensorCoherence.Basic
import StacksFrontier.AlgebraicGeometry.Algebraization.CoherentTripleTwistSupport
import StacksFrontier.AlgebraicGeometry.TopDegreeCoherentFiniteness.Support
import StacksFrontier.AlgebraicGeometry.Morphisms.Support.PullbackSkyscraper

/-!
# The theta transform of a Lazarsfeld–Mukai kernel (route T, step T1)

`X` is an abelian surface over `ℂ`, `L` an invertible module, `Λ = μ^* L ⊗ pr₂^* L^∨` the
project's Mumford bundle on `X × X` (`KL.mumfordBundle`). For a sheaf `M` on `X` and an
invertible `N` on `X` the file studies

  `Φ^q(M) = R^q pr₁_* ((pr₂^* M ⊗ Λ) ⊗ pr₁^* N)`,

and, for sections `s` generating `M` with kernel `𝒲 = lmDual M s`, the sheaf `𝒯 = Φ²(𝒲)`.
The plan's `R² pr₁_*(Λ₃ ⊗ pr₁^* 𝒫 ⊗ pr₂^* 𝒲)` with `Λ₃ = Λ ⊗ pr₁^* L^∨` is the case
`N = L^∨ ⊗ 𝒫`, the tensor factors being written in another order.

## Definitions

* `family X K N`, `Phi X K N q`: the transform with an arbitrary rank-one kernel `K` on `X × X`
  and rank-one twist `N`; `Phi0 X K q` is the untwisted one.
* `thetaFunctor L N q := Phi X (KL.mumfordBundle X L) N q`, `thetaSheaf L N M s`.
* `lmSeq M s`: the complex `lmDual M s ⟶ 𝒪^h ⟶ M`.

## What is proved

* `Phiδ`, `Phi_exact`, `Phi_exact_δ`, `Phi_δ_exact`, `Phiδ_naturality`: the long exact sequence
  of `Φ` for a short exact sequence of sheaves on `X`, and its naturality.
* `phiTwistIso`: `Φ^q_{K,N} ≅ Φ₀^q_K ⋙ (- ⊗ N)` (projection formula); `supp_Phi`.
* `isCoherent_Phi`, `isCoherent_thetaSheaf`: coherence.
* `isZero_Phi_of_two_lt`, `epi_Phi_two_map`: `Φ^q = 0` for `q > 2`, and `Φ²` is right exact.
* `notMem_supp_Phi_two_iff`, `notMem_supp_thetaFunctor_iff`: a `ℂ`-point `a` is off the support
  of `Φ²(M)` iff `H²(X, M ⊗ (t_a^* L ⊗ L^∨)) = 0`. This is the fibre description, stated on
  supports: the fibre of `Φ²(M)` at `a` vanishes iff that `H²` does.
* `isZero_Phi_two_of_supp_dim_le_one`: `Φ²(M) = 0` when `dim Supp M ≤ 1`.
* `mem_supp_thetaFunctor_iff_of_picZero`: for `M` invertible of degree zero, `a ∈ Supp Φ²(M)` iff
  `[M] + φ_L(a) = 0`.
* `isZero_thetaFunctor_lmDual`: `Φ^q(𝒲) = 0` for `q ≠ 2`, from `KL.MumfordVanish` and the
  hypothesis `Φ⁰(M) = 0`.
* `thetaSheaf_shortExact`: `0 ⟶ Φ¹(M) ⟶ 𝒯 ⟶ Φ²(𝒪^h) ⟶ 0` is short exact when
  `dim Supp M ≤ 1`; `phiUnitIso`, `supp_thetaFunctor_unit`: `Φ²(𝒪) ≅ KL.R2 X L ⊗ N`, supported
  where `KL.R2 X L` is.
* `mumfordVanish`: `KL.MumfordVanish X L` in the setting of the theorem.

## What is not proved

* That `Φ⁰(M) = 0` for `M = i_* A`: it is a hypothesis of `isZero_thetaFunctor_lmDual`. It
  follows from the vanishing of `H⁰(C, A ⊗ P_a)` for one `a` (semicontinuity, and `Φ⁰(M)` being
  torsion free); neither step is available in the project.
* An isomorphism between the fibre of `𝒯` at `a` and `H²(X, 𝒲 ⊗ P_a)`, or its duality with
  `Hom(P_a, E)`: only the vanishing criterion above is proved.
* Nothing about `χ`, the degree or the rank of `𝒯`: see `Theta/Numerics.lean`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

namespace AbelianPetri.Spectral.Theta

open Stacks.ProjectionFormula (tensorRightInvertible)
open Stacks.Cohomology.CechDelta (rightDerivedPlusδ rightDerivedPlus_deltaAxioms)

section Kernel

variable (X : Over (Spec (.of ℂ)))
  (K : (X ⊗ X).left.Modules) (N : X.left.Modules)

/-- The family on `X × X` attached to a sheaf `M` on `X`, a kernel `K` on `X × X` and a twist `N`
on `X`: `M ↦ (pr₂^* M ⊗ K) ⊗ pr₁^* N`. -/
noncomputable def family : X.left.Modules ⥤ (X ⊗ X).left.Modules :=
  Scheme.Modules.pullback (snd X X).left ⋙ tensorRightInvertible (X ⊗ X).left K ⋙
    tensorRightInvertible (X ⊗ X).left ((Scheme.Modules.pullback (fst X X).left).obj N)

/-- **The integral transform with kernel `K` and twist `N`**:
`Φ^q(M) = R^q pr₁_* ((pr₂^* M ⊗ K) ⊗ pr₁^* N)`. -/
noncomputable def Phi (q : ℕ) : X.left.Modules ⥤ X.left.Modules :=
  family X K N ⋙ (Scheme.Modules.pushforward (fst X X).left).rightDerivedPlus (q : ℤ)

/-- `family` on objects, in the project's `tens`. -/
theorem family_obj (M : X.left.Modules) :
    (family X K N).obj M = tens _ (tens _ ((Scheme.Modules.pullback (snd X X).left).obj M) K)
      ((Scheme.Modules.pullback (fst X X).left).obj N) := rfl

/-- `Φ^q` on objects, as the project's `KL.RPush`. -/
theorem Phi_obj (q : ℕ) (M : X.left.Modules) :
    (Phi X K N q).obj M = KL.RPush (fst X X).left q ((family X K N).obj M) := rfl

/-- `pr₂ : X × X ⟶ X` is flat. -/
instance flat_snd_left : Flat (snd X X).left := by
  change Flat (pullback.snd X.hom X.hom); infer_instance

variable [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} K 1]
  [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} N 1]

/-- A rank-one kernel is finite locally free. -/
theorem isFiniteLocallyFree_kernel : SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} K :=
  SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree.{0, 0, 0} K 1

instance : PreservesFiniteLimits (family X K N) := by
  have := preservesFiniteLimits_modulesPullback_of_flat (snd X X).left
  have := isFiniteLocallyFree_kernel X K
  have := SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree.{0, 0, 0} N 1
  unfold family
  infer_instance

instance : PreservesFiniteColimits (family X K N) := by
  have := isFiniteLocallyFree_kernel X K
  have := SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree.{0, 0, 0} N 1
  unfold family
  infer_instance

instance : (family X K N).Additive := by
  have := isFiniteLocallyFree_kernel X K
  have := SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree.{0, 0, 0} N 1
  unfold family
  infer_instance

instance (q : ℕ) : (Phi X K N q).Additive := by
  have := (rightDerivedPlus_deltaAxioms (Scheme.Modules.pushforward (fst X X).left)).1 q
  unfold Phi
  infer_instance

/-- `family` is exact: `pr₂` is flat and the two tensor factors are invertible. -/
theorem shortExact_family {S : ShortComplex X.left.Modules} (hS : S.ShortExact) :
    (S.map (family X K N)).ShortExact := hS.map_of_exact _

/-- The connecting map `Φ^q(S.X₃) ⟶ Φ^{q+1}(S.X₁)` of a short exact sequence `S`. -/
noncomputable def Phiδ {S : ShortComplex X.left.Modules} (hS : S.ShortExact) (q : ℕ) :
    (Phi X K N q).obj S.X₃ ⟶ (Phi X K N (q + 1)).obj S.X₁ :=
  rightDerivedPlusδ (Scheme.Modules.pushforward (fst X X).left) (shortExact_family X K N hS) q

/-- The long exact sequence of `Φ`, at `Φ^q(S.X₂)`. -/
theorem Phi_exact {S : ShortComplex X.left.Modules} (hS : S.ShortExact) (q : ℕ) :
    (S.map (Phi X K N q)).Exact :=
  ((rightDerivedPlus_deltaAxioms (Scheme.Modules.pushforward (fst X X).left)).2.2.1
    (shortExact_family X K N hS) q).choose_spec

/-- `Φ^q(g) ≫ δ = 0`. -/
theorem map_Phiδ {S : ShortComplex X.left.Modules} (hS : S.ShortExact) (q : ℕ) :
    (Phi X K N q).map S.g ≫ Phiδ X K N hS q = 0 :=
  ((rightDerivedPlus_deltaAxioms (Scheme.Modules.pushforward (fst X X).left)).2.2.2.1
    (shortExact_family X K N hS) q).choose

/-- The long exact sequence of `Φ`, at `Φ^q(S.X₃)`. -/
theorem Phi_exact_δ {S : ShortComplex X.left.Modules} (hS : S.ShortExact) (q : ℕ) :
    (ShortComplex.mk _ _ (map_Phiδ X K N hS q)).Exact :=
  ((rightDerivedPlus_deltaAxioms (Scheme.Modules.pushforward (fst X X).left)).2.2.2.1
    (shortExact_family X K N hS) q).choose_spec

/-- `δ ≫ Φ^{q+1}(f) = 0`. -/
theorem Phiδ_map {S : ShortComplex X.left.Modules} (hS : S.ShortExact) (q : ℕ) :
    Phiδ X K N hS q ≫ (Phi X K N (q + 1)).map S.f = 0 :=
  ((rightDerivedPlus_deltaAxioms (Scheme.Modules.pushforward (fst X X).left)).2.2.2.2.1
    (shortExact_family X K N hS) q).choose

/-- The long exact sequence of `Φ`, at `Φ^{q+1}(S.X₁)`. -/
theorem Phi_δ_exact {S : ShortComplex X.left.Modules} (hS : S.ShortExact) (q : ℕ) :
    (ShortComplex.mk _ _ (Phiδ_map X K N hS q)).Exact :=
  ((rightDerivedPlus_deltaAxioms (Scheme.Modules.pushforward (fst X X).left)).2.2.2.2.1
    (shortExact_family X K N hS) q).choose_spec

/-- The connecting map is natural in the short exact sequence. -/
theorem Phiδ_naturality {S S' : ShortComplex X.left.Modules} (hS : S.ShortExact)
    (hS' : S'.ShortExact) (φ : S ⟶ S') (q : ℕ) :
    (Phi X K N q).map φ.τ₃ ≫ Phiδ X K N hS' q =
      Phiδ X K N hS q ≫ (Phi X K N (q + 1)).map φ.τ₁ :=
  (rightDerivedPlus_deltaAxioms (Scheme.Modules.pushforward (fst X X).left)).2.2.2.2.2
    (shortExact_family X K N hS) (shortExact_family X K N hS')
    ((family X K N).mapShortComplex.map φ) q

/-- `Φ⁰` is left exact. -/
theorem mono_Phi_zero_map {S : ShortComplex X.left.Modules} (hS : S.ShortExact) :
    Mono ((Phi X K N 0).map S.f) := by
  have h := (rightDerivedPlus_deltaAxioms (Scheme.Modules.pushforward (fst X X).left)).2.1
    (shortExact_family X K N hS)
  simpa [Phi] using h


/-- A module that is finite locally free of rank one is invertible. -/
theorem isInvertible_of_rankOne {Y : Scheme.{0}} (K : Y.Modules)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} K 1] :
    SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 K :=
  (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ K).1
    ((Stacks.SheafOfModules.Scheme.isInvertible_iff_isFiniteLocallyFreeOfRank_one Y K).2
      inferInstance)

/-- **The untwisted transform** `Φ₀^q(M) = R^q pr₁_* (pr₂^* M ⊗ K)`. -/
noncomputable def Phi0 (q : ℕ) : X.left.Modules ⥤ X.left.Modules :=
  Scheme.Modules.pullback (snd X X).left ⋙ tensorRightInvertible (X ⊗ X).left K ⋙
    (Scheme.Modules.pushforward (fst X X).left).rightDerivedPlus (q : ℤ)

/-- The projection formula `R^q f_*(F ⊗ f^* E) ≅ R^q f_* F ⊗ E` for `E` finite locally free, as an
isomorphism of functors on `rightDerived` (Stacks' statement, whose `rightDerivedPlus` is taken
in another derived-category instance than the project's). -/
noncomputable def projRightDerivedIso {Y Z : Scheme.{0}} (f : Y ⟶ Z) (E : Z.Modules)
    [SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} E] (q : ℕ) :
    tensorRightInvertible Y ((Scheme.Modules.pullback f).obj E) ⋙
        (Scheme.Modules.pushforward f).rightDerived q ≅
      (Scheme.Modules.pushforward f).rightDerived q ⋙ tensorRightInvertible Z E :=
  letI := Scheme.Modules.hasDerivedCategory Y
  letI := Scheme.Modules.hasDerivedCategory Z
  Functor.isoWhiskerLeft _ (Stacks.DerivedIndexing.rightDerivedIso
      (Scheme.Modules.pushforward f) q) ≪≫
    Stacks.ProjectionFormula.higherDirectImageTensorRightFiniteLocallyFreeIso f E (q : ℤ) ≪≫
    Functor.isoWhiskerRight (Stacks.DerivedIndexing.rightDerivedIso
      (Scheme.Modules.pushforward f) q).symm _

/-- The projection formula for the project's `KL.RPush`:
`R^q f_*(F ⊗ f^* E) ≅ R^q f_* F ⊗ E`, naturally in `F`. -/
noncomputable def projRPushIso {Y Z : Scheme.{0}} (f : Y ⟶ Z) (E : Z.Modules)
    [SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} E] (q : ℕ) :
    tensorRightInvertible Y ((Scheme.Modules.pullback f).obj E) ⋙
        (Scheme.Modules.pushforward f).rightDerivedPlus (q : ℤ) ≅
      (Scheme.Modules.pushforward f).rightDerivedPlus (q : ℤ) ⋙ tensorRightInvertible Z E :=
  Functor.isoWhiskerLeft _ (Stacks.DerivedIndexing.rightDerivedIso
      (Scheme.Modules.pushforward f) q).symm ≪≫
    projRightDerivedIso f E q ≪≫
    Functor.isoWhiskerRight (Stacks.DerivedIndexing.rightDerivedIso
      (Scheme.Modules.pushforward f) q) _

/-- **The twist comes out**: `Φ^q_{K,N}(M) ≅ Φ₀^q_K(M) ⊗ N`, naturally in `M`. -/
noncomputable def phiTwistIso (q : ℕ) :
    Phi X K N q ≅ Phi0 X K q ⋙ tensorRightInvertible X.left N :=
  haveI := SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree.{0, 0, 0} N 1
  show (Scheme.Modules.pullback (snd X X).left ⋙ tensorRightInvertible (X ⊗ X).left K) ⋙
      tensorRightInvertible (X ⊗ X).left ((Scheme.Modules.pullback (fst X X).left).obj N) ⋙
      (Scheme.Modules.pushforward (fst X X).left).rightDerivedPlus (q : ℤ) ≅
    (Scheme.Modules.pullback (snd X X).left ⋙ tensorRightInvertible (X ⊗ X).left K) ⋙
      (Scheme.Modules.pushforward (fst X X).left).rightDerivedPlus (q : ℤ) ⋙
      tensorRightInvertible X.left N from
  Functor.isoWhiskerLeft
    (Scheme.Modules.pullback (snd X X).left ⋙ tensorRightInvertible (X ⊗ X).left K)
    (projRPushIso (fst X X).left N q)

omit [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} K 1] in
/-- The support of the transform does not depend on the twist. -/
theorem supp_Phi (q : ℕ) (M : X.left.Modules) :
    _root_.SheafOfModules.supp ((Phi X K N q).obj M) =
      _root_.SheafOfModules.supp ((Phi0 X K q).obj M) := by
  have := isInvertible_of_rankOne N
  rw [SheafOfModules.supp_eq_of_iso ((phiTwistIso X K N q).app M)]
  exact Stacks.Algebraization.supp_tensorModules_of_isInvertible X.left ((Phi0 X K q).obj M) N

end Kernel

section Surface

open KLVanish KLBaseChange

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  (hdim : topologicalKrullDim X.left = 2)

/-- `family` preserves coherence. -/
theorem isCoherent_family (K : (X ⊗ X).left.Modules) (N : X.left.Modules)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} K 1]
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} N 1] {M : X.left.Modules}
    (hM : M.IsCoherent) :
    ((family X K N).obj M).IsCoherent := by
  have : LocallyOfFiniteType (X ⊗ X).hom := by
    rw [← KL.fst_left_comp X]; infer_instance
  have : IsLocallyNoetherian (X ⊗ X).left := LocallyOfFiniteType.isLocallyNoetherian (X ⊗ X).hom
  have h1 : ((Scheme.Modules.pullback (snd X X).left).obj M).IsCoherent :=
    isCoherent_pullback (snd X X).left M
  have := isInvertible_of_rankOne K
  have h2 := SheafOfModules.isCoherent_tensorSheaf_of_isInvertible (X ⊗ X).left
    ((Scheme.Modules.pullback (snd X X).left).obj M) K
  have := isFiniteLocallyFreeOfRank_pullback (fst X X).left N 1
  have := isInvertible_of_rankOne ((Scheme.Modules.pullback (fst X X).left).obj N)
  have h3 : (tens _ ((Scheme.Modules.pullback (snd X X).left).obj M) K).IsCoherent := h2
  exact SheafOfModules.isCoherent_tensorSheaf_of_isInvertible (X ⊗ X).left
    (tens _ ((Scheme.Modules.pullback (snd X X).left).obj M) K)
    ((Scheme.Modules.pullback (fst X X).left).obj N)

/-- **`Φ^q(M)` is coherent** for `M` coherent (`pr₁` is proper). -/
theorem isCoherent_Phi (K : (X ⊗ X).left.Modules) (N : X.left.Modules)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} K 1]
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} N 1] {M : X.left.Modules}
    (hM : M.IsCoherent) (q : ℕ) :
    ((Phi X K N q).obj M).IsCoherent :=
  ProperCoherenceWitness.higherDirectImageIsCoherent _ _ _ inferInstance inferInstance _
    (isCoherent_family K N hM) q

include hdim in
/-- `R^q pr₁_* F = 0` for `q > 2` and `F` coherent on `X × X` (the fibres are surfaces). -/
theorem isZero_RPush_fst_of_two_lt (F : (X ⊗ X).left.Modules) (hF : F.IsCoherent) (q : ℕ)
    (hq : 2 < q) : IsZero (KL.RPush (fst X X).left q F) := by
  set G := KL.RPush (fst X X).left q F
  have : G.IsCoherent :=
    ProperCoherenceWitness.higherDirectImageIsCoherent _ _ _ inferInstance inferInstance _ hF q
  have : G.IsFiniteType := SheafOfModules.IsCoherent.isFiniteType
  have hM : F.IsQuasicoherent :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent F).1
  refine KL.isZero_of_supp_eq_empty G (Set.eq_empty_iff_forall_notMem.2 fun y hy => ?_)
  obtain ⟨z, hz, hzc⟩ := (isClosed_closure (s := ({y} : Set X.left))).exists_closed_singleton
    ⟨y, subset_closure rfl⟩
  have hzs : z ∈ _root_.SheafOfModules.supp G :=
    (SheafOfModules.isClosed_supp G).closure_subset_iff.mpr (Set.singleton_subset_iff.2 hy) hz
  obtain ⟨a, rfl⟩ := exists_pointOf X z hzc
  have hfib : topologicalKrullDim ((fst X X).left.fiber (pointOf X a)) ≤
      ((2 : ℕ) : WithBot ℕ∞) := by
    have e := (isPullback_residue a).isoPullback
    change topologicalKrullDim (Limits.pullback (fst X X).left
      (X.left.fromSpecResidueField (pointOf X a)) : Scheme) ≤ _
    rw [← IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph, hdim]
    rfl
  exact (Stacks.AlgebraicGeometry.TopDegreeBaseChange.notMem_supp_iff_isZero_stalk G _).2
    (open Stacks.AlgebraicGeometry.TopDegreeBaseChange in
      isZero_stalk_rightDerivedPlus_of_topologicalKrullDim_fiber_le
      (fst X X).left (pointOf X a) 2 hfib _ (q : ℤ) (by exact_mod_cast hq)) hzs

include hdim in
/-- **Fibre criterion in top degree**: a `ℂ`-point `a` lies off the support of `R² pr₁_* F` iff
`H²(X, F|_{{a} × X}) = 0` (base change in top degree, and Nakayama). -/
theorem notMem_supp_RPush_two_iff (F : (X ⊗ X).left.Modules) (hF : F.IsCoherent)
    (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (p : (𝟙_ (Over (Spec (.of ℂ)))).left) :
    a.left p ∉ _root_.SheafOfModules.supp (KL.RPush (fst X X).left 2 F) ↔
      hi X ((Scheme.Modules.pullback (fibreSection X a).left).obj F) 2 = 0 := by
  set G := KL.RPush (fst X X).left 2 F
  have : G.IsCoherent :=
    ProperCoherenceWitness.higherDirectImageIsCoherent _ _ _ inferInstance inferInstance _ hF 2
  have : G.IsFiniteType := SheafOfModules.IsCoherent.isFiniteType
  have : F.IsQuasicoherent :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent F).1
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hG : ((Scheme.Modules.pullback (fibreSection X a).left).obj F).IsCoherent :=
    isCoherent_pullback (fibreSection X a).left F
  obtain ⟨hfd, hfr⟩ := KL.Chart.finrank_pullback_RPush X hdim a F hG
  let := KL.Chart.fibreOfC X G (a.left p)
  have h := KL.Chart.rank_fibreOf_eq X a p G
  rw [hfr] at h
  have hfin : Module.Finite (X.left.presheaf.stalk (a.left p))
      ((Scheme.Modules.presheaf G).stalk (a.left p)) := Stacks.StalkFiniteType.finite_stalk G _
  constructor
  · intro hns
    have hsub : Subsingleton ((Scheme.Modules.presheaf G).stalk (a.left p)) := by
      refine ⟨fun u v => ?_⟩
      have hu : u = 0 := by by_contra h; exact hns ⟨u, h⟩
      have hv : v = 0 := by by_contra h; exact hns ⟨v, h⟩
      rw [hu, hv]
    have hq : Subsingleton (KL.Chart.fibreOf X G (a.left p)) := by
      refine ⟨fun u v => ?_⟩
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ v
      rw [Subsingleton.elim x y]
    rw [rank_zero_iff.2 hq] at h
    exact_mod_cast h.symm
  · intro h0 hmem
    rw [h0, Nat.cast_zero] at h
    have hq : Subsingleton (KL.Chart.fibreOf X G (a.left p)) := rank_zero_iff.1 h
    have htop : (⊤ : Submodule (X.left.presheaf.stalk (a.left p))
        ((Scheme.Modules.presheaf G).stalk (a.left p))) ≤
        IsLocalRing.maximalIdeal (X.left.presheaf.stalk (a.left p)) • ⊤ := by
      intro f _
      rw [← Submodule.Quotient.mk_eq_zero]
      exact Subsingleton.elim _ _
    have hbot := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot
      (IsLocalRing.maximalIdeal (X.left.presheaf.stalk (a.left p))) ⊤ Module.Finite.fg_top htop
      (le_of_eq (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).symm)
    obtain ⟨f, hf⟩ := hmem
    exact hf ((Submodule.mem_bot _).1 (hbot ▸ Submodule.mem_top))

include hdim in
/-- `Φ^q(M) = 0` for `q > 2`. -/
theorem isZero_Phi_of_two_lt (K : (X ⊗ X).left.Modules) (N : X.left.Modules)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} K 1]
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} N 1] {M : X.left.Modules}
    (hM : M.IsCoherent) (q : ℕ) (hq : 2 < q) : IsZero ((Phi X K N q).obj M) :=
  isZero_RPush_fst_of_two_lt hdim _ (isCoherent_family K N hM) q hq

include hdim in
/-- `Φ²` is right exact. -/
theorem epi_Phi_two_map (K : (X ⊗ X).left.Modules) (N : X.left.Modules)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} K 1]
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} N 1] {S : ShortComplex X.left.Modules}
    (hS : S.ShortExact) (h₁ : S.X₁.IsCoherent) : Epi ((Phi X K N 2).map S.g) :=
  (Phi_exact_δ X K N hS 2).epi_f
    ((isZero_Phi_of_two_lt hdim K N h₁ 3 (by norm_num)).eq_of_tgt _ _)

/-- The restriction of `pr₂^* M ⊗ K` to `{a} × X` is `M ⊗ K|_{{a} × X}`. -/
noncomputable def fibreFamilyIso (K : (X ⊗ X).left.Modules) (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (M : X.left.Modules) :
    (Scheme.Modules.pullback (fibreSection X a).left).obj
        (tens _ ((Scheme.Modules.pullback (snd X X).left).obj M) K) ≅
      tens X.left M ((Scheme.Modules.pullback (fibreSection X a).left).obj K) :=
  KL.pullbackTensIso (fibreSection X a).left _ _ ≪≫
    ((Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨X.left.toRingedSpace.presheaf, X.left.toRingedSpace.IsSheaf⟩).mapIso
        ((Scheme.Modules.pullbackComp (fibreSection X a).left (snd X X).left).app M ≪≫
          eqToIso (congrArg (fun h => (Scheme.Modules.pullback h).obj M)
            (fibreSection_snd X a)) ≪≫
          (Scheme.Modules.pullbackId X.left).app M)).app _

/-- `pr₂^* M ⊗ K` is coherent. -/
theorem isCoherent_family0 (K : (X ⊗ X).left.Modules)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} K 1] {M : X.left.Modules}
    (hM : M.IsCoherent) :
    (tens _ ((Scheme.Modules.pullback (snd X X).left).obj M) K).IsCoherent := by
  have : LocallyOfFiniteType (X ⊗ X).hom := by
    rw [← KL.fst_left_comp X]; infer_instance
  have : IsLocallyNoetherian (X ⊗ X).left := LocallyOfFiniteType.isLocallyNoetherian (X ⊗ X).hom
  have h1 : ((Scheme.Modules.pullback (snd X X).left).obj M).IsCoherent :=
    isCoherent_pullback (snd X X).left M
  have := isInvertible_of_rankOne K
  exact SheafOfModules.isCoherent_tensorSheaf_of_isInvertible (X ⊗ X).left
    ((Scheme.Modules.pullback (snd X X).left).obj M) K

include hdim in
/-- **Fibre criterion for the transform**: `a ∉ Supp Φ²(M)` iff `H²(X, M ⊗ K|_{{a} × X}) = 0`. -/
theorem notMem_supp_Phi_two_iff (K : (X ⊗ X).left.Modules) (N : X.left.Modules)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} K 1]
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} N 1] {M : X.left.Modules}
    (hM : M.IsCoherent) (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (p : (𝟙_ (Over (Spec (.of ℂ)))).left) :
    a.left p ∉ _root_.SheafOfModules.supp ((Phi X K N 2).obj M) ↔
      hi X (tens X.left M ((Scheme.Modules.pullback (fibreSection X a).left).obj K)) 2 = 0 := by
  rw [supp_Phi]
  have h := notMem_supp_RPush_two_iff hdim _ (isCoherent_family0 K hM) a p
  have e : hi X ((Scheme.Modules.pullback (fibreSection X a).left).obj
      (tens _ ((Scheme.Modules.pullback (snd X X).left).obj M) K)) 2 =
      hi X (tens X.left M ((Scheme.Modules.pullback (fibreSection X a).left).obj K)) 2 :=
    finrank_cohomologyOverField_eq_of_iso ℂ X.hom (fibreFamilyIso K a M) 2
  rw [← e]
  exact h

include hdim in
/-- `Φ²(M) = 0` as soon as `H²(X, M ⊗ K|_{{a} × X}) = 0` for every `ℂ`-point `a`. -/
theorem isZero_Phi_two_of_fibres (K : (X ⊗ X).left.Modules) (N : X.left.Modules)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} K 1]
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} N 1] {M : X.left.Modules}
    (hM : M.IsCoherent)
    (h : ∀ a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X,
      hi X (tens X.left M ((Scheme.Modules.pullback (fibreSection X a).left).obj K)) 2 = 0) :
    IsZero ((Phi X K N 2).obj M) := by
  set G := (Phi X K N 2).obj M
  have : G.IsCoherent := isCoherent_Phi K N hM 2
  have : G.IsFiniteType := SheafOfModules.IsCoherent.isFiniteType
  refine KL.isZero_of_supp_eq_empty G (Set.eq_empty_iff_forall_notMem.2 fun y hy => ?_)
  obtain ⟨z, hz, hzc⟩ := (isClosed_closure (s := ({y} : Set X.left))).exists_closed_singleton
    ⟨y, subset_closure rfl⟩
  have hzs : z ∈ _root_.SheafOfModules.supp G :=
    (SheafOfModules.isClosed_supp G).closure_subset_iff.mpr (Set.singleton_subset_iff.2 hy) hz
  obtain ⟨a, rfl⟩ := exists_pointOf X z hzc
  exact (notMem_supp_Phi_two_iff hdim K N hM a (IsLocalRing.closedPoint ℂ)).2 (h a) hzs

include hdim in
/-- **`Φ²(M) = 0` when `dim Supp M ≤ 1`** (Grothendieck vanishing on each fibre). -/
theorem isZero_Phi_two_of_supp_dim_le_one (K : (X ⊗ X).left.Modules) (N : X.left.Modules)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} K 1]
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} N 1] {M : X.left.Modules}
    (hM : M.IsCoherent)
    (hs : topologicalKrullDim (_root_.SheafOfModules.supp M) ≤ ((1 : ℕ) : WithBot ℕ∞)) :
    IsZero ((Phi X K N 2).obj M) := by
  refine isZero_Phi_two_of_fibres hdim K N hM fun a => ?_
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have := isFiniteLocallyFreeOfRank_pullback (fibreSection X a).left K 1
  have := isInvertible_of_rankOne ((Scheme.Modules.pullback (fibreSection X a).left).obj K)
  have hc : (tens X.left M ((Scheme.Modules.pullback (fibreSection X a).left).obj K)).IsCoherent :=
    SheafOfModules.isCoherent_tensorSheaf_of_isInvertible X.left M _
  have hsub : _root_.SheafOfModules.supp
      (tens X.left M ((Scheme.Modules.pullback (fibreSection X a).left).obj K)) ⊆
      _root_.SheafOfModules.supp M := fun y hy => by
    by_contra hn
    exact AlgebraicGeometry.notMem_supp_tensorSheaf_of_notMem_supp M _ hn hy
  have hd : topologicalKrullDim (_root_.SheafOfModules.supp
      (tens X.left M ((Scheme.Modules.pullback (fibreSection X a).left).obj K))) ≤
      ((1 : ℕ) : WithBot ℕ∞) :=
    ((Topology.IsEmbedding.inclusion hsub).isInducing.topologicalKrullDim_le).trans hs
  have hz := AlgebraicGeometry.isZero_cohomologyOverField_of_topologicalKrullDim_supp_le
    (k := ℂ) (f := X.hom) _ hd (i := 2) (by norm_num)
  have : Subsingleton (cohomologyOverField ℂ X.hom
      (tens X.left M ((Scheme.Modules.pullback (fibreSection X a).left).obj K)) 2) :=
    ModuleCat.isZero_iff_subsingleton.1 hz
  exact Module.finrank_zero_of_subsingleton

end Surface

section Free

/-- An additive functor that kills `𝒪` kills `𝒪^h`. -/
theorem isZero_obj_free {Y Z : Scheme.{0}} (F : Y.Modules ⥤ Z.Modules) [F.Additive] (h : ℕ)
    (hz : IsZero (F.obj (SheafOfModules.unit Y.ringCatSheaf))) :
    IsZero (F.obj (SheafOfModules.free (R := Y.ringCatSheaf) (Fin h))) := by
  let f : Fin h → Y.Modules := fun _ => SheafOfModules.unit Y.ringCatSheaf
  have hb : IsZero (F.obj (⨁ f)) := by
    rw [IsZero.iff_id_eq_zero, ← F.map_id, ← biproduct.total, F.map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [F.map_comp, hz.eq_of_tgt (F.map (biproduct.π f j)) 0, zero_comp]
  exact hb.of_iso (F.mapIso (biproduct.isoCoproduct f).symm)

end Free

section LM

variable {X : Over (Spec (.of ℂ))} (M : X.left.Modules) {h : ℕ} (s : Fin h → M.sections)

/-- The Lazarsfeld–Mukai complex `lmDual M s ⟶ 𝒪^h ⟶ M`. -/
noncomputable def lmSeq : ShortComplex X.left.Modules :=
  ShortComplex.mk (kernel.ι (evalMap M s)) (evalMap M s) (kernel.condition (evalMap M s))

/-- It is short exact when the sections generate. -/
theorem lmSeq_shortExact (hepi : Epi (evalMap M s)) : (lmSeq M s).ShortExact :=
  have : Mono (kernel.ι (evalMap M s)) := equalizer.ι_mono
  ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel _) this hepi

end LM

section Sequence

variable {X : Over (Spec (.of ℂ))}
  (K : (X ⊗ X).left.Modules) (N : X.left.Modules)
  [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} K 1]
  [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} N 1]
  (hK : ∀ q : ℕ, q ≠ 2 → IsZero ((Phi X K N q).obj (SheafOfModules.unit X.left.ringCatSheaf)))
  (M : X.left.Modules) {h : ℕ} (s : Fin h → M.sections) (hepi : Epi (evalMap M s))

include hK in
/-- `Φ^q(𝒪^h) = 0` for `q ≠ 2`, when `Φ^q(𝒪) = 0` for `q ≠ 2`. -/
theorem isZero_Phi_free (q : ℕ) (hq : q ≠ 2) :
    IsZero ((Phi X K N q).obj (SheafOfModules.free (R := X.left.ringCatSheaf) (Fin h))) :=
  isZero_obj_free (Phi X K N q) h (hK q hq)

include hK hepi in
/-- `Φ⁰(𝒲) = 0`. -/
theorem isZero_Phi_zero_lmDual : IsZero ((Phi X K N 0).obj (lmDual M s)) := by
  have := mono_Phi_zero_map X K N (lmSeq_shortExact M s hepi)
  exact @IsZero.of_mono_eq_zero _ _ _ _ _ ((Phi X K N 0).map (lmSeq M s).f) this
    ((isZero_Phi_free K N hK (h := h) 0 (by norm_num)).eq_of_tgt _ _)

include hK hepi in
/-- `Φ¹(𝒲) = 0` when `Φ⁰(M) = 0`: the piece `Φ⁰(M) ⟶ Φ¹(𝒲) ⟶ Φ¹(𝒪^h)` of the long exact
sequence. -/
theorem isZero_Phi_one_lmDual (h0 : IsZero ((Phi X K N 0).obj M)) :
    IsZero ((Phi X K N 1).obj (lmDual M s)) := by
  have hS := lmSeq_shortExact M s hepi
  have hex := Phi_δ_exact X K N hS 0
  have hm : Mono ((Phi X K N 1).map (lmSeq M s).f) :=
    hex.mono_g (h0.eq_of_src _ _)
  exact @IsZero.of_mono_eq_zero _ _ _ _ _ ((Phi X K N 1).map (lmSeq M s).f) hm
    ((isZero_Phi_free K N hK (h := h) 1 (by norm_num)).eq_of_tgt _ _)

include hK hepi in
/-- `Φ¹(M) ⟶ Φ²(𝒲)` is a monomorphism. -/
theorem mono_Phiδ_one : Mono (Phiδ X K N (lmSeq_shortExact M s hepi) 1) :=
  (Phi_exact_δ X K N (lmSeq_shortExact M s hepi) 1).mono_g
    ((isZero_Phi_free K N hK (h := h) 1 (by norm_num)).eq_of_src _ _)

include hK hepi in
/-- **The sequence `0 ⟶ Φ¹(M) ⟶ Φ²(𝒲) ⟶ Φ²(𝒪^h) ⟶ 0`** is short exact when `Φ²(M) = 0`. -/
theorem thetaSeq_shortExact (h2 : IsZero ((Phi X K N 2).obj M)) :
    (ShortComplex.mk (Phiδ X K N (lmSeq_shortExact M s hepi) 1)
      ((Phi X K N 2).map (lmSeq M s).f)
      (Phiδ_map X K N (lmSeq_shortExact M s hepi) 1)).ShortExact :=
  have h1 := mono_Phiδ_one K N hK M s hepi
  have h3 : Epi ((Phi X K N 2).map (lmSeq M s).f) :=
    (Phi_exact X K N (lmSeq_shortExact M s hepi) 2).epi_f (h2.eq_of_tgt _ _)
  ShortComplex.ShortExact.mk' (Phi_δ_exact X K N (lmSeq_shortExact M s hepi) 1) h1 h3

end Sequence

section Mumford

open KLVanish ExceptionalCurveContraction

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  (hdim : topologicalKrullDim X.left = 2)
  (K : (X ⊗ X).left.Modules) (L N : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]
  [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} K 1]
  [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} N 1]

instance : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} (KL.mumfordBundle X L) 1 :=
  KL.mumfordBundle_rank_one X L

/-- `Φ₀^q(𝒪) ≅ R^q pr₁_* K`. -/
noncomputable def phi0UnitIso (q : ℕ) :
    (Phi0 X K q).obj (SheafOfModules.unit X.left.ringCatSheaf) ≅ KL.RPush (fst X X).left q K :=
  ((Scheme.Modules.pushforward (fst X X).left).rightDerivedPlus (q : ℤ)).mapIso
    ((tensorRightInvertible (X ⊗ X).left K).mapIso
      (Scheme.Modules.pullbackUnitIso (snd X X).left) ≪≫ KL.unitTensIso _ K)

/-- `Φ^q(𝒪) ≅ R^q pr₁_* K ⊗ N`. -/
noncomputable def phiUnitIso (q : ℕ) :
    (Phi X K N q).obj (SheafOfModules.unit X.left.ringCatSheaf) ≅
      tens X.left (KL.RPush (fst X X).left q K) N :=
  (phiTwistIso X K N q).app _ ≪≫ (tensorRightInvertible X.left N).mapIso (phi0UnitIso K q)

omit [IsAbelianVariety ℂ X] [Stacks.Ample.IsInvertibleModule X.left L] in
/-- `Φ^q(𝒪) = 0` for `q ≠ 2`, for the Mumford kernel. -/
theorem isZero_Phi_unit (hv : KL.MumfordVanish X L) (q : ℕ) (hq : q ≠ 2) :
    IsZero ((Phi X (KL.mumfordBundle X L) N q).obj (SheafOfModules.unit X.left.ringCatSheaf)) :=
  haveI := SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree.{0, 0, 0} N 1
  ((tensorRightInvertible X.left N).map_isZero (hv q hq)).of_iso
    (phiUnitIso (KL.mumfordBundle X L) N q)

/-- **The transform with the Mumford bundle `Λ = μ^* L ⊗ pr₂^* L^∨` as kernel**, twisted by `N`:
`M ↦ R^q pr₁_* ((pr₂^* M ⊗ Λ) ⊗ pr₁^* N)`. The plan's `Λ₃ ⊗ pr₁^* 𝒫` is `N = L^∨ ⊗ 𝒫`. -/
noncomputable abbrev thetaFunctor (q : ℕ) : X.left.Modules ⥤ X.left.Modules :=
  Phi X (KL.mumfordBundle X L) N q

/-- **The sheaf `𝒯`**: `R² pr₁_*` of the family attached to the Lazarsfeld–Mukai kernel
`𝒲 = lmDual M s`. -/
noncomputable abbrev thetaSheaf (M : X.left.Modules) {h : ℕ} (s : Fin h → M.sections) :
    X.left.Modules :=
  (thetaFunctor L N 2).obj (lmDual M s)

/-- The Lazarsfeld–Mukai kernel is coherent. -/
theorem isCoherent_lmDual {M : X.left.Modules} (hM : M.IsCoherent) {h : ℕ}
    (s : Fin h → M.sections) : (lmDual M s).IsCoherent :=
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  @SheafOfModules.kernel_isCoherent _ _ _ _ _ (trivialSheaf_isCoherent X.left h) hM (evalMap M s)

/-- **`𝒯` is coherent.** -/
theorem isCoherent_thetaSheaf {M : X.left.Modules} (hM : M.IsCoherent) {h : ℕ}
    (s : Fin h → M.sections) : (thetaSheaf L N M s).IsCoherent :=
  isCoherent_Phi _ N (isCoherent_lmDual hM s) 2

include hdim in
/-- **Concentration in degree `2`**: `R^q pr₁_*` of the family of `𝒲` vanishes for `q ≠ 2`, given
that `R⁰ pr₁_*` of the family of `M` vanishes (hypothesis `h0`; for `M = i_* A` this is generic
vanishing of `H⁰(C, A ⊗ P_a)`, not proved here). -/
theorem isZero_thetaFunctor_lmDual (hv : KL.MumfordVanish X L) {M : X.left.Modules}
    (hM : M.IsCoherent) {h : ℕ} (s : Fin h → M.sections) (hepi : Epi (evalMap M s))
    (h0 : IsZero ((thetaFunctor L N 0).obj M)) (q : ℕ) (hq : q ≠ 2) :
    IsZero ((thetaFunctor L N q).obj (lmDual M s)) := by
  have hK := isZero_Phi_unit L N hv
  obtain rfl | rfl | h3 : q = 0 ∨ q = 1 ∨ 2 < q := by omega
  · exact isZero_Phi_zero_lmDual _ N hK M s hepi
  · exact isZero_Phi_one_lmDual _ N hK M s hepi h0
  · exact isZero_Phi_of_two_lt hdim _ N (isCoherent_lmDual hM s) q h3

include hdim in
/-- **The exact sequence `0 ⟶ R¹Φ(M) ⟶ 𝒯 ⟶ R²Φ(𝒪^h) ⟶ 0`**, for `M` with support of
dimension at most one. -/
theorem thetaSheaf_shortExact (hv : KL.MumfordVanish X L) {M : X.left.Modules}
    (hM : M.IsCoherent) {h : ℕ} (s : Fin h → M.sections) (hepi : Epi (evalMap M s))
    (hs : topologicalKrullDim (_root_.SheafOfModules.supp M) ≤ ((1 : ℕ) : WithBot ℕ∞)) :
    (ShortComplex.mk (Phiδ X (KL.mumfordBundle X L) N (lmSeq_shortExact M s hepi) 1)
      ((thetaFunctor L N 2).map (lmSeq M s).f)
      (Phiδ_map X (KL.mumfordBundle X L) N (lmSeq_shortExact M s hepi) 1)).ShortExact :=
  thetaSeq_shortExact _ N (isZero_Phi_unit L N hv) M s hepi
    (isZero_Phi_two_of_supp_dim_le_one hdim _ N hM hs)

include hdim in
/-- **The fibre of the transform**: `a ∉ Supp R²Φ(M)` iff `H²(X, M ⊗ (t_a^* L ⊗ L^∨)) = 0`. -/
theorem notMem_supp_thetaFunctor_iff {M : X.left.Modules} (hM : M.IsCoherent)
    (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (p : (𝟙_ (Over (Spec (.of ℂ)))).left) :
    a.left p ∉ _root_.SheafOfModules.supp ((thetaFunctor L N 2).obj M) ↔
      hi X (tens X.left M (fibreBundle L a)) 2 = 0 := by
  rw [notMem_supp_Phi_two_iff hdim _ N hM a p]
  obtain ⟨e⟩ := mumfordFibreIso X L a
  have h : hi X (tens X.left M ((Scheme.Modules.pullback (fibreSection X a).left).obj
      (KL.mumfordBundle X L))) 2 = hi X (tens X.left M (fibreBundle L a)) 2 :=
    finrank_cohomologyOverField_eq_of_iso ℂ X.hom
      (((Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨X.left.toRingedSpace.presheaf, X.left.toRingedSpace.IsSheaf⟩).obj M).mapIso e) 2
  rw [h]

omit [IsAbelianVariety ℂ X] [Stacks.Ample.IsInvertibleModule X.left L] in
/-- `R²Φ(𝒪)` has the support of the project's `KL.R2`, which is `K(L)`. -/
theorem supp_thetaFunctor_unit :
    _root_.SheafOfModules.supp
        ((thetaFunctor L N 2).obj (SheafOfModules.unit X.left.ringCatSheaf)) =
      _root_.SheafOfModules.supp (KL.R2 X L) :=
  (supp_Phi X (KL.mumfordBundle X L) N 2 _).trans
    (SheafOfModules.supp_eq_of_iso (phi0UnitIso (KL.mumfordBundle X L) 2))

include hdim in
/-- **The transform of a line bundle of degree zero** is supported at the points `a` with
`φ_L(a) = -[M]`. -/
theorem mem_supp_thetaFunctor_iff_of_picZero (hamp : Scheme.Modules.IsAmple X.left L)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)
    (M : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left M]
    (hM0 : cls M ∈ Faltings.picZero ℂ X)
    (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (p : (𝟙_ (Over (Spec (.of ℂ)))).left) :
    a.left p ∈ _root_.SheafOfModules.supp ((thetaFunctor L N 2).obj M) ↔
      cls M + KL.phi X L a = 0 := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hMc : M.IsCoherent :=
    Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible X.left M
  have := isInvertibleModule_fibreBundle L a
  have hT : Stacks.Ample.IsInvertibleModule X.left (tens X.left M (fibreBundle L a)) :=
    KernelsDet.isInvertibleModule_tens M (fibreBundle L a)
  have hcls : cls (tens X.left M (fibreBundle L a)) = cls M + KL.phi X L a := by
    rw [KernelsDet.cls_tens, cls_fibreBundle]
  have hp0 : cls (tens X.left M (fibreBundle L a)) ∈ Faltings.picZero ℂ X := by
    rw [hcls]; exact add_mem hM0 (phi_mem_picZero L a)
  have hdim' : topologicalKrullDim X.left = ((2 : ℕ) : WithBot ℕ∞) := by rw [hdim]; rfl
  rw [← not_iff_not, notMem_supp_thetaFunctor_iff hdim L N hMc a p, ← hcls]
  constructor
  · intro h0 hc
    obtain ⟨e⟩ := (Stacks.SheafOfModules.picardClass_eq_zero_iff _ _ _ _).1 hc
    have h1 : hi X (tens X.left M (fibreBundle L a)) 2 = hi X (structureModule X.left) 2 :=
      finrank_cohomologyOverField_eq_of_iso ℂ X.hom e 2
    rw [h1, hi_unit_two X L hamp hdim] at h0
    exact one_ne_zero h0
  · intro hne
    exact KLVanish.hi_eq_zero hdim' L hamp hNS _ hp0 hne 2

include hdim in
/-- `KL.MumfordVanish` in the setting of the theorem, from the project's open points now proved. -/
theorem mumfordVanish (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) : KL.MumfordVanish X L :=
  KL.mumfordVanish_of_global X L (KLVanish.globalVanishM X L hdim hamp)
    (openKLRqSuppFinite_of openKLMumfordBaseChange openKLFinite X hdim L hamp n hn hh0 hNS)

end Mumford


end AbelianPetri.Spectral.Theta
