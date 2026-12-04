/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.StalkTwist
import StacksFrontier.AlgebraicGeometry.HigherDirectImage.Basic
import StacksFrontier.AlgebraicGeometry.Cohomology.ZeroDimensionalSupport.Vanishing
import StacksFrontier.AlgebraicGeometry.ProperCoherenceWitness.ChowStalk
import StacksFrontier.AlgebraicGeometry.ClosedImmersionEuler.Basic
import StacksFrontier.AlgebraicGeometry.ComponentDegreeReduction.Basic
import StacksFrontier.AlgebraicGeometry.CurveDegreeTensor.Cohomological
import StacksFrontier.AlgebraicGeometry.Modules.DualFiniteLocallyFree
import StacksFrontier.Algebra.Homology.DerivedCategory.AcyclicObjects
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorInjective
import StacksFrontier.Homology.DerivedIndexing.Basic
import StacksFrontier.AlgebraicGeometry.AffineCohomologyComparison.Basic
import StacksFrontier.Topology.Sheaves.Cohomology.Leray.BaseVanishingCollapse
import StacksFrontier.AlgebraicGeometry.Variety.EulerChar.CohomologyComparison
import StacksFrontier.AlgebraicGeometry.FlatBaseChangeCohomology.HigherDirectImageSections
import StacksFrontier.AlgebraicGeometry.ProjectionFormula.HigherDirectImageFiniteLocallyFree
import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.AffineIsoCriterion
import StacksFrontier.AlgebraicGeometry.ProperCohomologyFinite.OverFieldProper
import StacksFrontier.AlgebraicGeometry.CoherentTFAE.Basic
import StacksFrontier.AlgebraicGeometry.LeraySectionsCollapse.OverField
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafTensorAdditiveOnOpens
import StacksFrontier.AlgebraicGeometry.GroupScheme.Differentials
import StacksFrontier.AlgebraicGeometry.Descent.CounitFlatBaseChange
import StacksFrontier.AlgebraicGeometry.DeRham.RelativePoincareDuality.GlobalSectionsPointedConnected

/-!
# `ChiProduct` and `ChiKernelLe` by Leray along `pr₁`

Both Euler characteristics on `X × X` are read off `pr₁`: when `Rᵠ pr₁_* F` vanishes for
`q ≠ 2`, the Leray spectral sequence has one row and `Hⁿ(X × X, F) = Hⁿ⁻²(X, R² pr₁_* F)`
(`LerayOneRow`, a general statement). Then:

* `ChiProduct`: `R² pr₁_*(pr₁^* L ⊗ pr₂^* L^∨) ≅ L ⊗_ℂ H²(L^∨)` (projection formula + flat base
  change, `ProductRTwo`) and the other `Rᵠ` vanish (`ProductVanish`, `Hᵠ(L^∨) = 0` for `q ≠ 2`);
  with `Hᵖ(L) = 0` for `p > 0` (project) and Serre duality `h²(L^∨) = h⁰(L)` (project) this gives
  `χ = h⁰(L)² = χ(L) χ(L^∨)`.
* `ChiKernelLe`: `Rᵠ pr₁_* M = 0` for `q ≠ 2` (`MumfordVanish`), `R² pr₁_* M` coherent
  (`MumfordRTwoCoherent`) with zero-dimensional support (`MumfordRTwoSuppDim`, the support is the
  finite `K(L)`), hence acyclic (Stacks 0AYT, proved here), and `h⁰(R² pr₁_* M) ≤ |K(L)|`
  (`MumfordRTwoH0Le`: support `K(L)`, length `≤ 1` at each point).

`MumfordRTwoCoherent` is proved (Stacks 02O5, `mumfordRTwoCoherent`). Leray with its row
at `q = 0` is proved (`leray_row_zero`, Stacks 01F4 (1) over `ℂ`), and so is the vanishing half of
Stacks 01F4 (2) (`isZero_cohomology_of_baseVanishing`). Second route, `openKLOrderChiLower_of_edge`:
* `ChiProduct` along `pr₂` (row at `q = 0`, Leray proved): `ProductSndVanish`, `ProductSndPush`.
* `ChiKernelLe` along `pr₁` by the edge map of 01F4 (2), which Stacks proves as an isomorphism of
  abelian groups; `LerayEdgeLinear` (its `ℂ`-linearity) replaces `LerayOneRow`.

`ChiProduct` is proved along `pr₂` (`chiProduct_holds`: flat base change, the projection formula
for a locally free sheaf, ample vanishing).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

namespace AbelianPetri.KL

/-- The higher direct image `Rᵠ f_* F`. -/
noncomputable abbrev RPush {Y Z : Scheme.{0}} (f : Y ⟶ Z) (q : ℕ) (F : Y.Modules) : Z.Modules :=
  ((Scheme.Modules.pushforward f).rightDerivedPlus (q : ℤ)).obj F

/-- **Leray with one nonzero row** (Grothendieck spectral sequence for `Γ_Z ∘ f_* = Γ_Y`):
if `Rᵠ f_* F = 0` for `q ≠ d`, then `hⁿ(Y, F) = hⁿ⁻ᵈ(Z, Rᵈ f_* F)` (and `0` for `n < d`). Open. -/
def LerayOneRow : Prop :=
  ∀ (Y Z : Scheme.{0}) (f : Y ⟶ Z) (g : Z ⟶ Spec (.of ℂ)) (F : Y.Modules) (d : ℕ),
    (∀ q : ℕ, q ≠ d → IsZero (RPush f q F)) →
    ∀ n : ℕ, Module.finrank ℂ (cohomologyOverField ℂ (f ≫ g) F n) =
      if d ≤ n then Module.finrank ℂ (cohomologyOverField ℂ g (RPush f d F) (n - d)) else 0

/-- **[Stacks, Tag 01F4] (1) over `ℂ`, `ℂ`-linearly**: if `Rᵠ π_* M = 0` for `q > 0` then
`Hⁿ(Y, M) ≅ Hⁿ(Z, π_* M)`. (The same composite as Stacks'
`cohomologyOverFieldPushforwardIsoOfIsZero`, whose module is not built.) -/
noncomputable def cohomologyPushforwardIsoOfIsZero {Y Z : Scheme.{0}} (π : Y ⟶ Z)
    (g : Z ⟶ Spec (.of ℂ)) (M : Y.Modules) (hM : ∀ q : ℕ, 0 < q → IsZero (RPush π q M))
    (n : ℕ) :
    cohomologyOverField ℂ (π ≫ g) M n ≅
      cohomologyOverField ℂ g ((Scheme.Modules.pushforward π).obj M) n :=
  ModuleCat.restrictScalarsComp'App
      ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ g.appLE ⊤ ⊤ (by simp)).hom
      (π.app (⊤ : Z.Opens)).hom
      ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (π ≫ g).appLE ⊤ ⊤ (by simp)).hom
      (by
        rw [← CommRingCat.hom_comp]
        refine congrArg CommRingCat.Hom.hom ?_
        rw [Category.assoc, Scheme.Hom.appLE_comp_top π g (by simp) (by simp)]
        rfl) _ ≪≫
    (ModuleCat.restrictScalars
      ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ g.appLE ⊤ ⊤ (by simp)).hom).mapIso
      (Stacks.Cohomology.AffineComparison.restrictScalarsRightDerivedIso π M n ≪≫
        Stacks.Cohomology.AffineComparison.rightDerivedCollapseIso
          (Scheme.Modules.pushforward π) (Stacks.Cohomology.AffineBase.moduleGlobalSections Z)
          (Stacks.Cohomology.AffineComparison.rightAcyclic_moduleGlobalSections_pushforward_obj π)
          M ((Stacks.DerivedIndexing.rightAcyclic_iff_forall_nat
            (Scheme.Modules.pushforward π) M).2 fun q hq =>
              (Stacks.DerivedIndexing.isZero_rightDerived_obj_iff _ q M).2 (hM q hq)) n)

/-- **Leray with the one row at `q = 0`** (proved): `hⁿ(Y, F) = hⁿ(Z, f_* F)`. -/
theorem leray_row_zero {Y Z : Scheme.{0}} (f : Y ⟶ Z) (g : Z ⟶ Spec (.of ℂ)) (F : Y.Modules)
    (hv : ∀ q : ℕ, 0 < q → IsZero (RPush f q F)) (n : ℕ) :
    Module.finrank ℂ (cohomologyOverField ℂ (f ≫ g) F n) =
      Module.finrank ℂ (cohomologyOverField ℂ g ((Scheme.Modules.pushforward f).obj F) n) :=
  (cohomologyPushforwardIsoOfIsZero f g F hv n).toLinearEquiv.finrank_eq

theorem isZero_cohomologyOverField_of_isZero {Z : Scheme.{0}} (g : Z ⟶ Spec (.of ℂ))
    {G : Z.Modules} (hG : IsZero G) (p : ℕ) : IsZero (cohomologyOverField ℂ g G p) :=
  (ModuleCat.restrictScalars _).map_isZero
    (((SheafOfModules.evaluation Z.ringCatSheaf (Opposite.op ⊤)).rightDerived p).map_isZero hG)

/-- **[Stacks, Tag 01F4] (2), vanishing part** (proved, from Stacks' abelian-group statement):
if `Hᵖ(Z, Rᵠ f_* F) = 0` for all `p > 0` and all `q`, and `Rⁿ f_* F = 0`, then `Hⁿ(Y, F) = 0`. -/
theorem isZero_cohomology_of_baseVanishing {Y Z : Scheme.{0}} (f : Y ⟶ Z)
    (g : Z ⟶ Spec (.of ℂ)) (F : Y.Modules)
    (hvan : ∀ p q : ℕ, 0 < p → IsZero (cohomologyOverField ℂ g (RPush f q F) p))
    (n : ℕ) (hn : IsZero (RPush f n F)) : IsZero (cohomologyOverField ℂ (f ≫ g) F n) := by
  rw [isZero_cohomologyOverField_iff_isZero_hgroup]
  obtain ⟨e⟩ :=
    Stacks.Cohomology.LerayModules.nonempty_cohomology_iso_higherDirectImage_of_vanishing
    f.toLRSHom.toShHom F (fun p q hp => by
      have h := (isZero_cohomologyOverField_iff_isZero_hgroup ℂ g _ p).1 (hvan p q hp)
      exact h.of_iso ((Hfunctor _ ⊤ p).mapIso
        ((Stacks.DerivedIndexing.rightDerivedIso (Scheme.Modules.pushforward f) q).app F))) n
  have hz : IsZero (((Scheme.Modules.pushforward f).rightDerived n).obj F) :=
    hn.of_iso ((Stacks.DerivedIndexing.rightDerivedIso _ n).app F)
  exact IsZero.of_iso (Functor.map_isZero (Hfunctor _ ⊤ 0) hz) e

/-- **[Stacks, Tag 01F4] (2), `ℂ`-linearly**: under the same base vanishing,
`hⁿ(Y, F) = h⁰(Z, Rⁿ f_* F)`. Stacks proves the isomorphism of abelian groups
(`nonempty_cohomology_iso_higherDirectImage_of_vanishing`; its vanishing consequence is
`isZero_cohomology_of_baseVanishing` above); what is missing is that the edge map is `ℂ`-linear.
Proved: `lerayEdgeLinear`. -/
def LerayEdgeLinear : Prop :=
  ∀ (Y Z : Scheme.{0}) (f : Y ⟶ Z) (g : Z ⟶ Spec (.of ℂ)) (F : Y.Modules),
    (∀ p q : ℕ, 0 < p → IsZero (cohomologyOverField ℂ g (RPush f q F) p)) →
    ∀ n : ℕ, Module.finrank ℂ (cohomologyOverField ℂ (f ≫ g) F n) =
      Module.finrank ℂ (cohomologyOverField ℂ g (RPush f n F) 0)

/-- `χ(Y, F) = m` when `F` has cohomology `m` in degree `2` only. -/
theorem chi_eq_of_concentrated (Y : Over (Spec (.of ℂ))) (F : Y.left.Modules) (m : ℕ)
    (h : ∀ n, hi Y F n = if n = 2 then m else 0) : chi Y F = m := by
  unfold chi
  rw [finsum_eq_single _ 2 (fun n hn => by simp [h, hn])]
  simp [h]

variable (X : Over (Spec (.of ℂ))) [GrpObj X] (L : X.left.Modules)

omit [GrpObj X] in
theorem fst_left_comp : (fst X X).left ≫ X.hom = (X ⊗ X).hom := Over.w (fst X X)

omit [GrpObj X] in
/-- `hⁿ(X × X, F)` read along `pr₁`. -/
theorem hi_of_leray (hL : LerayOneRow) (F : (X ⊗ X).left.Modules)
    (hv : ∀ q : ℕ, q ≠ 2 → IsZero (RPush (fst X X).left q F)) (n : ℕ) :
    hi (X ⊗ X) F n = if 2 ≤ n then hi X (RPush (fst X X).left 2 F) (n - 2) else 0 := by
  unfold hi
  have h := hL _ _ (fst X X).left X.hom F 2 hv n
  rw [fst_left_comp] at h
  exact h

/-! ### `ChiKernelLe` -/

/-- **`Rᵠ pr₁_* M = 0` for `q ≠ 2`** (`M|_{{x}×X} = t_x^*L ⊗ L^∨` has no cohomology off `K(L)`,
and on `K(L)` only in degree `g = 2`). Open. -/
def MumfordVanish : Prop :=
  ∀ q : ℕ, q ≠ 2 → IsZero (RPush (fst X X).left q (mumfordBundle X L))

/-- **`R² pr₁_* M` is coherent** (Stacks 02O5: higher direct images of coherent modules along a
proper morphism of Noetherian schemes). Proved below: `mumfordRTwoCoherent`. -/
def MumfordRTwoCoherent : Prop := (RPush (fst X X).left 2 (mumfordBundle X L)).IsCoherent

/-- **`R² pr₁_* M` has zero-dimensional support** (its support is the finite `K(L)`). Open. -/
def MumfordRTwoSuppDim : Prop :=
  topologicalKrullDim (_root_.SheafOfModules.supp (RPush (fst X X).left 2 (mumfordBundle X L)))
    ≤ 0

/-- **`h⁰(X, R² pr₁_* M) ≤ |K(L)|`**: `H⁰ = ⨁_{x ∈ K(L)} (R² pr₁_* M)_x` (Stacks 0AYT (2)) and each
stalk has length `≤ 1` (`K(L)` reduced in characteristic `0`). Open. -/
def MumfordRTwoH0Le : Prop :=
  hi X (RPush (fst X X).left 2 (mumfordBundle X L)) 0 ≤ Nat.card (kernelSet X L)

/-- **`R² pr₁_* M` is acyclic**, from coherence and zero-dimensional support (Stacks 0AYT (3)). -/
theorem mumfordRTwo_acyclic [IsProper X.hom] (hc : MumfordRTwoCoherent X L)
    (hs : MumfordRTwoSuppDim X L) (p : ℕ) (hp : 0 < p) :
    hi X (RPush (fst X X).left 2 (mumfordBundle X L)) p = 0 := by
  have : (RPush (fst X X).left 2 (mumfordBundle X L)).IsCoherent := hc
  unfold hi
  have hz := isZero_cohomologyOverField_of_topologicalKrullDim_supp_le_zero ℂ X.hom _ hs p hp
  have : Subsingleton (cohomologyOverField ℂ X.hom
      (RPush (fst X X).left 2 (mumfordBundle X L)) p) := ModuleCat.isZero_iff_subsingleton.1 hz
  exact Module.finrank_zero_of_subsingleton


/-- **`ChiKernelLe` from Leray along `pr₁`.** -/
theorem chiKernelLe_of_leray [IsProper X.hom] (hL : LerayOneRow) (hv : MumfordVanish X L)
    (hc : MumfordRTwoCoherent X L) (hs : MumfordRTwoSuppDim X L) (h0 : MumfordRTwoH0Le X L) :
    ChiKernelLe X L := by
  unfold ChiKernelLe
  have hχ : chi (X ⊗ X) (mumfordBundle X L) =
      hi X (RPush (fst X X).left 2 (mumfordBundle X L)) 0 := by
    refine chi_eq_of_concentrated _ _ _ fun n => ?_
    rw [hi_of_leray X hL _ hv n]
    by_cases h2 : n = 2
    · subst h2; simp
    · rw [ite_eq_right h2]
      split_ifs with hn
      · exact mumfordRTwo_acyclic X L hc hs (n - 2) (by omega)
      · rfl
  rw [hχ]
  exact_mod_cast h0

/-! ### `ChiProduct` -/

/-- **`Rᵠ pr₁_*(pr₁^* L ⊗ pr₂^* L^∨) = 0` for `q ≠ 2`**: by the projection formula and flat
base change it is `L ⊗_ℂ Hᵠ(X, L^∨)`, and `Hᵠ(L^∨) = 0` for `q ≠ 2` (`L` ample on an abelian
surface: Serre duality and Kodaira–Mumford vanishing). Open. -/
def ProductVanish : Prop :=
  ∀ q : ℕ, q ≠ 2 → IsZero (RPush (fst X X).left q (productBundle X L))

/-- **`R² pr₁_*(pr₁^* L ⊗ pr₂^* L^∨) ≅ L ⊗_ℂ H²(X, L^∨)`** (projection formula + flat base change,
Stacks 01E6 and 02KH), read on cohomology: `hᵖ(R² pr₁_* P) = h²(L^∨) hᵖ(L)`. Open. -/
def ProductRTwo : Prop :=
  ∀ p : ℕ, hi X (RPush (fst X X).left 2 (productBundle X L)) p =
    hi X (Stacks.Duality.dualModule L) 2 * hi X L p

variable [IsAbelianVariety ℂ X] [Stacks.Ample.IsInvertibleModule X.left L]

/-- **`ChiProduct` from Leray along `pr₁`**, with the project's ample vanishing, `χ(L) = h⁰(L)`,
Serre duality `h²(L^∨) = h⁰(L)` and `χ(L^∨) = χ(L)`. -/
theorem chiProduct_of_leray (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (hL : LerayOneRow) (hv : ProductVanish X L)
    (hr : ProductRTwo X L) : ChiProduct X L := by
  have hLf : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} L :=
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree.{0, 0, 0} L 1
  have hχP : chi (X ⊗ X) (productBundle X L) = hi X (Stacks.Duality.dualModule L) 2 * hi X L 0 := by
    refine chi_eq_of_concentrated _ _ _ fun n => ?_
    rw [hi_of_leray X hL _ hv n]
    by_cases h2 : n = 2
    · subst h2; simp only [le_refl, ite_true, Nat.sub_self]; exact hr 0
    · rw [ite_eq_right h2]
      split_ifs with hn
      · rw [hr, show hi X L (n - 2) = 0 from
          finrank_cohomology_eq_zero_of_pos X hdim L hamp (n - 2) (by omega), mul_zero]
      · rfl
  have hd := finrank_dual_eq X L hamp hdim L hLf 0
  simp only [le_refl, ite_true, Int.toNat_zero, sub_zero, Nat.ofNat_nonneg] at hd
  have hd' : hi X (Stacks.Duality.dualModule L) 2 = hi X L 0 := hd.symm
  have h0 : chi X L = hi X L 0 := chi_eq_h0 X hdim L hamp
  unfold ChiProduct
  rw [hχP, chi_dual_eq X L hamp hdim L hLf, h0, hd']

/-! ### `MumfordRTwoCoherent` (proved, Stacks 02O5) -/

instance isProper_fst_left : IsProper (fst X X).left := by
  change IsProper (pullback.fst X.hom X.hom); infer_instance

omit [GrpObj X] [IsAbelianVariety ℂ X] in
theorem dual_rank_one :
    SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} (Stacks.Duality.dualModule L) 1 :=
  Stacks.AlgebraicGeometry.ReflexiveModules.isFiniteLocallyFreeOfRank_dualSheaf L 1 inferInstance

omit [IsAbelianVariety ℂ X] in
theorem mumfordBundle_rank_one :
    SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} (mumfordBundle X L) 1 := by
  have := isFiniteLocallyFreeOfRank_pullback μ[X].left L 1
  have := dual_rank_one X L
  have := isFiniteLocallyFreeOfRank_pullback (snd X X).left (Stacks.Duality.dualModule L) 1
  exact SheafOfModules.isFiniteLocallyFreeOfRank_tensorSheaf _ _ _ 1 1

theorem mumfordBundle_isCoherent : (mumfordBundle X L).IsCoherent :=
  have := mumfordBundle_rank_one X L
  AlgebraicGeometry.isCoherent_of_isFiniteLocallyFreeOfRank _ 1

/-- **`MumfordRTwoCoherent`** (in every degree): Stacks 02O5 along the proper `pr₁`. -/
theorem isCoherent_RPush_mumford (q : ℕ) :
    (RPush (fst X X).left q (mumfordBundle X L)).IsCoherent :=
  ProperCoherenceWitness.higherDirectImageIsCoherent _ _ _ inferInstance inferInstance _
    (mumfordBundle_isCoherent X L) q

theorem mumfordRTwoCoherent : MumfordRTwoCoherent X L := isCoherent_RPush_mumford X L 2

/-! ### `ChiKernelLe` by the `ℂ`-linear edge map -/

/-- **`ChiKernelLe` from `LerayEdgeLinear`** (coherence now proved; `LerayOneRow` not used). -/
theorem chiKernelLe_of_edge (he : LerayEdgeLinear) (hv : MumfordVanish X L)
    (hs : MumfordRTwoSuppDim X L) (h0 : MumfordRTwoH0Le X L) : ChiKernelLe X L := by
  have hc : (RPush (fst X X).left 2 (mumfordBundle X L)).IsCoherent := mumfordRTwoCoherent X L
  have hbase : ∀ p q : ℕ, 0 < p → IsZero (cohomologyOverField ℂ X.hom
      (RPush (fst X X).left q (mumfordBundle X L)) p) := by
    intro p q hp
    by_cases hq : q = 2
    · subst hq
      exact isZero_cohomologyOverField_of_topologicalKrullDim_supp_le_zero ℂ X.hom _ hs p hp
    · exact isZero_cohomologyOverField_of_isZero X.hom (hv q hq) p
  have hn : ∀ n, hi (X ⊗ X) (mumfordBundle X L) n =
      hi X (RPush (fst X X).left n (mumfordBundle X L)) 0 := by
    intro n
    unfold hi
    have h := he _ _ (fst X X).left X.hom (mumfordBundle X L) hbase n
    rw [fst_left_comp] at h
    exact h
  unfold ChiKernelLe
  have hχ : chi (X ⊗ X) (mumfordBundle X L) =
      hi X (RPush (fst X X).left 2 (mumfordBundle X L)) 0 := by
    refine chi_eq_of_concentrated _ _ _ fun n => ?_
    rw [hn n]
    by_cases h2 : n = 2
    · subst h2; simp
    · rw [ite_eq_right h2]
      have := isZero_cohomologyOverField_of_isZero X.hom (hv n h2) 0
      unfold hi
      have : Subsingleton (cohomologyOverField ℂ X.hom
          (RPush (fst X X).left n (mumfordBundle X L)) 0) :=
        ModuleCat.isZero_iff_subsingleton.1 this
      exact Module.finrank_zero_of_subsingleton
  rw [hχ]
  exact_mod_cast h0

/-! ### `ChiProduct` by Leray along `pr₂` (row at `q = 0`, proved) -/

omit [IsAbelianVariety ℂ X] [Stacks.Ample.IsInvertibleModule X.left L] in
omit [GrpObj X] in
theorem snd_left_comp : (snd X X).left ≫ X.hom = (X ⊗ X).hom := Over.w (snd X X)

/-- **`Rᵠ pr₂_*(pr₁^* L ⊗ pr₂^* L^∨) = 0` for `q > 0`**: projection formula and flat base change
give `Hᵠ(X, L) ⊗_ℂ L^∨`, and `Hᵠ(L) = 0` for `q > 0` (`L` ample). Proved:
`productSndVanish_holds`. -/
def ProductSndVanish : Prop :=
  ∀ q : ℕ, 0 < q → IsZero (RPush (snd X X).left q (productBundle X L))

/-- **`pr₂_*(pr₁^* L ⊗ pr₂^* L^∨) ≅ H⁰(X, L) ⊗_ℂ L^∨`** (degree-0 projection formula and flat
base change), read on cohomology. Proved: `productSndPush_holds`. -/
def ProductSndPush : Prop :=
  ∀ n : ℕ, hi X ((Scheme.Modules.pushforward (snd X X).left).obj (productBundle X L)) n =
    hi X L 0 * hi X (Stacks.Duality.dualModule L) n

/-- `hⁿ(L^∨) = 0` for `n ≠ 2` (Serre duality and ample vanishing). -/
theorem hi_dual_eq_zero (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : n ≠ 2) :
    hi X (Stacks.Duality.dualModule L) n = 0 := by
  have hLf : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} L :=
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree.{0, 0, 0} L 1
  have hd := finrank_dual_eq X L hamp hdim L hLf (2 - (n : ℤ))
  rcases Nat.lt_or_gt_of_ne hn with h | h
  · rw [ite_eq_left (by omega), ite_eq_left (by omega),
      show (2 - (2 - (n : ℤ))).toNat = n by omega,
      show (2 - (n : ℤ)).toNat = 2 - n by omega,
      finrank_cohomology_eq_zero_of_pos X hdim L hamp (2 - n) (by omega)] at hd
    exact hd.symm
  · rw [ite_eq_right (by omega), ite_eq_left (by omega),
      show (2 - (2 - (n : ℤ))).toNat = n by omega] at hd
    exact hd.symm

/-- **`ChiProduct` from the two `pr₂` pieces** (Leray along `pr₂` is proved). -/
theorem chiProduct_of_snd (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (hv : ProductSndVanish X L)
    (hp : ProductSndPush X L) : ChiProduct X L := by
  have hLf : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} L :=
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree.{0, 0, 0} L 1
  have hd := finrank_dual_eq X L hamp hdim L hLf 0
  simp only [le_refl, ite_true, Int.toNat_zero, sub_zero, Nat.ofNat_nonneg] at hd
  have hd' : hi X (Stacks.Duality.dualModule L) 2 = hi X L 0 := hd.symm
  have hχP : chi (X ⊗ X) (productBundle X L) = hi X L 0 * hi X L 0 := by
    refine chi_eq_of_concentrated _ _ _ fun n => ?_
    have h := leray_row_zero (snd X X).left X.hom (productBundle X L) hv n
    rw [snd_left_comp] at h
    change hi (X ⊗ X) (productBundle X L) n = _ at h
    rw [h]
    change hi X _ n = _
    rw [hp n]
    by_cases h2 : n = 2
    · subst h2; simp [hd']
    · rw [ite_eq_right h2, hi_dual_eq_zero X L hdim hamp n h2, mul_zero]
  have h0 : chi X L = hi X L 0 := chi_eq_h0 X hdim L hamp
  unfold ChiProduct
  rw [hχP, chi_dual_eq X L hamp hdim L hLf, h0]

/-- A quasi-coherent module on an affine scheme with no nonzero global section is zero. -/
theorem isZero_of_subsingleton_top {Y : Scheme.{0}} [IsAffine Y] (M : Y.Modules)
    [M.IsQuasicoherent] (h : Subsingleton Γ(M, ⊤)) : IsZero M := by
  have : IsIso (0 : M ⟶ M) :=
    Stacks.AlgebraicGeometry.AffineBaseChange.isIso_of_isIso_app_top _
      ((ConcreteCategory.isIso_iff_bijective _).mpr
        ⟨fun x y _ => Subsingleton.elim x y, fun y => ⟨y, Subsingleton.elim _ _⟩⟩)
  rw [IsZero.iff_id_eq_zero, ← IsIso.hom_inv_id (0 : M ⟶ M), zero_comp]

open Stacks.AlgebraicGeometry.HigherDirectImageSections in
/-- `Rᵠ X.hom_* L = 0` for `q > 0` (`Hᵠ(L) = 0`, flat base change at the affine base `Spec ℂ`). -/
theorem isZero_rightDerived_hom (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (q : ℕ) (hq : 0 < q) :
    IsZero (((Scheme.Modules.pushforward X.hom).rightDerived q).obj L) := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hLc : L.IsCoherent :=
    Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible X.left L
  have hfd := finiteDimensional_cohomologyOverField_of_isProper ℂ X.hom L q
  have hz : IsZero (cohomologyOverField ℂ X.hom L q) := by
    rw [ModuleCat.isZero_iff_subsingleton]
    exact Module.finrank_zero_iff.1 (finrank_cohomology_eq_zero_of_pos X hdim L hamp q hq)
  have hH := (isZero_cohomologyOverField_iff_isZero_hgroup ℂ X.hom L q).1 hz
  have := isIso_edge X.hom L q
  have hS : IsZero ((sections _).obj (((Scheme.Modules.pushforward X.hom).rightDerived q).obj L)) :=
    hH.of_iso (asIso (edge X.hom L q)).symm
  have hsub : Subsingleton Γ((((Scheme.Modules.pushforward X.hom).rightDerived q).obj L), ⊤) :=
    AddCommGrpCat.subsingleton_of_isZero hS
  have hcoh : (((Scheme.Modules.pushforward X.hom).rightDerived q).obj L).IsCoherent :=
    have := isWeakSerreClass_coherentModules (Spec (.of ℂ))
    ObjectProperty.prop_of_iso (P := fun P : (Spec (.of ℂ)).Modules => P.IsCoherent)
      ((Stacks.DerivedIndexing.rightDerivedIso (Scheme.Modules.pushforward X.hom) q).app L).symm
      (ProperCoherenceWitness.higherDirectImageIsCoherent _ _ _ inferInstance inferInstance _ hLc q)
  have := (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent
    (((Scheme.Modules.pushforward X.hom).rightDerived q).obj L)).1
  exact isZero_of_subsingleton_top _ hsub

omit [GrpObj X] [IsAbelianVariety ℂ X] [Stacks.Ample.IsInvertibleModule X.left L] in
theorem isPullback_fst_snd : IsPullback (fst X X).left (snd X X).left X.hom X.hom :=
  IsPullback.of_hasPullback X.hom X.hom

/-- `Rᵠ pr₂_*(pr₁^* L) = 0` for `q > 0`: flat base change (Stacks 02KH) of `Rᵠ X.hom_* L = 0`. -/
instance flat_fst_left : Flat (fst X X).left := by
  change Flat (pullback.fst X.hom X.hom); infer_instance

theorem isZero_rightDerived_snd (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (q : ℕ) (hq : 0 < q) :
    IsZero (((Scheme.Modules.pushforward (snd X X).left).rightDerived q).obj
      ((Scheme.Modules.pullback (fst X X).left).obj L)) := by
  have := Stacks.AlgebraicGeometry.HigherDirectImageSections.isIso_baseChange X.hom X.hom
    (fst X X).left (snd X X).left (isPullback_fst_snd X) L q
  exact ((Scheme.Modules.pullback X.hom).map_isZero
    (isZero_rightDerived_hom X L hdim hamp q hq)).of_iso
    (asIso (Stacks.AlgebraicGeometry.HigherDirectImageSections.baseChange X.hom X.hom
      (fst X X).left (snd X X).left (isPullback_fst_snd X).w L q)).symm

/-- **`ProductSndVanish`** (ℕ-indexed): `Rᵠ pr₂_*(pr₁^* L ⊗ pr₂^* L^∨) = 0` for `q > 0`, by the
projection formula for the finite locally free `L^∨` (Stacks 01E8). -/
theorem isZero_rightDerived_snd_product (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (q : ℕ) (hq : 0 < q) :
    IsZero (((Scheme.Modules.pushforward (snd X X).left).rightDerived q).obj
      (tens _ ((Scheme.Modules.pullback (fst X X).left).obj L)
        ((Scheme.Modules.pullback (snd X X).left).obj (Stacks.Duality.dualModule L)))) := by
  let := Scheme.Modules.hasDerivedCategory (X ⊗ X).left
  let := Scheme.Modules.hasDerivedCategory X.left
  have e := Stacks.ProjectionFormula.higherDirectImageProjectionFormulaFiniteLocallyFreeIso
    (snd X X).left (Stacks.Duality.dualModule L) ((Scheme.Modules.pullback (fst X X).left).obj L) q
  have h2 := (isZero_rightDerived_snd X L hdim hamp q hq).of_iso
      ((Stacks.DerivedIndexing.rightDerivedIso (Scheme.Modules.pushforward (snd X X).left) q).app
        ((Scheme.Modules.pullback (fst X X).left).obj L)).symm
  have h3 := (((Stacks.SheafOfModules.Tensor.sheafTensor.{0, 0, 0, 0, 0} X.left.sheaf).flip.obj
      (Stacks.Duality.dualModule L)).map_isZero h2).of_iso e
  exact h3.of_iso ((Stacks.DerivedIndexing.rightDerivedIso
    (Scheme.Modules.pushforward (snd X X).left) q).app _)

theorem productSndVanish (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (q : ℕ) (hq : 0 < q) :
    IsZero (RPush (snd X X).left q (tens _ ((Scheme.Modules.pullback (fst X X).left).obj L)
      ((Scheme.Modules.pullback (snd X X).left).obj (Stacks.Duality.dualModule L)))) :=
  (isZero_rightDerived_snd_product X L hdim hamp q hq).of_iso
    ((Stacks.DerivedIndexing.rightDerivedIso (Scheme.Modules.pushforward (snd X X).left) q).app
      _).symm

open Stacks.SheafOfModules.Invertible in
/-- `𝒪 ⊗ E ≅ E`. -/
noncomputable def unitTensIso (Y : Scheme.{0}) (E : Y.Modules) :
    tens Y (structureModule Y) E ≅ E :=
  tensorProductLeftUnitor Y.presheaf Y.ringCatSheaf.2 E

noncomputable abbrev tensR (Y : Scheme.{0}) (E : Y.Modules) : Y.Modules ⥤ Y.Modules :=
  (Stacks.SheafOfModules.Tensor.sheafTensor.{0, 0, 0, 0, 0} Y.sheaf).flip.obj E

open scoped Stacks.Topology.SheafTensorAdditiveOnOpens in
instance tensR_additive (Y : Scheme.{0}) (E : Y.Modules) : (tensR Y E).Additive where
  map_add {A B f g} := by
    change ((Stacks.SheafOfModules.Tensor.sheafTensor.{0, 0, 0, 0, 0} Y.sheaf).map (f + g)).app E =
      ((Stacks.SheafOfModules.Tensor.sheafTensor.{0, 0, 0, 0, 0} Y.sheaf).map f).app E +
        ((Stacks.SheafOfModules.Tensor.sheafTensor.{0, 0, 0, 0, 0} Y.sheaf).map g).app E
    have h := (Stacks.Topology.SheafTensorAdditiveOnOpens.sheafTensorAdditive Y.sheaf).map_add
      (f := f) (g := g)
    exact (congrArg (fun φ => NatTrans.app φ E) h).trans (NatTrans.app_add _ _ _)

/-- `hⁿ(𝒪^c ⊗ E) = c · hⁿ(E)`, for a coherent `E` on a proper scheme over `ℂ`. -/
theorem finrank_tens_trivialSheaf {Y : Scheme.{0}} (g : Y ⟶ Spec (.of ℂ)) [IsProper g]
    (E : Y.Modules) [E.IsCoherent] (n : ℕ) (c : ℕ) :
    FiniteDimensional ℂ (cohomologyOverField ℂ g (tens Y (trivialSheaf Y c) E) n) ∧
    Module.finrank ℂ (cohomologyOverField ℂ g (tens Y (trivialSheaf Y c) E) n) =
      c * Module.finrank ℂ (cohomologyOverField ℂ g E n) := by
  have hE := finiteDimensional_cohomologyOverField_of_isProper ℂ g E n
  induction c with
  | zero =>
    have hZ : IsZero (tens Y (trivialSheaf Y 0) E) :=
      (tensR Y E).map_isZero (isZero_trivialSheaf_zero Y)
    have hz : IsZero (cohomologyOverField ℂ g (tens Y (trivialSheaf Y 0) E) n) :=
      (ModuleCat.restrictScalars _).map_isZero
        (((SheafOfModules.evaluation Y.ringCatSheaf (Opposite.op ⊤)).rightDerived n).map_isZero hZ)
    have : Subsingleton (cohomologyOverField ℂ g (tens Y (trivialSheaf Y 0) E) n) :=
      ModuleCat.isZero_iff_subsingleton.1 hz
    exact ⟨inferInstance, by simp [Module.finrank_zero_of_subsingleton]⟩
  | succ k ih =>
    obtain ⟨hk, ih⟩ := ih
    let e : tens Y (trivialSheaf Y (k + 1)) E ≅ E ⊞ tens Y (trivialSheaf Y k) E :=
      (tensR Y E).mapIso (trivialSheafSuccIso Y k) ≪≫
        @Functor.mapBiprod _ _ _ _ _ _ (tensR Y E) _ _ _ _
          (preservesBinaryBiproduct_of_preservesBiproduct _ _ _) ≪≫
        biprod.mapIso (unitTensIso Y E) (Iso.refl _)
    obtain ⟨l⟩ := nonempty_cohomologyOverField_biprod_linearEquiv ℂ g E
      (tens Y (trivialSheaf Y k) E) n
    have h1 := finrank_cohomologyOverField_eq_of_iso ℂ g e n
    have l' := (cohomologyOverFieldIso ℂ g e n).toLinearEquiv.trans l
    refine ⟨Module.Finite.equiv l'.symm, ?_⟩
    rw [l'.finrank_eq, Module.finrank_prod, ih]
    ring

open Stacks.SheafOfModules.Invertible in
noncomputable def tensUnitIso (Y : Scheme.{0}) (E : Y.Modules) :
    tens Y E (structureModule Y) ≅ E :=
  tensorProductRightUnitor Y.presheaf Y.ringCatSheaf.2 E

/-- `hⁿ(𝒪^c) = c · hⁿ(𝒪)` on a proper scheme over `ℂ`. -/
theorem finrank_trivialSheaf {Y : Scheme.{0}} (g : Y ⟶ Spec (.of ℂ)) [IsProper g]
    [IsLocallyNoetherian Y] (n c : ℕ) :
    Module.finrank ℂ (cohomologyOverField ℂ g (trivialSheaf Y c) n) =
      c * Module.finrank ℂ (cohomologyOverField ℂ g (structureModule Y) n) := by
  have := Stacks.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent Y
  rw [← (finrank_tens_trivialSheaf g (structureModule Y) n c).2]
  exact (finrank_cohomologyOverField_eq_of_iso ℂ g (tensUnitIso Y _) n).symm

/-- `h⁰(Spec ℂ, 𝒪) = 1`. -/
theorem finrank_spec_unit_zero :
    Module.finrank ℂ (cohomologyOverField ℂ (𝟙 (Spec (.of ℂ))) (structureModule _) 0) = 1 :=
  (finrank_cohomologyOverField_zero_unit_eq_finrank_globalSections ℂ (𝟙 _)).trans
    (finrank_globalSections_eq_one_of_section ℂ (𝟙 _) (𝟙 _) (by simp))

/-- `X.hom_* L ≅ 𝒪^c` on `Spec ℂ` for some `c`. -/
theorem exists_pushforward_iso_trivial :
    ∃ c : ℕ, Nonempty ((Scheme.Modules.pushforward X.hom).obj L ≅
      trivialSheaf (Spec (.of ℂ)) c) := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hLc : L.IsCoherent :=
    Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible X.left L
  have hV : ((Scheme.Modules.pushforward X.hom).obj L).IsCoherent :=
    ProperCoherenceWitness.isCoherent_pushforward X.hom L
  have := (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent
    ((Scheme.Modules.pushforward X.hom).obj L)).1
  obtain ⟨I, ⟨e⟩⟩ := GroupSchemeDifferentials.exists_free_iso_of_isQuasicoherent_spec_field ℂ
    ((Scheme.Modules.pushforward X.hom).obj L)
  have hI : (SheafOfModules.free (R := (Spec (.of ℂ)).ringCatSheaf) I).IsCoherent := by
    have := isWeakSerreClass_coherentModules (Spec (.of ℂ))
    exact ObjectProperty.prop_of_iso (P := fun P : (Spec (.of ℂ)).Modules => P.IsCoherent) e hV
  have : Finite I := AlgebraicGeometry.VectorBundleCodimensionOne.finite_of_isFiniteType_free
    (genericPoint (Spec (.of ℂ))) I hI.isFiniteType
  let _ := Fintype.ofFinite I
  exact ⟨Fintype.card I, ⟨e ≪≫ SheafOfModules.freeFunctor.mapIso (Fintype.equivFin I).toIso⟩⟩

/-- `h⁰(L) = c` when `X.hom_* L ≅ 𝒪^c` (Leray along `X.hom`, `Rᵠ X.hom_* L = 0` for `q > 0`). -/
theorem hi_zero_eq_of_iso (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (c : ℕ)
    (e : (Scheme.Modules.pushforward X.hom).obj L ≅ trivialSheaf (Spec (.of ℂ)) c) :
    hi X L 0 = c := by
  have hv : ∀ q : ℕ, 0 < q →
      IsZero (((Scheme.Modules.pushforward X.hom).rightDerivedPlus (q : ℤ)).obj L) :=
    fun q hq => (isZero_rightDerived_hom X L hdim hamp q hq).of_iso
      ((Stacks.DerivedIndexing.rightDerivedIso (Scheme.Modules.pushforward X.hom) q).app L).symm
  have h : Module.finrank ℂ (cohomologyOverField ℂ (X.hom ≫ 𝟙 _) L 0) =
      Module.finrank ℂ (cohomologyOverField ℂ (𝟙 _) ((Scheme.Modules.pushforward X.hom).obj L) 0) :=
    (cohomologyOverFieldPushforwardIsoOfIsZero ℂ X.hom (𝟙 _) L hv 0).toLinearEquiv.finrank_eq
  have h' : hi X L 0 = Module.finrank ℂ (cohomologyOverField ℂ (X.hom ≫ 𝟙 _) L 0) := by
    unfold hi; rw [Category.comp_id]
  rw [h', h, finrank_cohomologyOverField_eq_of_iso ℂ _ e 0, finrank_trivialSheaf,
    finrank_spec_unit_zero, mul_one]

set_option maxHeartbeats 1600000 in
-- the elaboration of this proof is long
/-- **`ProductSndPush`**: `hⁿ(X, pr₂_*(pr₁^* L ⊗ pr₂^* L^∨)) = h⁰(L) · hⁿ(L^∨)`. -/
theorem productSndPush (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) :
    hi X ((Scheme.Modules.pushforward (snd X X).left).obj
      (tens _ ((Scheme.Modules.pullback (fst X X).left).obj L)
        ((Scheme.Modules.pullback (snd X X).left).obj (Stacks.Duality.dualModule L)))) n =
      hi X L 0 * hi X (Stacks.Duality.dualModule L) n := by
  obtain ⟨c, ⟨e⟩⟩ := exists_pushforward_iso_trivial X L
  rw [hi_zero_eq_of_iso X L hdim hamp c e]
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hrk : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} (Stacks.Duality.dualModule L) 1 :=
    Stacks.AlgebraicGeometry.ReflexiveModules.isFiniteLocallyFreeOfRank_dualSheaf L 1 inferInstance
  have hEc : (Stacks.Duality.dualModule L).IsCoherent :=
    AlgebraicGeometry.isCoherent_of_isFiniteLocallyFreeOfRank _ 1
  let A := (Scheme.Modules.pullback (fst X X).left).obj L
  have e1 := (Stacks.ProjectionFormula.pushforwardTensorRightFiniteLocallyFreeNatIso
    (snd X X).left (Stacks.Duality.dualModule L)).app A
  have := Stacks.AlgebraicGeometry.HigherDirectImageSections.isIso_baseChange X.hom X.hom
    (fst X X).left (snd X X).left (isPullback_fst_snd X) L 0
  have e2 : (Scheme.Modules.pushforward (snd X X).left).obj A ≅
      (Scheme.Modules.pullback X.hom).obj ((Scheme.Modules.pushforward X.hom).obj L) :=
    ((Scheme.Modules.pushforward (snd X X).left).rightDerivedZeroIsoSelf.app A).symm ≪≫
      (asIso (Stacks.AlgebraicGeometry.HigherDirectImageSections.baseChange X.hom X.hom
        (fst X X).left (snd X X).left (isPullback_fst_snd X).w L 0)).symm ≪≫
      (Scheme.Modules.pullback X.hom).mapIso
        ((Scheme.Modules.pushforward X.hom).rightDerivedZeroIsoSelf.app L)
  have e3 : (Scheme.Modules.pullback X.hom).obj ((Scheme.Modules.pushforward X.hom).obj L) ≅
      trivialSheaf X.left c :=
    (Scheme.Modules.pullback X.hom).mapIso e ≪≫
      SheafOfModules.pullbackObjFreeIso X.hom.toRingCatSheafHom (Fin c)
  have e4 := e1 ≪≫ (tensR X.left (Stacks.Duality.dualModule L)).mapIso (e2 ≪≫ e3)
  exact (finrank_cohomologyOverField_eq_of_iso ℂ X.hom e4 n).trans
    (finrank_tens_trivialSheaf X.hom (Stacks.Duality.dualModule L) n c).2

/-! ### `ChiProduct` proved -/

theorem productSndVanish_holds (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) : ProductSndVanish X L :=
  fun q hq => productSndVanish X L hdim hamp q hq

theorem productSndPush_holds (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) : ProductSndPush X L :=
  fun n => productSndPush X L hdim hamp n

/-- **`ChiProduct`**: `χ(pr₁^* L ⊗ pr₂^* L^∨) = χ(L) χ(L^∨)`. -/
theorem chiProduct_holds (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) : ChiProduct X L :=
  chiProduct_of_snd X L hdim hamp (productSndVanish_holds X L hdim hamp)
    (productSndPush_holds X L hdim hamp)

end AbelianPetri.KL
