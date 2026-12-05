/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.Theta.SectionsPoint
import AbelianPetri.Spectral.Theta.Sections
import AbelianPetri.Spectral.Theta.Degree

/-!
# The two-step extension of a point of a curve by `𝒪_X`, and its vanishings

`X` is an abelian surface over `ℂ`, `L` an ample invertible sheaf, `t` a section of `L` whose
zero scheme `C' = Z(t)` is a smooth proper curve (the instance block used everywhere in
`Theta/`), `K` a canonical divisor of `C'` and `p` a closed point of `C'`. The file builds the
two-step extension required by `Theta/Sections.lean` (`epi_sectionU`, `sectionU_ne_zero`) with
quotient the skyscraper at the `ℂ`-point of `X` at `p`, and proves its two vanishings.

The curve is data: nothing relates `t` to any other section of `L`. A consumer who needs the
point off a given curve `C = Z(s)` applies the file to a second section `t` and a closed point
`p` of `Z(t)` whose image is off `C` (`pointX_apply` gives the image, `eq_pointX` identifies a
given `ℂ`-point of `X` with `pointX L t p`).

## What is proved

* `hi_eq_zero_of_cls_sub_mem`, `isZero_thetaFunctor_two_tens`: **(h₁)** `Φ²(V ⊗ M) = 0` for
  `V ≅ L` and `M` invertible of class in `Pic⁰`.
* `degC`, `degC_lineBundle`, `finrank_h1_eq_zero_of_degC`: degree on the curve as
  `χ(F) - χ(𝒪)`, and `H¹(C', F) = 0` for `F` invertible of degree at least `2g - 1`.
* `rpushClosedImmersionIso`: `R^q f_*(i_* G) ≅ R^q (i ≫ f)_* G` for a closed immersion `i`.
* `relSituation`, `relTopBaseChangeIso`, `finrank_pullback_RPush_one`,
  `notMem_supp_RPush_one_of_fibre`: base change in top degree for `X × C' ⟶ X` (relative
  dimension one), and the fibre criterion `H¹(C', F|_{{a} × C'}) = 0 ⟹ a ∉ supp R¹pr₁_* F`.
* `nonempty_sec₁_relFamily_iso`, `degC_tens_pullback`,
  `isZero_thetaFunctor_one_pushforward_tens`: **(h₂)** `Φ¹(i_* A ⊗ M) = 0` for `A` invertible
  on `C'` of degree at least `2g - 1` and `M` invertible of class in `Pic⁰`.
* `isIso_pointIdeal_subschemeι_comp`, `pointSection`, `pointX`, `pointX_apply`, `eq_pointX`:
  the reduced closed point of a curve over `ℂ` is `Spec ℂ`; the `ℂ`-point of `X` at `p`.
* `pointTwist`, `degC_pointTwist`, `exists_pointSequence`:
  `0 ⟶ i_* B ⟶ i_*(𝒪_{C'}(p) ⊗ B) ⟶ k(x₁) ⟶ 0` on `X`, and `deg(𝒪(p) ⊗ B) = deg B + 1`.
* `exists_twoStep_point`: **the main statement.** A `TwoStep` `E` with `E.S₁.X₁ ≅ 𝒪`,
  `E.S₂.X₃ ≅ pointSheaf X (pointX L t p)` such that for every invertible twist `N` and every
  invertible `M` of class in `Pic⁰`: `Φ¹(E.S₂.X₂ ⊗ M) = 0`, `Φ²(E.S₁.X₂ ⊗ M) = 0`,
  `Φ¹(E.c ⊗ M)` is epi (the splice is an identity), and for every `w : κ ⟶ E.S₂.X₃ ⊗ M` with
  `Φ⁰(w)` epi, `sectionU … M w` is epi, and nonzero when `Φ²(M) ≠ 0`.

## What is NOT proved

* The existence of a second section `t` (with the instance block) and of a closed point of
  `Z(t)` whose image is off a given curve `C`: both are hypotheses of the consumer.
* The fibre dictionary `Hom(k(x₁), k(x₁) ⊗ M) ≅ M(x₁)`, that a nonzero such `w` is an
  isomorphism, and the compatibility of `w ≫ (k(x₁) ⊗ θ)` with `θ(x₁)` in the `fibreAt`
  language. `exists_twoStep_point` takes `Epi (Φ⁰ w)` as a hypothesis (it holds for `w` an
  isomorphism).
* `E` is produced by an existence statement (its two sequences come from existence theorems),
  so the three objects `E`, `e₁` and the isomorphism of the quotient are obtained together
  and once, for all `N` and `M`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

namespace AbelianPetri.Spectral.Theta

attribute [local instance] tpModulesMonoidal

open Stacks.ProjectionFormula (tensorRightInvertible)
open KLVanish ExceptionalCurveContraction DegDiv LengthBoundProof BasePointsClosedProof
open DualCurveInfinite
open Stacks.Zeta

section HOne

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  (hdim : topologicalKrullDim X.left = 2)
  (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
  (hamp : Scheme.Modules.IsAmple X.left L)
  (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)

include hdim hamp hNS in
/-- `Hⁱ(X, F) = 0` for `i > 0` and `F` invertible with `[F] - [L] ∈ Pic⁰`: `F` is a translate of
`L`. -/
theorem hi_eq_zero_of_cls_sub_mem (F : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left F]
    (hF : cls F - cls L ∈ Faltings.picZero ℂ X) (i : ℕ) (hi' : 0 < i) : hi X F i = 0 := by
  obtain ⟨P, hP, hc⟩ : ∃ (P : X.left.Modules) (_ : Stacks.Ample.IsInvertibleModule X.left P),
      cls P = cls F - cls L := by
    have := isInvertibleModule_invL L
    exact ⟨tens X.left F (invL X L), KernelsDet.isInvertibleModule_tens _ _, by
      rw [KernelsDet.cls_tens, cls_invL]; abel⟩
  obtain ⟨b, hb⟩ := PicZeroFamily.exists_phi_eq hdim L hamp hNS P (hc ▸ hF)
  have : Stacks.Ample.IsInvertibleModule X.left
      ((Scheme.Modules.pullback (translate X b).left).obj L) := isInvertible_pullbackObj _ L
  obtain ⟨e⟩ : Nonempty (F ≅ (Scheme.Modules.pullback (translate X b).left).obj L) := by
    apply KernelsDet.nonempty_iso_of_cls_eq
    rw [← schemePullbackClass_cls]
    have h := phi_eq L b
    rw [hb, hc] at h
    change cls F - cls L = Stacks.Picard.schemePullbackClass (translate X b).left (cls L) -
      cls L at h
    exact sub_left_injective h
  have hiso : IsIso (translate X b) := inferInstance
  rw [show hi X F i = hi X ((Scheme.Modules.pullback (translate X b).left).obj L) i from
    finrank_cohomologyOverField_eq_of_iso ℂ X.hom e i, hi_pullback_of_isIso X (translate X b) L i]
  exact finrank_cohomology_eq_zero_of_pos X hdim L hamp i hi'

variable (N : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left N]

attribute [local instance] KernelsDet.ofRank_one

include hdim hamp hNS in
/-- **(h₁) `Φ²(V ⊗ M) = 0`** for `V ≅ L` and `M` invertible of class in `Pic⁰`: every fibre is
`H²` of a translate of `L`. -/
theorem isZero_thetaFunctor_two_tens {V : X.left.Modules} (e : V ≅ L) (M : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left M] (hM : cls M ∈ Faltings.picZero ℂ X) :
    IsZero ((thetaFunctor L N 2).obj ((tensorRightInvertible X.left M).obj V)) := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hV : Stacks.Ample.IsInvertibleModule X.left V := KernelsDet.isInvertibleModule_of_iso e.symm
  have hVM : Stacks.Ample.IsInvertibleModule X.left (tens X.left V M) :=
    KernelsDet.isInvertibleModule_tens V M
  have hc : (tens X.left V M).IsCoherent :=
    Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible X.left _
  set G := (thetaFunctor L N 2).obj (tens X.left V M) with hG
  have hGc : G.IsCoherent := isCoherent_Phi _ N hc 2
  have : G.IsFiniteType := SheafOfModules.IsCoherent.isFiniteType
  refine KL.isZero_of_supp_eq_empty G (Set.eq_empty_iff_forall_notMem.2 fun y hy => ?_)
  obtain ⟨z, hz, hzc⟩ := (isClosed_closure (s := ({y} : Set X.left))).exists_closed_singleton
    ⟨y, subset_closure rfl⟩
  have hzs : z ∈ _root_.SheafOfModules.supp G :=
    (SheafOfModules.isClosed_supp G).closure_subset_iff.mpr (Set.singleton_subset_iff.2 hy) hz
  obtain ⟨a, rfl⟩ := exists_pointOf X z hzc
  refine (notMem_supp_thetaFunctor_iff hdim L N hc a (IsLocalRing.closedPoint ℂ)).2 ?_ hzs
  have := isInvertibleModule_fibreBundle L a
  have hT : Stacks.Ample.IsInvertibleModule X.left
      (tens X.left (tens X.left V M) (fibreBundle L a)) := KernelsDet.isInvertibleModule_tens _ _
  refine hi_eq_zero_of_cls_sub_mem hdim L hamp hNS _ ?_ 2 (by norm_num)
  rw [KernelsDet.cls_tens, KernelsDet.cls_tens, cls_fibreBundle, KernelsDet.cls_congr e]
  have : cls L + cls M + KL.phi X L a - cls L = cls M + KL.phi X L a := by abel
  rw [this]
  exact add_mem hM (phi_mem_picZero L a)

end HOne

section CurveVanishing

variable {X : Over (Spec (.of ℂ))} (L : X.left.Modules) (t : Γ(L, ⊤))
  [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]

/-- The degree of an invertible sheaf on the curve, as `χ(F) - χ(𝒪_C)`. -/
noncomputable def degC
    (F : (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules) : ℤ :=
  chiOn (curveOf X L t) F - chiOn (curveOf X L t) (SheafOfModules.unit
    (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf)

/-- `deg 𝒪_C(D) = deg D`, and `h⁰(𝒪_C) = 1`. -/
theorem degC_lineBundle
    (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ) :
    degC L t (lineBundle L t D) = divDeg D ∧
      Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t) (SheafOfModules.unit
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf) 0) = 1 := by
  have hcl : ∀ E : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme
      →₀ ℤ, (haveI := DualCurveInfinite.isInvertibleModule_lineBundle L t E
      cls (lineBundle L t E)) = divisorClass (curveOf X L t) E :=
    fun E => Stacks.Picard.classOf_picardRepresentative _ _
  have h1 : Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t) (SheafOfModules.unit
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf) 0) = 1 := by
    have := DualCurveInfinite.isInvertibleModule_lineBundle L t 0
    have h0 : cls (lineBundle L t 0) = 0 := by rw [hcl 0, map_zero]
    obtain ⟨e⟩ := (Stacks.SheafOfModules.picardClass_eq_zero_iff _ _ _ _).1 h0
    exact ((finrank_cohomologyOverField_eq_of_iso ℂ (curveOf X L t) e 0).symm.trans
      (Sanity.h0_eq_sheaf_h0 (curveOf X L t) 0).symm).trans (Sanity.h0_zero (curveOf X L t))
  refine ⟨?_, h1⟩
  have := DualCurveInfinite.isInvertibleModule_lineBundle L t D
  have hA := DualCurveInfinite.h0_sub_h1_eq L t (lineBundle L t D)
  have hR := Sanity.riemann_roch_sheaf (curveOf X L t) D
  have hh := Sanity.h0_eq_sheaf_h0 (curveOf X L t) D
  change (Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t) (lineBundle L t D) 0) : ℤ) -
    Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t) (lineBundle L t D) 1) = _ at hA
  change (h0 (curveOf X L t) D : ℤ) -
    Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t) (lineBundle L t D) 1) = _ at hR
  change h0 (curveOf X L t) D =
    Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t) (lineBundle L t D) 0) at hh
  rw [h1] at hA
  unfold degC
  push_cast at hA
  rw [hh] at hR
  linarith

/-- **`H¹(C, F) = 0` for `F` invertible of degree at least `2g - 1`.** -/
theorem finrank_h1_eq_zero_of_degC
    (F : (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules)
    [Stacks.Ample.IsInvertibleModule _ F]
    (hd : 2 * (genus (curveOf X L t) : ℤ) - 1 ≤ degC L t F) :
    Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t) F 1) = 0 := by
  obtain ⟨D, hD⟩ := exists_divisorClass_eq (curveOf X L t) (cls F)
  have := DualCurveInfinite.isInvertibleModule_lineBundle L t D
  obtain ⟨e⟩ : Nonempty (F ≅ lineBundle L t D) := by
    apply KernelsDet.nonempty_iso_of_cls_eq
    exact hD.symm.trans (Stacks.Picard.classOf_picardRepresentative _ _).symm
  have hdeg : degC L t F = divDeg D := by
    rw [← (degC_lineBundle L t D).1]
    unfold degC
    rw [chiOn_congr (curveOf X L t) e]
  rw [finrank_cohomologyOverField_eq_of_iso ℂ (curveOf X L t) e 1]
  have hR := Sanity.riemann_roch_sheaf (curveOf X L t) D
  have hl := Sanity.h0_of_large_degree (curveOf X L t) (D := D) (by rw [← hdeg]; exact hd)
  change (h0 (curveOf X L t) D : ℤ) -
    Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t) (lineBundle L t D) 1) = _ at hR
  omega

end CurveVanishing

section ClosedImmersion

/-- **Higher direct images of a sheaf pushed forward along a closed immersion**:
`R^q f_*(i_* G) ≅ R^q (i ≫ f)_* G` (the push-forward `i_*` is exact, and `R(i ≫ f)_* = R f_* ∘
R i_*`, Stacks 01F5). -/
noncomputable def rpushClosedImmersionIso {Z Y W : Scheme.{0}} (i : Z ⟶ Y) [IsClosedImmersion i]
    (f : Y ⟶ W) (q : ℕ) (G : Z.Modules) :
    KL.RPush f q ((Scheme.Modules.pushforward i).obj G) ≅ KL.RPush (i ≫ f) q G :=
  (DerivedCategory.Plus.homologyFunctor W.Modules (q : ℤ)).mapIso
    ((Scheme.Modules.pushforward f).rightDerivedFunctorPlus.mapIso
        ((Stacks.Cohomology.AcyclicCollapse.singleFunctorIso
          (Scheme.Modules.pushforward i)).app G).symm ≪≫
      (Stacks.Cohomology.DerivedDirectImageComposition.higherDirectImagesCompIso
        i.toLRSHom.toShHom f.toLRSHom.toShHom).app _)

end ClosedImmersion

section TopDegree

open Stacks.AlgebraicGeometry.TopDegreeBaseChange
  Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces

variable (X : Over (Spec (.of ℂ))) {Z₂ : Scheme.{0}} (g₂ : Z₂ ⟶ Spec (.of ℂ)) [IsProper g₂]
  (hd : topologicalKrullDim Z₂ ≤ 1)

/-- The top-degree base-change situation of `pr₁ : X × C ⟶ X`, base change of `C ⟶ Spec ℂ`
(whose higher direct images vanish above `1`). -/
noncomputable abbrev relSituation [CompactSpace X.left] [QuasiSeparatedSpace X.left] :
    Stacks.AlgebraicGeometry.TopDegreeBaseChangeSituation.{0} where
  X := Z₂
  Y := Spec (.of ℂ)
  f := g₂
  d := 1
  isCompact_X := QuasiCompact.compactSpace_of_compactSpace g₂
  isQuasiSeparated_X := quasiSeparatedSpace_of_quasiSeparated g₂
  isCompact_Y := inferInstance
  isQuasiSeparated_Y := inferInstance
  vanishes_above := fun i hi F hF =>
    have := hF
    isZero_rightDerivedPlus_pushforward_of_forall_fiber_dim_le g₂
      (fun y => KL.Chart.topologicalKrullDim_fiber_le g₂ (d := ((1 : ℕ) : WithBot ℕ∞))
        (by exact_mod_cast hd) y) F i hi
  X' := pullback X.hom g₂
  Y' := X.left
  g' := pullback.snd X.hom g₂
  f' := pullback.fst X.hom g₂
  g := X.hom
  isPullback := (IsPullback.of_hasPullback X.hom g₂).flip

variable [CompactSpace X.left] [QuasiSeparatedSpace X.left]

/-- **Top-degree base change along `pr₁ : X × C ⟶ X` at a `ℂ`-point** (Stacks 0EX3 (c)):
`a^* R¹ pr₁_* F ≅ R¹ (C ⟶ Spec ℂ)_* (F|_{{a} × C})` for quasi-coherent `F` on `X × C`. -/
noncomputable def relTopBaseChangeIso (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (F : (pullback X.hom g₂).Modules) [F.IsQuasicoherent] :
    (Scheme.Modules.pullback a.left).obj (KL.RPush (pullback.fst X.hom g₂) 1 F) ≅
      KL.RPush g₂ 1 ((Scheme.Modules.pullback (sec₁ X.hom g₂ a.left (Over.w a))).obj F) :=
  (Scheme.Modules.pullback a.left).mapIso
      (homologyDerivedPushforwardSingleIso (pullback.fst X.hom g₂).toLRSHom.toShHom
        ((1 : ℕ) : ℤ) F).symm ≪≫
    @asIso _ _ _ _ (topDirectImageBaseChangeMap (relSituation X g₂ hd) F
      (sec₁ X.hom g₂ a.left (Over.w a)) g₂ a.left
      (toShHom_comm_of_isPullback _ _ _ (isPullback_sec₁ X.hom g₂ a.left (Over.w a))))
      (isIso_topDirectImageBaseChangeMap (relSituation X g₂ hd) F
        (sec₁ X.hom g₂ a.left (Over.w a)) g₂ a.left
        (isPullback_sec₁ X.hom g₂ a.left (Over.w a))) ≪≫
    homologyDerivedPushforwardSingleIso g₂.toLRSHom.toShHom ((1 : ℕ) : ℤ) _

include hd in
/-- **`dim Γ(Spec ℂ, a^* R¹ pr₁_* F) = h¹(C, F|_{{a} × C})`**, and it is finite. -/
theorem finrank_pullback_RPush_one (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (F : (pullback X.hom g₂).Modules) [F.IsQuasicoherent]
    (hG : ((Scheme.Modules.pullback (sec₁ X.hom g₂ a.left (Over.w a))).obj F).IsCoherent) :
    FiniteDimensional ℂ (globalSectionsOverField ℂ (𝟙_ (Over (Spec (.of ℂ)))).hom
        ((Scheme.Modules.pullback a.left).obj (KL.RPush (pullback.fst X.hom g₂) 1 F))) ∧
      Module.finrank ℂ (globalSectionsOverField ℂ (𝟙_ (Over (Spec (.of ℂ)))).hom
        ((Scheme.Modules.pullback a.left).obj (KL.RPush (pullback.fst X.hom g₂) 1 F))) =
        Module.finrank ℂ (cohomologyOverField ℂ g₂
          ((Scheme.Modules.pullback (sec₁ X.hom g₂ a.left (Over.w a))).obj F) 1) := by
  let G := (Scheme.Modules.pullback (sec₁ X.hom g₂ a.left (Over.w a))).obj F
  let g := (𝟙_ (Over (Spec (.of ℂ)))).hom
  have : IsProper g := show IsProper (𝟙 (Spec (.of ℂ))) from inferInstance
  have : IsLocallyNoetherian Z₂ := LocallyOfFiniteType.isLocallyNoetherian g₂
  have hRc : ∀ q : ℕ, (KL.RPush g₂ q G).IsCoherent := fun q =>
    ProperCoherenceWitness.higherDirectImageIsCoherent _ _ _ inferInstance inferInstance _ hG q
  let e := relTopBaseChangeIso X g₂ hd a F
  let N := (Scheme.Modules.pullback a.left).obj (KL.RPush (pullback.fst X.hom g₂) 1 F)
  let e' : globalSectionsOverField ℂ g N ≅ cohomologyOverField ℂ g (KL.RPush g₂ 1 G) 0 :=
    (cohomologyOverFieldZeroIso ℂ g N).symm ≪≫ cohomologyOverFieldIso ℂ g e 0
  have := hRc 1
  have := finiteDimensional_cohomologyOverField_of_isProper ℂ g (KL.RPush g₂ 1 G) 0
  refine ⟨LinearEquiv.finiteDimensional e'.toLinearEquiv.symm, ?_⟩
  rw [e'.toLinearEquiv.finrank_eq]
  have hsupp : ∀ q : ℕ, topologicalKrullDim (_root_.SheafOfModules.supp (KL.RPush g₂ q G)) ≤ 0 :=
    fun q => (topologicalKrullDim_subspace_le _ _).trans (by
      rw [show topologicalKrullDim (Spec (.of ℂ)) = ringKrullDim ℂ from
        PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim ℂ, ringKrullDim_eq_zero_of_field])
  have hvan : ∀ p q : ℕ, 0 < p → IsZero (cohomologyOverField ℂ g (KL.RPush g₂ q G) p) :=
    fun p q hp => by
      have := hRc q
      exact isZero_cohomologyOverField_of_topologicalKrullDim_supp_le_zero ℂ g _ (hsupp q) p hp
  have hl := KL.lerayEdgeLinear Z₂ (𝟙_ (Over (Spec (.of ℂ)))).left g₂ g G hvan 1
  have hc : g₂ ≫ g = g₂ := Category.comp_id _
  rw [hc] at hl
  exact hl.symm

include hd in
/-- **Fibre criterion in top degree on the relative curve**: a `ℂ`-point `a` with
`H¹(C, F|_{{a} × C}) = 0` lies off the support of `R¹ pr₁_* F` (base change in top degree, and
Nakayama). -/
theorem notMem_supp_RPush_one_of_fibre [IsProper X.hom] (F : (pullback X.hom g₂).Modules)
    (hF : F.IsCoherent) (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (p : (𝟙_ (Over (Spec (.of ℂ)))).left)
    (h0 : Module.finrank ℂ (cohomologyOverField ℂ g₂
      ((Scheme.Modules.pullback (sec₁ X.hom g₂ a.left (Over.w a))).obj F) 1) = 0) :
    a.left p ∉ _root_.SheafOfModules.supp (KL.RPush (pullback.fst X.hom g₂) 1 F) := by
  set G := KL.RPush (pullback.fst X.hom g₂) 1 F
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsLocallyNoetherian Z₂ := LocallyOfFiniteType.isLocallyNoetherian g₂
  have : IsLocallyNoetherian (pullback X.hom g₂) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst X.hom g₂ ≫ X.hom)
  have : G.IsCoherent :=
    ProperCoherenceWitness.higherDirectImageIsCoherent _ _ _ inferInstance inferInstance _ hF 1
  have : G.IsFiniteType := SheafOfModules.IsCoherent.isFiniteType
  have : F.IsQuasicoherent :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent F).1
  have hG : ((Scheme.Modules.pullback (sec₁ X.hom g₂ a.left (Over.w a))).obj F).IsCoherent :=
    isCoherent_pullback (sec₁ X.hom g₂ a.left (Over.w a)) F
  obtain ⟨hfd, hfr⟩ := finrank_pullback_RPush_one X g₂ hd a F hG
  let := KL.Chart.fibreOfC X G (a.left p)
  have h := KL.Chart.rank_fibreOf_eq X a p G
  rw [hfr] at h
  have hfin : Module.Finite (X.left.presheaf.stalk (a.left p))
      ((Scheme.Modules.presheaf G).stalk (a.left p)) := Stacks.StalkFiniteType.finite_stalk G _
  intro hmem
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

end TopDegree

section HTwo

attribute [local instance] isInvertible_pullbackObj isInvertibleModule_invL
  KL.Reduced.isInvertibleModule_mumfordBundle KernelsDet.ofRank_one isInvertibleModule_fibreBundle
  isInvertibleModule_relFamily isInvertibleModule_relFamily0

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  (hdim : topologicalKrullDim X.left = 2)
  (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
  (hamp : Scheme.Modules.IsAmple X.left L)
  (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)
  (N : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left N]
  (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
  (A : (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules)
  [Stacks.Ample.IsInvertibleModule _ A]

omit [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme] in
/-- **The restriction of the family to `{a} × C`** is `A ⊗ (P_a|_C)` (the twist `pr₁^* N` is
trivial there). -/
theorem nonempty_sec₁_relFamily_iso (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    Nonempty ((Scheme.Modules.pullback (sec₁ X.hom (curveOf X L t) a.left (Over.w a))).obj
        (relFamily L t A (KL.mumfordBundle X L) N) ≅
      tens _ A ((Scheme.Modules.pullback (curveι L t)).obj (fibreBundle L a))) := by
  obtain ⟨e0⟩ := nonempty_sec₁_relFamily0_iso L t A a
  refine KernelsDet.nonempty_iso_of_cls_eq ?_
  have hN0 : Stacks.Picard.schemePullbackClass
      (sec₁ X.hom (curveOf X L t) a.left (Over.w a) ≫ prodMap L t ≫ (fst X X).left) (cls N) =
      0 := by
    refine spc_point (X' := X) N a (Over.homMk (curveOf X L t) (by simp) :
      Over.mk (curveOf X L t) ⟶ 𝟙_ (Over (Spec (.of ℂ)))) ?_
    rw [prodMap_fst, sec₁_fst]
    rfl
  rw [← Stacks.Picard.schemePullbackClass_comp, ← Stacks.Picard.schemePullbackClass_comp] at hN0
  have hsplit : cls (relFamily L t A (KL.mumfordBundle X L) N) =
      cls (relFamily0 L t A (KL.mumfordBundle X L)) +
        Stacks.Picard.schemePullbackClass (prodMap L t)
          (Stacks.Picard.schemePullbackClass (fst X X).left (cls N)) := by
    change cls (tens _ (relFamily0 L t A (KL.mumfordBundle X L))
      ((Scheme.Modules.pullback (prodMap L t)).obj
        ((Scheme.Modules.pullback (fst X X).left).obj N))) = _
    rw [KernelsDet.cls_tens,
      ← schemePullbackClass_cls (prodMap L t) ((Scheme.Modules.pullback (fst X X).left).obj N),
      ← schemePullbackClass_cls (fst X X).left N]
  rw [← schemePullbackClass_cls (sec₁ X.hom (curveOf X L t) a.left (Over.w a)), hsplit,
    Stacks.Picard.schemePullbackClass_add, hN0, add_zero, schemePullbackClass_cls]
  exact KernelsDet.cls_congr e0

omit [Smooth (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme] in
include hdim hamp hNS in
/-- `deg(A ⊗ P|_C) = deg A` for `P ∈ Pic⁰(X)`. -/
theorem degC_tens_pullback (P : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P]
    (hP : cls P ∈ Faltings.picZero ℂ X) :
    degC L t (tens _ A ((Scheme.Modules.pullback (curveι L t)).obj P)) = degC L t A := by
  have hdimC : topologicalKrullDim (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme
      ≤ 1 := (IsCurve.topologicalKrullDim_eq_one (curveOf X L t)).le
  have hχ := chiOn_tensor_sub_on_curve (curveOf X L t) hdimC A
    ((Scheme.Modules.pullback (curveι L t)).obj P) 1
  have hP' := chiOn_pullback_picZero hdim L hamp hNS t P hP
  change chiOn (curveOf X L t) (tens _ A ((Scheme.Modules.pullback (curveι L t)).obj P)) -
    chiOn (curveOf X L t) ((Scheme.Modules.pullback (curveι L t)).obj P) = _ at hχ
  unfold degC
  push_cast at hχ
  linarith

include hdim hamp hNS in
/-- **(h₂) `Φ¹(i_* A ⊗ M) = 0`** for `A` invertible on the curve of degree at least `2g - 1` and
`M` invertible of class in `Pic⁰`: `Φ¹` is `R¹` of the projection `X × C ⟶ X` of an invertible
sheaf, in top degree, and every fibre is `H¹(C, A ⊗ (M ⊗ P_a)|_C) = 0`. -/
theorem isZero_thetaFunctor_one_pushforward_tens
    (hA : 2 * (genus (curveOf X L t) : ℤ) - 1 ≤ degC L t A) (M : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left M] (hM : cls M ∈ Faltings.picZero ℂ X) :
    IsZero ((thetaFunctor L N 1).obj ((tensorRightInvertible X.left M).obj
      ((Scheme.Modules.pushforward (curveι L t)).obj A))) := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  let C := (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme
  have hlnP : IsLocallyNoetherian (pullback X.hom (curveOf X L t)) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst X.hom (curveOf X L t) ≫ X.hom)
  set A' : C.Modules := tens C A ((Scheme.Modules.pullback (curveι L t)).obj M) with hA'
  have hA'i : Stacks.Ample.IsInvertibleModule C A' := KernelsDet.isInvertibleModule_tens _ _
  have hA'c := Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible _ A'
  have : A'.IsQuasicoherent :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent A').1
  have hdeg' : degC L t A' = degC L t A := degC_tens_pullback hdim L hamp hNS t A M hM
  -- the projection formula on `X`
  let e₁ : (tensorRightInvertible X.left M).obj ((Scheme.Modules.pushforward (curveι L t)).obj A) ≅
      (Scheme.Modules.pushforward (curveι L t)).obj A' :=
    Stacks.AffineProjectionFormula.closedImmersionProjectionFormulaIso (curveι L t) A M
  set R := relFamily L t A' (KL.mumfordBundle X L) N with hR
  have hRc : R.IsCoherent := Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible _ R
  let e₂ : (thetaFunctor L N 1).obj ((Scheme.Modules.pushforward (curveι L t)).obj A') ≅
      KL.RPush (prodMap L t ≫ (fst X X).left) 1 R :=
    ((Scheme.Modules.pushforward (fst X X).left).rightDerivedPlus ((1 : ℕ) : ℤ)).mapIso
        (familyIso L t A' (KL.mumfordBundle X L) N) ≪≫
      rpushClosedImmersionIso (prodMap L t) (fst X X).left 1 R
  refine IsZero.of_iso ?_ ((thetaFunctor L N 1).mapIso e₁ ≪≫ e₂)
  rw [prodMap_fst]
  set G := KL.RPush (pullback.fst X.hom (curveOf X L t)) 1 R with hG
  have hGc : G.IsCoherent :=
    ProperCoherenceWitness.higherDirectImageIsCoherent _ _ _ inferInstance inferInstance _ hRc 1
  have : G.IsFiniteType := SheafOfModules.IsCoherent.isFiniteType
  refine KL.isZero_of_supp_eq_empty G (Set.eq_empty_iff_forall_notMem.2 fun y hy => ?_)
  obtain ⟨z, hz, hzc⟩ := (isClosed_closure (s := ({y} : Set X.left))).exists_closed_singleton
    ⟨y, subset_closure rfl⟩
  have hzs : z ∈ _root_.SheafOfModules.supp G :=
    (SheafOfModules.isClosed_supp G).closure_subset_iff.mpr (Set.singleton_subset_iff.2 hy) hz
  obtain ⟨a, rfl⟩ := exists_pointOf X z hzc
  have hdimC : topologicalKrullDim C ≤ 1 :=
    (IsCurve.topologicalKrullDim_eq_one (curveOf X L t)).le
  have : QuasiSeparatedSpace X.left := quasiSeparatedSpace_of_quasiSeparated X.hom
  refine notMem_supp_RPush_one_of_fibre X (curveOf X L t) hdimC R hRc a
    (IsLocalRing.closedPoint ℂ) ?_ hzs
  obtain ⟨e⟩ := nonempty_sec₁_relFamily_iso L N t A' a
  rw [finrank_cohomologyOverField_eq_of_iso ℂ (curveOf X L t) e 1]
  have hTi : Stacks.Ample.IsInvertibleModule C
      (tens C A' ((Scheme.Modules.pullback (curveι L t)).obj (fibreBundle L a))) :=
    KernelsDet.isInvertibleModule_tens _ _
  refine finrank_h1_eq_zero_of_degC L t _ ?_
  rw [degC_tens_pullback hdim L hamp hNS t A' (fibreBundle L a)
    (by rw [cls_fibreBundle]; exact phi_mem_picZero L a), hdeg']
  exact hA

end HTwo

section IsoPushTwo

variable {S Z : Scheme.{0}} (u : S ⟶ Z) (σ : Z ⟶ S) (h₁ : u ≫ σ = 𝟙 S) (h₂ : σ ≫ u = 𝟙 Z)

/-- Push-forward along an isomorphism is an equivalence, with inverse the push-forward along the
inverse. -/
noncomputable def pushforwardEquiv₂ : S.Modules ≌ Z.Modules :=
  CategoryTheory.Equivalence.mk (Scheme.Modules.pushforward u) (Scheme.Modules.pushforward σ)
    ((Scheme.Modules.pushforwardId S).symm ≪≫ Scheme.Modules.pushforwardCongr h₁.symm ≪≫
      (Scheme.Modules.pushforwardComp u σ).symm)
    (Scheme.Modules.pushforwardComp σ u ≪≫ Scheme.Modules.pushforwardCongr h₂ ≪≫
      Scheme.Modules.pushforwardId Z)

/-- `u_* ≅ σ^*` for inverse isomorphisms `u`, `σ`. -/
noncomputable def pullbackIsoPushforward₂ :
    Scheme.Modules.pullback σ ≅ Scheme.Modules.pushforward u :=
  (Scheme.Modules.pullbackPushforwardAdjunction σ).leftAdjointUniq
    (pushforwardEquiv₂ u σ h₁ h₂).toAdjunction

end IsoPushTwo

section PointOnCurve

variable {C : Scheme.{0}} (g : C ⟶ Spec (.of ℂ)) [IsProper g] [Smooth g] [IsCurve ℂ g]
  (p : ClosedPoint C)

/-- The reduced closed point `{p}` of a curve over `ℂ` is `Spec ℂ`. -/
theorem isIso_pointIdeal_subschemeι_comp : IsIso ((pointIdeal p).subschemeι ≫ g) := by
  have := isEffectiveCartierDivisor_pointIdeal g p
  set D := pointIdeal p
  have hfin : IsFinite (D.subschemeι ≫ g) :=
    isFinite_divisorSubscheme ℂ g (topologicalKrullDim_le_one g) D
  have haff : IsAffine D.subscheme := isAffine_of_isAffineHom (D.subschemeι ≫ g)
  have : IsIntegral D.subscheme :=
    StacksTag09NX.isIntegral_subscheme_vanishingIdeal_of_isIrreducible _ isIrreducible_singleton
  let φ : ℂ →+* Γ(D.subscheme, ⊤) :=
    ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (D.subschemeι ≫ g).appTop).hom
  have hφ : φ.Finite := by
    have hiso : Function.Surjective ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv).hom :=
      (ConcreteCategory.bijective_of_isIso ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv)).surjective
    change ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (D.subschemeι ≫ g).appTop).hom.Finite
    rw [CommRingCat.hom_comp]
    exact RingHom.Finite.comp (Scheme.Hom.finite_appTop (D.subschemeι ≫ g))
      (RingHom.Finite.of_surjective _ hiso)
  have hbij : Function.Bijective φ :=
    IsAlgClosed.ringHom_bijective_of_isIntegral φ hφ.to_isIntegral
  have h1 : IsIso ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (D.subschemeι ≫ g).appTop) :=
    (ConcreteCategory.isIso_iff_bijective _).2 hbij
  have h2 : IsIso (D.subschemeι ≫ g).appTop :=
    IsIso.of_isIso_comp_left (Scheme.ΓSpecIso (.of ℂ)).inv _
  exact isIso_of_isAffine_of_isIso_appTop _ h2

/-- The `ℂ`-point of the curve at a closed point. -/
noncomputable def pointSection : Spec (.of ℂ) ⟶ C :=
  @inv _ _ _ _ ((pointIdeal p).subschemeι ≫ g) (isIso_pointIdeal_subschemeι_comp g p) ≫
    (pointIdeal p).subschemeι

theorem pointSection_comp : pointSection g p ≫ g = 𝟙 _ := by
  have := isIso_pointIdeal_subschemeι_comp g p
  unfold pointSection
  rw [Category.assoc, IsIso.inv_hom_id]

end PointOnCurve

section PointSequence

/-- A short exact sequence with its ends replaced by isomorphic objects. -/
theorem shortExact_transport {𝒜 : Type*} [Category 𝒜] [Abelian 𝒜] {S : ShortComplex 𝒜}
    (hS : S.ShortExact) {Y₁ Y₃ : 𝒜} (e₁ : S.X₁ ≅ Y₁) (e₃ : S.X₃ ≅ Y₃) :
    (ShortComplex.mk (e₁.inv ≫ S.f) (S.g ≫ e₃.hom) (by simp)).ShortExact :=
  ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk e₁ (Iso.refl _) e₃ (by simp) (by simp)) hS

attribute [local instance] isInvertible_pullbackObj KernelsDet.ofRank_one

variable {X : Over (Spec (.of ℂ))} (L : X.left.Modules) (t : Γ(L, ⊤))
  [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
  (p : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme)
  (B : (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules)

/-- `𝒪_C(p) ⊗ B` on the curve, `𝒪_C(p)` the invertible sheaf of the reduced point `p`. -/
noncomputable def pointTwist :
    (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules :=
  haveI := isEffectiveCartierDivisor_pointIdeal (curveOf X L t) p
  tens _ (Stacks.Divisors.modulesInvertibleSheaf (pointIdeal p)) B

/-- The `ℂ`-point of `X` at a closed point of the curve. -/
noncomputable def pointX : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X :=
  ptX L t (pointSection (curveOf X L t) p) (pointSection_comp (curveOf X L t) p)

variable [Stacks.Ample.IsInvertibleModule _ B]

omit [IsProper (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme] in
/-- `𝒪_C(p) ⊗ B` is invertible. -/
theorem isInvertibleModule_pointTwist :
    Stacks.Ample.IsInvertibleModule _ (pointTwist L t p B) := by
  have := isEffectiveCartierDivisor_pointIdeal (curveOf X L t) p
  unfold pointTwist
  exact KernelsDet.isInvertibleModule_tens _ _

/-- `deg(𝒪_C(p) ⊗ B) = deg B + 1`. -/
theorem degC_pointTwist : degC L t (pointTwist L t p B) = degC L t B + 1 := by
  have hE := isEffectiveCartierDivisor_pointIdeal (curveOf X L t) p
  have hdimC : topologicalKrullDim (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme
      ≤ 1 := (IsCurve.topologicalKrullDim_eq_one (curveOf X L t)).le
  have hχ := chiOn_tensor_sub_on_curve (curveOf X L t) hdimC
    (Stacks.Divisors.modulesInvertibleSheaf (pointIdeal p)) B 1
  have := DualCurveInfinite.isInvertibleModule_lineBundle L t (Finsupp.single p 1)
  obtain ⟨e⟩ : Nonempty (Stacks.Divisors.modulesInvertibleSheaf (pointIdeal p) ≅
      lineBundle L t (Finsupp.single p 1)) := by
    apply KernelsDet.nonempty_iso_of_cls_eq
    have h1 : cls (lineBundle L t (Finsupp.single p 1)) =
        divisorClass (curveOf X L t) (Finsupp.single p 1) :=
      Stacks.Picard.classOf_picardRepresentative _ _
    rw [h1, divisorClass_single, one_smul]
    rfl
  have h1 := (degC_lineBundle L t (Finsupp.single p 1)).1
  have hd1 : divDeg (Finsupp.single p (1 : ℤ)) = 1 := by
    unfold divDeg
    rw [Finsupp.sum_single_index rfl]
  rw [hd1] at h1
  unfold degC at h1 ⊢
  rw [← chiOn_congr (curveOf X L t) e] at h1
  change chiOn (curveOf X L t) (pointTwist L t p B) - chiOn (curveOf X L t) B = _ at hχ
  push_cast at hχ
  linarith

omit [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme] in
/-- **The point sequence on the surface**: `0 ⟶ i_* B ⟶ i_*(𝒪_C(p) ⊗ B) ⟶ k(x) ⟶ 0`, `x` the
`ℂ`-point of `X` at `p`. On the curve it is `0 ⟶ 𝒪 ⟶ 𝒪(p) ⟶ j_* j^* 𝒪(p) ⟶ 0` (the canonical
section of the divisor `p`, Stacks 0C6K) tensored with `B`; the reduced point is `Spec ℂ` and
every invertible sheaf on it is trivial. -/
theorem exists_pointSequence :
    ∃ (f : (Scheme.Modules.pushforward (curveι L t)).obj B ⟶
        (Scheme.Modules.pushforward (curveι L t)).obj (pointTwist L t p B))
      (q : (Scheme.Modules.pushforward (curveι L t)).obj (pointTwist L t p B) ⟶
        pointSheaf X (pointX L t p)) (w : f ≫ q = 0), (ShortComplex.mk f q w).ShortExact := by
  have hE := isEffectiveCartierDivisor_pointIdeal (curveOf X L t) p
  set D := pointIdeal p with hD
  have hσ := isIso_pointIdeal_subschemeι_comp (curveOf X L t) p
  let j : D.subscheme ⟶ (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme :=
    D.subschemeι
  let σ : D.subscheme ⟶ Spec (.of ℂ) := j ≫ curveOf X L t
  have hσ' : IsIso σ := hσ
  let u : Spec (.of ℂ) ⟶ D.subscheme := inv σ
  have h₁ : u ≫ σ = 𝟙 _ := IsIso.inv_hom_id σ
  have h₂ : σ ≫ u = 𝟙 _ := IsIso.hom_inv_id σ
  obtain ⟨h, hS⟩ := Stacks.Divisors.isShortExactUnitSequence_canonicalSections D
  have hBf : SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} B :=
    SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree.{0, 0, 0} B 1
  -- the third term
  set W : D.subscheme.Modules := tens _
    ((Scheme.Modules.pullback j).obj (Stacks.Divisors.modulesInvertibleSheaf D))
    ((Scheme.Modules.pullback j).obj B) with hW
  have hWi : Stacks.Ample.IsInvertibleModule D.subscheme W := KernelsDet.isInvertibleModule_tens _ _
  have hc : cls W = 0 := by
    have h0 := spc_point (X' := Over.mk σ) W
      (Over.homMk u h₁ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ Over.mk σ)
      (Over.homMk σ (by simp) : Over.mk σ ⟶ 𝟙_ (Over (Spec (.of ℂ)))) (f := 𝟙 D.subscheme)
      (by rw [Over.comp_left]; exact h₂.symm)
    rwa [Stacks.Picard.schemePullbackClass_id] at h0
  obtain ⟨eW⟩ := (Stacks.SheafOfModules.picardClass_eq_zero_iff _ _ _ _).1 hc
  let e₃ : (tensorRightInvertible _ B).obj ((Scheme.Modules.pushforward j).obj
      ((Scheme.Modules.pullback j).obj (Stacks.Divisors.modulesInvertibleSheaf D))) ≅
      (Scheme.Modules.pushforward (pointSection (curveOf X L t) p)).obj
        (SheafOfModules.unit (Spec (.of ℂ)).ringCatSheaf) :=
    Stacks.AffineProjectionFormula.closedImmersionProjectionFormulaIso j _ B ≪≫
      (Scheme.Modules.pushforward j).mapIso (eW ≪≫
        (Scheme.Modules.pullbackUnitIso σ).symm ≪≫
        (pullbackIsoPushforward₂ u σ h₁ h₂).app _) ≪≫
      (Scheme.Modules.pushforwardComp u j).app _
  let e₁ : (tensorRightInvertible _ B).obj (SheafOfModules.unit
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf) ≅ B :=
    KL.unitTensIso _ B
  have hT := hS.map_of_exact (tensorRightInvertible _ B)
  have hX := (shortExact_transport hT e₁ e₃).map_of_exact
    (Scheme.Modules.pushforward (curveι L t))
  let e₄ : (Scheme.Modules.pushforward (curveι L t)).obj
      ((Scheme.Modules.pushforward (pointSection (curveOf X L t) p)).obj
        (SheafOfModules.unit (Spec (.of ℂ)).ringCatSheaf)) ≅ pointSheaf X (pointX L t p) :=
    (Scheme.Modules.pushforwardComp (pointSection (curveOf X L t) p) (curveι L t)).app _
  exact ⟨_, _, _, shortExact_transport hX (Iso.refl _) e₄⟩

end PointSequence

section PointImage

variable {X : Over (Spec (.of ℂ))} (L : X.left.Modules) (t : Γ(L, ⊤))
  [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
  (p : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme)

/-- The `ℂ`-point `pointX L t p` of `X` sits at the image of `p`. -/
theorem pointX_apply (q : (𝟙_ (Over (Spec (.of ℂ)))).left) :
    (pointX L t p).left q = curveι L t p.1 := by
  have hmem : pointSection (curveOf X L t) p q ∈ Set.range (pointIdeal p).subschemeι := ⟨_, rfl⟩
  rw [Scheme.IdealSheafData.range_subschemeι] at hmem
  have hq : pointSection (curveOf X L t) p q = p.1 := by
    unfold pointIdeal at hmem
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal] at hmem
    exact hmem
  change curveι L t (pointSection (curveOf X L t) p q) = _
  rw [hq]

/-- A `ℂ`-point of `X` at the image of `p` is `pointX L t p`. -/
theorem eq_pointX (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (q : (𝟙_ (Over (Spec (.of ℂ)))).left)
    (ha : a.left q = curveι L t p.1) : a = pointX L t p :=
  KL.eq_of_apply_eq X a (pointX L t p) q q (ha.trans (pointX_apply L t p q).symm)

end PointImage

section Main

attribute [local instance] KernelsDet.ofRank_one KL.Reduced.isInvertibleModule_mumfordBundle
  isInvertibleModule_pointTwist

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  (hdim : topologicalKrullDim X.left = 2)
  (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
  (hamp : Scheme.Modules.IsAmple X.left L)
  (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)
  (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]

include hdim hamp hNS in
/-- **The two-step extension of a point of a curve `C' = Z(t)` by `𝒪_X`, with its vanishings.**
`E` splices `0 ⟶ 𝒪 ⟶ V ⟶ i_* 𝒪_{C'}(K) ⟶ 0` (`V ≅ L`) with
`0 ⟶ i_* 𝒪_{C'}(K) ⟶ i_* 𝒪_{C'}(K + p) ⟶ k(x₁) ⟶ 0`, the splice being the identity. For every
twist `N` and every invertible `M` of class in `Pic⁰`: `Φ¹(E.S₂.X₂ ⊗ M) = 0`,
`Φ²(E.S₁.X₂ ⊗ M) = 0`, `Φ¹(E.c ⊗ M)` is epi, hence `u_M(w)` is epi for every `w` with `Φ⁰(w)`
epi, and nonzero when `Φ²(M) ≠ 0`. -/
theorem exists_twoStep_point (n : ℕ)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hK : IsCanonicalDivisor (curveOf X L t) K)
    (p : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme) :
    ∃ (E : TwoStep X.left.Modules) (e₁ : E.S₁.X₁ ≅ SheafOfModules.unit X.left.ringCatSheaf)
      (_ : E.S₂.X₃ ≅ pointSheaf X (pointX L t p)),
      ∀ (N : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left N] (M : X.left.Modules)
        [Stacks.Ample.IsInvertibleModule X.left M], cls M ∈ Faltings.picZero ℂ X →
        IsZero ((Phi X (KL.mumfordBundle X L) N 1).obj
          ((tensorRightInvertible X.left M).obj E.S₂.X₂)) ∧
        IsZero ((Phi X (KL.mumfordBundle X L) N 2).obj
          ((tensorRightInvertible X.left M).obj E.S₁.X₂)) ∧
        Epi ((Phi X (KL.mumfordBundle X L) N 1).map
          ((tensorRightInvertible X.left M).map E.c)) ∧
        ∀ {κ : X.left.Modules} (w : κ ⟶ (tensorRightInvertible X.left M).obj E.S₂.X₃),
          Epi ((Phi X (KL.mumfordBundle X L) N 0).map w) →
          Epi (sectionU X (KL.mumfordBundle X L) N E e₁ M w) ∧
          (¬ IsZero ((Phi X (KL.mumfordBundle X L) N 2).obj M) →
            sectionU X (KL.mumfordBundle X L) N E e₁ M w ≠ 0) := by
  obtain ⟨V, e, f₂, g₂, w₂, hS₁⟩ := exists_sectionSequence hdim L t hamp n hh0 K hK
  have := DualCurveInfinite.isInvertibleModule_lineBundle L t K
  obtain ⟨f, q, w, hS₂⟩ := exists_pointSequence L t p (lineBundle L t K)
  let E : TwoStep X.left.Modules :=
    { S₁ := ShortComplex.mk f₂ g₂ w₂
      S₂ := ShortComplex.mk f q w
      h₁ := hS₁
      h₂ := hS₂
      c := 𝟙 _ }
  refine ⟨E, Iso.refl _, Iso.refl _, fun N _ M _ hM => ?_⟩
  have hdeg : 2 * (genus (curveOf X L t) : ℤ) - 1 ≤
      degC L t (pointTwist L t p (lineBundle L t K)) := by
    rw [degC_pointTwist, (degC_lineBundle L t K).1, hK.1]
    linarith
  have h₂ : IsZero ((Phi X (KL.mumfordBundle X L) N 1).obj
      ((tensorRightInvertible X.left M).obj E.S₂.X₂)) :=
    isZero_thetaFunctor_one_pushforward_tens hdim L hamp hNS N t _ hdeg M hM
  have h₁ : IsZero ((Phi X (KL.mumfordBundle X L) N 2).obj
      ((tensorRightInvertible X.left M).obj E.S₁.X₂)) :=
    isZero_thetaFunctor_two_tens hdim L hamp hNS N e M hM
  have hc : Epi ((Phi X (KL.mumfordBundle X L) N 1).map
      ((tensorRightInvertible X.left M).map E.c)) := by
    change Epi ((Phi X (KL.mumfordBundle X L) N 1).map
      ((tensorRightInvertible X.left M).map (𝟙 _)))
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    infer_instance
  refine ⟨h₂, h₁, hc, fun w hw => ⟨?_, fun hne => ?_⟩⟩
  · exact epi_sectionU X (KL.mumfordBundle X L) N E (Iso.refl _) w h₂ h₁
  · exact sectionU_ne_zero X (KL.mumfordBundle X L) N E (Iso.refl _) w h₂ h₁ hne

end Main

end AbelianPetri.Spectral.Theta
