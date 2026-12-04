/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.MonoEnd
import StacksFrontier.AlgebraicGeometry.Divisors.Reflexive.SpanRestrictInvertible
import StacksFrontier.AlgebraicGeometry.Algebraization.LefschetzSerreFreeStalk
import StacksFrontier.AlgebraicGeometry.Modules.StalkSupport
import StacksFrontier.AlgebraicGeometry.Variety.Curve.CokernelSupportDegree
import StacksFrontier.AlgebraicGeometry.ProperCoherenceWitness.IsoOverOpen

/-!
# Quotients of a line bundle on the curve have zero-dimensional support

`CurveQuotientZeroDim` is **proved** (`curveQuotientZeroDim`): for a nonzero `Q ⊆ i_* A`, with
`A` invertible on the integral curve `C`, the cokernel `i_* A / Q` is supported at finitely many
points.

At the generic point `η` of `C` the stalk of `i_* A` is the stalk `A_η`, a line over the function
field. A nonzero section of `Q` maps to a nonzero section of `A` (`Q ⊆ i_* A`), whose germ at `η`
is nonzero (`A` is torsion free); so the image of `Q_η` is a nonzero subspace of a line, the whole
line, and `η` is outside the support of the cokernel (`genericPoint_notMem_supp_cokernel`). That
support lies on `C` (`i_* A` has no germs off `C`), is closed, and misses `η`: a proper closed
subset of an irreducible curve, of dimension `≤ 0` (`topologicalKrullDim_supp_cokernel_le_zero`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace AbelianPetri

/-- A nonzero morphism of modules has a section with nonzero image. -/
theorem exists_app_ne_zero {Y : Scheme.{0}} {M N : Y.Modules} (f : M ⟶ N) (hf : f ≠ 0) :
    ∃ (U : Y.Opens) (m : M.presheaf.obj (op U)), f.val.app (op U) m ≠ 0 := by
  by_contra h
  push Not at h
  apply hf
  ext U m
  exact h _ m

/-- **The generic point of an integral curve `C ⊆ X` is outside the support of `i_* A / Q`**, for
a nonzero `Q ⊆ i_* A` and `A` invertible on `C`. -/
theorem genericPoint_notMem_supp_cokernel {X C : Scheme.{0}} (i : C ⟶ X) [IsClosedImmersion i]
    [IsIntegral C] [IsLocallyNoetherian C] (A : C.Modules) [Stacks.Ample.IsInvertibleModule C A]
    {Q : X.Modules} (ι : Q ⟶ (Scheme.Modules.pushforward i).obj A) [Mono ι] (hQ : ¬ IsZero Q) :
    i (genericPoint C) ∉ SheafOfModules.supp (cokernel ι) := by
  let := Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule A
  have hι0 : ι ≠ 0 := fun h => hQ (by
    subst h; exact IsZero.of_mono_zero Q ((Scheme.Modules.pushforward i).obj A))
  obtain ⟨U, q, hq⟩ := exists_app_ne_zero ι hι0
  have hU : (i ⁻¹ᵁ U) ≠ ⊥ := fun h => hq (eq_zero_of_eq_bot A h _)
  have hηU : genericPoint C ∈ i ⁻¹ᵁ U :=
    ((genericPoint_spec C).mem_open_set_iff (i ⁻¹ᵁ U).isOpen).mpr
      (by rw [Set.univ_inter, Set.nonempty_iff_ne_empty]
          exact fun h => hU (SetLike.coe_injective h))
  have hiU : i (genericPoint C) ∈ U := hηU
  have hind : Topology.IsInducing i := i.isClosedEmbedding.isInducing
  let N := (Scheme.Modules.pushforward i).obj A
  let comp := Stacks.Chow.stalkPushforwardComparison i A (genericPoint C)
  have hbij := Stacks.Chow.bijective_stalkPushforwardComparison i A (genericPoint C) hind
  let s := (Q.presheaf.germ U _ hiU).hom q
  let a0 := comp (stalkLinearMap Q N ι _ s)
  have ha0 : a0 = (A.presheaf.germ (i ⁻¹ᵁ U) (genericPoint C) hηU).hom (ι.val.app (op U) q) := by
    simp only [a0, s, comp]
    rw [stalkLinearMap_germ]
    exact Stacks.Chow.stalkPushforwardComparison_germ i A (genericPoint C) U hiU _
  have ha0ne : a0 ≠ 0 := by
    rw [ha0]
    intro h0
    exact hq (AlgebraicGeometry.injective_generic_germ_of_isTorsionFree A
      (Stacks.AlgebraicGeometry.ReflexiveModules.isTorsionFree_of_isInvertibleModule A) hηU
      (h0.trans (map_zero _).symm))
  let : Field (C.presheaf.stalk (genericPoint C)) := inferInstanceAs (Field C.functionField)
  have hrank :=
    Stacks.AlgebraicGeometry.ReflexiveModules.finrank_stalk_genericPoint_eq_one_of_isInvertible A
  have hspan := (finrank_eq_one_iff_of_nonzero' _ ha0ne).mp hrank
  rw [← Scheme.Modules.surjective_stalkLinearMap_iff_notMem_supp_cokernel]
  intro y
  obtain ⟨c, hc⟩ := hspan (comp y)
  obtain ⟨r, hr⟩ := i.stalkMap_surjective (genericPoint C) c
  refine ⟨r • s, hbij.1 ?_⟩
  rw [map_smul]
  exact (Stacks.Chow.stalkPushforwardComparison_smul i A (genericPoint C) r _).trans
    (by rw [hr]; exact hc)

/-- **The support of `i_* A / Q` is zero-dimensional** for a nonzero `Q ⊆ i_* A`, `i : C → X` a
closed immersion of an integral Noetherian scheme of dimension `1` and `A` invertible on `C`. -/
theorem topologicalKrullDim_supp_cokernel_le_zero {X C : Scheme.{0}} (i : C ⟶ X)
    [IsClosedImmersion i] [IsIntegral C] [IsLocallyNoetherian C]
    [TopologicalSpace.NoetherianSpace C]
    (hdimC : topologicalKrullDim C ≤ 1) (A : C.Modules) [Stacks.Ample.IsInvertibleModule C A]
    {Q : X.Modules} (ι : Q ⟶ (Scheme.Modules.pushforward i).obj A) [Mono ι] (hQ : ¬ IsZero Q)
    (hcl : IsClosed (SheafOfModules.supp (cokernel ι))) :
    topologicalKrullDim (SheafOfModules.supp (cokernel ι)) ≤ 0 := by
  set S := SheafOfModules.supp (cokernel ι)
  have hη := genericPoint_notMem_supp_cokernel i A ι hQ
  -- `S` lies on the curve: `i_* A` has no germs off it
  have hSi : S ⊆ Set.range i := by
    intro x hx
    by_contra hxi
    obtain ⟨a, ha⟩ := Scheme.Modules.supp_cokernel_subset_supp ι hx
    apply ha
    obtain ⟨V, hV, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq
      ((Scheme.Modules.pushforward i).obj A).presheaf a
    let W : X.Opens := ⟨_, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
    have hxW : x ∈ V ⊓ W := ⟨hV, hxi⟩
    rw [← TopCat.Presheaf.germ_res_apply _ (homOfLE (inf_le_left : V ⊓ W ≤ V)) _ hxW m]
    have h0 : i ⁻¹ᵁ (V ⊓ W) = ⊥ := by
      ext z
      simp only [TopologicalSpace.Opens.map_coe, Set.mem_preimage, SetLike.mem_coe,
        TopologicalSpace.Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
      exact fun hz => hz.2 ⟨z, rfl⟩
    rw [eq_zero_of_eq_bot A h0 (((Scheme.Modules.pushforward i).obj A).presheaf.map
      (homOfLE (inf_le_left : V ⊓ W ≤ V)).op m)]
    exact map_zero (((Scheme.Modules.pushforward i).obj A).presheaf.germ (V ⊓ W) x hxW).hom
  -- `S` is homeomorphic to its preimage `T` on the curve
  let T : Set C := i ⁻¹' S
  have hhom : IsHomeomorph (S.restrictPreimage i) := by
    rw [isHomeomorph_iff_isEmbedding_surjective]
    refine ⟨i.isClosedEmbedding.isEmbedding.restrictPreimage S, fun y => ?_⟩
    obtain ⟨z, hz⟩ := hSi y.2
    exact ⟨⟨z, show i z ∈ S from hz ▸ y.2⟩, Subtype.ext hz⟩
  rw [← IsHomeomorph.topologicalKrullDim_eq _ hhom]
  have hTcl : IsClosed T := hcl.preimage i.base.hom.continuous
  have hnd : IsNowhereDense T := by
    rw [IsNowhereDense, hTcl.closure_eq, interior_eq_empty_iff_dense_compl]
    exact hTcl.isOpen_compl.dense ⟨genericPoint C, hη⟩
  have h1 := le_trans (hnd.topologicalKrullDim_add_one_le hTcl) hdimC
  rcases eq_or_ne (topologicalKrullDim T) ⊥ with hb | hb
  · exact hb.trans_le bot_le
  obtain ⟨n, hn⟩ := WithBot.ne_bot_iff_exists.mp hb
  rw [← hn] at h1 ⊢
  have h2 : n + 1 ≤ 1 := by exact_mod_cast h1
  have hn0 : n < 1 := by
    rcases eq_or_ne n ⊤ with rfl | hne
    · simp at h2
    · exact (ENat.add_one_le_iff hne).mp h2
  exact_mod_cast (Order.lt_one_iff.mp hn0).le

/-- **`CurveQuotientZeroDim` holds.** -/
theorem curveQuotientZeroDim (X : Over (Spec (.of ℂ))) [IsIntegral X.left]
    [IsLocallyNoetherian X.left] (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] : CurveQuotientZeroDim X L := by
  intro t _ _ _ _ D Q ι hι hQc hQnz
  let A := Stacks.Picard.picardRepresentative _ (Stacks.Zeta.divisorClass (curveOf X L t) D)
  have : Stacks.Ample.IsInvertibleModule
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme A.obj := A.property
  have : IsNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme :=
    isNoetherian_of_locallyOfFiniteType (curveOf X L t)
  have hdimC : topologicalKrullDim (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme
      ≤ 1 := (IsCurve.topologicalKrullDim_eq_one (f := curveOf X L t)).le
  have hM := pushedCoherent X L t D
  have hcl := Scheme.Modules.isClosed_supp_cokernel ι
    (@_root_.SheafOfModules.IsCoherent.isFiniteType _ _ _ _ hM)
  exact @topologicalKrullDim_supp_cokernel_le_zero _ _ (curveι L t) _ _ _ _ hdimC A.obj _ _ ι hι
    hQnz hcl

/-- `SurfaceBackground34` without `CurveQuotientZeroDim`. -/
def SurfaceBackground35 (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ) : Prop :=
  Adjunction X L n ∧ DegreeDivisible X L ∧ BogomolovSemistable X L ∧
    LMConstruction X L n ∧ FlatInTrivial X L ∧ ChiStructureZero X ∧
    LMStableE X L n ∧ ElementaryKernel X L n ∧
    ImageOnCurve X L ∧ MukaiKernelHomogeneous X L ∧ CanonicalMap X L ∧ Prop314 X L ∧
    ExtensionStable X L ∧ Prop315 X L ∧ HomCount X L ∧ InfinitesimalCriterion X L n

/-- **The thesis's theorem from the named statements**, with `CurveQuotientZeroDim` proved. -/
theorem mainTheorem_of_35
    (hX : ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
      topologicalKrullDim X.left = 2 →
      ∀ (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L],
      Scheme.Modules.IsAmple X.left L →
      ∀ n : ℕ, 2 ≤ n → Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n →
      (∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) →
      SurfaceBackground35 X L n) :
    MainTheorem :=
  mainTheorem_of_34 fun X _ _ hdim L _ hamp n hn hh0 hNS => by
    obtain ⟨hAdj, hdiv, hBog, hcon, hF, hO, hE, hKer, hImg, hM,
      hcan, h314, hext, h315, hcount, h1⟩ := hX X hdim L hamp n hn hh0 hNS
    have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
    exact ⟨hAdj, hdiv, hBog, hcon, hF, hO, curveQuotientZeroDim X L, hE, hKer, hImg, hM, hcan,
      h314, hext, h315, hcount, h1⟩

end AbelianPetri
