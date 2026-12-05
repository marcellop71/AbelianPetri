/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.IncidenceRational
import AbelianPetri.KernelsDet
import AbelianPetri.KLDualTop
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.EmbeddedResolution.AmbientCurveResolution
import StacksFrontier.AlgebraicGeometry.Variety.Bertini.VanishingDivisorOneStepReduction

/-!
# Curves of `|L|` with the same points, and translates (plan J, H5)

`X` an abelian variety over `ℂ`, `L` invertible, `t, t' ∈ H⁰(X, L)`, `Z(t)` the zero scheme.
Zero sets are read as sets of closed points of `X.left`.

Proved:
* (b) `exists_scalar_of_closedPoints`: if `Z(t)` is reduced and `Z(t')`, `Z(t)` have the same
  closed points, then `t' = u t` for a `u ∈ ℂ^×`. `t'` is arbitrary (no smoothness, `t' = 0`
  allowed: then `t = 0`). `exists_scalar_of_isSmoothCurveOfGenus` is the same for `Z(t)` a smooth
  curve. No hypothesis on the dimension of `X`, on ampleness or on `NS(X)` is used: an inclusion
  of ideals `I(Z(t')) ⊆ I(Z(t))` already gives `t' = r t` with `r ∈ Γ(X, 𝒪_X) = ℂ`
  (`exists_eq_smul_of_zeroScheme_le`, the one-sided form of `Sard.sameZeroSchemeUnit`), so the
  multiplicity argument of the plan (`div t' = k C`, `k = 1`) is not needed.
* (a) `mem_klSubgroup_of_translate`: `X` a surface, `Z(t)` and `Z(t')` smooth curves; if the
  closed points of `Z(t')` are the images under `(translate X d).left` of the closed points of
  `Z(t)`, then `d ∈ klSubgroup X L`.
  **Direction.** `translate X d` sends the point `g` to `g * d` (`KL.comp_translate`), and
  `klSubgroup X L` is `{d : (translate X d)^* L ≅ L}` (`KL.kernelSet`). The hypothesis is
  `Z(t') = Z(t) + d`, that is `(translate X d)⁻¹ Z(t') = Z(t)`: the section
  `(translate X d)^* t'` of `(translate X d)^* L` and the section `t` of `L` have the same zero
  scheme, so the two bundles are isomorphic. (`IncidenceAction.transAut d` is
  `translate X d⁻¹`; since `klSubgroup` is a subgroup the conclusion is the same for both.)

Not proved here: nothing of the brief is missing. Not attempted: (a) for `t'` not smooth (it
would need the multiplicity argument), and any statement about the scheme structure of a
translate beyond its closed points.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace MonoidalCategory
open scoped CategoryTheory.MonObj

namespace AbelianPetri.Spectral.TranslateUnique

open Stacks.Zeta

/-! ### Zero schemes on a general scheme -/

section General

variable {Y : Scheme.{0}}

/-- A closed set of a Jacobson space is contained in another one if its closed points are. -/
theorem closeds_le_of_closedPoints [JacobsonSpace Y] {S T : Closeds Y}
    (h : ∀ x : Y, IsClosed ({x} : Set Y) → x ∈ S → x ∈ T) : S ≤ T := by
  have h1 := JacobsonSpace.closure_inter_closedPoints_eq_closure
    (S := (S : Set Y)) S.isClosed.isLocallyClosed
  rw [S.isClosed.closure_eq] at h1
  intro x hx
  have hx' : x ∈ closure ((S : Set Y) ∩ closedPoints Y) := by rw [h1]; exact hx
  exact closure_minimal (fun y hy => h y hy.2 hy.1) T.isClosed hx'

/-- An ideal sheaf vanishing on the support of a reduced closed subscheme lies in its ideal. -/
theorem le_of_support_le (I J : Y.IdealSheafData) [IsReduced J.subscheme]
    (h : J.support ≤ I.support) : I ≤ J := by
  rw [← radical_eq_of_isReduced J, ← Scheme.IdealSheafData.vanishingIdeal_support]
  exact Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.1 h

variable (M : Y.Modules) [Stacks.Ample.IsInvertibleModule Y M]

/-- Local ratio on trivializing affine opens, from an inclusion of ideals. -/
theorem exists_local_ratio {a t : Γ(M, ⊤)}
    (h : Stacks.RegularSectionSequence.zeroScheme Y M a ≤
      Stacks.RegularSectionSequence.zeroScheme Y M t) (y : Y) :
    ∃ V : Y.affineOpens, y ∈ V.1 ∧ ∃ u : Γ(Y, V.1),
      M.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op a =
        u • M.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op t := by
  have : Stacks.SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property M :=
    inferInstanceAs (Stacks.SheafOfModules.IsInvertible Y.presheaf _ M)
  obtain ⟨V, hyV, -, ⟨e⟩⟩ := exists_affineOpens_linearEquiv_le Y M y ⊤ trivial
  have ha := AlgebraicGeometry.zeroScheme_ideal_of_trivialization Y M a V e _ rfl
  have ht := AlgebraicGeometry.zeroScheme_ideal_of_trivialization Y M t V e _ rfl
  have hle : (AlgebraicGeometry.zeroScheme Y M a).ideal V ≤
      (AlgebraicGeometry.zeroScheme Y M t).ideal V := h V
  rw [ha, ht] at hle
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 (hle (Ideal.subset_span rfl))
  exact ⟨V, hyV, u, e.injective (by rw [map_smul, smul_eq_mul, hu])⟩

/-- **One-sided `Sard.sameZeroSchemeUnit`.** On an integral scheme, if the ideal of `Z(a)` is
contained in the ideal of `Z(t)` then `a = r • t` for a global function `r`. -/
theorem exists_eq_smul_of_zeroScheme_le [IsIntegral Y] {a t : Γ(M, ⊤)}
    (h : Stacks.RegularSectionSequence.zeroScheme Y M a ≤
      Stacks.RegularSectionSequence.zeroScheme Y M t) : ∃ r : Γ(Y, ⊤), a = r • t := by
  classical
  have : Stacks.SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property M :=
    inferInstanceAs (Stacks.SheafOfModules.IsInvertible Y.presheaf _ M)
  choose V hyV u hu using exists_local_ratio M h
  have hcov : (⊤ : Y.Opens) ≤ ⨆ y, (V y).1 := fun y _ => Opens.mem_iSup.2 ⟨y, hyV y⟩
  by_cases ht0 : t = 0
  · refine ⟨1, ?_⟩
    rw [one_smul]
    refine TopCat.Sheaf.eq_of_locally_eq' ⟨M.presheaf, M.isSheaf⟩ (fun y => (V y).1) ⊤
      (fun y => homOfLE le_top) hcov a t fun y => ?_
    change M.presheaf.map (homOfLE le_top).op a = M.presheaf.map (homOfLE le_top).op t
    rw [hu y, ht0, map_zero, smul_zero]
  · have key : ∀ y (W : Y.Opens) (hW : W ≤ (V y).1),
        Y.presheaf.map (homOfLE hW).op (u y) •
            M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op t =
          M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op a := by
      intro y W hW
      rw [← Scheme.Modules.map_map_le_top M t hW, ← Scheme.Modules.map_smul, ← hu y,
        Scheme.Modules.map_map_le_top]
    obtain ⟨r, hr, -⟩ := Y.sheaf.existsUnique_gluing' (fun y => (V y).1) ⊤
      (fun y => homOfLE le_top) hcov u fun i j =>
        eq_of_smul_map_le_top_eq_of_isIntegral M t ht0 _
          ((key i _ inf_le_left).trans (key j _ inf_le_right).symm)
    let r0 : Γ(Y, ⊤) := r
    refine ⟨r0, TopCat.Sheaf.eq_of_locally_eq' ⟨M.presheaf, M.isSheaf⟩ (fun y => (V y).1) ⊤
      (fun y => homOfLE le_top) hcov a (r0 • t) fun y => ?_⟩
    change M.presheaf.map (homOfLE le_top).op a = M.presheaf.map (homOfLE le_top).op (r0 • t)
    rw [Scheme.Modules.map_smul, hu y]
    congr 1
    exact (hr y).symm

/-- A section whose zero scheme is everything is zero (integral scheme). -/
theorem eq_zero_of_zeroScheme_eq_bot [IsIntegral Y] {t : Γ(M, ⊤)}
    (h : Stacks.RegularSectionSequence.zeroScheme Y M t = ⊥) : t = 0 := by
  obtain ⟨r, hr⟩ := exists_eq_smul_of_zeroScheme_le M (a := t) (t := 0) (h.le.trans bot_le)
  rw [hr, smul_zero]

/-- **Reduced zero scheme and fewer closed points ⇒ multiple.** On an integral Jacobson scheme,
if `Z(t)` is reduced and every closed point of `Z(t)` is a point of `Z(a)`, then `a = r • t`. -/
theorem exists_eq_smul_of_closedPoints [IsIntegral Y] [JacobsonSpace Y] {a t : Γ(M, ⊤)}
    [IsReduced (Stacks.RegularSectionSequence.zeroScheme Y M t).subscheme]
    (h : ∀ x : Y, IsClosed ({x} : Set Y) →
      x ∈ (Stacks.RegularSectionSequence.zeroScheme Y M t).support →
      x ∈ (Stacks.RegularSectionSequence.zeroScheme Y M a).support) :
    ∃ r : Γ(Y, ⊤), a = r • t :=
  exists_eq_smul_of_zeroScheme_le M (le_of_support_le _ _ (closeds_le_of_closedPoints h))

end General

/-! ### On the abelian variety -/

section Abelian

variable (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]

/-- `Γ(X, 𝒪_X) = ℂ`: every global function is a scalar. -/
theorem exists_scalars_eq (r : Γ(X.left, ⊤)) : ∃ c : ℂ, scalars X c = r := by
  let : Algebra ℂ Γ(X.left, ⊤) := (scalars X).toAlgebra
  have : IsProper X.hom := inferInstance
  have : Smooth X.hom := smooth_hom X
  have : PreconnectedSpace X.left :=
    ⟨(IrreducibleSpace.isIrreducible_univ X.left).isPreirreducible.isPreconnected⟩
  have h1 : Module.finrank ℂ Γ(X.left, ⊤) = 1 :=
    finrank_globalSections_eq_one_of_section ℂ X.hom η[X].left (InfBN.eta_comp X)
  have : Module.Finite ℂ Γ(X.left, ⊤) := Module.finite_of_finrank_eq_succ h1
  have : Nontrivial Γ(X.left, ⊤) := Module.nontrivial_of_finrank_eq_succ h1
  have h2 := Subalgebra.bot_eq_top_of_finrank_eq_one h1
  have hr : r ∈ (⊥ : Subalgebra ℂ Γ(X.left, ⊤)) := by rw [h2]; trivial
  obtain ⟨c, hc⟩ := Algebra.mem_bot.1 hr
  exact ⟨c, hc⟩

variable (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]

/-- **(b), on a reduced zero scheme.** If `Z(t)` is reduced and `Z(t')` and `Z(t)` have the same
closed points, then `t'` is a nonzero scalar multiple of `t`. -/
theorem exists_scalar_of_closedPoints (t t' : Γ(L, ⊤))
    [IsReduced (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (h : ∀ x : X.left, IsClosed ({x} : Set X.left) →
      (x ∈ (Stacks.RegularSectionSequence.zeroScheme X.left L t').support ↔
        x ∈ (Stacks.RegularSectionSequence.zeroScheme X.left L t).support)) :
    ∃ u : ℂ, u ≠ 0 ∧ t' = scalars X u • t := by
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  have : IsIntegral X.left := inferInstance
  obtain ⟨r, hr⟩ := exists_eq_smul_of_closedPoints L (a := t') (t := t)
    fun x hx hxt => (h x hx).2 hxt
  obtain ⟨c, rfl⟩ := exists_scalars_eq X r
  by_cases hc : c = 0
  · have ht' : t' = 0 := by rw [hr, hc, map_zero, zero_smul]
    have hbot : Stacks.RegularSectionSequence.zeroScheme X.left L t' = ⊥ := by
      rw [ht']
      exact @AlgebraicGeometry.zeroScheme_zero X.left L
        ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).1 ‹_›)
    have hsupp : (Stacks.RegularSectionSequence.zeroScheme X.left L t).support = ⊤ := by
      refine top_le_iff.1 (closeds_le_of_closedPoints fun x hx _ => (h x hx).1 ?_)
      rw [hbot, Scheme.IdealSheafData.support_bot]
      trivial
    have ht : t = 0 :=
      eq_zero_of_zeroScheme_eq_bot L (Scheme.IdealSheafData.support_eq_top_iff.1 hsupp)
    exact ⟨1, one_ne_zero, by rw [ht', ht, smul_zero]⟩
  · exact ⟨c, hc, hr⟩

omit [GrpObj X] [IsAbelianVariety ℂ X] [Stacks.Ample.IsInvertibleModule X.left L] in
variable {X L} in
/-- The zero scheme of a section cutting out a smooth curve is reduced. -/
theorem isReduced_of_smooth (t : Γ(L, ⊤)) [Smooth (curveOf X L t)] :
    IsReduced (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme :=
  Stacks.SectionsVanishingOnSubscheme.isReduced_of_smooth_over_field ℂ (curveOf X L t)

/-- **(b).** If `Z(t)` is a smooth curve and `Z(t')`, for any section `t'` of `L`, has the same
closed points as `Z(t)`, then `t' = u t` with `u ∈ ℂ`, `u ≠ 0`. -/
theorem exists_scalar_of_isSmoothCurveOfGenus {g : ℕ} (t t' : Γ(L, ⊤))
    (ht : IsSmoothCurveOfGenus X L t g)
    (h : ∀ x : X.left, IsClosed ({x} : Set X.left) →
      (x ∈ (Stacks.RegularSectionSequence.zeroScheme X.left L t').support ↔
        x ∈ (Stacks.RegularSectionSequence.zeroScheme X.left L t).support)) :
    ∃ u : ℂ, u ≠ 0 ∧ t' = scalars X u • t := by
  have : Smooth (curveOf X L t) := ht.1.2.1
  have := isReduced_of_smooth t
  exact exists_scalar_of_closedPoints X L t t' h

end Abelian

/-! ### Translates -/

section Translate

open Stacks.AlgebraicGeometry.ReflexiveModules KLVanish DegDiv ExceptionalCurveContraction

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

/-- Two invertible modules with nonzero sections cutting out the same zero scheme have the same
Picard class (both are `𝒪_X(Z)`). -/
theorem cls_eq_of_zeroScheme_eq (M : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left M]
    (a : Γ(M, ⊤)) (t : Γ(L, ⊤)) (ha : a ≠ 0) (ht : t ≠ 0)
    (h : Stacks.RegularSectionSequence.zeroScheme X.left M a =
      Stacks.RegularSectionSequence.zeroScheme X.left L t) : cls M = cls L := by
  have : IsIntegral X.left := inferInstance
  have hD1 : Stacks.Divisors.IsEffectiveCartierDivisor
      (Stacks.RegularSectionSequence.zeroScheme X.left M a) :=
    Koszul.isEffectiveCartierDivisor_zeroScheme M a ha
  have hD2 : Stacks.Divisors.IsEffectiveCartierDivisor
      (Stacks.RegularSectionSequence.zeroScheme X.left L t) :=
    Koszul.isEffectiveCartierDivisor_zeroScheme L t ht
  rw [← KernelsDet.picardClass_zeroScheme M a ha, ← KernelsDet.picardClass_zeroScheme L t ht]
  have key : ∀ (I J : X.left.IdealSheafData) [Stacks.Divisors.IsEffectiveCartierDivisor I]
      [Stacks.Divisors.IsEffectiveCartierDivisor J], I = J →
      Stacks.Divisors.picardClass I = Stacks.Divisors.picardClass J := by
    intro I J _ _ hIJ
    subst hIJ
    rfl
  exact key _ _ h

/-- **(a).** `X` a surface, `Z(t)` and `Z(t')` smooth curves of `|L|`. If the closed points of
`Z(t')` are exactly the images under the translation `translate X d` (`x ↦ x + d`) of the closed
points of `Z(t)`, then `d ∈ K(L)`. -/
theorem mem_klSubgroup_of_translate (hdim : topologicalKrullDim X.left = 2) {g g' : ℕ}
    (t t' : Γ(L, ⊤)) (ht : IsSmoothCurveOfGenus X L t g) (ht' : IsSmoothCurveOfGenus X L t' g')
    (d : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (h : ∀ y : X.left, IsClosed ({y} : Set X.left) →
      (y ∈ (Stacks.RegularSectionSequence.zeroScheme X.left L t').support ↔
        ∃ x : X.left, IsClosed ({x} : Set X.left) ∧
          x ∈ (Stacks.RegularSectionSequence.zeroScheme X.left L t).support ∧
          (translate X d).left x = y)) :
    d ∈ IncidenceAction.klSubgroup X L := by
  have : Smooth (curveOf X L t) := ht.1.2.1
  have : IsCurve ℂ (curveOf X L t) := ht.1.2.2.1
  have : Smooth (curveOf X L t') := ht'.1.2.1
  have hred := isReduced_of_smooth t
  have hred' := isReduced_of_smooth t'
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  have : IsIntegral X.left := inferInstance
  have ht0 : t ≠ 0 := ne_zero_of_curve X hdim L t
  let τ : X.left ⟶ X.left := (translate X d).left
  let I : X.left.IdealSheafData := Stacks.RegularSectionSequence.zeroScheme X.left L t
  let I' : X.left.IdealSheafData := Stacks.RegularSectionSequence.zeroScheme X.left L t'
  have hinj : Function.Injective τ := τ.homeomorph.injective
  have hcl : ∀ x : X.left, IsClosed ({x} : Set X.left) → IsClosed ({τ x} : Set X.left) := by
    intro x hx
    have := τ.homeomorph.isClosedMap _ hx
    rwa [Set.image_singleton] at this
  -- the inverse image of `Z(t')` is reduced
  have hredc : IsReduced (I'.comap τ).subscheme := by
    have : IsReduced (pullback τ I'.subschemeι) :=
      isReduced_of_isOpenImmersion (pullback.snd τ I'.subschemeι)
    exact isReduced_of_isOpenImmersion (I'.comapIso τ).hom
  -- and has the closed points of `Z(t)`
  have hsupp : (I'.comap τ).support = I.support := by
    rw [Scheme.IdealSheafData.support_comap]
    apply le_antisymm <;> apply closeds_le_of_closedPoints
    · intro x hx hxm
      obtain ⟨x', -, hx'm, hxx⟩ := (h (τ x) (hcl x hx)).1 hxm
      rwa [← hinj hxx]
    · intro x hx hxm
      exact (h (τ x) (hcl x hx)).2 ⟨x, hx, hxm, rfl⟩
  have hI : I'.comap τ = I :=
    le_antisymm (le_of_support_le _ _ hsupp.ge) (le_of_support_le _ _ hsupp.le)
  -- the pulled-back section
  let M : X.left.Modules := (Scheme.Modules.pullback τ).obj L
  have hM : Stacks.Ample.IsInvertibleModule X.left M := isInvertible_pullbackObj _ L
  have hL : Stacks.SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L :=
    inferInstanceAs (Stacks.SheafOfModules.IsInvertible X.left.presheaf _ L)
  let a : Γ(M, ⊤) := pullbackGlobalSections τ L t'
  have hZ : Stacks.RegularSectionSequence.zeroScheme X.left M a = I :=
    (Stacks.Divisors.zeroScheme_pullback τ L t').trans hI
  have ha : a ≠ 0 := by
    intro ha0
    apply ht0
    apply eq_zero_of_zeroScheme_eq_bot L
    change I = ⊥
    rw [← hZ, ha0]
    exact @AlgebraicGeometry.zeroScheme_zero X.left M
      ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ M).1 hM)
  obtain ⟨e⟩ := KernelsDet.nonempty_iso_of_cls_eq (cls_eq_of_zeroScheme_eq M a t ha ht0 hZ)
  exact ⟨e⟩

end Translate

end AbelianPetri.Spectral.TranslateUnique
