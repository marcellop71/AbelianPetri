/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.Theta.SectionsCurve
import AbelianPetri.Spectral.KInv.Divisible
import AbelianPetri.CanonicalExists

/-!
# A second smooth curve of `|L|` with a point off a given one

`X` is an abelian surface over `ℂ`, `L` ample with `h⁰(L) = n ≥ 2` and
`Pic X = ℤ[L] + Pic⁰ X`, and `s` a section of `L` whose zero scheme `C = Z(s)` is a smooth proper
curve (the instance block of `Theta/`). `Theta/SectionsCurve.lean` builds its two-step extension
at a closed point of a curve `Z(t)` of `|L|`; the consumer needs that point off `C`. This file
produces `t` and the point, by translating `C` by a point of `K(L)`.

## What is proved

* `comapAutIso`, `comapAutIso_comp`, `curve_instances_comap`: the inverse image of a closed
  subscheme under an automorphism `τ` of `Y` over `Spec ℂ` is isomorphic to it over `Spec ℂ`, so
  the four instances `IsProper`, `Smooth`, `IsCurve ℂ`, `IsLocallyNoetherian` transport.
* `exists_klSubgroup_comap_ne`: for `s ≠ 0`, some `a ∈ K(L)` has `t_a⁻¹ Z(s) ≠ Z(s)` (otherwise
  `n ∣ 1` by `KInv.klInvariantDivisible'` with `N = L`, `k' = 1`).
* `exists_second_curve_point`: **the main statement.** A section `t` of `L` with the four
  instances and a closed point `p` of `Z(t)` with `curveι L t p ∉ C`. Here `t` is `U_a s`
  (`KInv.transOp`, from `t_a^* L ≅ L`), `Z(t) = t_a⁻¹ C`; if every closed point of `Z(t)` were on
  `C`, then `s = c • t` (`Z(t)` is reduced) and `Z(t) = Z(s)`.
* `exists_point_off_curve_twoStep`: the combination the assembly needs: a `ℂ`-point `x` of `X`
  (with `x ≫ X.hom = 𝟙`), an open `U ∋ x` (the complement of `C`) on which `i_* 𝒪_C(D')` vanishes
  for every `D'` (in particular `pushedLineBundle L s (K - D)`), and the two-step extension of
  `exists_twoStep_point` (for `Z(t)`, a canonical divisor of `Z(t)`, and `p`) with quotient the
  skyscraper at `x`, with its vanishings.

## What is NOT proved

* The genus of `Z(t)` (`IsSmoothCurveOfGenus X L t (n + 1)`) is not stated: it is not needed by
  `exists_twoStep_point`.
* `Z(t)` is a translate of `C`, not a general member of `|L|`: no Bertini statement is used.
* Nothing relates the canonical divisor of `Z(t)` to the data on `C`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open Stacks.ProjectionFormula (tensorRightInvertible)
open Stacks.Zeta

namespace AbelianPetri.Spectral.Theta

open KLVanish ExceptionalCurveContraction DegDiv

section Transport

variable {Y : Scheme.{0}} (τ : Y ⟶ Y) [IsIso τ] (g : Y ⟶ Spec (.of ℂ)) (hτ : τ ≫ g = g)
  (I : Y.IdealSheafData)

/-- The inverse image of a closed subscheme under an automorphism is isomorphic to it. -/
noncomputable def comapAutIso : (I.comap τ).subscheme ⟶ I.subscheme :=
  (I.comapIso τ).hom ≫ pullback.snd τ I.subschemeι

instance isIso_comapAutIso : IsIso (comapAutIso τ I) := by
  unfold comapAutIso
  infer_instance

omit [IsIso τ] in
include hτ in
/-- `comapAutIso` lies over `Spec ℂ`. -/
theorem comapAutIso_comp : comapAutIso τ I ≫ I.subschemeι ≫ g = (I.comap τ).subschemeι ≫ g := by
  unfold comapAutIso
  rw [Category.assoc, ← Category.assoc (pullback.snd _ _), ← pullback.condition, Category.assoc,
    hτ, ← Category.assoc, Scheme.IdealSheafData.comapIso_hom_fst]

include hτ in
/-- **The four instances of a smooth proper curve transport along an automorphism over
`Spec ℂ`.** -/
theorem curve_instances_comap (J : Y.IdealSheafData) (hJ : J = I.comap τ)
    [IsProper (I.subschemeι ≫ g)] [Smooth (I.subschemeι ≫ g)] [IsCurve ℂ (I.subschemeι ≫ g)]
    [IsLocallyNoetherian I.subscheme] :
    IsProper (J.subschemeι ≫ g) ∧ Smooth (J.subschemeι ≫ g) ∧ IsCurve ℂ (J.subschemeι ≫ g) ∧
      IsLocallyNoetherian J.subscheme := by
  subst hJ
  rw [← comapAutIso_comp τ g hτ I]
  set φ := comapAutIso τ I
  have : IsIntegral I.subscheme := inferInstance
  have : Nonempty (I.comap τ).subscheme := ⟨inv φ (Classical.arbitrary _)⟩
  have : IsIntegral (I.comap τ).subscheme := isIntegral_of_isOpenImmersion φ
  have hP : IsProper (φ ≫ I.subschemeι ≫ g) :=
    (MorphismProperty.cancel_left_of_respectsIso @IsProper φ _).2 inferInstance
  have hS : Smooth (φ ≫ I.subschemeι ≫ g) :=
    (MorphismProperty.cancel_left_of_respectsIso @Smooth φ _).2 inferInstance
  have hV : IsVariety ℂ (I.subschemeι ≫ g) := IsCurve.toIsVariety
  have : LocallyOfFiniteType (φ ≫ I.subschemeι ≫ g) := hP.toLocallyOfFiniteType
  have : IsSeparated (φ ≫ I.subschemeι ≫ g) := hP.toIsSeparated
  have : QuasiCompact (φ ≫ I.subschemeι ≫ g) :=
    (MorphismProperty.cancel_left_of_respectsIso @QuasiCompact φ _).2 hV.toQuasiCompact
  refine ⟨hP, hS, ?_, isLocallyNoetherian_of_isOpenImmersion φ⟩
  have hd : topologicalKrullDim (I.comap τ).subscheme = 1 :=
    (IsHomeomorph.topologicalKrullDim_eq _ φ.homeomorph.isHomeomorph).trans
      (IsCurve.topologicalKrullDim_eq_one (I.subschemeι ≫ g))
  have : IsVariety ℂ (φ ≫ I.subschemeι ≫ g) := {}
  exact { topologicalKrullDim_eq_one := hd }

end Transport

section Second

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  (hdim : topologicalKrullDim X.left = 2)
  (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
  (hamp : Scheme.Modules.IsAmple X.left L)
  (n : ℕ) (hn : 2 ≤ n) (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
  (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)

include hdim hamp hn hh0 hNS in
/-- **A curve of `|L|` is not `K(L)`-invariant**: some `a ∈ K(L)` moves the zero scheme of a
nonzero section of `L` (otherwise `n ∣ 1`). -/
theorem exists_klSubgroup_comap_ne (s : Γ(L, ⊤)) (hs : s ≠ 0) :
    ∃ a ∈ IncidenceAction.klSubgroup X L,
      (Stacks.RegularSectionSequence.zeroScheme X.left L s).comap (translate X a).left ≠
        Stacks.RegularSectionSequence.zeroScheme X.left L s := by
  by_contra h
  push Not at h
  have hd := KInv.klInvariantDivisible' L hdim hamp n hn hh0 hNS L 1
    (by rw [one_smul, sub_self]; exact zero_mem _) s hs h
  have := Int.le_of_dvd one_pos hd
  omega

include hdim hamp hn hh0 hNS in
/-- **A second smooth curve of `|L|` with a closed point off a given one.** For `C = Z(s)` a
smooth proper curve, some translate `Z(t) = t_a⁻¹ C`, `a ∈ K(L)`, is a section of `L` with the
same four instances and a closed point whose image in `X` is not on `C`. -/
theorem exists_second_curve_point (s : Γ(L, ⊤)) [IsProper (curveOf X L s)]
    [Smooth (curveOf X L s)] [IsCurve ℂ (curveOf X L s)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L s).subscheme] :
    ∃ (t : Γ(L, ⊤)) (_ : IsProper (curveOf X L t)) (_ : Smooth (curveOf X L t))
      (_ : IsCurve ℂ (curveOf X L t))
      (_ : IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme)
      (p : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme),
      curveι L t p.1 ∉ Set.range (curveι L s) := by
  have hs0 : s ≠ 0 := ne_zero_of_curve X hdim L s
  obtain ⟨a, ha, hne⟩ := exists_klSubgroup_comap_ne hdim L hamp n hn hh0 hNS s hs0
  obtain ⟨e⟩ := (ha : a ∈ KL.kernelSet X L)
  let t : Γ(L, ⊤) := KInv.transOp a e (show KInv.H0 X L from s)
  have hZ : Stacks.RegularSectionSequence.zeroScheme X.left L t =
      (Stacks.RegularSectionSequence.zeroScheme X.left L s).comap (translate X a).left :=
    KInv.translates_transOp a e s
  have : IsProper ((Stacks.RegularSectionSequence.zeroScheme X.left L s).subschemeι ≫ X.hom) :=
    ‹IsProper (curveOf X L s)›
  have : Smooth ((Stacks.RegularSectionSequence.zeroScheme X.left L s).subschemeι ≫ X.hom) :=
    ‹Smooth (curveOf X L s)›
  have : IsCurve ℂ ((Stacks.RegularSectionSequence.zeroScheme X.left L s).subschemeι ≫ X.hom) :=
    ‹IsCurve ℂ (curveOf X L s)›
  obtain ⟨h1, h2, h3, h4⟩ := curve_instances_comap (translate X a).left X.hom (Over.w _) _ _ hZ
  have h1 : IsProper (curveOf X L t) := h1
  have h2 : Smooth (curveOf X L t) := h2
  have h3 : IsCurve ℂ (curveOf X L t) := h3
  refine ⟨t, h1, h2, h3, h4, ?_⟩
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  have : IsIntegral X.left := inferInstance
  have := TranslateUnique.isReduced_of_smooth t
  have hx : ∃ x : X.left, IsClosed ({x} : Set X.left) ∧
      x ∈ (Stacks.RegularSectionSequence.zeroScheme X.left L t).support ∧
      x ∉ (Stacks.RegularSectionSequence.zeroScheme X.left L s).support := by
    by_contra hc
    push Not at hc
    obtain ⟨r, hr⟩ := TranslateUnique.exists_eq_smul_of_closedPoints L (a := s) (t := t) hc
    obtain ⟨c, rfl⟩ := TranslateUnique.exists_scalars_eq X r
    have hc0 : c ≠ 0 := by
      rintro rfl
      apply hs0
      rw [hr, map_zero, zero_smul]
    apply hne
    rw [← hZ, hr, Sard.zeroScheme_unit_smul L ((isUnit_iff_ne_zero.2 hc0).map (scalars X))]
  obtain ⟨x, hxc, hxt, hxs⟩ := hx
  have hxt' : x ∈ Set.range (Stacks.RegularSectionSequence.zeroScheme X.left L t).subschemeι := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    exact hxt
  obtain ⟨y, rfl⟩ := hxt'
  have hyc : IsClosed ({y} : Set (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme) :=
    (Scheme.Hom.isClosedEmbedding _).isClosed_iff_image_isClosed.2 (by rwa [Set.image_singleton])
  refine ⟨⟨y, hyc⟩, ?_⟩
  rw [show Set.range (curveι L s) = _ from Scheme.IdealSheafData.range_subschemeι _]
  exact hxs

include hdim hamp hn hh0 hNS in
/-- **The point off the curve, with its two-step extension.** For `C = Z(s)` a smooth proper
curve of `|L|`: a `ℂ`-point `x` of `X` and an open `U ∋ x` on which every `i_* 𝒪_C(D')` vanishes
(`U` is the complement of `C`), and the two-step extension of `exists_twoStep_point` with quotient
the skyscraper at `x` (`x` a closed point of a second curve `Z(t)`, `exists_second_curve_point`,
with a canonical divisor of `Z(t)`). -/
theorem exists_point_off_curve_twoStep (s : Γ(L, ⊤)) [IsProper (curveOf X L s)]
    [Smooth (curveOf X L s)] [IsCurve ℂ (curveOf X L s)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L s).subscheme] :
    ∃ (x : Spec (.of ℂ) ⟶ X.left) (hx : x ≫ X.hom = 𝟙 _) (U : X.left.Opens),
      Set.range x.base ⊆ U ∧
      (∀ D' : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L s).subscheme →₀ ℤ,
        IsZero ((Scheme.Modules.pullback U.ι).obj (pushedLineBundle L s D'))) ∧
      ∃ (E : TwoStep X.left.Modules) (e₁ : E.S₁.X₁ ≅ SheafOfModules.unit X.left.ringCatSheaf)
        (_ : E.S₂.X₃ ≅ pointSheaf X (Over.homMk x hx : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)),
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
  obtain ⟨t, _, _, _, _, p, hp⟩ := exists_second_curve_point hdim L hamp n hn hh0 hNS s
  obtain ⟨K, hK⟩ := exists_isCanonicalDivisor (curveOf X L t)
  obtain ⟨E, e₁, e₃, hE⟩ := exists_twoStep_point hdim L hamp hNS t n hh0 K hK p
  let a := pointX L t p
  have heq : (Over.homMk a.left (Over.w a) : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) = a := by
    ext
    rfl
  let C := Stacks.RegularSectionSequence.zeroScheme X.left L s
  refine ⟨a.left, Over.w a, ⟨(C.support : Set X.left)ᶜ, C.support.isClosed.isOpen_compl⟩, ?_,
    fun D' => ?_, E, e₁, heq ▸ e₃, hE⟩
  · rintro _ ⟨q, rfl⟩ hq
    apply hp
    rw [show Set.range (curveι L s) = _ from Scheme.IdealSheafData.range_subschemeι _]
    exact (pointX_apply L t p q).symm ▸ hq
  · have := pushedCoherent X L s D'
    have : (pushedLineBundle L s D').IsFiniteType := SheafOfModules.IsCoherent.isFiniteType
    refine KL.isZero_of_supp_eq_empty _ ?_
    rw [Stacks.Modules.supp_pullback]
    refine Set.eq_empty_iff_forall_notMem.2 fun y hy => y.2 ?_
    have h := Stacks.AlgebraicGeometry.HigherRankIrreducibleDevissage.supp_pushforward_subset_range
      (curveι L s) _ hy
    rwa [show Set.range (curveι L s) = _ from Scheme.IdealSheafData.range_subschemeι _] at h

end Second

end AbelianPetri.Spectral.Theta
