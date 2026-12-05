/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.TranslateUnique
import AbelianPetri.Spectral.KInv.Integral

/-!
# A translate of a curve of `|L|` that is again in `|L|` comes from `K(L)` (plan J, H5 fix)

`X` an abelian variety over `ℂ`, `L` invertible, `t, t' ∈ H⁰(X, L)`, `Z(t)` the zero scheme.
Zero sets are read as sets of closed points of `X.left`; `translate X d` is `x ↦ x * d`.
`TranslateUnique.mem_klSubgroup_of_translate` asks that both `Z(t)` and `Z(t')` be smooth curves.
Here the second curve is not assumed smooth.

Proved:
* `mem_klSubgroup_of_translate_of_isReduced`: `t ≠ 0`, `Z(t)` and `Z(t')` reduced; if the closed
  points of `Z(t')` are the images under `translate X d` of the closed points of `Z(t)`, then
  `d ∈ klSubgroup X L`. No hypothesis on `dim X`, ampleness or `NS(X)`.
* `mem_klSubgroup_of_translate_of_ne_zero`: `X` a surface, `L` ample, `Pic X = ℤ [L] + Pic⁰ X`
  (`hdim`, `hamp`, `hNS`), `t ≠ 0`, `t'` ANY section of `L` (zero allowed: the hypothesis then
  fails); same conclusion. Every member of `|L|` is integral (`KInv.isIntegral_zeroScheme`), so
  both zero schemes are reduced.
* `mem_klSubgroup_of_translate_of_smooth`: the same with `Z(t)` a smooth curve of genus `g`
  ("`C + d ∈ |L|` as a set `⇒ d ∈ K(L)`").
* `exists_scalar_of_closedPoints_of_ne_zero`: under `hdim`, `hamp`, `hNS`, `t ≠ 0`: if `Z(t')`
  and `Z(t)` have the same closed points then `t' = u t`, `u ≠ 0`. For `Z(t)` smooth this is
  `TranslateUnique.exists_scalar_of_isSmoothCurveOfGenus`, which needs none of the three
  hypotheses ("`σ c` gives the same curve `⇒ σ c ∝ c`"); it is restated here as
  `exists_scalar_of_smooth` so that the pair used by the count is in one place.

Not proved: that the translate of a smooth curve is smooth (not needed: reducedness of `Z(t')`
is all the argument uses), and the statement for `t'` arbitrary WITHOUT `hamp`, `hNS` (it would
need the multiplicity argument `div t' = k (C + d)`, `k = 1`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace MonoidalCategory
open scoped CategoryTheory.MonObj

namespace AbelianPetri.Spectral.TranslateSmooth

open Stacks.Zeta TranslateUnique
open Stacks.AlgebraicGeometry.ReflexiveModules KLVanish DegDiv ExceptionalCurveContraction

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

/-- **Translates, both zero schemes reduced.** `t ≠ 0`, `Z(t)` and `Z(t')` reduced. If the
closed points of `Z(t')` are exactly the images under `translate X d` (`x ↦ x * d`) of the closed
points of `Z(t)`, then `d ∈ K(L)`. -/
theorem mem_klSubgroup_of_translate_of_isReduced (t t' : Γ(L, ⊤)) (ht0 : t ≠ 0)
    [hred : IsReduced (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    [hred' : IsReduced (Stacks.RegularSectionSequence.zeroScheme X.left L t').subscheme]
    (d : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (h : ∀ y : X.left, IsClosed ({y} : Set X.left) →
      (y ∈ (Stacks.RegularSectionSequence.zeroScheme X.left L t').support ↔
        ∃ x : X.left, IsClosed ({x} : Set X.left) ∧
          x ∈ (Stacks.RegularSectionSequence.zeroScheme X.left L t).support ∧
          (translate X d).left x = y)) :
    d ∈ IncidenceAction.klSubgroup X L := by
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  have : IsIntegral X.left := inferInstance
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

/-- If every closed point of `X` is a translate of a closed point of `Z(t)`, then `t = 0`. -/
theorem eq_zero_of_translate_zero (t : Γ(L, ⊤)) (d : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (h : ∀ y : X.left, IsClosed ({y} : Set X.left) →
      ∃ x : X.left, IsClosed ({x} : Set X.left) ∧
        x ∈ (Stacks.RegularSectionSequence.zeroScheme X.left L t).support ∧
        (translate X d).left x = y) : t = 0 := by
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  have : IsIntegral X.left := inferInstance
  let τ : X.left ⟶ X.left := (translate X d).left
  have hinj : Function.Injective τ := τ.homeomorph.injective
  have hcl : ∀ x : X.left, IsClosed ({x} : Set X.left) → IsClosed ({τ x} : Set X.left) := by
    intro x hx
    have := τ.homeomorph.isClosedMap _ hx
    rwa [Set.image_singleton] at this
  have hsupp : (Stacks.RegularSectionSequence.zeroScheme X.left L t).support = ⊤ := by
    refine top_le_iff.1 (closeds_le_of_closedPoints fun x hx _ => ?_)
    obtain ⟨x', -, hx'm, hxx⟩ := h (τ x) (hcl x hx)
    rwa [← hinj hxx]
  exact eq_zero_of_zeroScheme_eq_bot L (Scheme.IdealSheafData.support_eq_top_iff.1 hsupp)

variable (hdim : topologicalKrullDim X.left = 2) (hamp : Scheme.Modules.IsAmple X.left L)
  (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)

include hdim hamp hNS in
/-- **Translates, `t'` arbitrary.** `X` a surface, `L` ample, `Pic X = ℤ [L] + Pic⁰ X`,
`t ≠ 0` and `t'` any section of `L`. If the closed points of `Z(t')` are exactly the images
under `translate X d` (`x ↦ x * d`) of the closed points of `Z(t)`, then `d ∈ K(L)`. -/
theorem mem_klSubgroup_of_translate_of_ne_zero (t t' : Γ(L, ⊤)) (ht0 : t ≠ 0)
    (d : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (h : ∀ y : X.left, IsClosed ({y} : Set X.left) →
      (y ∈ (Stacks.RegularSectionSequence.zeroScheme X.left L t').support ↔
        ∃ x : X.left, IsClosed ({x} : Set X.left) ∧
          x ∈ (Stacks.RegularSectionSequence.zeroScheme X.left L t).support ∧
          (translate X d).left x = y)) :
    d ∈ IncidenceAction.klSubgroup X L := by
  have ht0' : t' ≠ 0 := by
    rintro rfl
    refine ht0 (eq_zero_of_translate_zero t d fun y hy => (h y hy).1 ?_)
    have hbot : Stacks.RegularSectionSequence.zeroScheme X.left L (0 : Γ(L, ⊤)) = ⊥ :=
      @AlgebraicGeometry.zeroScheme_zero X.left L
        ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).1 ‹_›)
    rw [hbot, Scheme.IdealSheafData.support_bot]
    trivial
  have h1 : IsIntegral (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme :=
    KInv.isIntegral_zeroScheme L hamp hNS hdim t ht0
  have h2 : IsIntegral (Stacks.RegularSectionSequence.zeroScheme X.left L t').subscheme :=
    KInv.isIntegral_zeroScheme L hamp hNS hdim t' ht0'
  exact mem_klSubgroup_of_translate_of_isReduced t t' ht0 d h

include hdim hamp hNS in
/-- **`C + d ∈ |L|` as a set `⇒ d ∈ K(L)`.** `Z(t)` a smooth curve, `t'` any section of `L`
(no smoothness of `Z(t')`): if the closed points of `Z(t')` are the translates by `d` of the
closed points of `Z(t)`, then `d ∈ K(L)`. -/
theorem mem_klSubgroup_of_translate_of_smooth {g : ℕ} (t t' : Γ(L, ⊤))
    (ht : IsSmoothCurveOfGenus X L t g) (d : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (h : ∀ y : X.left, IsClosed ({y} : Set X.left) →
      (y ∈ (Stacks.RegularSectionSequence.zeroScheme X.left L t').support ↔
        ∃ x : X.left, IsClosed ({x} : Set X.left) ∧
          x ∈ (Stacks.RegularSectionSequence.zeroScheme X.left L t).support ∧
          (translate X d).left x = y)) :
    d ∈ IncidenceAction.klSubgroup X L := by
  have : IsCurve ℂ (curveOf X L t) := ht.1.2.2.1
  exact mem_klSubgroup_of_translate_of_ne_zero hdim hamp hNS t t' (ne_zero_of_curve X hdim L t) d h

include hdim hamp hNS in
/-- **Same closed points `⇒` proportional, `t ≠ 0` only.** Under `hamp`, `hNS` the zero scheme
of `t ≠ 0` is integral, so a section `t'` of `L` with the same closed points is `u t`,
`u ≠ 0`. -/
theorem exists_scalar_of_closedPoints_of_ne_zero (t t' : Γ(L, ⊤)) (ht0 : t ≠ 0)
    (h : ∀ x : X.left, IsClosed ({x} : Set X.left) →
      (x ∈ (Stacks.RegularSectionSequence.zeroScheme X.left L t').support ↔
        x ∈ (Stacks.RegularSectionSequence.zeroScheme X.left L t).support)) :
    ∃ u : ℂ, u ≠ 0 ∧ t' = scalars X u • t := by
  have h1 : IsIntegral (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme :=
    KInv.isIntegral_zeroScheme L hamp hNS hdim t ht0
  exact exists_scalar_of_closedPoints X L t t' h

/-- **`σ c` gives the same curve `⇒ σ c ∝ c`**
(`TranslateUnique.exists_scalar_of_isSmoothCurveOfGenus` restated): `Z(t)` a smooth curve,
`t'` any section of `L` with the same closed points; then `t' = u t`, `u ≠ 0`.
No hypothesis on `dim X`, ampleness or `NS(X)`. -/
theorem exists_scalar_of_smooth {g : ℕ} (t t' : Γ(L, ⊤)) (ht : IsSmoothCurveOfGenus X L t g)
    (h : ∀ x : X.left, IsClosed ({x} : Set X.left) →
      (x ∈ (Stacks.RegularSectionSequence.zeroScheme X.left L t').support ↔
        x ∈ (Stacks.RegularSectionSequence.zeroScheme X.left L t).support)) :
    ∃ u : ℂ, u ≠ 0 ∧ t' = scalars X u • t :=
  exists_scalar_of_isSmoothCurveOfGenus X L t t' ht h

end AbelianPetri.Spectral.TranslateSmooth
