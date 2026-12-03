/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.CokernelTwist

/-!
# Translations by `K(L)` on the base locus of `|L|`

`K(L) = {a : t_a^*L ≅ L}` (`kernelSet`). A map `f` with `f^*L ≅ L` maps the base locus to itself
(`mapsTo_commonZeroSet`); translations are injective in the translation vector at a closed point
(`translate_injective_of_isClosed`). So with closed base points, `n²` elements of `K(L)` give
`KLTranslations` (`klTranslations_of`). What is left is the order of `K(L)`: at least `χ(L)²`
(`OrderChiLower`), classically `= χ(L)²` (`OrderChi`, Mumford §16, §23).
-/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace AbelianPetri.KL

universe u v

/-- **An automorphism-like map preserving `L` preserves the base locus.** If `f : X ⟶ X` and
`f^* L ≅ L`, and every section of `L` lies in the linear system, then `f` maps the common
zero set into itself. -/
theorem mapsTo_commonZeroSet (D : Stacks.Bertini.FamilyDivisors.{u, v})
    (hψ : Function.Surjective D.ψ) (f : D.X ⟶ D.X)
    (e : (Scheme.Modules.pullback f).obj D.L ≅ D.L) {x : D.X}
    (hx : x ∈ D.commonZeroSet) : f x ∈ D.commonZeroSet := by
  simp only [Stacks.Bertini.FamilyDivisors.commonZeroSet, Set.mem_iInter] at hx ⊢
  intro w
  obtain ⟨w', hw'⟩ := hψ (e.hom.app ⊤ (pullbackGlobalSections f D.L (D.sectionOf w)))
  have h1 := hx w'
  change x ∈ (Stacks.Divisors.zeroScheme D.X D.L (D.ψ w')).supportSet at h1
  rw [hw'] at h1
  rw [Stacks.Divisors.zeroScheme_congr_iso e, Stacks.Divisors.zeroScheme_pullback] at h1
  change x ∈ (((Stacks.Divisors.zeroScheme D.X D.L (D.sectionOf w)).comap f).support :
    Set D.X) at h1
  rw [Scheme.IdealSheafData.support_comap] at h1
  exact h1

variable (X : Over (Spec (.of ℂ))) [GrpObj X]

/-- Translation by `a` sends the point `g` to `g · a`. -/
theorem comp_translate (g a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    g ≫ translate X a = g * a := by
  rw [translate, MonObj.comp_mul, Category.comp_id, ← Category.assoc,
    Subsingleton.elim (g ≫ toUnit X) (𝟙 _), Category.id_comp]

/-- **Translations by distinct `ℂ`-points move a closed point to distinct points.** -/
theorem translate_injective_of_isClosed [LocallyOfFiniteType X.hom] (x : X.left)
    (hx : IsClosed ({x} : Set X.left)) {a b : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X}
    (h : (translate X a).left x = (translate X b).left x) : a = b := by
  let g : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X :=
    Over.homMk (pointOfClosedPoint X.hom x hx) (pointOfClosedPoint_comp X.hom x hx)
  have hg : ∀ c, (g * c).left (IsLocalRing.closedPoint ℂ) = (translate X c).left x := by
    intro c
    rw [← comp_translate]
    exact congrArg (translate X c).left (pointOfClosedPoint_apply X.hom x hx _)
  have hw : ∀ c : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X, c.left ≫ X.hom = 𝟙 _ := fun c => Over.w c
  have : (g * a).left = (g * b).left :=
    ext_of_apply_closedPoint_eq X.hom (hw _) (hw _) (by rw [hg, hg, h])
  exact mul_left_cancel (Over.OverMorphism.ext this)


/-- **`K(L)`**: the `ℂ`-points `a` of `X` with `t_a^* L ≅ L`. -/
def kernelSet (L : X.left.Modules) : Set (𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :=
  {a | Nonempty ((Scheme.Modules.pullback (translate X a).left).obj L ≅ L)}

/-- **`|K(L)| = χ(L)²`** (Mumford, *Abelian Varieties*, §16 and §23: `K(L) = ker φ_L`,
`deg φ_L = χ(L)²` by Riemann–Roch, `φ_L` separable in characteristic `0`). Open. -/
def OrderChi (L : X.left.Modules) : Prop :=
  Nat.card (kernelSet X L) = (chi X L).natAbs ^ 2

/-- **`|K(L)| ≥ χ(L)²`**, the half of `OrderChi` the counting uses: `χ(L)²` distinct
`ℂ`-points `a` with `t_a^* L ≅ L`. Open. -/
def OrderChiLower (L : X.left.Modules) : Prop :=
  ∃ s : Finset (𝟙_ (Over (Spec (.of ℂ))) ⟶ X), (↑s : Set _) ⊆ kernelSet X L ∧
    (chi X L).natAbs ^ 2 ≤ s.card

theorem orderChiLower_of_orderChi (L : X.left.Modules) (hpos : chi X L ≠ 0)
    (hK : OrderChi X L) : OrderChiLower X L := by
  unfold OrderChi at hK
  have : Finite (kernelSet X L) :=
    Nat.finite_of_card_ne_zero (by rw [hK]; exact pow_ne_zero 2 (Int.natAbs_ne_zero.2 hpos))
  have hfin : (kernelSet X L).Finite := Set.toFinite _
  refine ⟨hfin.toFinset, by simp, ?_⟩
  rw [← hK, Nat.card_eq_card_finite_toFinset hfin]

/-- `n²` distinct `ℂ`-points of `K(L)`, from `OrderChiLower` and `χ(L) = n`. -/
theorem exists_injective_of_orderChiLower (L : X.left.Modules) {n : ℕ}
    (hK : OrderChiLower X L) (hχ : chi X L = n) :
    ∃ f : Fin (n ^ 2) → (𝟙_ (Over (Spec (.of ℂ))) ⟶ X), Function.Injective f ∧
      ∀ i, Nonempty ((Scheme.Modules.pullback (translate X (f i)).left).obj L ≅ L) := by
  obtain ⟨s, hs, hcard⟩ := hK
  rw [hχ, Int.natAbs_natCast] at hcard
  obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq hcard
  let e : t ≃ Fin (n ^ 2) := t.equivFinOfCardEq ht
  exact ⟨fun i => (e.symm i).1, fun i j h => e.symm.injective (Subtype.ext h),
    fun i => hs (hts (e.symm i).2)⟩

variable (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]

/-- **`KLTranslations` from `n²` points of `K(L)` and closed base points.** -/
theorem klTranslations_of [LocallyOfFiniteType X.hom] (n : ℕ)
    (hcl : BasePointsClosed X L)
    (f : Fin (n ^ 2) → (𝟙_ (Over (Spec (.of ℂ))) ⟶ X)) (hf : Function.Injective f)
    (hK : ∀ i, Nonempty ((Scheme.Modules.pullback (translate X (f i)).left).obj L ≅ L)) :
    KLTranslations X L n := by
  intro _
  refine ⟨Fin (n ^ 2), inferInstance, Fintype.card_fin _, fun i => (translate X (f i)).left,
    fun i x hx => ?_, fun i j x hx h => hf ?_⟩
  · exact mapsTo_commonZeroSet (GenericAlg.sectionsFamily X L) Function.surjective_id
      (translate X (f i)).left (hK i).some hx
  · exact translate_injective_of_isClosed X x (hcl x hx) h

end AbelianPetri.KL
