/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Pareschi.LinLift

/-!
# The cover is the identity once the pushout along `u` splits

`costrSeq` is `0 → X₁ → X₂ → X₃ → 0` and `u · : costrSeq → N ⊗ costrSeq` (`mulU`). If
`u · : X₁ → N ⊗ X₁` extends along `X₁ → X₂` (the pushout of the sequence along `u` splits),
then `u · : X₃ → N ⊗ X₃` lifts through `N ⊗ X₂` at the sheaf level
(`exists_lift_of_split`), so `CoverFor u` holds with `P = X₃`, `b = 𝟙`.

The split is asked on the untwisted sequence `0 → ker r → i^*E^∨ → im r → 0`
(`UntwistedSplit`); twisting by `𝒪_C(K - D)` is coherence (`twist_coh`).

What `A_ε` gives (Pareschi): sections `s̃` of `A_ε` lifting `s` make `ψ : 𝒪_X^h → A_ε` with
`ψ ≫ (A_ε → A) = ev`, so `ψ` sends `E^∨` into `ε A_ε = A`; on `ker r` (classes of `t·g`) it is
`t ψ(g) = -ε s' ψ(g) = -s' ev(g)`, i.e. `-u ·` under `N ⊗ ker r ≅ A`. That map `i^*E^∨ → A`
is the split. `LinearSplitFromLift` names exactly this.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory

noncomputable local instance spModulesMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

noncomputable local instance spModulesSymmetric (X : Scheme.{0}) : SymmetricCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorSymmetric X.sheaf.obj X.ringCatSheaf.property

namespace AbelianPetri
namespace Split

open Stacks.Zeta Costr InfBN Linear LinLift

/-- **A split pushout gives a lift.** For `φ : S₁ ⟶ S₂` with `S₁` short exact and
`ρ : S₁.X₂ ⟶ S₂.X₁` extending `φ.τ₁`, `φ.τ₃` lifts through `S₂.g`. -/
theorem exists_lift_of_split {C : Type*} [Category C] [Abelian C] {S₁ S₂ : ShortComplex C}
    (φ : S₁ ⟶ S₂) (hS₁ : S₁.ShortExact) (ρ : S₁.X₂ ⟶ S₂.X₁) (hρ : S₁.f ≫ ρ = φ.τ₁) :
    ∃ ψ : S₁.X₃ ⟶ S₂.X₂, ψ ≫ S₂.g = φ.τ₃ := by
  have h0 : S₁.f ≫ (φ.τ₂ - ρ ≫ S₂.f) = 0 := by
    rw [Preadditive.comp_sub, ← φ.comm₁₂, ← Category.assoc, hρ, sub_self]
  obtain ⟨ψ, hψ⟩ := CokernelCofork.IsColimit.desc' hS₁.gIsCokernel _ h0
  have hψ' : S₁.g ≫ ψ = φ.τ₂ - ρ ≫ S₂.f := hψ
  refine ⟨ψ, ?_⟩
  have := hS₁.epi_g
  rw [← cancel_epi S₁.g, ← Category.assoc, hψ', Preadditive.sub_comp, Category.assoc,
    S₂.zero, comp_zero, sub_zero, φ.comm₂₃]

/-- **The general form**: `φ.τ₁ ≫ S₂.f` factors as `S₁.f ≫ ρ ≫ κ` with `κ ≫ S₂.g = 0`. -/
theorem exists_lift_of_factor {C : Type*} [Category C] [Abelian C] {S₁ S₂ : ShortComplex C}
    (φ : S₁ ⟶ S₂) (hS₁ : S₁.ShortExact) {T : C} (ρ : S₁.X₂ ⟶ T) (κ : T ⟶ S₂.X₂)
    (hκ : κ ≫ S₂.g = 0) (hρ : S₁.f ≫ ρ ≫ κ = φ.τ₁ ≫ S₂.f) :
    ∃ ψ : S₁.X₃ ⟶ S₂.X₂, ψ ≫ S₂.g = φ.τ₃ := by
  have h0 : S₁.f ≫ (φ.τ₂ - ρ ≫ κ) = 0 := by
    rw [Preadditive.comp_sub, ← φ.comm₁₂, hρ, sub_self]
  obtain ⟨ψ, hψ⟩ := CokernelCofork.IsColimit.desc' hS₁.gIsCokernel _ h0
  have hψ' : S₁.g ≫ ψ = φ.τ₂ - ρ ≫ κ := hψ
  refine ⟨ψ, ?_⟩
  have := hS₁.epi_g
  rw [← cancel_epi S₁.g, ← Category.assoc, hψ', Preadditive.sub_comp, Category.assoc,
    hκ, comp_zero, sub_zero, φ.comm₂₃]

/-- `B ⊗ (N ⊗ X) ≅ N ⊗ (B ⊗ X)`, natural in `X`. -/
theorem swap_naturality {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [BraidedCategory 𝒞]
    {B N X Y : 𝒞} (g : X ⟶ Y) :
    B ◁ (N ◁ g) ≫ (α_ B N Y).inv ≫ (β_ B N).hom ▷ Y ≫ (α_ N B Y).hom =
      ((α_ B N X).inv ≫ (β_ B N).hom ▷ X ≫ (α_ N B X).hom) ≫ N ◁ (B ◁ g) := by
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  simp only [Category.assoc, associator_naturality_right]

theorem twist_coh {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [BraidedCategory 𝒞]
    {B N X : 𝒞} (u : 𝟙_ 𝒞 ⟶ N) :
    B ◁ ((λ_ X).inv ≫ u ▷ X) ≫ (α_ B N X).inv ≫ (β_ B N).hom ▷ X ≫ (α_ N B X).hom =
      (λ_ (B ⊗ X)).inv ≫ u ▷ (B ⊗ X) := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight_assoc, BraidedCategory.braiding_naturality_right, comp_whiskerRight_assoc,
    associator_naturality_left, braiding_tensorUnit_right]
  monoidal

/-- The two twisting steps, in any braided category. -/
theorem twist_kappa {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [BraidedCategory 𝒞]
    {B N T Y Y' : 𝒞} (κ : T ⟶ N ⊗ Y) (q : Y ⟶ Y') :
    (B ◁ κ ≫ (α_ B N Y).inv ≫ (β_ B N).hom ▷ Y ≫ (α_ N B Y).hom) ≫ N ◁ (B ◁ q) =
      B ◁ (κ ≫ N ◁ q) ≫ (α_ B N Y').inv ≫ (β_ B N).hom ▷ Y' ≫ (α_ N B Y').hom := by
  rw [MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  rw [swap_naturality]
  simp only [Category.assoc]

theorem twist_rho {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [BraidedCategory 𝒞]
    {B N T X₁ X₂ : 𝒞} (u : 𝟙_ 𝒞 ⟶ N) (f : X₁ ⟶ X₂) (ρ : X₂ ⟶ T) (κ : T ⟶ N ⊗ X₂)
    (hρ : f ≫ ρ ≫ κ = ((λ_ X₁).inv ≫ u ▷ X₁) ≫ N ◁ f) :
    B ◁ f ≫ B ◁ ρ ≫ (B ◁ κ ≫ (α_ B N X₂).inv ≫ (β_ B N).hom ▷ X₂ ≫ (α_ N B X₂).hom) =
      ((λ_ (B ⊗ X₁)).inv ≫ u ▷ (B ⊗ X₁)) ≫ N ◁ (B ◁ f) := by
  have h1 : B ◁ f ≫ B ◁ ρ ≫ B ◁ κ = B ◁ ((λ_ X₁).inv ≫ u ▷ X₁) ≫ B ◁ (N ◁ f) := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, hρ,
      MonoidalCategory.whiskerLeft_comp]
  rw [reassoc_of% h1, swap_naturality, ← twist_coh (B := B) (X := X₁) u]
  simp only [Category.assoc]

section Curve

variable {X : Over (Spec (.of ℂ))} (L : X.left.Modules) (t : Γ(L, ⊤))
  [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
  (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
  (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
  [AlgebraicGeometry.SheafOfModules.IsInvertible
    (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
    (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property
    (normalBundle L t)]

/-- **The pushout of `0 → ker r → i^*E^∨ → im r → 0` along `u : 𝒪_C → N` splits**:
`u · : ker r → N ⊗ ker r` extends to `i^*E^∨`. -/
def UntwistedSplit (u : H0N L t) : Prop :=
  ∃ ρ₀ : (Scheme.Modules.pullback (curveι L t)).obj (evSeq L t D s).X₁ ⟶
      normalBundle L t ⊗ kernel (restrictIncl L t D s),
    kernel.ι (restrictIncl L t D s) ≫ ρ₀ = (λ_ _).inv ≫ uMap L t u ▷ _

/-- **The split in the form Pareschi's construction gives it**: some `T`, `ρ : i^*E^∨ → T`,
`κ : T → N ⊗ i^*E^∨` killed by `N ⊗ (i^*E^∨ → im r)`, with `ρ ≫ κ = u ·` on `ker r`. (For
`A_ε`: `T = A`, `ρ = -φ^♭`, `κ` the Tor map `A ≅ N ⊗ ker r ↪ N ⊗ i^*E^∨`.) -/
def PushoutSplit (u : H0N L t) : Prop :=
  ∃ (T : (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules)
    (ρ : (Scheme.Modules.pullback (curveι L t)).obj (evSeq L t D s).X₁ ⟶ T)
    (κ : T ⟶ normalBundle L t ⊗ (Scheme.Modules.pullback (curveι L t)).obj (evSeq L t D s).X₁),
    κ ≫ normalBundle L t ◁ Abelian.factorThruImage (restrictIncl L t D s) = 0 ∧
    kernel.ι (restrictIncl L t D s) ≫ ρ ≫ κ =
      ((λ_ _).inv ≫ uMap L t u ▷ _) ≫ normalBundle L t ◁ kernel.ι (restrictIncl L t D s)

theorem pushoutSplit_of_untwistedSplit (u : H0N L t) (h : UntwistedSplit L t D s u) :
    PushoutSplit L t D s u := by
  obtain ⟨ρ₀, hρ₀⟩ := h
  refine ⟨_, ρ₀, normalBundle L t ◁ kernel.ι (restrictIncl L t D s), ?_, ?_⟩
  · rw [← MonoidalCategory.whiskerLeft_comp, kernel_ι_factorThruImage]
    exact (tensorLeft _).map_zero _ _
  · rw [reassoc_of% hρ₀]

/-- **`u ·` on `X₃` lifts through `N ⊗ X₂` at the sheaf level**, given the split. -/
theorem exists_sheafLift_of_pushoutSplit (u : H0N L t) (h : PushoutSplit L t D s u) :
    ∃ ψ : (costrSeq L t D K s).X₃ ⟶ (twistSeq L t D K s).X₂,
      ψ ≫ (twistSeq L t D K s).g = (mulU L t D K s u).τ₃ := by
  obtain ⟨T, ρ, κ, hκ, hρ⟩ := h
  let B := lineBundle L t (K - D)
  let N := normalBundle L t
  let sw : ∀ Y, B ⊗ (N ⊗ Y) ⟶ N ⊗ (B ⊗ Y) := fun Y =>
    (α_ B N Y).inv ≫ (β_ B N).hom ▷ Y ≫ (α_ N B Y).hom
  refine exists_lift_of_factor (mulU L t D K s u) (costrSeq_shortExact L t D K s)
    (B ◁ ρ) (B ◁ κ ≫ sw _) ?_ ?_
  · change (B ◁ κ ≫ sw _) ≫ N ◁ (B ◁ Abelian.factorThruImage (restrictIncl L t D s)) = 0
    have h := twist_kappa
        (𝒞 := (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules)
      (B := B) κ (Abelian.factorThruImage (restrictIncl L t D s))
    refine h.trans ?_
    rw [hκ]
    have : B ◁ (0 : T ⟶ N ⊗ Abelian.image (restrictIncl L t D s)) = 0 :=
      (tensorLeft B).map_zero _ _
    rw [this, zero_comp]
  · exact twist_rho (𝒞 := (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules)
      (uMap L t u) (kernel.ι (restrictIncl L t D s)) ρ κ hρ

theorem exists_sheafLift_of_untwistedSplit (u : H0N L t) (h : UntwistedSplit L t D s u) :
    ∃ ψ : (costrSeq L t D K s).X₃ ⟶ (twistSeq L t D K s).X₂,
      ψ ≫ (twistSeq L t D K s).g = (mulU L t D K s u).τ₃ :=
  exists_sheafLift_of_pushoutSplit L t D K s u (pushoutSplit_of_untwistedSplit L t D s u h)

/-- **`CoverFor u` with `P = X₃`, `b = 𝟙`** from the split. -/
theorem coverFor_of_pushoutSplit (u : H0N L t) (h : PushoutSplit L t D s u) :
    CoverFor L t D K s u := by
  obtain ⟨ψ, hψ⟩ := exists_sheafLift_of_pushoutSplit L t D K s u h
  refine ⟨_, ψ, 𝟙 _, by rw [hψ, Category.id_comp], ?_⟩
  rw [cohomologyOverFieldMap_id]
  exact fun z => ⟨z, rfl⟩

theorem coverFor_of_untwistedSplit (u : H0N L t) (h : UntwistedSplit L t D s u) :
    CoverFor L t D K s u :=
  coverFor_of_pushoutSplit L t D K s u (pushoutSplit_of_untwistedSplit L t D s u h)

end Curve

section Deform

variable {X : Over (Spec (.of ℂ))} [GrpObj X] {L : X.left.Modules}
  [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L]
  [Flat X.hom] [LocallyOfFinitePresentation X.hom] [IsIntegral X.left]
variable (L) (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)]
  [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
  (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
  (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
  [AlgebraicGeometry.SheafOfModules.IsInvertible
    (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
    (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property
    (normalBundle L t)]

/-- **Named: Pareschi's computation, linear case, as a split.** With `A_ε` on `Z = V(t + εs')`
restricting to `A`, its ε-sequence and every section lifting, the pushout of
`0 → ker r → i^*E^∨ → im r → 0` along `s'|_C` splits. (The split is `-φ^♭`, `φ : E^∨ → εA_ε = A`
the restriction to `E^∨` of `ψ : 𝒪^h → A_ε` given by lifted sections; on `ker r` it is
`t ψ(g) = -ε s' ψ(g)`.) -/
def LinearSplitFromLift : Prop :=
  ∀ (ht : t ≠ 0) (s' : Γ(L, ⊤)) (Aε : (linearDeform ht s').Z.Modules),
    Stacks.Ample.IsInvertibleModule (linearDeform ht s').Z Aε →
    Nonempty ((Scheme.Modules.pullback (linearDeform ht s').j).obj Aε ≅ lineBundle L t D) →
    ∀ S : ShortComplex (linearDeform ht s').Z.Modules, S.ShortExact → Nonempty (S.X₂ ≅ Aε) →
    Nonempty (S.X₃ ≅ (Scheme.Modules.pushforward (linearDeform ht s').j).obj
        ((Scheme.Modules.pullback (linearDeform ht s').j).obj Aε)) →
    Function.Surjective (cohomologyOverFieldMap ℂ ((linearDeform ht s').ι ≫
        pullback.fst X.hom dualStructure ≫ X.hom) S.g 0).hom →
    PushoutSplit L t D s (normalOfLinear L t s')

omit [GrpObj X] in
theorem linearCoverFromLift_of_split (h : LinearSplitFromLift L t D s) :
    LinearCoverFromLift L t D K s :=
  fun ht s' Aε hA hj S hS e2 e3 hsurj =>
    coverFor_of_pushoutSplit L t D K s _ (h ht s' Aε hA hj S hS e2 e3 hsurj)

/-- **Named: the translation case as a split.** -/
def TranslationSplit (nT : TangentVector X → H0N L t) : Prop :=
  ∀ ξ, ExtendsWithSections (translationDeform L t ξ) D → PushoutSplit L t D s (nT ξ)

omit [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L]
  [Flat X.hom] [LocallyOfFinitePresentation X.hom] [IsIntegral X.left] in
theorem translationCover_of_split (nT : TangentVector X → H0N L t)
    (h : TranslationSplit L t D s nT) : TranslationCover L t D K s nT :=
  fun ξ hext => coverFor_of_pushoutSplit L t D K s _ (h ξ hext)

end Deform

end Split
end AbelianPetri
