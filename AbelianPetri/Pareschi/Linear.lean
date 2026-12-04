/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Pareschi.R1
import AbelianPetri.Pareschi.Delta

/-!
# The linear clause of `Pareschi18Vanishing` on the thesis's Costruzione

`c` is `costruzioneOf e₁ obs17` on `costrSeq` and `d` is the **canonical** connecting map
`Delta.conn` (an arbitrary exact `d`, as `exists_cohomologyOverField_longExactSequence` gives,
does not carry the clause).

For `u ∈ H⁰(N)` (`N = i^*L`) let `ũ : 𝒪_C → N` be the map with `H⁰`-value `u`, and
`mulU u : costrSeq ⟶ N ⊗ costrSeq` the morphism `λ⁻¹ ≫ ũ ▷ -`. Then for `z ∈ H⁰(X₃)`
(`linearVanishing_of`, `nu_delta_eq_zero_of_lifts`):

`H¹(ũ)(δ z) = H¹(N ⊗ e₁ ≫ ρ)(δ_N(u · z))`  (naturality of `δ`, coherence),

so `u · z ∈ im H⁰(N ⊗ X₂)` forces `ν(u)(δ z) = 0` given `NuCup` (Serre duality is the cup
product: `ν(u)(η)` vanishes when `ũ ∪ η = 0`). Two named statements remain:

* `NuCup L t`: `H¹(ũ)(η) = 0 → ν α u η = 0` (Serre duality natural in its first variable).
* `LiftsFor u`: `u · H⁰(X₃) ⊆ im H⁰(N ⊗ X₂ → N ⊗ X₃)`, asked for `u = s'|_C` whenever `A`
  extends with its sections along `V(t + ε s')` (`LinearLift`): Pareschi's computation.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory

noncomputable local instance linModulesMonoidal (X : Scheme.{0}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

namespace AbelianPetri
namespace Linear

open Stacks.Zeta Costr InfBN Delta

theorem cohomologyOverFieldIso_hom {Y : Scheme.{0}} (f : Y ⟶ Spec (.of ℂ)) {F G : Y.Modules}
    (e : F ≅ G) (n : ℕ) : (cohomologyOverFieldIso ℂ f e n).hom =
        cohomologyOverFieldMap ℂ f e.hom n := by
  unfold cohomologyOverFieldIso cohomologyOverFieldMap
  rfl

section Coherence

variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞]

theorem mulU_comm {N A B : 𝒞} (u : 𝟙_ 𝒞 ⟶ N) (f : A ⟶ B) :
    ((λ_ A).inv ≫ u ▷ A) ≫ N ◁ f = f ≫ (λ_ B).inv ≫ u ▷ B := by
  rw [Category.assoc, ← whisker_exchange, leftUnitor_inv_naturality_assoc]

theorem mulU_unit {N A : 𝒞} (u : 𝟙_ 𝒞 ⟶ N) (e : A ⟶ 𝟙_ 𝒞) :
    ((λ_ A).inv ≫ u ▷ A) ≫ (N ◁ e ≫ (ρ_ N).hom) = e ≫ u := by
  rw [Category.assoc, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc,
    rightUnitor_naturality, unitors_inv_equal, Iso.inv_hom_id_assoc]

end Coherence

section Curve

variable {X : Over (Spec (.of ℂ))} (L : X.left.Modules) (t : Γ(L, ⊤))
  [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
  (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
  (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)

/-- The canonical connecting map `H⁰(costrSeq.X₃) ⟶ H¹(costrSeq.X₁)`. -/
noncomputable abbrev dC :
    cohomologyOverField ℂ (curveOf X L t) (costrSeq L t D K s).X₃ 0 ⟶
      cohomologyOverField ℂ (curveOf X L t) (costrSeq L t D K s).X₁ (0 + 1) :=
  conn ℂ (curveOf X L t) (costrSeq_shortExact L t D K s) 0

theorem exact_dC : Function.Exact (cohomologyOverFieldMap ℂ (curveOf X L t)
    (costrSeq L t D K s).g 0) (dC L t D K s) :=
  exact_conn ℂ _ _ 0

/-- **The Costruzione with the canonical `δ`**: `c.S = costrSeq`, `d = conn`, exact. -/
theorem costruzione_exists_canonical [IsProper X.hom] (hs : IsLMData L t D s)
    (e₁ : (costrSeq L t D K s).X₁ ≅ structureModule _) :
    ∃ (c : Costruzione L t D K s) (d : cohomologyOverField ℂ (curveOf X L t) c.S.X₃ 0 ⟶
        cohomologyOverField ℂ (curveOf X L t) c.S.X₁ 1),
      c.S = costrSeq L t D K s ∧
      Function.Exact (cohomologyOverFieldMap ℂ (curveOf X L t) c.S.g 0) d :=
  ⟨costruzioneOf L t D K s e₁ (R2.nonempty_h0_X₃_equiv_ker_petriMap L t D K s hs).some,
    dC L t D K s, rfl, exact_dC L t D K s⟩

/-- The map `𝒪_C → N` of a section `u ∈ H⁰(N)`. -/
noncomputable def uMap (u : H0N L t) : structureModule _ ⟶ normalBundle L t :=
  letI : Linear ℂ (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules :=
    modulesLinear ℂ (Over.mk (curveOf X L t))
  (CurveDuality.unitHomCohomologyZeroLinearEquiv ℂ (curveOf X L t) (normalBundle L t)).symm u

/-- **Named: Serre duality is the cup product.** `ν(u)(η)` vanishes when `ũ ∪ η = H¹(ũ)(η)`
does (`ν(u)(η) = Tr(α(ũ ∪ η))`; Serre duality natural in its first argument). -/
def NuCup : Prop :=
  ∀ (α : normalBundle L t ≅ omegaC L t) (u : H0N L t)
    (η : cohomologyOverField ℂ (curveOf X L t) (structureModule _) 1),
    cohomologyOverFieldMap ℂ (curveOf X L t) (uMap L t u) 1 η = 0 → nu L t α u η = 0

variable [AlgebraicGeometry.SheafOfModules.IsInvertible
  (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
  (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property
  (normalBundle L t)]

/-- `N ⊗ costrSeq`. -/
noncomputable abbrev twistSeq :
    ShortComplex (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules :=
  (costrSeq L t D K s).map (tensorLeft (normalBundle L t))

theorem twistSeq_shortExact : (twistSeq L t D K s).ShortExact :=
  shortExact_tensorLeft _ (costrSeq_shortExact L t D K s)

/-- Multiplication by `u`: `costrSeq ⟶ N ⊗ costrSeq`, `λ⁻¹ ≫ ũ ▷ -`. -/
noncomputable def mulU (u : H0N L t) : costrSeq L t D K s ⟶ twistSeq L t D K s where
  τ₁ := (λ_ _).inv ≫ uMap L t u ▷ _
  τ₂ := (λ_ _).inv ≫ uMap L t u ▷ _
  τ₃ := (λ_ _).inv ≫ uMap L t u ▷ _
  comm₁₂ := mulU_comm (uMap L t u) (costrSeq L t D K s).f
  comm₂₃ := mulU_comm (uMap L t u) (costrSeq L t D K s).g

/-- **Named: `u · H⁰(X₃)` lifts to `H⁰(N ⊗ X₂)`.** -/
def LiftsFor (u : H0N L t) : Prop :=
  ∀ z : cohomologyOverField ℂ (curveOf X L t) (costrSeq L t D K s).X₃ 0,
    cohomologyOverFieldMap ℂ (curveOf X L t) (mulU L t D K s u).τ₃ 0 z ∈
      LinearMap.range (cohomologyOverFieldMap ℂ (curveOf X L t) (twistSeq L t D K s).g 0).hom

/-- `N ⊗ X₁ ≅ N` through `e₁`. -/
noncomputable def twistX₁Iso (e₁ : (costrSeq L t D K s).X₁ ≅ structureModule _) :
    (twistSeq L t D K s).X₁ ≅ normalBundle L t :=
  whiskerLeftIso (normalBundle L t) e₁ ≪≫ ρ_ _

theorem mulU_τ₁_twistX₁Iso (e₁ : (costrSeq L t D K s).X₁ ≅ structureModule _) (u : H0N L t) :
    (mulU L t D K s u).τ₁ ≫ (twistX₁Iso L t D K s e₁).hom = e₁.hom ≫ uMap L t u :=
  mulU_unit (uMap L t u) e₁.hom

/-- **Naturality of `δ` under multiplication by `u`.** -/
theorem uMap_delta (e₁ : (costrSeq L t D K s).X₁ ≅ structureModule _) (u : H0N L t)
    (z : cohomologyOverField ℂ (curveOf X L t) (costrSeq L t D K s).X₃ 0) :
    cohomologyOverFieldMap ℂ (curveOf X L t) (e₁.hom ≫ uMap L t u) 1 (dC L t D K s z) =
      cohomologyOverFieldMap ℂ (curveOf X L t) (twistX₁Iso L t D K s e₁).hom 1
        (conn ℂ (curveOf X L t) (twistSeq_shortExact L t D K s) 0
          (cohomologyOverFieldMap ℂ (curveOf X L t) (mulU L t D K s u).τ₃ 0 z)) := by
  rw [← mulU_τ₁_twistX₁Iso, cohomologyOverFieldMap_comp,
    conn_naturality_apply ℂ (curveOf X L t) (costrSeq_shortExact L t D K s)
      (twistSeq_shortExact L t D K s) (mulU L t D K s u) 0 z]
  rfl

/-- **`ν(u)(δ z) = 0` when `u · z` lifts**, given `NuCup`. -/
theorem nu_delta_eq_zero_of_lifts (hcup : NuCup L t) (α : normalBundle L t ≅ omegaC L t)
    (e₁ : (costrSeq L t D K s).X₁ ≅ structureModule _) (u : H0N L t)
    (z : cohomologyOverField ℂ (curveOf X L t) (costrSeq L t D K s).X₃ 0)
    (hz : cohomologyOverFieldMap ℂ (curveOf X L t) (mulU L t D K s u).τ₃ 0 z ∈
      LinearMap.range (cohomologyOverFieldMap ℂ (curveOf X L t) (twistSeq L t D K s).g 0).hom) :
    nu L t α u (cohomologyOverFieldMap ℂ (curveOf X L t) e₁.hom 1 (dC L t D K s z)) = 0 := by
  apply hcup
  obtain ⟨y, hy⟩ := hz
  have h0 := (exact_conn ℂ (curveOf X L t) (twistSeq_shortExact L t D K s) 0).apply_apply_eq_zero y
  have h1 := uMap_delta L t D K s e₁ u z
  rw [cohomologyOverFieldMap_comp] at h1
  refine h1.trans ?_
  erw [← hy, h0, map_zero]

/-- `ν(u)(δ w) = 0` on the thesis's Costruzione when `LiftsFor u`. -/
theorem nu_cdelta_eq_zero [IsProper X.hom] (hs : IsLMData L t D s) (hcup : NuCup L t)
    (α : normalBundle L t ≅ omegaC L t) (e₁ : (costrSeq L t D K s).X₁ ≅ structureModule _)
    (u : H0N L t) (hl : LiftsFor L t D K s u) (w) :
    nu L t α u ((costruzioneOf L t D K s e₁
      (R2.nonempty_h0_X₃_equiv_ker_petriMap L t D K s hs).some).delta (dC L t D K s) w) = 0 := by
  unfold Costruzione.delta
  simp only [LinearMap.coe_comp, Function.comp_apply]
  rw [cohomologyOverFieldIso_hom]
  exact nu_delta_eq_zero_of_lifts L t D K s hcup α e₁ _ _ (hl _)

end Curve

section Split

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

/-- **Named: Pareschi's computation, linear case.** If `A = 𝒪_C(D)` extends with its sections
along `V(t + ε s')`, then `s'|_C · H⁰(X₃)` lifts to `H⁰(N ⊗ X₂)`. -/
def LinearLift : Prop :=
  ∀ (ht : t ≠ 0) (s' : Γ(L, ⊤)), ExtendsWithSections (linearDeform ht s') D →
    LiftsFor L t D K s (normalOfLinear L t s')

omit [GrpObj X] in
/-- **The linear clause on the thesis's Costruzione**, from `NuCup` and `LinearLift`. -/
theorem linearVanishing_of [IsProper X.hom] (hs : IsLMData L t D s)
    (e₁ : (costrSeq L t D K s).X₁ ≅ structureModule _) (hcup : NuCup L t)
    (hlift : LinearLift L t D K s) (α : normalBundle L t ≅ omegaC L t) :
    LinearVanishing
      (costruzioneOf L t D K s e₁ (R2.nonempty_h0_X₃_equiv_ker_petriMap L t D K s hs).some)
      (dC L t D K s) α := by
  intro ht s' hext w
  exact nu_cdelta_eq_zero L t D K s hs hcup α e₁ _ (hlift ht s' hext) w

/-- **Named: Pareschi's computation, translation case**, for a normal map `nT`. -/
def TranslationLift (nT : TangentVector X → H0N L t) : Prop :=
  ∀ ξ, ExtendsWithSections (translationDeform L t ξ) D → LiftsFor L t D K s (nT ξ)

omit [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L] [Flat X.hom]
    [LocallyOfFinitePresentation X.hom] [IsIntegral X.left] in
theorem translationVanishing_of [IsProper X.hom] (hs : IsLMData L t D s)
    (e₁ : (costrSeq L t D K s).X₁ ≅ structureModule _) (hcup : NuCup L t)
    (nT : TangentVector X → H0N L t) (hlift : TranslationLift L t D K s nT)
    (α : normalBundle L t ≅ omegaC L t) :
    TranslationVanishing
      (costruzioneOf L t D K s e₁ (R2.nonempty_h0_X₃_equiv_ker_petriMap L t D K s hs).some)
      (dC L t D K s) α nT := by
  intro ξ hext w
  exact nu_cdelta_eq_zero L t D K s hs hcup α e₁ _ (hlift ξ hext) w

end Split

section Compose

variable (X : Over (Spec (.of ℂ))) [GrpObj X] (L : X.left.Modules)
  [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L]
  [Flat X.hom] [LocallyOfFinitePresentation X.hom] [IsIntegral X.left]

/-- The named statements per curve: `NuCup`, `LinearLift`, `TranslationLift` (for `nT`). -/
def LiftsAll (nT : ∀ t : Γ(L, ⊤), TangentVector X → H0N L t) : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    [AlgebraicGeometry.SheafOfModules.IsInvertible
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property
      (normalBundle L t)]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections),
    IsCanonicalDivisor (curveOf X L t) K → IsLMData L t D s →
    NuCup L t ∧ LinearLift L t D K s ∧ TranslationLift L t D K s (nT t)

variable {X L}

set_option maxHeartbeats 1000000 in
-- the elaboration of this proof is long
/-- **`Pareschi18Vanishing` with the thesis's Costruzione and the canonical `δ`**, from
`KerRestrictClass` (Lemma 1.6), `NormalIsCanonical` (`α`) and `LiftsAll` (the two clauses). -/
theorem pareschi18Vanishing_of [IsAbelianVariety ℂ X] [IsProper X.hom]
    [Stacks.Ample.IsInvertibleModule X.left L] (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n₀ : ℕ)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n₀)
    (hkr : KerRestrictClass X L) (hα : InfBN.NormalIsCanonical X L)
    (nT : ∀ t : Γ(L, ⊤), TangentVector X → H0N L t) (hl : LiftsAll X L nT) (n : ℕ) :
    Pareschi18Vanishing X L n nT := by
  intro t _ _ _ _ D K hK _ _ _ s hs
  have : Stacks.SheafOfModules.IsInvertible X.left.presheaf X.left.ringCatSheaf.property L :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ L ‹_›
  have : AlgebraicGeometry.SheafOfModules.IsInvertible
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property
      (normalBundle L t) :=
    (Stacks.ProjectiveBundleQuotients.isInvertible_pullback_obj (curveι L t) L).toAlgebraicGeometry
  obtain ⟨hk, hM, hcl⟩ := hkr t D s hs
  let e₁ := (R1.nonempty_X₁_iso_of_kerClass L t D K s hdim hamp n₀ hh0 hK hk hM hcl).some
  obtain ⟨α⟩ := hα t
  obtain ⟨hcup, hlin, htr⟩ := hl t D K s hK hs
  refine ⟨ne_zero_of_isCurve X L hdim t, costruzioneOf L t D K s e₁
    (R2.nonempty_h0_X₃_equiv_ker_petriMap L t D K s hs).some, dC L t D K s, α,
    exact_dC L t D K s, ?_, ?_⟩
  · exact linearVanishing_of L t D K s hs e₁ hcup hlin α
  · exact translationVanishing_of L t D K s hs e₁ hcup (nT t) htr α

end Compose

end Linear
end AbelianPetri
