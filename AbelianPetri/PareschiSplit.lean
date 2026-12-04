/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.SardBaseChange
import StacksFrontier.AlgebraicGeometry.Descent.EffectiveEpi.QuasicoherentSectionsEqualizer.GlobalSections

/-!
# The restrictions span `H⁰(N_C)` up to codimension 2; Prop. 1.8 split

`restrictionCodim`: the restrictions `s|_C` of `H⁰(X, L)` have codimension `≤ 2` in `H⁰(C, L|_C)`,
from `0 → 𝒪_X → L → i_*(L|_C) → 0` (the cokernel embeds in `H¹(X, 𝒪_X)`) and `h¹(𝒪_X) ≤ 2`
(`hi_unit_one_le_two`). `Pareschi18Explicit` is split into the vanishing clauses for a normal map
`nT` of the translations (`Pareschi18Vanishing`) and the spanning (`TranslationsIndependentFor`),
`pareschi18Explicit_of_split`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Stacks.Zeta

namespace AbelianPetri
namespace InfBN

variable {X : Over (Spec (.of ℂ))} (L : X.left.Modules) (t : Γ(L, ⊤))

/-- `Γ(X, i_* N) = Γ(C, N)`, `ℂ`-linearly. -/
noncomputable def sectionsPushEquiv :
    (restrictScalarsOverBase ℂ X.hom).obj
      ((SheafOfModules.evaluation X.left.ringCatSheaf (op (⊤ : X.left.Opens))).obj
      ((Scheme.Modules.pushforward (curveι L t)).obj (normalBundle L t))) ≃ₗ[ℂ]
    (restrictScalarsOverBase ℂ (curveOf X L t)).obj
      ((SheafOfModules.evaluation _ (op ⊤)).obj (normalBundle L t)) where
  toFun x := x
  invFun x := x
  map_add' _ _ := rfl
  map_smul' c x := by
    simp only [RingHom.id_apply]
    erw [ModuleCat.restrictScalars.smul_def]
    change (show Γ((Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme, ⊤) from
      (curveι L t).app ⊤ (((Scheme.ΓSpecIso (.of ℂ)).inv ≫ X.hom.appLE ⊤ ⊤ (by simp)).hom c)) •
      (show (normalBundle L t).val.obj (op ⊤) from x) =
      (((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (curveOf X L t).appLE ⊤ ⊤ (by simp)).hom c) •
      (show (normalBundle L t).val.obj (op ⊤) from x)
    congr 1
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, curveOf, Scheme.Hom.comp_appLE,
      Scheme.Hom.app_eq_appLE]
    rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- `H⁰(X, i_* N) ≃ H⁰(C, N)`. -/
noncomputable def h0PushEquiv :
    cohomologyOverField ℂ X.hom ((Scheme.Modules.pushforward (curveι L t)).obj (normalBundle L t)) 0
      ≃ₗ[ℂ] H0N L t :=
  ((cohomologyOverFieldZeroLinearIso ℂ X.hom _).toLinearEquiv.trans (sectionsPushEquiv L t)).trans
    (cohomologyOverFieldZeroLinearIso ℂ (curveOf X L t) (normalBundle L t)).toLinearEquiv.symm

theorem restrictionUnit_top (σ : Γ(L, ⊤)) :
    ((restrictScalarsOverBase ℂ X.hom).map ((SheafOfModules.evaluation X.left.ringCatSheaf
      (op ⊤)).map (Stacks.RegularSectionSequence.restrictionUnit
      (Stacks.RegularSectionSequence.zeroScheme X.left L t) L))).hom σ =
      pullbackGlobalSections (curveι L t) L σ := by
  rw [SectionsEqualizer.pullbackGlobalSections_unit]
  rfl

/-- `H⁰` of the restriction `L → i_*(L|_C)` is `normalOfLinear` through `H⁰ ≅ Γ`. -/
theorem h0PushEquiv_restriction (x : cohomologyOverField ℂ X.hom L 0) :
    h0PushEquiv L t (cohomologyOverFieldMap ℂ X.hom (Stacks.RegularSectionSequence.restrictionUnit
      (Stacks.RegularSectionSequence.zeroScheme X.left L t) L) 0 x) =
      normalOfLinear L t ((cohomologyOverFieldZeroLinearIso ℂ X.hom L).hom x) := by
  have h := congrArg (fun φ => φ.hom x) (cohomologyOverFieldZeroLinearIso_naturality ℂ X.hom
    (Stacks.RegularSectionSequence.restrictionUnit
      (Stacks.RegularSectionSequence.zeroScheme X.left L t) L))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  unfold normalOfLinear
  change (cohomologyOverFieldZeroLinearIso ℂ (curveOf X L t) (normalBundle L t)).inv.hom
    (sectionsPushEquiv L t ((cohomologyOverFieldZeroLinearIso ℂ X.hom _).hom.hom
      ((cohomologyOverFieldMap ℂ X.hom (Stacks.RegularSectionSequence.restrictionUnit
        (Stacks.RegularSectionSequence.zeroScheme X.left L t) L) 0).hom x))) = _
  erw [h]
  congr 1
  exact restrictionUnit_top L t _

/-- **`RestrictionCodim`**: the cokernel of `H⁰(X, L) → H⁰(C, L|_C)` embeds in `H¹(X, 𝒪_X)`,
which has dimension `≤ 2`. -/
theorem restrictionCodim {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
    (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L)
    (t : Γ(L, ⊤)) [IsCurve ℂ (curveOf X L t)] : RestrictionCodim L t := by
  obtain ⟨s, rfl⟩ : ∃ s : L.sections, s.eval (op ⊤) = t :=
    ⟨_, Stacks.Divisors.sectionsOfTop_eval_top L t⟩
  have hs := AlgebraicGeometry.isRegularSection_of_eval_top_ne_zero L s
    (ne_zero_of_isCurve X L hdim _)
  have : Mono (L.unitHomEquiv.symm s) := hs
  obtain ⟨hz, hS⟩ := Stacks.Tag0C6KSectionIdeal.shortExact_zeroScheme X.left L s
  obtain ⟨d, -, -, hexd, -⟩ := exists_cohomologyOverField_longExactSequence ℂ X.hom hS
  set E := h0PushEquiv L (s.eval (op ⊤))
  let g0 := cohomologyOverFieldMap ℂ X.hom (Stacks.RegularSectionSequence.restrictionUnit
    (Stacks.RegularSectionSequence.zeroScheme X.left L (s.eval (op ⊤))) L) 0
  set R := LinearMap.range g0.hom
  set W := Submodule.span ℂ (Set.range (normalOfLinear L (s.eval (op ⊤))))
  have hRW : R.map E.toLinearMap ≤ W := by
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    rw [LinearEquiv.coe_coe]
    exact (h0PushEquiv_restriction L _ x).symm ▸ Submodule.subset_span ⟨_, rfl⟩
  have hV := finiteDimensional_cohomologyOverField_of_isProper ℂ X.hom
    ((Scheme.Modules.pushforward (curveι L (s.eval (op ⊤)))).obj
      (normalBundle L (s.eval (op ⊤)))) 0
  have hH : FiniteDimensional ℂ (H0N L (s.eval (op ⊤))) := LinearEquiv.finiteDimensional E
  have h1 := finiteDimensional_cohomologyOverField_of_isProper ℂ X.hom
    (SheafOfModules.unit X.left.ringCatSheaf) 1
  -- `V ⧸ R ≃ range (d 0)`, inside `H¹(𝒪_X)`
  have hker : LinearMap.ker (d 0).hom = R := (hexd 0).linearMap_ker_eq
  have hVR : Module.finrank ℂ (_ ⧸ R) ≤ 2 := by
    rw [← hker, LinearEquiv.finrank_eq (d 0).hom.quotKerEquivRange]
    exact (Submodule.finrank_le _).trans (hi_unit_one_le_two X hdim L hamp)
  -- `H0N ⧸ W` is a quotient of `H0N ⧸ E(R) ≃ V ⧸ R`
  have hsurj : Function.Surjective (Submodule.factor hRW) := by
    intro y
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective W y
    exact ⟨Submodule.mkQ _ z, rfl⟩
  refine ⟨inferInstance, ?_⟩
  have hle := LinearMap.finrank_range_le (Submodule.factor hRW)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hle
  refine hle.trans (le_of_eq_of_le ?_ hVR)
  exact (Submodule.Quotient.equiv R (R.map E.toLinearMap) E rfl).finrank_eq.symm


/-! ### `Pareschi18Explicit` split: vanishing clauses apart from the spanning -/

section Split

variable {X : Over (Spec (.of ℂ))} [GrpObj X] {L : X.left.Modules}
  [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L]
  [Flat X.hom] [LocallyOfFinitePresentation X.hom] [IsIntegral X.left]

variable {t : Γ(L, ⊤)} [IsProper (curveOf X L t)] [Smooth (curveOf X L t)]
  [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
  {D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ}
  {s : _}

/-- **Named: the linear clause** (Pareschi's computation for `V(t + ε s')`): the linear
deformations that carry `𝒪(D)` with its sections kill `ν(s'|_C)(δ w)`. -/
def LinearVanishing (c : Costruzione L t D K s)
    (d : cohomologyOverField ℂ (curveOf X L t) c.S.X₃ 0 ⟶
      cohomologyOverField ℂ (curveOf X L t) c.S.X₁ 1)
    (α : normalBundle L t ≅ omegaC L t) : Prop :=
  ∀ (ht : t ≠ 0) s', ExtendsWithSections (linearDeform ht s') D →
    ∀ w, nu L t α (normalOfLinear L t s') (c.delta d w) = 0

/-- **Named: the translation clause** for a normal map `nT` of the translations. -/
def TranslationVanishing (c : Costruzione L t D K s)
    (d : cohomologyOverField ℂ (curveOf X L t) c.S.X₃ 0 ⟶
      cohomologyOverField ℂ (curveOf X L t) c.S.X₁ 1)
    (α : normalBundle L t ≅ omegaC L t) (nT : TangentVector X → H0N L t) : Prop :=
  ∀ ξ, ExtendsWithSections (translationDeform L t ξ) D →
    ∀ w, nu L t α (nT ξ) (c.delta d w) = 0

end Split

section Split2

variable (X : Over (Spec (.of ℂ))) [GrpObj X] (L : X.left.Modules)
  [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L]
  [Flat X.hom] [LocallyOfFinitePresentation X.hom] [IsIntegral X.left]

/-- **The vanishing half of `Pareschi18Explicit`** for a given normal map `nT` (one per curve):
a `Costruzione` with `δ` and `α : N_C ≅ ω_C` satisfying both vanishing clauses. No spanning. -/
def Pareschi18Vanishing (n : ℕ) (nT : ∀ t : Γ(L, ⊤), TangentVector X → H0N L t) : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ),
    IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
    2 ≤ h0 (curveOf X L t) D → divDeg D < n →
    ∀ s, IsLMData L t D s →
    t ≠ 0 ∧ ∃ (c : Costruzione L t D K s) (d : cohomologyOverField ℂ (curveOf X L t) c.S.X₃ 0 ⟶
        cohomologyOverField ℂ (curveOf X L t) c.S.X₁ 1) (α : normalBundle L t ≅ omegaC L t),
      Function.Exact (cohomologyOverFieldMap ℂ (curveOf X L t) c.S.g 0) d ∧
      LinearVanishing c d α ∧ TranslationVanishing c d α (nT t)

/-- **The spanning half**: on every smooth curve `C_t`, the `nT t ξ` reach a `2`-dimensional
space modulo the restrictions. -/
def TranslationsIndependentFor (nT : ∀ t : Γ(L, ⊤), TangentVector X → H0N L t) : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsCurve ℂ (curveOf X L t)], TranslationsIndependent L t (nT t)

variable {X L}

/-- **Composition**: vanishing + `TranslationsIndependentFor` give `Pareschi18Explicit`;
`NormalSpanning` comes from `restrictionCodim` (proved) and `TranslationsIndependent`. -/
theorem pareschi18Explicit_of_split [IsAbelianVariety ℂ X]
    [Stacks.Ample.IsInvertibleModule X.left L] (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) {n : ℕ}
    (nT : ∀ t : Γ(L, ⊤), TangentVector X → H0N L t) (hv : Pareschi18Vanishing X L n nT)
    (hi : TranslationsIndependentFor X L nT) : Pareschi18Explicit X L n := by
  intro t _ _ _ _ D K hK hD h2 hdeg s hs
  obtain ⟨ht, c, d, α, hex, hlin, htr⟩ := hv t D K hK hD h2 hdeg s hs
  exact ⟨ht, c, d, α, nT t, hex,
    normalSpanning_of L t (nT t) (restrictionCodim hdim L hamp t) (hi t),
    fun s' h => hlin ht s' h, htr⟩

end Split2

end InfBN
end AbelianPetri
