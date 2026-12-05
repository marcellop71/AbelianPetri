/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.AbelianSurface
import AbelianPetri.IncidenceAction
import StacksFrontier.AlgebraicGeometry.AffineDifferentialsIso.Surjective
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FreeSectionsTuples
import StacksFrontier.AlgebraicGeometry.DeRham.LineBundle.LaurentChartDictionary
import Mathlib.RingTheory.Etale.Kaehler

/-!
# Regular 1-forms on an abelian surface, as rational differentials

`X` is an abelian surface over `ℂ` (`X : Over (Spec (.of ℂ))`, `[GrpObj X]`,
`[IsAbelianVariety ℂ X]`, `topologicalKrullDim X.left = 2`), `K = X.left.functionField`.

## Proved here

* `exists_regular_basis`: there is a `K`-basis `ω₁, ω₂` of `Ω[K⁄ℂ]` such that at **every** point
  `x` of `X` the `𝒪_{X,x}`-span of `ω₁, ω₂` is the `𝒪_{X,x}`-span of the `d g`, `g ∈ 𝒪_{X,x}`
  (the image of `Ω[𝒪_{X,x}⁄ℂ]` in `Ω[K⁄ℂ]`): the two forms are regular at `x` and generate the
  regular forms there. This is (a) and (b) of the plan, (b) in a sharp form.
* `exists_basis_mem_range`: the same basis, (b) as membership in the range of
  `KaehlerDifferential.map ℂ ℂ 𝒪_{X,x} K` (`range_map_eq_span` converts the two forms).

The `ℂ`-algebra structures are `functionFieldAlgebra X` on `K`
(`((Scheme.ΓSpecIso (.of ℂ)).inv ≫ X.hom.appTop ≫ X.left.germToFunctionField ⊤).hom.toAlgebra`:
the formula of `IncidenceScheme.ffAlgebra g` with `X.hom` in place of `g ≫ aff1Str`) and
`stalkAlgebra X x` on the stalk (the same with `X.left.presheaf.germ ⊤ x trivial`); the stalk
acts on `K` by Mathlib's `stalkFunctionFieldAlgebra`, and `isScalarTower_stalk` is the tower.

## The construction (`InvariantForms`)

For `f : X ⟶ S` with `X` integral and `S` affine: on an affine open `U`,
`Γ(U, Ω_{X/S}) = Ω[Γ(X, U)⁄Γ(S, ⊤)]` (Stacks 01UT, `isIso_kaehlerToSections`), which maps to
`Ω[K⁄Γ(S, ⊤)]`; this is `ratForm f U`, additive, semilinear along `Γ(X, U) → K`, `d a ↦ d a`,
compatible with restriction to a smaller affine open (`ratForm_res`), and a localisation at the
nonzero elements of `Γ(X, U)` (`isLocalizedModule_ratLin`). A global section `σ` of `Ω_{X/S}` has
therefore one rational form `form f σ` (`form_eq`), regular at every point (`form_mem_span`).
If `Ω_{X/S}` is free on `n` sections these give a `K`-basis of `Ω[K⁄Γ(S, ⊤)]` (`formBasis`) which
generates the regular forms at every point (`D_mem_span_forms`). For the abelian surface,
`Ω_{X/ℂ}` is free (Stacks 047I) of rank `2` (`card_differentials_index`), and
`Γ(Spec ℂ, ⊤) ≅ ℂ` carries `Ω[K⁄Γ(Spec ℂ, ⊤)]` to `Ω[K⁄ℂ]` (`toC`).

## Not proved here

* (c) invariance of `ω₁, ω₂` under the automorphisms of `K` induced by the translations, and
  (d) `ι^* ωᵢ = -ωᵢ` for `ι : x ↦ x⁻¹`; nor the weaker statements for `ω₁ ∧ ω₂`. Nothing in this
  file mentions the group law beyond the freeness of `Ω_{X/ℂ}`.
* What is missing for them: (1) the action of an automorphism `g` of `X` on `Ω[K⁄ℂ]` preserves
  the regular forms (stalk maps against `dominantFunctionFieldMap`); (2) an everywhere regular
  form is a `ℂ`-combination of `ω₁, ω₂` (a rational function lying in every stalk is a global
  section, and `Γ(X, 𝒪_X) = ℂ`), which with (1) gives `ρ : Aut X → GL₂(ℂ)`; (3) `ρ(ι) = -1`:
  the derivative of `ι` at the origin is `-1`
  (`Stacks.Groupoids.zpow_tangentMap_apply_at_identity` with `d = -1`), to be paired with the
  regular forms at the origin; (4) then `ρ(t_a) = 1` follows from `ι t_a ι = t_{a⁻¹}`
  (`IncidenceAction.invAut_mul_transAut`) and the `2`-divisibility of `X(ℂ)`:
  `ρ(t_a)⁻¹ = ρ(ι) ρ(t_a) ρ(ι)⁻¹ = ρ(t_a)`, so `ρ(t_a)² = 1` and `ρ(t_{b²}) = 1`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

open scoped KaehlerDifferential

namespace AbelianPetri.Rigidity

section Structures

variable (X : Over (Spec (.of ℂ)))

/-- **The `ℂ`-algebra structure of the function field** of `X` over `Spec ℂ` (the formula of
`IncidenceScheme.ffAlgebra`, with `X.hom` as the structure morphism). -/
noncomputable abbrev functionFieldAlgebra [IsIntegral X.left] : Algebra ℂ X.left.functionField :=
  ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ X.hom.appTop ≫ X.left.germToFunctionField ⊤).hom.toAlgebra

/-- **The `ℂ`-algebra structure of the stalk** of `X` at `x`. -/
noncomputable abbrev stalkAlgebra (x : X.left) : Algebra ℂ (X.left.presheaf.stalk x) :=
  ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ X.hom.appTop ≫ X.left.presheaf.germ ⊤ x trivial).hom.toAlgebra

/-- `ℂ → 𝒪_{X,x} → K` is a tower. -/
theorem isScalarTower_stalk [IsIntegral X.left] (x : X.left) :
    letI := functionFieldAlgebra X
    letI := stalkAlgebra X x
    IsScalarTower ℂ (X.left.presheaf.stalk x) X.left.functionField := by
  let := functionFieldAlgebra X
  let := stalkAlgebra X x
  refine .of_algebraMap_eq' ?_
  change ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ X.hom.appTop ≫ X.left.germToFunctionField ⊤).hom =
    ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ X.hom.appTop ≫ X.left.presheaf.germ ⊤ x trivial ≫
      X.left.presheaf.stalkSpecializes ((genericPoint_spec X.left).specializes trivial)).hom
  exact congrArg
    (fun k => ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ X.hom.appTop ≫ k).hom)
    (TopCat.Presheaf.germ_stalkSpecializes X.left.presheaf
      (show x ∈ (⊤ : X.left.Opens) from trivial)
      ((genericPoint_spec X.left).specializes trivial)).symm

end Structures

namespace InvariantForms

section Alg
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- Induction on Kähler differentials: `d a`, sums, multiples. -/
theorem kaehler_induction {P : Ω[A⁄R] → Prop} (hD : ∀ a, P (KaehlerDifferential.D R A a))
    (hadd : ∀ x y, P x → P y → P (x + y)) (hsmul : ∀ (a : A) x, P x → P (a • x)) (x : Ω[A⁄R]) :
    P x := by
  have hx : x ∈ Submodule.span A (Set.range (KaehlerDifferential.D R A)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨a, rfl⟩ := hy; exact hD a
  | zero => simpa using hsmul 0 _ (hD 0)
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul a x _ hx => exact hsmul a x hx

/-- If `R → k` and `k → R` are both compatible with the structure maps to `B`, then
`Ω[B⁄R] → Ω[B⁄k]` is bijective. -/
theorem map_bijective {R k B : Type*} [CommRing R] [CommRing k] [CommRing B] [Algebra R k]
    [Algebra k R] [Algebra R B] [Algebra k B] [IsScalarTower R k B] [IsScalarTower k R B] :
    Function.Bijective (KaehlerDifferential.map R k B B) := by
  refine ⟨Function.LeftInverse.injective (g := KaehlerDifferential.map k R B B) fun x => ?_,
    KaehlerDifferential.map_surjective R k B⟩
  induction x using kaehler_induction with
  | hD a => rw [KaehlerDifferential.map_D, KaehlerDifferential.map_D]; rfl
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hsmul a x hx => rw [map_smul, map_smul, hx]

/-- The range of `Ω[A⁄R] → Ω[B⁄S]` is the `A`-span of the `d a`, `a ∈ A`. -/
theorem range_map_eq_span {R S A B : Type*} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R S] [Algebra A B] [Algebra S B] [Algebra R B] [IsScalarTower R A B]
    [IsScalarTower R S B] [SMulCommClass S A B] :
    LinearMap.range (KaehlerDifferential.map R S A B) =
      Submodule.span A (Set.range fun a : A =>
        KaehlerDifferential.D S B (algebraMap A B a)) := by
  rw [LinearMap.range_eq_map, ← KaehlerDifferential.span_range_derivation, Submodule.map_span,
    ← Set.range_comp]
  congr 2
  funext a
  exact KaehlerDifferential.map_D R S A B a

end Alg

section General
variable {X S : Scheme.{0}} [IsIntegral X] (f : X ⟶ S)

/-- The function field of `X` as an algebra over the global functions of the base. -/
noncomputable abbrev baseAlg : Algebra Γ(S, ⊤) X.functionField :=
  (f.appTop ≫ X.germToFunctionField ⊤).hom.toAlgebra

omit [IsIntegral X] in
/-- Every open lies over the whole base. -/
theorem le_pre (U : X.Opens) : U ≤ f ⁻¹ᵁ ⊤ := fun _ _ => trivial


open Stacks.AlgebraicGeometry.AffineDifferentials Stacks.AlgebraicGeometry.AffineDifferentialsIso

variable [IsAffine S]

omit [IsAffine S] in
/-- `Γ(S, ⊤) → Γ(X, U) → K` is a tower. -/
theorem tower (U : X.Opens) [Nonempty U] :
    letI := baseAlg f
    letI := Stacks.Smooth.algebraAppLE f (le_pre f U)
    IsScalarTower Γ(S, ⊤) Γ(X, U) X.functionField := by
  let := baseAlg f
  let := Stacks.Smooth.algebraAppLE f (le_pre f U)
  refine IsScalarTower.of_algebraMap_eq' ?_
  change (f.appTop ≫ X.germToFunctionField ⊤).hom =
    (f.appLE ⊤ U (le_pre f U) ≫ X.germToFunctionField U).hom
  congr 1
  rw [Scheme.Hom.appLE, Category.assoc]
  congr 1
  exact (TopCat.Presheaf.germ_res _ _ _ _).symm

/-- `Ω[Γ(X, U)⁄Γ(S, ⊤)] → Ω[K⁄Γ(S, ⊤)]`. -/
noncomputable def kLin (U : X.Opens) [Nonempty U] :
    letI := baseAlg f
    letI := Stacks.Smooth.algebraAppLE f (le_pre f U)
    Ω[Γ(X, U)⁄Γ(S, ⊤)] →ₗ[Γ(X, U)] Ω[X.functionField⁄Γ(S, ⊤)] :=
  letI := baseAlg f
  letI := Stacks.Smooth.algebraAppLE f (le_pre f U)
  haveI := tower f U
  KaehlerDifferential.map Γ(S, ⊤) Γ(S, ⊤) Γ(X, U) X.functionField

/-- **The rational form of a section of `Ω_{X/S}` over an affine open `U`**: through
`Γ(U, Ω_{X/S}) = Ω[Γ(X, U)⁄Γ(S, ⊤)]` (Stacks 01UT). -/
noncomputable def ratForm (U : X.Opens) [Nonempty U] (hU : IsAffineOpen U)
    (t : Γ(f.relativeDifferentials, U)) :
    letI := baseAlg f
    Ω[X.functionField⁄Γ(S, ⊤)] :=
  haveI := isIso_kaehlerToSections f hU (le_pre f U) (isAffineOpen_top S)
  kLin f U ((inv (kaehlerToSections f ⊤ U (le_pre f U))).hom t)


omit [IsIntegral X] in
/-- On an affine open every section of `Ω_{X/S}` comes from a Kähler differential. -/
theorem kts_surj (U : X.Opens) (hU : IsAffineOpen U) (t : Γ(f.relativeDifferentials, U)) :
    ∃ κ, (kaehlerToSections f ⊤ U (le_pre f U)).hom κ = t := by
  have := isIso_kaehlerToSections f hU (le_pre f U) (isAffineOpen_top S)
  exact ⟨(inv (kaehlerToSections f ⊤ U (le_pre f U))).hom t,
    congrArg (fun k => ModuleCat.Hom.hom k t)
      (IsIso.inv_hom_id (kaehlerToSections f ⊤ U (le_pre f U)))⟩

/-- `ratForm` on the image of a Kähler differential. -/
theorem ratForm_kts (U : X.Opens) [Nonempty U] (hU : IsAffineOpen U)
    (κ : CommRingCat.KaehlerDifferential (f.appLE ⊤ U (le_pre f U))) :
    ratForm f U hU ((kaehlerToSections f ⊤ U (le_pre f U)).hom κ) = kLin f U κ := by
  have := isIso_kaehlerToSections f hU (le_pre f U) (isAffineOpen_top S)
  exact congrArg (kLin f U)
    (congrArg (fun k => ModuleCat.Hom.hom k κ)
      (IsIso.hom_inv_id (kaehlerToSections f ⊤ U (le_pre f U))))

omit [IsIntegral X] in
/-- Induction on the sections of `Ω_{X/S}` over an affine open: `d a`, sums, multiples. -/
theorem sections_induction (U : X.Opens) (hU : IsAffineOpen U)
    {P : Γ(f.relativeDifferentials, U) → Prop}
    (hD : ∀ a : Γ(X, U), P ((Scheme.Hom.universalRelativeDerivation f).d a))
    (hadd : ∀ x y, P x → P y → P (x + y)) (hsmul : ∀ (a : Γ(X, U)) x, P x → P (a • x))
    (t : Γ(f.relativeDifferentials, U)) : P t := by
  obtain ⟨κ, rfl⟩ := kts_surj f U hU t
  let := Stacks.Smooth.algebraAppLE f (le_pre f U)
  refine kaehler_induction (R := Γ(S, ⊤)) (A := Γ(X, U))
    (P := fun κ => P ((kaehlerToSections f ⊤ U (le_pre f U)).hom κ)) ?_ ?_ ?_ κ
  · intro a
    exact (kaehlerToSections_d f ⊤ U (le_pre f U) a) ▸ hD a
  · intro x y hx hy
    exact ((kaehlerToSections f ⊤ U (le_pre f U)).hom.map_add x y).symm ▸ hadd _ _ hx hy
  · intro a x hx
    exact ((kaehlerToSections f ⊤ U (le_pre f U)).hom.map_smul a x).symm ▸ hsmul _ _ hx

/-- `ratForm` sends `d a` to `d a`. -/
theorem ratForm_d (U : X.Opens) [Nonempty U] (hU : IsAffineOpen U) (a : Γ(X, U)) :
    letI := baseAlg f
    ratForm f U hU ((Scheme.Hom.universalRelativeDerivation f).d a) =
      KaehlerDifferential.D Γ(S, ⊤) X.functionField ((X.germToFunctionField U).hom a) := by
  rw [← kaehlerToSections_d f ⊤ U (le_pre f U) a, ratForm_kts]
  let := baseAlg f
  let := Stacks.Smooth.algebraAppLE f (le_pre f U)
  have := tower f U
  exact KaehlerDifferential.map_D Γ(S, ⊤) Γ(S, ⊤) Γ(X, U) X.functionField a

/-- `ratForm` is additive. -/
theorem ratForm_add (U : X.Opens) [Nonempty U] (hU : IsAffineOpen U)
    (s t : Γ(f.relativeDifferentials, U)) :
    ratForm f U hU (s + t) = ratForm f U hU s + ratForm f U hU t := by
  have := isIso_kaehlerToSections f hU (le_pre f U) (isAffineOpen_top S)
  exact (congrArg (kLin f U)
    ((inv (kaehlerToSections f ⊤ U (le_pre f U))).hom.map_add s t)).trans (map_add _ _ _)

/-- `ratForm` is semilinear along `Γ(X, U) → K`. -/
theorem ratForm_smul (U : X.Opens) [Nonempty U] (hU : IsAffineOpen U) (a : Γ(X, U))
    (t : Γ(f.relativeDifferentials, U)) :
    ratForm f U hU (a • t) = (X.germToFunctionField U).hom a • ratForm f U hU t := by
  have := isIso_kaehlerToSections f hU (le_pre f U) (isAffineOpen_top S)
  exact (congrArg (kLin f U)
    ((inv (kaehlerToSections f ⊤ U (le_pre f U))).hom.map_smul a t)).trans (map_smul _ _ _)


/-- `ratForm` is compatible with the restriction to a smaller affine open. -/
theorem ratForm_res {U W : X.Opens} [Nonempty U] [Nonempty W] (hU : IsAffineOpen U)
    (hW : IsAffineOpen W) (h : W ≤ U) (t : Γ(f.relativeDifferentials, U)) :
    ratForm f W hW ((f.relativeDifferentials.val.map (homOfLE h).op).hom t) =
      ratForm f U hU t := by
  induction t using sections_induction f U hU with
  | hD a =>
    have h1 := (Scheme.Hom.universalRelativeDerivation f).d_map (homOfLE h).op a
    refine ((congrArg (ratForm f W hW) h1.symm).trans (ratForm_d f W hW _)).trans
      (Eq.trans ?_ (ratForm_d f U hU a).symm)
    congr 1
    exact TopCat.Presheaf.germ_res_apply _ _ _ _ _
  | hadd x y hx hy =>
    exact (congrArg (ratForm f W hW)
      ((f.relativeDifferentials.val.map (homOfLE h).op).hom.map_add x y)).trans
      ((ratForm_add f W hW _ _).trans
        ((congrArg₂ (· + ·) hx hy).trans (ratForm_add f U hU x y).symm))
  | hsmul a x hx =>
    exact (congrArg (ratForm f W hW)
      (PresheafOfModules.map_smul f.relativeDifferentials.val (homOfLE h).op a x)).trans
      ((ratForm_smul f W hW _ _).trans
        ((congrArg₂ (· • ·) (TopCat.Presheaf.germ_res_apply _ _ _ _ _) hx).trans
          (ratForm_smul f U hU a x).symm))

/-- `ratForm` as a linear map. -/
noncomputable def ratLin (U : X.Opens) [Nonempty U] (hU : IsAffineOpen U) :
    letI := baseAlg f
    Γ(f.relativeDifferentials, U) →ₗ[Γ(X, U)] Ω[X.functionField⁄Γ(S, ⊤)] :=
  letI := baseAlg f
  { toFun := ratForm f U hU
    map_add' := ratForm_add f U hU
    map_smul' := ratForm_smul f U hU }

/-- `Ω[K⁄Γ(S, ⊤)]` is the localisation of `Γ(U, Ω_{X/S})` at the nonzero elements of `Γ(X, U)`. -/
theorem isLocalizedModule_ratLin (U : X.Opens) [Nonempty U] (hU : IsAffineOpen U) :
    letI := baseAlg f
    IsLocalizedModule (nonZeroDivisors Γ(X, U)) (ratLin f U hU) := by
  let := baseAlg f
  let := Stacks.Smooth.algebraAppLE f (le_pre f U)
  have := tower f U
  have := isIso_kaehlerToSections f hU (le_pre f U) (isAffineOpen_top S)
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  have : IsLocalizedModule (nonZeroDivisors Γ(X, U)) (kLin f U) :=
    KaehlerDifferential.isLocalizedModule_map Γ(S, ⊤) Γ(X, U) X.functionField
      (nonZeroDivisors Γ(X, U))
  exact IsLocalizedModule.of_linearEquiv_right (nonZeroDivisors Γ(X, U)) (kLin f U)
    (asIso (kaehlerToSections f ⊤ U (le_pre f U))).toLinearEquiv.symm

section Free

variable {n : ℕ}
  (e : f.relativeDifferentials ≅ SheafOfModules.free (R := X.ringCatSheaf) (ULift.{0} (Fin n)))

/-- The global sections of `Ω_{X/S}` given by a trivialisation. -/
noncomputable def gs (i : Fin n) : f.relativeDifferentials.sections :=
  SheafOfModules.freeHomEquiv _ e.inv (ULift.up i)

/-- The sections of a free `Ω_{X/S}` over `U` are free on the restrictions of the generators. -/
noncomputable def secBasis (U : X.Opens) : Module.Basis (Fin n) Γ(X, U)
    Γ(f.relativeDifferentials, U) :=
  show Module.Basis (Fin n) (X.ringCatSheaf.obj.obj (op U))
    (f.relativeDifferentials.val.obj (op U)) from
  Module.Basis.ofEquivFun
    ((Stacks.SheafOfModules.freeSectionsCoeff (R := X.ringCatSheaf) n (op U)).trans
      ((SheafOfModules.evaluation X.ringCatSheaf (op U)).mapIso e.symm).toLinearEquiv).symm

omit [IsIntegral X] [IsAffine S] in
/-- The basis of the sections over `U` consists of the restrictions of the generators. -/
theorem secBasis_apply (U : X.Opens) (i : Fin n) :
    secBasis f e U i = (gs f e i).val (op U) := by
  classical
  refine (congrFun (Module.Basis.coe_ofEquivFun
    (R := X.ringCatSheaf.obj.obj (op U)) (M := f.relativeDifferentials.val.obj (op U)) _)
    i).trans ?_
  change (e.inv.val.app (op U)).hom
    (Stacks.SheafOfModules.freeSectionsCoeff (R := X.ringCatSheaf) n (op U) (Pi.single i 1)) = _
  rw [Stacks.SheafOfModules.freeSectionsCoeff_apply]
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
    exact congrArg (e.inv.val.app (op U)).hom (one_smul _ _)
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj]
    exact zero_smul _ _
  · simp

end Free

/-- The generic point lies in every nonempty open. -/
theorem generic_mem (U : X.Opens) [Nonempty U] : genericPoint X ∈ U := by
  obtain ⟨⟨y, hy⟩⟩ := ‹Nonempty U›
  exact ((genericPoint_spec X).mem_open_set_iff U.isOpen).2 ⟨y, trivial, hy⟩

/-- The germ at `x` followed by `𝒪_{X,x} → K` is the germ at the generic point. -/
theorem germ_tower {U : X.Opens} [Nonempty U] {x : X} (hxU : x ∈ U) (a : Γ(X, U)) :
    algebraMap (X.presheaf.stalk x) X.functionField ((X.presheaf.germ U x hxU).hom a) =
      (X.germToFunctionField U).hom a :=
  congrArg (fun k : Γ(X, U) ⟶ X.functionField => k.hom a)
    (TopCat.Presheaf.germ_stalkSpecializes X.presheaf hxU
      ((genericPoint_spec X).specializes trivial))

omit [IsIntegral X] in
/-- A nonempty open contains a nonempty affine open. -/
theorem exists_affine_le (V : X.Opens) (hV : (V : Set X).Nonempty) :
    ∃ W : X.Opens, IsAffineOpen W ∧ Nonempty W ∧ W ≤ V := by
  obtain ⟨x, hx⟩ := hV
  obtain ⟨W, hW, hxW, hWV⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hx
  exact ⟨W, hW, ⟨⟨x, hxW⟩⟩, hWV⟩

variable (X) in
/-- A nonempty affine open of `X`, chosen once. -/
noncomputable def chart : X.Opens :=
  (exists_affine_le (X := X) ⊤ ⟨genericPoint X, trivial⟩).choose

/-- The chosen open is affine. -/
theorem chart_affine : IsAffineOpen (chart X) :=
  (exists_affine_le (X := X) ⊤ ⟨genericPoint X, trivial⟩).choose_spec.1

instance nonempty_chart : Nonempty (chart X) :=
  (exists_affine_le (X := X) ⊤ ⟨genericPoint X, trivial⟩).choose_spec.2.1

/-- **The rational form of a global section** of `Ω_{X/S}`. -/
noncomputable def form (σ : f.relativeDifferentials.sections) :
    letI := baseAlg f
    Ω[X.functionField⁄Γ(S, ⊤)] :=
  ratForm f (chart X) chart_affine (σ.val (op (chart X)))

/-- The rational form of a global section, read on a smaller affine open. -/
theorem ratForm_section {U W : X.Opens} [Nonempty U] [Nonempty W] (hU : IsAffineOpen U)
    (hW : IsAffineOpen W) (h : W ≤ U) (σ : f.relativeDifferentials.sections) :
    ratForm f W hW (σ.val (op W)) = ratForm f U hU (σ.val (op U)) :=
  (congrArg (ratForm f W hW) (PresheafOfModules.sections_property σ (homOfLE h).op).symm).trans
    (ratForm_res f hU hW h _)

/-- The rational form of a global section can be read on any nonempty affine open. -/
theorem form_eq (U : X.Opens) [Nonempty U] (hU : IsAffineOpen U)
    (σ : f.relativeDifferentials.sections) :
    ratForm f U hU (σ.val (op U)) = form f σ := by
  have hne : ((U ⊓ chart X : X.Opens) : Set X).Nonempty :=
    ⟨genericPoint X, generic_mem U, generic_mem (chart X)⟩
  obtain ⟨W, hW, hWne, hWle⟩ := exists_affine_le _ hne
  exact (ratForm_section f hU hW (hWle.trans inf_le_left) σ).symm.trans
    (ratForm_section f chart_affine hW (hWle.trans inf_le_right) σ)

/-- **The rational form of a global section is regular at every point** `x`: an
`𝒪_{X,x}`-combination of the `d g`, `g ∈ 𝒪_{X,x}`. -/
theorem form_mem_span (σ : f.relativeDifferentials.sections) (x : X) :
    letI := baseAlg f
    form f σ ∈ Submodule.span (X.presheaf.stalk x)
      (Set.range fun g : X.presheaf.stalk x =>
        KaehlerDifferential.D Γ(S, ⊤) X.functionField (algebraMap _ X.functionField g)) := by
  obtain ⟨U, hU, hxU, -⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show x ∈ (⊤ : X.Opens) from trivial)
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  rw [← form_eq f U hU σ]
  generalize σ.val (op U) = t
  induction t using sections_induction f U hU with
  | hD a =>
    refine (ratForm_d f U hU a).symm ▸ ?_
    exact Submodule.subset_span ⟨(X.presheaf.germ U x hxU).hom a,
      congrArg _ (germ_tower hxU a)⟩
  | hadd s t hs ht => exact (ratForm_add f U hU s t) ▸ Submodule.add_mem _ hs ht
  | hsmul a t ht =>
    refine (ratForm_smul f U hU a t).symm ▸ ?_
    rw [← germ_tower hxU a, algebraMap_smul]
    exact Submodule.smul_mem _ _ ht

section Free

variable {n : ℕ}
  (e : f.relativeDifferentials ≅ SheafOfModules.free (R := X.ringCatSheaf) (ULift.{0} (Fin n)))

/-- **The rational forms of the generators of a free `Ω_{X/S}` are a basis** of
`Ω[K⁄Γ(S, ⊤)]` over the function field. -/
noncomputable def formBasis :
    letI := baseAlg f
    Module.Basis (Fin n) X.functionField Ω[X.functionField⁄Γ(S, ⊤)] :=
  letI := baseAlg f
  haveI := isLocalizedModule_ratLin f (chart X) chart_affine
  haveI := functionField_isFractionRing_of_isAffineOpen X (chart X) chart_affine
  (secBasis f e (chart X)).ofIsLocalizedModule X.functionField
    (nonZeroDivisors Γ(X, chart X)) (ratLin f (chart X) chart_affine)

/-- The basis consists of the rational forms of the generators. -/
theorem formBasis_apply (i : Fin n) : formBasis f e i = form f (gs f e i) := by
  let := baseAlg f
  have := isLocalizedModule_ratLin f (chart X) chart_affine
  have := functionField_isFractionRing_of_isAffineOpen X (chart X) chart_affine
  refine (Module.Basis.ofIsLocalizedModule_apply X.functionField
    (nonZeroDivisors Γ(X, chart X)) (ratLin f (chart X) chart_affine) _ i).trans ?_
  exact congrArg (ratForm f (chart X) chart_affine) (secBasis_apply f e (chart X) i)

/-- The rational forms of the sections over `U` are the `Γ(X, U)`-span of the forms of the
generators. -/
theorem range_ratLin (U : X.Opens) [Nonempty U] (hU : IsAffineOpen U) :
    letI := baseAlg f
    LinearMap.range (ratLin f U hU) =
      Submodule.span Γ(X, U) (Set.range fun i => form f (gs f e i)) := by
  let := baseAlg f
  have := isLocalizedModule_ratLin f U hU
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  rw [← Module.Basis.ofIsLocalizedModule_span X.functionField (nonZeroDivisors Γ(X, U))
    (ratLin f U hU) (secBasis f e U)]
  congr 2
  funext i
  refine (Module.Basis.ofIsLocalizedModule_apply X.functionField
    (nonZeroDivisors Γ(X, U)) (ratLin f U hU) _ i).trans ?_
  exact (congrArg (ratForm f U hU) (secBasis_apply f e U i)).trans (form_eq f U hU _)

omit [IsAffine S] in
/-- A `Γ(X, U)`-combination is an `𝒪_{X,x}`-combination, for `x ∈ U`. -/
theorem span_sections_le {U : X.Opens} [Nonempty U] {x : X} (hxU : x ∈ U)
    (s : letI := baseAlg f; Set Ω[X.functionField⁄Γ(S, ⊤)])
    (y : letI := baseAlg f; Ω[X.functionField⁄Γ(S, ⊤)])
    (hy : letI := baseAlg f; y ∈ Submodule.span Γ(X, U) s) :
    letI := baseAlg f
    y ∈ Submodule.span (X.presheaf.stalk x) s := by
  induction hy using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | smul c y _ hy =>
    rw [← algebraMap_smul X.functionField c y]
    change (X.germToFunctionField U).hom c • y ∈ _
    rw [← germ_tower hxU c, algebraMap_smul]
    exact Submodule.smul_mem _ _ hy

/-- **The generators generate the regular forms at every point**: `d h`, for `h ∈ 𝒪_{X,x}`, is an
`𝒪_{X,x}`-combination of the rational forms of the generators. -/
theorem D_mem_span_forms (x : X) (h : X.presheaf.stalk x) :
    letI := baseAlg f
    KaehlerDifferential.D Γ(S, ⊤) X.functionField (algebraMap _ X.functionField h) ∈
      Submodule.span (X.presheaf.stalk x) (Set.range fun i => form f (gs f e i)) := by
  obtain ⟨V, hxV, a, rfl⟩ := X.presheaf.exists_germ_eq (x := x) h
  obtain ⟨U, hU, hxU, hUV⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hxV
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  rw [← TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE hUV) x hxU a, germ_tower hxU]
  refine (ratForm_d f U hU _) ▸ ?_
  exact span_sections_le f hxU _ _
    ((range_ratLin f e U hU) ▸ LinearMap.mem_range_self (ratLin f U hU) _)

end Free

end General

section Abelian

variable (X : Over (Spec (.of ℂ)))

/-- The structure morphism, with its target spelled `Spec ℂ`. -/
noncomputable abbrev str : X.left ⟶ Spec (.of ℂ) := X.hom

/-- `Ω[K⁄Γ(Spec ℂ, ⊤)] ≃ Ω[K⁄ℂ]`, along `Γ(Spec ℂ, ⊤) ≅ ℂ`. -/
noncomputable def toC [IsIntegral X.left] :
    letI := baseAlg (str X)
    letI := functionFieldAlgebra X
    Ω[X.left.functionField⁄Γ(Spec (.of ℂ), ⊤)] ≃ₗ[X.left.functionField]
      Ω[X.left.functionField⁄ℂ] :=
  letI := baseAlg (str X)
  letI := functionFieldAlgebra X
  letI : Algebra Γ(Spec (.of ℂ), ⊤) ℂ := (Scheme.ΓSpecIso (.of ℂ)).hom.hom.toAlgebra
  letI : Algebra ℂ Γ(Spec (.of ℂ), ⊤) := (Scheme.ΓSpecIso (.of ℂ)).inv.hom.toAlgebra
  haveI : IsScalarTower Γ(Spec (.of ℂ), ⊤) ℂ X.left.functionField :=
    .of_algebraMap_eq' (by
      change (X.hom.appTop ≫ X.left.germToFunctionField ⊤).hom =
        ((Scheme.ΓSpecIso (.of ℂ)).hom ≫ (Scheme.ΓSpecIso (.of ℂ)).inv ≫ X.hom.appTop ≫
          X.left.germToFunctionField ⊤).hom
      rw [Iso.hom_inv_id_assoc])
  haveI : IsScalarTower ℂ Γ(Spec (.of ℂ), ⊤) X.left.functionField := .of_algebraMap_eq' rfl
  LinearEquiv.ofBijective
    (KaehlerDifferential.map Γ(Spec (.of ℂ), ⊤) ℂ X.left.functionField X.left.functionField)
    map_bijective

/-- `toC` sends `d g` to `d g`. -/
theorem toC_D [IsIntegral X.left] (g : X.left.functionField) :
    letI := baseAlg (str X)
    letI := functionFieldAlgebra X
    toC X (KaehlerDifferential.D Γ(Spec (.of ℂ), ⊤) X.left.functionField g) =
      KaehlerDifferential.D ℂ X.left.functionField g := by
  let := baseAlg (str X)
  let := functionFieldAlgebra X
  let : Algebra Γ(Spec (.of ℂ), ⊤) ℂ := (Scheme.ΓSpecIso (.of ℂ)).hom.hom.toAlgebra
  have : IsScalarTower Γ(Spec (.of ℂ), ⊤) ℂ X.left.functionField :=
    .of_algebraMap_eq' (by
      change (X.hom.appTop ≫ X.left.germToFunctionField ⊤).hom =
        ((Scheme.ΓSpecIso (.of ℂ)).hom ≫ (Scheme.ΓSpecIso (.of ℂ)).inv ≫ X.hom.appTop ≫
          X.left.germToFunctionField ⊤).hom
      rw [Iso.hom_inv_id_assoc])
  exact KaehlerDifferential.map_D Γ(Spec (.of ℂ), ⊤) ℂ X.left.functionField
    X.left.functionField g

/-- `toC` carries `𝒪_{X,x}`-spans to `𝒪_{X,x}`-spans. -/
theorem toC_mem_span [IsIntegral X.left] (x : X.left)
    (s : letI := baseAlg (str X); Set Ω[X.left.functionField⁄Γ(Spec (.of ℂ), ⊤)])
    (y : letI := baseAlg (str X); Ω[X.left.functionField⁄Γ(Spec (.of ℂ), ⊤)])
    (hy : letI := baseAlg (str X); y ∈ Submodule.span (X.left.presheaf.stalk x) s) :
    letI := functionFieldAlgebra X
    toC X y ∈ Submodule.span (X.left.presheaf.stalk x) (toC X '' s) := by
  induction hy using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul c y _ hy =>
    rw [← algebraMap_smul X.left.functionField c y, map_smul, algebraMap_smul]
    exact Submodule.smul_mem _ _ hy

end Abelian

end InvariantForms

section Main

open InvariantForms

variable (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]

/-- **Regular 1-forms on an abelian surface.** There is a basis `ω₁, ω₂` of the rational
differentials `Ω[K⁄ℂ]` over the function field which at every point `x` generates, over the local
ring `𝒪_{X,x}`, exactly the regular forms at `x` (the `𝒪_{X,x}`-span of the `d g`, `g ∈ 𝒪_{X,x}`).
In particular `ω₁, ω₂` are regular at every point. -/
theorem exists_regular_basis (hdim : topologicalKrullDim X.left = 2) :
    letI := functionFieldAlgebra X
    ∃ b : Module.Basis (Fin 2) X.left.functionField Ω[X.left.functionField⁄ℂ],
      ∀ x : X.left, Submodule.span (X.left.presheaf.stalk x) (Set.range b) =
        Submodule.span (X.left.presheaf.stalk x)
          (Set.range fun g : X.left.presheaf.stalk x =>
            KaehlerDifferential.D ℂ X.left.functionField
              (algebraMap _ X.left.functionField g)) := by
  obtain ⟨I, ⟨e⟩⟩ := @GroupSchemeDifferentials.exists_free_iso_relativeDifferentials_of_field ℂ _
    X.left X.hom ‹GrpObj X›
  obtain ⟨_, hc⟩ := card_differentials_index X hdim I e
  let e' : (str X).relativeDifferentials ≅
      SheafOfModules.free (R := X.left.ringCatSheaf) (ULift.{0} (Fin 2)) :=
    e ≪≫ Stacks.SheafOfModules.freeIsoOfEquiv
      ((Fintype.equivFinOfCardEq hc).trans Equiv.ulift.symm)
  refine ⟨(formBasis (str X) e').map (toC X), fun x => le_antisymm ?_ ?_⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    rw [Module.Basis.map_apply, formBasis_apply]
    refine Submodule.span_mono ?_ (toC_mem_span X x _ _ (form_mem_span (str X) _ x))
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨g, (toC_D X _).symm⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨g, rfl⟩
    have h := toC_mem_span X x _ _ (D_mem_span_forms (str X) e' x g)
    refine Submodule.span_mono ?_ ((toC_D X (algebraMap _ X.left.functionField g)) ▸ h)
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, by rw [Module.Basis.map_apply, formBasis_apply]⟩

/-- **Regular 1-forms on an abelian surface**, regularity as membership in the image of
`Ω[𝒪_{X,x}⁄ℂ] → Ω[K⁄ℂ]`. -/
theorem exists_basis_mem_range (hdim : topologicalKrullDim X.left = 2) :
    letI := functionFieldAlgebra X
    ∃ b : Module.Basis (Fin 2) X.left.functionField Ω[X.left.functionField⁄ℂ],
      ∀ (i : Fin 2) (x : X.left),
        letI := stalkAlgebra X x
        haveI := isScalarTower_stalk X x
        b i ∈ LinearMap.range (KaehlerDifferential.map ℂ ℂ (X.left.presheaf.stalk x)
          X.left.functionField) := by
  obtain ⟨b, hb⟩ := exists_regular_basis X hdim
  refine ⟨b, fun i x => ?_⟩
  let := functionFieldAlgebra X
  let := stalkAlgebra X x
  have := isScalarTower_stalk X x
  rw [range_map_eq_span, ← hb x]
  exact Submodule.subset_span ⟨i, rfl⟩

end Main

end AbelianPetri.Rigidity
