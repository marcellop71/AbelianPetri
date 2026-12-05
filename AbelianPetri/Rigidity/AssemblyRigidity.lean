/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.CountSplit
import AbelianPetri.Rigidity.InvariantForms
import AbelianPetri.Rigidity.DescentForms

/-!
# Rigidity (R) assembled: the named statements and the reduction

Third layer of the assembly of `CountSplit.Rigidity X L n` (the special dual curves are countably
many) for an abelian surface `X` over `ℂ`. Notation: `K` the function field of `X`; for an
integral closed `Z₀ ⊂ X × 𝔸¹`, `γ = genPt X Z₀` is the image in `X` of its generic point and
`stalkToFF X Z₀ : 𝒪_{X,γ} → ℂ(Z₀)` the restriction of functions.

## The named statements

* **(F)** `FormsInvariant X L`: a basis of `Ω[K⁄ℂ]` regular at every point of `X` on which
  `K(L) ⋊ {±1}` (`pmMaps`, `pmFieldMaps`) acts by a common sign.
* **(D)** `FormsDescend X L`: these forms, the local rings and the group are defined over a
  countable field: `Descends (localRing X) (pmFieldMaps X L)`. On paper (F) gives (D) by
  spreading out.
* **(C)** `HasCentres X`: the valuative criterion. Proved in `AssemblyCentre.lean`.
* **(A)** `ActsThroughX X L`: the group of a datum acts through `K(L) ⋊ {±1}`. Proved in
  `AssemblyAction.lean`.
* **(N)** `NotContracted X`: a curve of `X × 𝔸¹` with two different `X`-coordinates is not
  contracted to a point of `X`. Proved in `AssemblyContract.lean`.
* **(Z)** `CountableZeroCurves X`: a nonzero rational function vanishes at countably many
  non-closed points.
* **(E)** `DualCurveDetermined X L n`: the special dual curves with a datum over a given point
  of `X` are countably many.

## What is proved

* `stalkToFF_algebraMap`, `isUnit_of_stalkToFF_ne_zero`, `algebraMap_stalkSpecializes`.
* `exists_countable_genPt` (Corollaries A1, A2 for points): from (D), (C), (A), (N), (Z), the
  points `genPt X Z₀` for `Z₀` with a rational quotient and two different `X`-coordinates lie in
  a countable set: the non-closed zeros of the nonzero elements of the countable field `K₀`
  (`IsDescent.exists_ne_zero_map_eq_zero`).
* `exists_ptIn_ne_of_datum`: a datum for a pencil with infinite dual curve has two different
  `X`-coordinates.
* `rigidity_of`: (D), (C), (A), (N), (Z), (E), (G0) give (R). `rigidity_of_formsInvariant`: the
  same from (F) and (F) ⟹ (D).

## What is not proved

(F), (F) ⟹ (D), (Z), (E). (G0) is `DualCurveInfinite.globalDualCurveInfinite`. See
`AssemblyMain.lean` for the statement with the proved hypotheses removed.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory TopologicalSpace

open scoped KaehlerDifferential

namespace AbelianPetri.Rigidity

open PencilFamily DegreeGMinusOne IncidenceScheme IncidenceAction IncidenceRational
open PencilChiZero Stacks.Zeta

section Points

variable (X : Over (Spec (.of ℂ))) [IsIntegral X.left]

/-- **The local ring `𝒪_{X,x}` as a `ℂ`-subalgebra of the function field.** -/
noncomputable def localRing (x : X.left) :
    @Subalgebra ℂ X.left.functionField _ _ (functionFieldAlgebra X) :=
  letI := functionFieldAlgebra X
  letI := stalkAlgebra X x
  haveI := isScalarTower_stalk X x
  (IsScalarTower.toAlgHom ℂ (X.left.presheaf.stalk x) X.left.functionField).range

/-- The rational function `f` is regular at `x` and vanishes there: it lies in the maximal ideal
of `𝒪_{X,x}`. -/
def VanishesAt (x : X.left) (f : X.left.functionField) : Prop :=
  ∃ s : X.left.presheaf.stalk x, algebraMap _ X.left.functionField s = f ∧ ¬ IsUnit s

/-- The residue field of `x` is larger than `ℂ`: some `s ∈ 𝒪_{X,x}` is congruent to no constant
modulo the maximal ideal. For `X` of finite type over `ℂ`: `x` is not a closed point. -/
def IsNonRationalPoint (x : X.left) : Prop :=
  ∃ s : X.left.presheaf.stalk x, ∀ c : ℂ, IsUnit (s - (stalkAlgebra X x).algebraMap c)

/-- **(Z) A rational function vanishes along countably many curves.** For `f ≠ 0` in the
function field, the non-closed points of `X` at which `f` is regular and vanishes are countably
many. (They are finitely many: on a noetherian integral scheme they are generic points of
irreducible components of the zero locus of `f`, by Krull's principal ideal theorem and
`dim X = 2`.) -/
def CountableZeroCurves : Prop :=
  ∀ f : X.left.functionField, f ≠ 0 →
    {x : X.left | IsNonRationalPoint X x ∧ VanishesAt X x f}.Countable

/-- **(C) Centres** (the valuative criterion for `X` proper over `ℂ`). For every integral scheme
`W`, every morphism `p : W ⟶ X` and every valuation ring `R` of the function field of `W`
containing the constants, there is a point `x` of `X`, a specialization of the image `γ` of the
generic point of `W`, such that `𝒪_{X,x} → 𝒪_{X,γ} → ℂ(W)` lands in `R`. -/
def HasCentres : Prop :=
  ∀ (W : Scheme.{0}) [IsIntegral W] (p : W ⟶ X.left) (R : ValuationSubring W.functionField),
    (∀ c : ℂ, ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (p ≫ X.hom).appTop ≫
      W.germToFunctionField ⊤).hom c ∈ R) →
    ∃ (x : X.left) (hx : p (genericPoint W) ⤳ x), ∀ s : X.left.presheaf.stalk x,
      (p.stalkMap (genericPoint W)).hom ((X.left.presheaf.stalkSpecializes hx).hom s) ∈ R

end Points

section Group

variable (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- The automorphisms `t_k` and `t_k ι` of `X`, `k ∈ K(L)`, `ι : x ↦ x⁻¹`, as morphisms of
schemes: the group `K(L) ⋊ {±1}` (the elements of `IncidenceAction.pmGroup`, before the product
with `𝔸¹`). -/
def pmMaps : Set (X.left ⟶ X.left) :=
  {f | ∃ k ∈ klSubgroup X L, f = (transAut X k).asIso.hom.left ∨
    f = (transAut X k * invAut X).asIso.hom.left}

/-- The action of `K(L) ⋊ {±1}` on the function field of `X`. -/
def pmFieldMaps : Set (X.left.functionField →+* X.left.functionField) :=
  {σ | ∃ f ∈ pmMaps X L, ∃ _ : IsDominant f, σ = dominantFunctionFieldMap f}

/-- **(F) Invariant regular forms.** There is a basis `ω₁, ω₂` of `Ω[K⁄ℂ]`, `K` the function
field of `X`, regular at every point of `X`, such that every element of `K(L) ⋊ {±1}` multiplies
`ω₁` and `ω₂` by a common sign (translations fix them, `x ↦ x⁻¹` changes their sign). -/
def FormsInvariant : Prop :=
  letI := functionFieldAlgebra X
  ∃ b : Module.Basis (Fin 2) X.left.functionField Ω[X.left.functionField⁄ℂ],
    (∀ (i : Fin 2) (x : X.left),
      letI := stalkAlgebra X x
      haveI := isScalarTower_stalk X x
      b i ∈ LinearMap.range (KaehlerDifferential.map ℂ ℂ (X.left.presheaf.stalk x)
        X.left.functionField)) ∧
    ∀ σ ∈ pmFieldMaps X L, ∀ T : Ω[X.left.functionField⁄ℂ] →+ Ω[X.left.functionField⁄ℂ],
      (∀ (a : X.left.functionField) (η : Ω[X.left.functionField⁄ℂ]), T (a • η) = σ a • T η) →
      (∀ a : X.left.functionField, T (KaehlerDifferential.D ℂ _ a) =
        KaehlerDifferential.D ℂ _ (σ a)) →
      ((∀ i, T (b i) = b i) ∨ ∀ i, T (b i) = -b i)

/-- **(D) The forms descend to a countable field** (`Descends`, `IsDescent`): there are a
subfield `k₀` of `ℂ`, a countable subfield `K₀ ⊇ k₀` of the function field `K` of `X`, of
transcendence degree `2` over `k₀`, and two independent forms of `Ω[K₀⁄k₀]`, regular at every
point of `X` and multiplied by a common sign by every element of `K(L) ⋊ {±1}`; at every point
`x`, `K₀` is the field of fractions of `K₀ ∩ 𝒪_{X,x}` and `𝒪_{X,x}` is a localization of the
`ℂ`-algebra generated by `K₀ ∩ 𝒪_{X,x}`.

On paper: `X`, the finitely many automorphisms and the two regular forms are defined over a
countable field `k₀` (spreading out); `K₀` is the function field of the model `X₀` and the forms
are those of `X₀`. -/
def FormsDescend : Prop :=
  letI := functionFieldAlgebra X
  Descends (localRing X) (pmFieldMaps X L)

end Group

section Datum

variable (X : Over (Spec (.of ℂ))) (Z₀ : Closeds (fam X)) [IsIntegral (redSub Z₀)]

/-- The projection `Z₀ → X` of a closed subset of `X × 𝔸¹` with its reduced structure. -/
noncomputable abbrev toX : redSub Z₀ ⟶ X.left := redι Z₀ ≫ famX X

/-- **The point of `X` under `Z₀`**: the image `γ` of the generic point of the integral `Z₀`; the
generic point of the closure `Γ` of the projection of `Z₀` to `X`. -/
noncomputable abbrev genPt : X.left := (toX X Z₀) (genericPoint (redSub Z₀))

/-- `𝒪_{X,γ} → ℂ(Z₀)`: restriction of functions from `X` to `Z₀`. -/
noncomputable def stalkToFF :
    X.left.presheaf.stalk (genPt X Z₀) →+* (redSub Z₀).functionField :=
  ((toX X Z₀).stalkMap (genericPoint (redSub Z₀))).hom

/-- Restriction to `Z₀` is the identity on constants. -/
theorem stalkToFF_algebraMap (c : ℂ) :
    stalkToFF X Z₀ ((stalkAlgebra X (genPt X Z₀)).algebraMap c) =
      (ffAlgebra (redA Z₀)).algebraMap c := by
  have h1 : redA Z₀ ≫ aff1Str = toX X Z₀ ≫ X.hom := by rw [redA_str, Category.assoc]
  have h2 := Scheme.Hom.germ_stalkMap (toX X Z₀) ⊤ (genericPoint (redSub Z₀)) trivial
  change ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ X.hom.appTop ≫
      X.left.presheaf.germ ⊤ (genPt X Z₀) trivial ≫
        (toX X Z₀).stalkMap (genericPoint (redSub Z₀))).hom c =
    ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (redA Z₀ ≫ aff1Str).appTop ≫
      (redSub Z₀).germToFunctionField ⊤).hom c
  rw [h1, Scheme.Hom.comp_appTop, Category.assoc]
  exact congrArg (fun k ↦ ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ X.hom.appTop ≫ k).hom c) h2

/-- A function of `𝒪_{X,γ}` that does not vanish on `Z₀` is a unit. -/
theorem isUnit_of_stalkToFF_ne_zero {s : X.left.presheaf.stalk (genPt X Z₀)}
    (h : stalkToFF X Z₀ s ≠ 0) : IsUnit s :=
  isUnit_of_map_unit ((toX X Z₀).stalkMap (genericPoint (redSub Z₀))).hom s (Ne.isUnit h)

end Datum

section Specialize

variable {W : Scheme.{0}} [IsIntegral W]

/-- `𝒪_{W,x} ⊆ 𝒪_{W,y}` inside the function field when `x` is a specialization of `y`. -/
theorem algebraMap_stalkSpecializes {x y : W} (h : y ⤳ x) (s : W.presheaf.stalk x) :
    algebraMap (W.presheaf.stalk y) W.functionField ((W.presheaf.stalkSpecializes h).hom s) =
      algebraMap (W.presheaf.stalk x) W.functionField s := by
  change (W.presheaf.stalkSpecializes h ≫ W.presheaf.stalkSpecializes
    ((genericPoint_spec W).specializes trivial)).hom s = _
  rw [TopCat.Presheaf.stalkSpecializes_comp]
  rfl

end Specialize

section Bridge

variable (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ)

/-- **(N) A curve with two different `X`-coordinates is not contracted.** If the integral closed
subset `Z₀` of `X × 𝔸¹` has two `ℂ`-points with different projections to `X`, some function of
`𝒪_{X,γ}`, `γ` the image of the generic point of `Z₀`, is not constant on `Z₀`. (Otherwise the
residue field of `γ` is `ℂ`, `γ` is a closed point and `Z₀` lies in `{γ} × 𝔸¹`.) -/
def NotContracted : Prop :=
  ∀ (Z₀ : Closeds (fam X)) [IsIntegral (redSub Z₀)],
    (∃ (a a' : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (l l' : ℂ),
      PtIn X Z₀ a l ∧ PtIn X Z₀ a' l' ∧ a ≠ a') →
    ∃ s : X.left.presheaf.stalk (genPt X Z₀), ∀ c : ℂ,
      stalkToFF X Z₀ s ≠ (ffAlgebra (redA Z₀)).algebraMap c

/-- **(A) The group of `Z₀` acts through `X`.** Every element `h` of the image in `Aut Z₀` of the
stabiliser of `Z₀` in `K(L) ⋊ {±1}` is the restriction of an element `f` of `K(L) ⋊ {±1}`: `f`
maps `𝒪_{X,γ}` to itself (`γ` the image of the generic point of `Z₀`) and restriction of
functions `𝒪_{X,γ} → ℂ(Z₀)` intertwines `f` and `h`. -/
def ActsThroughX : Prop :=
  ∀ (Z₀ : Closeds (fam X)) [IsIntegral (redSub Z₀)]
    (h : actGroup (pmGroup X (klSubgroup X L)).subtype Z₀),
    ∃ f ∈ pmMaps X L, ∃ _ : IsDominant f, ∀ s : X.left.presheaf.stalk (genPt X Z₀),
      ∃ s' : X.left.presheaf.stalk (genPt X Z₀),
        algebraMap _ X.left.functionField s' =
          dominantFunctionFieldMap f (algebraMap _ X.left.functionField s) ∧
        stalkToFF X Z₀ s' = dominantFunctionFieldMap
          ((actGroup (pmGroup X (klSubgroup X L)).subtype Z₀).subtype h).asIso.inv
          (stalkToFF X Z₀ s)

/-- The special dual curves having a datum `Z₀` whose generic point lies over the point `x` of
`X`. -/
def SpecialDualCurvesOver (x : X.left) : Set (Set (𝟙_ (Over (Spec (.of ℂ))) ⟶ X)) :=
  {S | ∃ (t : Γ(L, ⊤)) (_ : IsSmoothCurveOfGenus X L t (n + 1))
    (_ : IsProper (curveOf X L t)) (_ : Smooth (curveOf X L t)) (_ : IsCurve ℂ (curveOf X L t))
    (_ : IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme)
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (Z₀ : Closeds (fam X)) (_ : IsIntegral (redSub Z₀)),
    IsCanonicalDivisor (curveOf X L t) K ∧ IsBasePointFree (curveOf X L t) D ∧
    h0 (curveOf X L t) D = 2 ∧ divDeg D = n ∧ RationalQuotientDatum X L t D K Z₀ ∧
    genPt X Z₀ = x ∧ S = dualCurve X L t D K}

/-- **(E) The dual curve is determined by the curve under its datum, up to countably many
choices.** For every point `x` of `X`, the special dual curves having a datum `Z₀` whose generic
point lies over `x` are countably many. (They are at most two: by `cover` and `fst_subset` the
dual curve `S` satisfies `S ∪ S⁻¹ = (K(L) ⋊ {±1}) · Γ` off `K(L)`, `Γ` the closure of `x`, and
`S ∪ K(L)` is the preimage under `φ_L` of an integral curve of the dual abelian surface.) -/
def DualCurveDetermined : Prop :=
  ∀ x : X.left, (SpecialDualCurvesOver X L n x).Countable

variable {X L}

/-- **Corollaries A1 and A2, for points.** If the two regular forms descend to a countable field
(D), the images in `X` of the generic points of the curves `Z₀ ⊂ X × 𝔸¹` carrying a rational
quotient by a subgroup of `K(L) ⋊ {±1}` (and not contracted to a point of `X`) lie in a countable
set of points of `X`. -/
theorem exists_countable_genPt (hD : FormsDescend X L) (hC : HasCentres X)
    (hA : ActsThroughX X L) (hN : NotContracted X) (hZ : CountableZeroCurves X) :
    ∃ C : Set X.left, C.Countable ∧ ∀ (Z₀ : Closeds (fam X)) [IsIntegral (redSub Z₀)]
      [IsDominant (redA Z₀)], (∀ l : ℂ, {a | PtIn X Z₀ a l}.Finite) →
      IsRationalQuotient (redA Z₀) (actGroup (pmGroup X (klSubgroup X L)).subtype Z₀) →
      (∃ (a a' : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (l l' : ℂ),
        PtIn X Z₀ a l ∧ PtIn X Z₀ a' l' ∧ a ≠ a') → genPt X Z₀ ∈ C := by
  let := functionFieldAlgebra X
  obtain ⟨k₀, K₀, y, ω, hD⟩ : Descends (localRing X) (pmFieldMaps X L) := hD
  have := hD.countable
  refine ⟨⋃ f : K₀, {x | IsNonRationalPoint X x ∧ (f : X.left.functionField) ≠ 0 ∧
    VanishesAt X x f}, Set.countable_iUnion fun f ↦ ?_, ?_⟩
  · by_cases hf : (f : X.left.functionField) = 0
    · refine Set.countable_empty.mono ?_
      rintro x ⟨-, hx, -⟩
      exact (hx hf).elim
    · refine (hZ f hf).mono ?_
      rintro x ⟨hx, -, hx'⟩
      exact ⟨hx, hx'⟩
  intro Z₀ _ _ hfin hrat h2
  obtain ⟨hH, -, htr, hfixeq, -, -⟩ := hrat
  let := ffAlgebra (redA Z₀)
  let := ffAction (actGroup (pmGroup X (klSubgroup X L)).subtype Z₀).subtype
  have := smulCommClass_ffAction (redA Z₀) _ hH
  have hfd : FiniteDimensional (IntermediateField.adjoin ℂ {coordOf (redA Z₀)})
      (redSub Z₀).functionField :=
    finiteDimensional_adjoin_coordOf (redA Z₀) (finite_functionField Z₀ hfin)
  let := stalkAlgebra X (genPt X Z₀)
  have := isScalarTower_stalk X (genPt X Z₀)
  let φ : X.left.presheaf.stalk (genPt X Z₀) →ₐ[ℂ] X.left.functionField :=
    IsScalarTower.toAlgHom ℂ _ _
  have hφ : Function.Injective φ :=
    IsFractionRing.injective (X.left.presheaf.stalk (genPt X Z₀)) X.left.functionField
  let e : X.left.presheaf.stalk (genPt X Z₀) ≃ₐ[ℂ] φ.range := AlgEquiv.ofInjective φ hφ
  have heφ : ∀ s, ((e s : φ.range) : X.left.functionField) = algebraMap _ _ s := fun _ ↦ rfl
  let jst : X.left.presheaf.stalk (genPt X Z₀) →ₐ[ℂ] (redSub Z₀).functionField :=
    { stalkToFF X Z₀ with commutes' := stalkToFF_algebraMap X Z₀ }
  have hjst : ∀ s, jst s = stalkToFF X Z₀ s := fun _ ↦ rfl
  let j : localRing X (genPt X Z₀) →ₐ[ℂ] (redSub Z₀).functionField :=
    jst.comp e.symm.toAlgHom
  have hj : ∀ s, j (e s) = stalkToFF X Z₀ s := fun s ↦
    congrArg (stalkToFF X Z₀) (e.symm_apply_apply s)
  have hj' : ∀ a : localRing X (genPt X Z₀), j a = stalkToFF X Z₀ (e.symm a) := fun _ ↦ rfl
  obtain ⟨s, hs⟩ := hN Z₀ h2
  have hnonrat : IsNonRationalPoint X (genPt X Z₀) := ⟨s, fun c ↦
    isUnit_of_stalkToFF_ne_zero X Z₀ (by
      rw [map_sub, stalkToFF_algebraMap]; exact sub_ne_zero.mpr (hs c))⟩
  obtain ⟨a, haK, ha0, hja⟩ := hD.exists_ne_zero_map_eq_zero (genPt X Z₀) j
    (fun a ha ↦ by
      obtain ⟨u, hu⟩ := isUnit_of_stalkToFF_ne_zero X Z₀ (hj' a ▸ ha)
      refine ⟨(↑u⁻¹ : X.left.presheaf.stalk (genPt X Z₀)), ?_⟩
      have h1 : (a : X.left.functionField) = φ u := by
        rw [hu]; exact (congrArg Subtype.val (e.apply_symm_apply a)).symm
      rw [h1]
      refine eq_inv_of_mul_eq_one_left ?_
      change φ ↑u⁻¹ * φ u = 1
      rw [← map_mul, Units.inv_mul, map_one])
    ⟨e s, by rintro ⟨c, hc⟩; exact hs c ((hj s).symm.trans hc.symm)⟩
    htr
    (fun x hx ↦ by
      have h1 : x ∈ (FixedPoints.intermediateField
          (actGroup (pmGroup X (klSubgroup X L)).subtype Z₀) :
          IntermediateField ℂ (redSub Z₀).functionField) := hx
      rwa [hfixeq] at h1)
    (smul_coordOf (redA Z₀) _ hH)
    (fun h ↦ by
      obtain ⟨f, hf, hdom, hfs⟩ := hA Z₀ h
      refine ⟨dominantFunctionFieldMap f, ⟨f, hf, hdom, rfl⟩, fun a ↦ ?_⟩
      obtain ⟨s', hs1, hs2⟩ := hfs (e.symm a)
      refine ⟨e s', ?_, ?_⟩
      · rw [heφ, hs1]
        exact congrArg (dominantFunctionFieldMap f)
          (congrArg Subtype.val (e.apply_symm_apply a))
      · rw [hj, hj']
        exact hs2)
    (fun R hR ↦ by
      have h1 : toX X Z₀ ≫ X.hom = redA Z₀ ≫ aff1Str := by rw [redA_str, Category.assoc]
      obtain ⟨x, hx, hxs⟩ := hC (redSub Z₀) (toX X Z₀) R fun c ↦ by
        rw [h1]; exact hR c
      refine ⟨x, ?_, ?_⟩
      · rintro _ ⟨s, rfl⟩
        exact ⟨(X.left.presheaf.stalkSpecializes hx).hom s, algebraMap_stalkSpecializes hx s⟩
      · rintro _ ⟨s, rfl⟩
        have h2 : ∀ hm, j ⟨algebraMap (X.left.presheaf.stalk x) X.left.functionField s, hm⟩ =
            stalkToFF X Z₀ ((X.left.presheaf.stalkSpecializes hx).hom s) := fun hm ↦ by
          rw [← hj]
          exact congrArg j (Subtype.ext (algebraMap_stalkSpecializes hx s).symm)
        exact Eq.mpr (congrArg (· ∈ R) (h2 _)) (hxs s))
  refine Set.mem_iUnion.2 ⟨⟨a, haK⟩, hnonrat, fun h ↦ ha0 (Subtype.ext h), e.symm a,
    congrArg Subtype.val (e.apply_symm_apply a), fun hu ↦ ?_⟩
  have := (hu.map (stalkToFF X Z₀)).ne_zero
  exact this ((hj' a).symm.trans hja)

end Bridge

section Rigidity

open CountSplit

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L] {n : ℕ}

/-- A datum for a pencil whose dual curve has infinitely many classes has two points with
different projections to `X`. -/
theorem exists_ptIn_ne_of_datum {t : Γ(L, ⊤)} [Smooth (curveOf X L t)]
    [IsCurve ℂ (curveOf X L t)]
    {D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ}
    {Z₀ : Closeds (fam X)} (h : RationalQuotientDatum X L t D K Z₀)
    (hinf : (KL.phi X L '' dualCurve X L t D K).Infinite) :
    ∃ (a a' : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (l l' : ℂ),
      PtIn X Z₀ a l ∧ PtIn X Z₀ a' l' ∧ a ≠ a' := by
  by_contra hcon
  obtain ⟨a₀, h₀⟩ := h.fibre_nonempty 0
  refine hinf (((Set.finite_singleton (KL.phi X L a₀)).insert (-KL.phi X L a₀)).subset ?_)
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨a, l, hal, hxa⟩ := h.cover x hx
  have ha : a = a₀ := by
    by_contra hne
    exact hcon ⟨a, a₀, l, 0, hal, h₀, hne⟩
  rw [ha] at hxa
  rcases hxa with hxa | hxa
  · exact Or.inr hxa
  · exact Or.inl hxa

/-- **Rigidity (R), assembled.** The special dual curves are countably many, provided

* (D) `FormsDescend`: the two regular `1`-forms of `X`, invariant up to sign under
  `K(L) ⋊ {±1}`, are defined over a countable field;
* (C) `HasCentres`: the valuative criterion for `X`;
* (A) `ActsThroughX`: the group of a datum acts through `K(L) ⋊ {±1}` on `X`;
* (N) `NotContracted`: a curve of `X × 𝔸¹` with two different `X`-coordinates is not contracted;
* (Z) `CountableZeroCurves`: a rational function vanishes along countably many curves;
* (E) `DualCurveDetermined`: a special dual curve is determined, up to countably many choices,
  by the curve under its datum;
* (G0) `GlobalDualCurveInfinite`: the dual curve is infinite
  (`DualCurveInfinite.globalDualCurveInfinite`).

The proof is Theorem A (`no_generic_datum`, through `IsDescent.exists_ne_zero_map_eq_zero` and
`exists_countable_genPt`): the generic point of the curve under a datum is a zero of a nonzero
function of the countable field `K₀`. -/
theorem rigidity_of (hD : FormsDescend X L) (hC : HasCentres X) (hA : ActsThroughX X L)
    (hN : NotContracted X) (hZ : CountableZeroCurves X) (hE : DualCurveDetermined X L n)
    (hG0 : GlobalDualCurveInfinite X L n) : Rigidity X L n := by
  obtain ⟨C, hCc, hCmem⟩ := exists_countable_genPt hD hC hA hN hZ
  refine (hCc.biUnion fun x _ ↦ hE x).mono ?_
  rintro S ⟨t, hsm, hprop, hsmooth, hcurve, hnoeth, D, K, Z₀, hK, hbpf, h2, hdeg, hdat, rfl⟩
  obtain ⟨hint, hdom, -, hrat⟩ := hdat.rational
  have hmem := hCmem Z₀ hdat.fibre_finite hrat
    (exists_ptIn_ne_of_datum hdat (hG0 t hsm D K hK hbpf h2 hdeg))
  exact Set.mem_biUnion hmem
    ⟨t, hsm, hprop, hsmooth, hcurve, hnoeth, D, K, Z₀, hint, hK, hbpf, h2, hdeg, hdat, rfl, rfl⟩

/-- **Rigidity (R)** from the invariance of the regular forms (F) and their spreading out
(F ⟹ D), with the other hypotheses of `rigidity_of`. -/
theorem rigidity_of_formsInvariant (hF : FormsInvariant X L)
    (hS : FormsInvariant X L → FormsDescend X L) (hC : HasCentres X) (hA : ActsThroughX X L)
    (hN : NotContracted X) (hZ : CountableZeroCurves X) (hE : DualCurveDetermined X L n)
    (hG0 : GlobalDualCurveInfinite X L n) : Rigidity X L n :=
  rigidity_of (hS hF) hC hA hN hZ hE hG0

end Rigidity

end AbelianPetri.Rigidity
