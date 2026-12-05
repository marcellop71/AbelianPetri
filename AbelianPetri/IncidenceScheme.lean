/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.DegreeGMinusOne
import StacksFrontier.AlgebraicGeometry.Variety.FibreDimensionTotal
import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.GenericallyFiniteDominant

/-!
# From the closed incidence `Z ⊂ X × 𝔸¹` to a curve with a transcendental function

Part of the second proof for pencils in degree `g - 1` (`paper/degree-g-1.pdf`, Remark
`rem:eigen` step 3, Lemma `lem:gonal`): the first four items (S0–S3) of what
`IncidenceCurve.lean` lists as not proved, between the closed set `Z` of an `EigenCorrespondence`
(`DegreeGMinusOne.lean`) and the field theory of `IncidenceCurve.lean`. `X` is locally of finite
type over `ℂ` (quasi-compact from S2 on), `Z` is a closed subset of `X × 𝔸¹ = fam X`, and the
hypotheses are on its `ℂ`-points `(a, l)`, through `DegreeGMinusOne.PtIn`.

## Proved here (S0, S1, S2, S3: all four)

* **S0.** `existsUnique_incPt_of_isClosed`: every closed point of `X × 𝔸¹` is
  `PencilIncidence.incPt a l` for a unique `(a, l)` (`pointEquivClosedPoint`; a `ℂ`-point of
  `𝔸¹` is an `l`, `exists_aff1Pt`). `redSub Z` is the reduced closed subscheme on `Z`
  (`Scheme.IdealSheafData.vanishingIdeal`), `redι Z` its immersion, `redA Z` its projection to
  `𝔸¹`; `isClosed_singleton_redSub_iff`: its closed points are exactly the points `(a, l)` with
  `PtIn X Z a l` (`exists_ptIn_of_isClosed`, `exists_isClosed_of_ptIn`).
* **S1.** `topologicalKrullDim_redSub_le_one`: if every fibre `{a | PtIn X Z a l}` is finite,
  `dim Z ≤ 1`. The fibre of `Z → 𝔸¹` through a closed point is a Jacobson space with finitely
  many closed points, so it is discrete (`discreteTopology_fibre`) of dimension `0`;
  `dim 𝔸¹ = 1` (`topologicalKrullDim_aff1`); then Stacks 0B2L (3) at the closed points
  (`topologicalKrullDim_le_of_isClosed_singleton_fiber_add_target`).
* **S2.** `exists_component_infinite`: if moreover `l` takes infinitely many values on `Z`,
  some irreducible component `Z₀` of `Z` has points over infinitely many `l` (`X × 𝔸¹` is a
  Noetherian space). For such a `Z₀`: `isIntegral_redSub`, `isDominant_redA` (a closed subset of
  `𝔸¹` with infinitely many `ℂ`-points is `𝔸¹`, `eq_univ_of_infinite_aff1Pt`) and
  `one_le_topologicalKrullDim_redSub`, so `dim Z₀ = 1`.
* **S3.** For an integral `W` dominating `𝔸¹` by `g`, `coordOf g ∈ ℂ(W)` is the coordinate `l`
  (on `Z₀`, the germ of the restriction of `PencilFamily.coordT`: `coordOf_redA`) and
  `transcendental_coordOf`: it is transcendental over `ℂ` (`ℂ[T] → ℂ(𝔸¹) → ℂ(W)` is injective).
  `finite_functionField`: `ℂ(Z₀)` is finite over `ℂ(𝔸¹)`, because the generic point of `Z₀` is
  the only point over that of `𝔸¹` (`eq_genericPoint_of_redA_eq`, from `dim Z₀ ≤ 1`) and Stacks
  02NX; `finiteDimensional_adjoin_coordOf`: hence finite over the subfield `ℂ(l) = ℂ⟮l⟯`, the
  form `IncidenceCurve.fixedPoints_eq_adjoin` asks for.
* `exists_curve_component` collects S0–S3 for a closed `Z`, and
  `EigenCorrespondence.exists_curve_component` states it for an `EigenCorrespondence`.

## Not proved here

The `ℂ`-algebra structure on `ℂ(Z₀)` is `ffAlgebra` (the formula of
`AlgebraicGeometry.functionFieldAlgebra`, which asks for `IsCurve`); `IsCurve ℂ` for `Z₀` is not
stated (`IsVariety` asks for more than an integral scheme locally of finite type, so for
hypotheses on `X`), only integral of dimension `1`. The later steps: the degree
`[ℂ(Z₀) : ℂ(l)]` bounded by the number of points of a general fibre, and the action of the
stabiliser `H` on `Z₀`, faithful on `ℂ(Z₀)`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory TopologicalSpace

namespace AbelianPetri.IncidenceScheme

open PencilFamily PencilIncidence DegreeGMinusOne

/-! ### `ℂ`-points of `𝔸¹` and of `X × 𝔸¹` -/

section Points

/-- `l` is determined by the `ℂ`-point `l` of `𝔸¹`. -/
theorem aff1Pt_injective : Function.Injective aff1Pt := fun l l' h => by
  simpa using congrArg (fun k => k.hom Polynomial.X) (Spec.map_injective h)

/-- Every `ℂ`-point of `𝔸¹` is some `l ∈ ℂ`. -/
theorem exists_aff1Pt (p : Spec (.of ℂ) ⟶ aff1) (hp : p ≫ aff1Str = 𝟙 _) :
    ∃ l : ℂ, p = aff1Pt l := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective p
  rw [← Spec.map_comp, ← Spec.map_id] at hp
  have h1 := Spec.map_injective hp
  have h2 : ∀ c : ℂ, φ.hom (Polynomial.C c) = c := fun c =>
    congrArg (fun k => k.hom c) h1
  refine ⟨φ.hom Polynomial.X, congrArg Spec.map (CommRingCat.hom_ext ?_)⟩
  refine Polynomial.ringHom_ext (fun c => ?_) ?_
  · rw [h2]
    simp
  · simp

/-- The `ℂ`-point `l` of `𝔸¹`, as a point, determines `l`. -/
theorem aff1Pt_apply_injective {l l' : ℂ}
    (h : (aff1Pt l).base (IsLocalRing.closedPoint ℂ) =
      (aff1Pt l').base (IsLocalRing.closedPoint ℂ)) : l = l' :=
  aff1Pt_injective (ext_of_apply_closedPoint_eq aff1Str (aff1Pt_aff1Str l) (aff1Pt_aff1Str l') h)

/-- The point `l` of `𝔸¹` is closed. -/
theorem isClosed_aff1Pt (l : ℂ) :
    IsClosed ({(aff1Pt l).base (IsLocalRing.closedPoint ℂ)} : Set aff1) :=
  (pointEquivClosedPoint aff1Str ⟨aff1Pt l, aff1Pt_aff1Str l⟩).2

variable {X : Over (Spec (.of ℂ))}

@[reassoc]
theorem incPt_famX (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (l : ℂ) : incPt a l ≫ famX X = a.left :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem incPt_famA (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (l : ℂ) : incPt a l ≫ famA X = aff1Pt l :=
  pullback.lift_snd _ _ _

theorem incPt_str (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (l : ℂ) :
    incPt a l ≫ famX X ≫ X.hom = 𝟙 _ := by
  rw [incPt_famX_assoc]
  exact Over.w a

/-- The image in `𝔸¹` of the point `(a, l)` is the point `l`. -/
theorem famA_incPt_apply (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (l : ℂ) :
    (famA X).base ((incPt a l).base (IsLocalRing.closedPoint ℂ)) =
      (aff1Pt l).base (IsLocalRing.closedPoint ℂ) := by
  rw [← incPt_famA a l]
  rfl

variable [LocallyOfFiniteType X.hom]

/-- The point `(a, l)` of `X × 𝔸¹` is closed. -/
theorem isClosed_incPt (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (l : ℂ) :
    IsClosed ({(incPt a l).base (IsLocalRing.closedPoint ℂ)} : Set (fam X)) :=
  (pointEquivClosedPoint (famX X ≫ X.hom) ⟨incPt a l, incPt_str a l⟩).2

/-- **The point `(a, l)` determines `a` and `l`.** -/
theorem incPt_apply_injective {a a' : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X} {l l' : ℂ}
    (h : (incPt a l).base (IsLocalRing.closedPoint ℂ) =
      (incPt a' l').base (IsLocalRing.closedPoint ℂ)) : a = a' ∧ l = l' := by
  have h1 : incPt a l = incPt a' l' :=
    ext_of_apply_closedPoint_eq (famX X ≫ X.hom) (incPt_str a l) (incPt_str a' l') h
  refine ⟨Over.OverMorphism.ext ?_, aff1Pt_injective ?_⟩
  · rw [← incPt_famX a l, h1, incPt_famX]
  · rw [← incPt_famA a l, h1, incPt_famA]

/-- **Every closed point of `X × 𝔸¹` is a point `(a, l)`.** -/
theorem exists_incPt_of_isClosed (y : fam X) (hy : IsClosed ({y} : Set (fam X))) :
    ∃ (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (l : ℂ),
      (incPt a l).base (IsLocalRing.closedPoint ℂ) = y := by
  set p := pointOfClosedPoint (famX X ≫ X.hom) y hy with hpdef
  have hp : p ≫ famX X ≫ X.hom = 𝟙 _ := pointOfClosedPoint_comp _ y hy
  obtain ⟨l, hl⟩ := exists_aff1Pt (p ≫ famA X) (by
    rw [Category.assoc, ← pullback.condition]
    exact hp)
  let a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X := Over.homMk (p ≫ famX X) (by
    rw [Category.assoc]
    exact hp)
  have hpa : incPt a l = p := by
    refine pullback.hom_ext ?_ ?_
    · rw [incPt_famX]
      rfl
    · rw [incPt_famA, hl]
  refine ⟨a, l, ?_⟩
  rw [hpa]
  exact pointOfClosedPoint_apply _ y hy _

/-- **Closed points of `X × 𝔸¹` are the pairs `(a, l)`**: the bijection. -/
theorem existsUnique_incPt_of_isClosed (y : fam X) (hy : IsClosed ({y} : Set (fam X))) :
    ∃! p : (𝟙_ (Over (Spec (.of ℂ))) ⟶ X) × ℂ,
      (incPt p.1 p.2).base (IsLocalRing.closedPoint ℂ) = y := by
  obtain ⟨a, l, h⟩ := exists_incPt_of_isClosed y hy
  refine ⟨(a, l), h, fun p hp => ?_⟩
  obtain ⟨h1, h2⟩ := incPt_apply_injective (hp.trans h.symm)
  exact Prod.ext h1 h2

end Points

/-! ### S0: the reduced closed subscheme on `Z` and its closed points -/

section Subscheme

variable {X : Over (Spec (.of ℂ))}

/-- **The reduced closed subscheme** on a closed set `Z ⊂ X × 𝔸¹`. -/
noncomputable abbrev redSub (Z : Closeds (fam X)) : Scheme.{0} :=
  (Scheme.IdealSheafData.vanishingIdeal Z).subscheme

/-- Its closed immersion into `X × 𝔸¹`. -/
noncomputable abbrev redι (Z : Closeds (fam X)) : redSub Z ⟶ fam X :=
  (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι

/-- The projection `Z → 𝔸¹`. -/
noncomputable abbrev redA (Z : Closeds (fam X)) : redSub Z ⟶ aff1 := redι Z ≫ famA X

/-- The underlying set of the reduced subscheme on `Z` is `Z`. -/
theorem range_redι (Z : Closeds (fam X)) : Set.range (redι Z).base = Z := by
  rw [← Scheme.IdealSheafData.coe_support_vanishingIdeal Z]
  exact Scheme.IdealSheafData.range_subschemeι _

theorem redι_mem (Z : Closeds (fam X)) (w : redSub Z) : (redι Z).base w ∈ (Z : Set (fam X)) := by
  rw [← range_redι Z]
  exact ⟨w, rfl⟩

theorem redι_injective (Z : Closeds (fam X)) : Function.Injective (redι Z).base :=
  (redι Z).isClosedEmbedding.injective

theorem redA_str (Z : Closeds (fam X)) : redA Z ≫ aff1Str = redι Z ≫ famX X ≫ X.hom := by
  rw [Category.assoc, pullback.condition]

variable [LocallyOfFiniteType X.hom]

/-- **S0, one direction.** A closed point of the reduced subscheme on `Z` is a point `(a, l)`
of `Z`. -/
theorem exists_ptIn_of_isClosed (Z : Closeds (fam X)) (w : redSub Z)
    (hw : IsClosed ({w} : Set (redSub Z))) :
    ∃ (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (l : ℂ), PtIn X Z a l ∧
      (redι Z).base w = (incPt a l).base (IsLocalRing.closedPoint ℂ) := by
  have h1 : IsClosed ({(redι Z).base w} : Set (fam X)) := by
    rw [← Set.image_singleton]
    exact (redι Z).isClosedEmbedding.isClosedMap _ hw
  obtain ⟨a, l, h⟩ := exists_incPt_of_isClosed _ h1
  refine ⟨a, l, ?_, h.symm⟩
  change (incPt a l).base (IsLocalRing.closedPoint ℂ) ∈ (Z : Set (fam X))
  rw [h]
  exact redι_mem Z w

/-- **S0, the other direction.** A point `(a, l)` of `Z` is a closed point of the reduced
subscheme on `Z`. -/
theorem exists_isClosed_of_ptIn (Z : Closeds (fam X)) {a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X} {l : ℂ}
    (h : PtIn X Z a l) :
    ∃ w : redSub Z, IsClosed ({w} : Set (redSub Z)) ∧
      (redι Z).base w = (incPt a l).base (IsLocalRing.closedPoint ℂ) := by
  have h' : (incPt a l).base (IsLocalRing.closedPoint ℂ) ∈ Set.range (redι Z).base := by
    rw [range_redι]
    exact h
  obtain ⟨w, hw⟩ := h'
  refine ⟨w, ?_, hw⟩
  have h2 : ({w} : Set (redSub Z)) =
      (redι Z).base ⁻¹' {(incPt a l).base (IsLocalRing.closedPoint ℂ)} := by
    ext w'
    simp only [Set.mem_singleton_iff, Set.mem_preimage]
    rw [← hw]
    exact ⟨fun h => h ▸ rfl, fun h => redι_injective Z h⟩
  rw [h2]
  exact (isClosed_incPt a l).preimage (redι Z).continuous

/-- **S0.** The closed points of the reduced subscheme on `Z` are exactly the points `(a, l)`
with `(a, l) ∈ Z`, each for a unique pair `(a, l)`. -/
theorem isClosed_singleton_redSub_iff (Z : Closeds (fam X)) (w : redSub Z) :
    IsClosed ({w} : Set (redSub Z)) ↔
      ∃! p : (𝟙_ (Over (Spec (.of ℂ))) ⟶ X) × ℂ, PtIn X Z p.1 p.2 ∧
        (redι Z).base w = (incPt p.1 p.2).base (IsLocalRing.closedPoint ℂ) := by
  constructor
  · intro hw
    obtain ⟨a, l, h1, h2⟩ := exists_ptIn_of_isClosed Z w hw
    refine ⟨(a, l), ⟨h1, h2⟩, fun p hp => ?_⟩
    obtain ⟨e1, e2⟩ := incPt_apply_injective (hp.2.symm.trans h2)
    exact Prod.ext e1 e2
  · rintro ⟨p, ⟨h1, h2⟩, -⟩
    obtain ⟨w', hw', h3⟩ := exists_isClosed_of_ptIn Z h1
    rwa [redι_injective Z (h3.trans h2.symm)] at hw'

end Subscheme

/-! ### S1: finite fibres give dimension at most `1` -/

section Dimension

variable {X : Over (Spec (.of ℂ))} [LocallyOfFiniteType X.hom]

/-- `dim 𝔸¹ = 1`. -/
theorem topologicalKrullDim_aff1 : topologicalKrullDim aff1 = 1 := by
  change topologicalKrullDim (PrimeSpectrum (Polynomial ℂ)) = 1
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]

/-- A fibre of `Z → 𝔸¹` through a closed point is a discrete space, when the fibres of `Z` on
`ℂ`-points are finite. -/
theorem discreteTopology_fibre (Z : Closeds (fam X))
    (hfin : ∀ l : ℂ, {a | PtIn X Z a l}.Finite) (w : redSub Z)
    (hw : IsClosed ({w} : Set (redSub Z))) :
    DiscreteTopology ((redA Z).base ⁻¹' {(redA Z).base w}) := by
  obtain ⟨a, l, -, hal⟩ := exists_ptIn_of_isClosed Z w hw
  have hfw : (redA Z).base w = (aff1Pt l).base (IsLocalRing.closedPoint ℂ) := by
    rw [← famA_incPt_apply a l, ← hal]
    rfl
  set S : Set (redSub Z) := (redA Z).base ⁻¹' {(redA Z).base w} with hS
  have hScl : IsClosed S := by
    rw [hS, hfw]
    exact (isClosed_aff1Pt l).preimage (redA Z).continuous
  have : JacobsonSpace (redSub Z) :=
    LocallyOfFiniteType.jacobsonSpace (redι Z ≫ famX X ≫ X.hom)
  have : JacobsonSpace S := .of_isClosedEmbedding hScl.isClosedEmbedding_subtypeVal
  refine JacobsonSpace.discreteTopology ?_
  let g : S → fam X := fun s => (redι Z).base s.1
  have hg : Function.Injective g := fun s s' h => Subtype.ext (redι_injective Z h)
  refine Set.Finite.subset (((hfin l).image
    fun a => (incPt a l).base (IsLocalRing.closedPoint ℂ)).preimage hg.injOn) ?_
  intro s hs
  have hs' : IsClosed ({s.1} : Set (redSub Z)) := by
    have := hScl.isClosedEmbedding_subtypeVal.isClosedMap _ (mem_closedPoints_iff.1 hs)
    rwa [Set.image_singleton] at this
  obtain ⟨a', l', h1, h2⟩ := exists_ptIn_of_isClosed Z s.1 hs'
  have hl : l' = l := by
    refine aff1Pt_apply_injective ?_
    rw [← hfw, ← famA_incPt_apply a' l', ← h2]
    exact s.2
  subst hl
  exact ⟨a', h1, h2.symm⟩

/-- **S1.** A closed `Z ⊂ X × 𝔸¹` whose fibres over the `ℂ`-points of `𝔸¹` are finite has
dimension at most `1`. -/
theorem topologicalKrullDim_redSub_le_one (Z : Closeds (fam X))
    (hfin : ∀ l : ℂ, {a | PtIn X Z a l}.Finite) : topologicalKrullDim (redSub Z) ≤ 1 := by
  refine topologicalKrullDim_le_of_isClosed_singleton_fiber_add_target ℂ
    (redι Z ≫ famX X ≫ X.hom) aff1Str (redA Z) (redA_str Z) fun w hw => ?_
  have := discreteTopology_fibre Z hfin w hw
  have h0 : topologicalKrullDim ((redA Z).fiber ((redA Z).base w)) = 0 := by
    rw [IsHomeomorph.topologicalKrullDim_eq _
      ((redA Z).fiberHomeo ((redA Z).base w)).isHomeomorph]
    have : Nonempty ((redA Z).base ⁻¹' {(redA Z).base w}) := ⟨⟨w, rfl⟩⟩
    exact topologicalKrullDim_eq_zero_of_discreteTopology_nonempty
  have h1 := (_root_.topologicalKrullDimAt_le_topologicalKrullDim ((redA Z).asFiber w)).trans h0.le
  have h2 := (_root_.topologicalKrullDimAt_le_topologicalKrullDim ((redA Z).base w)).trans
    topologicalKrullDim_aff1.le
  calc _ ≤ (0 : WithBot ℕ∞) + 1 := add_le_add h1 h2
    _ = 1 := zero_add 1

end Dimension
/-! ### S2: a component dominating `𝔸¹` -/

section Component

/-- A closed subset of `Spec ℂ[T]` containing infinitely many maximal ideals `(T - l)` is
everything. -/
theorem eq_univ_of_infinite_eval (C : Set (PrimeSpectrum (Polynomial ℂ))) (hC : IsClosed C)
    (hinf : {l : ℂ | PrimeSpectrum.comap (Polynomial.evalRingHom l)
      (IsLocalRing.closedPoint ℂ) ∈ C}.Infinite) : C = Set.univ := by
  have hI : PrimeSpectrum.vanishingIdeal C = ⊥ := by
    refine eq_bot_iff.2 fun p hp => ?_
    refine (Submodule.mem_bot _).2 (Polynomial.eq_zero_of_infinite_isRoot p (hinf.mono ?_))
    intro l hl
    have h1 := (PrimeSpectrum.mem_vanishingIdeal _ _).1 hp _ hl
    have h2 : Polynomial.eval l p ∈ IsLocalRing.maximalIdeal ℂ := h1
    rwa [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot] at h2
  have h3 := PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure C
  rw [hI, hC.closure_eq] at h3
  rw [← h3]
  simp

/-- A closed subset of `𝔸¹` containing infinitely many `ℂ`-points is `𝔸¹`. -/
theorem eq_univ_of_infinite_aff1Pt (C : Set aff1) (hC : IsClosed C)
    (hinf : {l : ℂ | (aff1Pt l).base (IsLocalRing.closedPoint ℂ) ∈ C}.Infinite) :
    C = Set.univ :=
  eq_univ_of_infinite_eval C hC hinf

variable {X : Over (Spec (.of ℂ))}

/-- The reduced subscheme on an irreducible closed set is integral. -/
theorem isIntegral_redSub (Z₀ : Closeds (fam X)) (hirr : IsIrreducible (Z₀ : Set (fam X))) :
    IsIntegral (redSub Z₀) := by
  have : IrreducibleSpace (redSub Z₀) := by
    rw [irreducibleSpace_def]
    let e := (redι Z₀).isClosedEmbedding.isEmbedding.toHomeomorph
    have h1 : IsIrreducible (Set.univ : Set (Set.range (redι Z₀).base)) := by
      have : IrreducibleSpace (Set.range (redι Z₀).base) := by
        rw [← isIrreducible_iff_irreducibleSpace, range_redι]
        exact hirr
      exact IrreducibleSpace.isIrreducible_univ _
    have h2 := h1.image e.symm e.symm.continuous.continuousOn
    rwa [Set.image_univ, e.symm.surjective.range_eq] at h2
  exact isIntegral_of_irreducibleSpace_of_isReduced _

/-- One of finitely many closed sets covering `Z` has points over infinitely many `l`. -/
theorem exists_mem_infinite (Z : Closeds (fam X)) (S : Set (Closeds (fam X))) (hS : S.Finite)
    (hZ : Z = sSup S) (hinf : {l : ℂ | ∃ a, PtIn X Z a l}.Infinite) :
    ∃ T ∈ S, {l : ℂ | ∃ a, PtIn X T a l}.Infinite := by
  by_contra hcon
  push Not at hcon
  refine hinf ((hS.biUnion fun T hT => hcon T hT).subset ?_)
  rintro l ⟨a, ha⟩
  let U : Closeds (fam X) := ⟨⋃ T ∈ S, (T : Set (fam X)), hS.isClosed_biUnion fun T _ => T.2⟩
  have hU : Z ≤ U := by
    rw [hZ]
    exact sSup_le fun T hT => SetLike.coe_subset_coe.1 (Set.subset_biUnion_of_mem hT)
  have h1 : (incPt a l).base (IsLocalRing.closedPoint ℂ) ∈ (U : Set (fam X)) := hU ha
  obtain ⟨T, hT, h2⟩ := Set.mem_iUnion₂.1 h1
  exact Set.mem_iUnion₂.2 ⟨T, hT, a, h2⟩

variable [LocallyOfFiniteType X.hom]

/-- The image of the closed point `(a, l)` of `Z` in `𝔸¹`. -/
theorem exists_redA_eq (Z : Closeds (fam X)) {a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X} {l : ℂ}
    (h : PtIn X Z a l) :
    ∃ w : redSub Z, IsClosed ({w} : Set (redSub Z)) ∧
      (redA Z).base w = (aff1Pt l).base (IsLocalRing.closedPoint ℂ) := by
  obtain ⟨w, hw, h1⟩ := exists_isClosed_of_ptIn Z h
  refine ⟨w, hw, ?_⟩
  rw [← famA_incPt_apply a l, ← h1]
  rfl

/-- A closed point of `Z` maps to a `ℂ`-point of `𝔸¹`. -/
theorem exists_redA_eq_of_isClosed (Z : Closeds (fam X)) (w : redSub Z)
    (hw : IsClosed ({w} : Set (redSub Z))) :
    ∃ l : ℂ, (redA Z).base w = (aff1Pt l).base (IsLocalRing.closedPoint ℂ) := by
  obtain ⟨a, l, -, h⟩ := exists_ptIn_of_isClosed Z w hw
  refine ⟨l, ?_⟩
  rw [← famA_incPt_apply a l, ← h]
  rfl

/-- **`Z₀ → 𝔸¹` is dominant** when `Z₀` has points over infinitely many `l`. -/
theorem isDominant_redA (Z₀ : Closeds (fam X))
    (hinf : {l : ℂ | ∃ a, PtIn X Z₀ a l}.Infinite) : IsDominant (redA Z₀) := by
  refine ⟨dense_iff_closure_eq.2 (eq_univ_of_infinite_aff1Pt _ isClosed_closure
    (hinf.mono ?_))⟩
  rintro l ⟨a, ha⟩
  obtain ⟨w, -, hw⟩ := exists_redA_eq Z₀ ha
  exact subset_closure ⟨w, hw⟩

/-- `dim Z₀ ≥ 1` when `Z₀` has points over two different `l`. -/
theorem one_le_topologicalKrullDim_redSub (Z₀ : Closeds (fam X))
    (hirr : IsIrreducible (Z₀ : Set (fam X)))
    (hinf : {l : ℂ | ∃ a, PtIn X Z₀ a l}.Infinite) : 1 ≤ topologicalKrullDim (redSub Z₀) := by
  have := isIntegral_redSub Z₀ hirr
  obtain ⟨l, ⟨a, ha⟩⟩ := hinf.nonempty
  obtain ⟨l', ⟨a', ha'⟩, hne⟩ := hinf.exists_notMem_finite (Set.finite_singleton l)
  obtain ⟨w, hw, h1⟩ := exists_redA_eq Z₀ ha
  obtain ⟨w', -, h1'⟩ := exists_redA_eq Z₀ ha'
  refine Order.one_le_krullDim_iff.2
    ⟨⟨{w}, isIrreducible_singleton, hw⟩,
      ⟨Set.univ, IrreducibleSpace.isIrreducible_univ _, isClosed_univ⟩, ?_⟩
  refine lt_of_le_of_ne (fun x _ => Set.mem_univ x) fun h => hne ?_
  have h2 : w' ∈ ({w} : Set (redSub Z₀)) := by
    have h3 := congrArg (fun s : IrreducibleCloseds (redSub Z₀) => (s : Set (redSub Z₀))) h
    exact (show ({w} : Set (redSub Z₀)) = Set.univ from h3) ▸ Set.mem_univ w'
  rw [Set.mem_singleton_iff] at h2
  subst h2
  exact (aff1Pt_apply_injective (h1'.symm.trans h1))

variable [CompactSpace X.left]

/-- **S2, the component.** If the eigenvalue `l` takes infinitely many values on `Z`, some
irreducible component `Z₀` of `Z` has points over infinitely many `l`. -/
theorem exists_component_infinite (Z : Closeds (fam X))
    (hinf : {l : ℂ | ∃ a, PtIn X Z a l}.Infinite) :
    ∃ Z₀ : Closeds (fam X), IsIrreducible (Z₀ : Set (fam X)) ∧ Z₀ ≤ Z ∧
      (∀ V : Set (fam X), IsIrreducible V → V ⊆ Z → (Z₀ : Set (fam X)) ⊆ V →
        V = (Z₀ : Set (fam X))) ∧
      {l : ℂ | ∃ a, PtIn X Z₀ a l}.Infinite := by
  have : IsLocallyNoetherian (fam X) :=
    LocallyOfFiniteType.isLocallyNoetherian (famX X ≫ X.hom)
  obtain ⟨S, hS, hirr, hZ⟩ := NoetherianSpace.exists_finite_set_closeds_irreducible Z
  obtain ⟨T, hT, hTinf⟩ := exists_mem_infinite Z S hS hZ hinf
  obtain ⟨Z₀, hTZ₀, hmax⟩ := hS.exists_le_maximal hT
  have hle : ∀ T' ∈ S, T' ≤ Z := fun T' hT' => hZ ▸ le_sSup hT'
  refine ⟨Z₀, hirr Z₀ hmax.1, hle Z₀ hmax.1, fun V hV hVZ hZ₀V => ?_, hTinf.mono ?_⟩
  · have hcov : V ⊆ ⋃₀ ↑(hS.toFinset.image fun T' : Closeds (fam X) => (T' : Set (fam X))) := by
      intro v hv
      let U : Closeds (fam X) :=
        ⟨⋃ T' ∈ S, (T' : Set (fam X)), hS.isClosed_biUnion fun T' _ => T'.2⟩
      have hU : Z ≤ U := by
        rw [hZ]
        exact sSup_le fun T' hT' => SetLike.coe_subset_coe.1 (Set.subset_biUnion_of_mem hT')
      obtain ⟨T', hT', h2⟩ := Set.mem_iUnion₂.1 (show v ∈ (U : Set (fam X)) from hU (hVZ hv))
      exact Set.mem_sUnion.2 ⟨T', Finset.mem_coe.2 (Finset.mem_image.2
        ⟨T', hS.mem_toFinset.2 hT', rfl⟩), h2⟩
    obtain ⟨z, hz, hVz⟩ := isIrreducible_iff_sUnion_isClosed.1 hV _ (by
      intro z hz
      obtain ⟨T', -, rfl⟩ := Finset.mem_image.1 hz
      exact T'.2) hcov
    obtain ⟨T', hT', rfl⟩ := Finset.mem_image.1 hz
    have hT'S : T' ∈ S := hS.mem_toFinset.1 hT'
    have h3 : Z₀ ≤ T' := SetLike.coe_subset_coe.1 (hZ₀V.trans hVz)
    have h4 : T' ≤ Z₀ := hmax.2 hT'S h3
    exact subset_antisymm (hVz.trans (SetLike.coe_subset_coe.2 h4)) hZ₀V
  · rintro l ⟨a, ha⟩
    exact ⟨a, hTZ₀ ha⟩

end Component

/-! ### S3: the eigenvalue as a transcendental function on `Z₀` -/

section FunctionField

/-- The generic point of `𝔸¹` is not a `ℂ`-point. -/
theorem aff1Pt_ne_genericPoint (l : ℂ) :
    (aff1Pt l).base (IsLocalRing.closedPoint ℂ) ≠ genericPoint aff1 := by
  intro h
  have h1 : closure ({genericPoint aff1} : Set aff1) = Set.univ := genericPoint_closure _
  rw [← h, (isClosed_aff1Pt l).closure_eq] at h1
  have h2 : (aff1Pt (l + 1)).base (IsLocalRing.closedPoint ℂ) ∈
      ({(aff1Pt l).base (IsLocalRing.closedPoint ℂ)} : Set aff1) := h1 ▸ Set.mem_univ _
  have h3 : l + 1 = l := aff1Pt_apply_injective h2
  simp at h3

section Generic

variable {W : Scheme.{0}} [IsIntegral W] (g : W ⟶ aff1)

/-- **The coordinate of `𝔸¹` as a rational function** on an integral scheme `W` over `𝔸¹`:
the germ at the generic point of the pullback of `T`. -/
noncomputable def coordOf : W.functionField :=
  (W.germToFunctionField ⊤).hom
    (g.appTop.hom ((Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv.hom Polynomial.X))

/-- The `ℂ`-algebra structure of the function field of `W` over `𝔸¹` (that of
`AlgebraicGeometry.functionFieldAlgebra`, which asks for a curve). -/
noncomputable abbrev ffAlgebra : Algebra ℂ W.functionField :=
  ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (g ≫ aff1Str).appTop ≫ W.germToFunctionField ⊤).hom.toAlgebra

/-- `ℂ[T] → ℂ(W)`, `T ↦ l`. -/
noncomputable def polyToFunctionField : Polynomial ℂ →+* W.functionField :=
  ((Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv ≫ g.appTop ≫ W.germToFunctionField ⊤).hom

theorem polyToFunctionField_X : polyToFunctionField g Polynomial.X = coordOf g := rfl

theorem polyToFunctionField_C (c : ℂ) :
    polyToFunctionField g (Polynomial.C c) = (ffAlgebra g).algebraMap c := by
  have h1 := Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ)))
  have h2 := congrArg (fun k => k.hom c) h1
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
    Polynomial.algebraMap_eq] at h2
  change _ = ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (g ≫ aff1Str).appTop ≫
    W.germToFunctionField ⊤).hom c
  rw [polyToFunctionField, Scheme.Hom.comp_appTop]
  simp only [CommRingCat.hom_comp, RingHom.comp_apply]
  rw [h2]

/-- With the algebra structure `ffAlgebra`, `ℂ[T] → ℂ(W)` is evaluation at `l`. -/
theorem aeval_coordOf :
    letI := ffAlgebra g
    ((Polynomial.aeval (coordOf g) : Polynomial ℂ →ₐ[ℂ] W.functionField) :
      Polynomial ℂ →+* W.functionField) = polyToFunctionField g := by
  let := ffAlgebra g
  refine Polynomial.ringHom_ext (fun c => ?_) ?_
  · rw [polyToFunctionField_C]
    simp
  · rw [polyToFunctionField_X]
    simp

variable [IsDominant g]

/-- `ℂ[T] → ℂ(W)` factors through `ℂ(𝔸¹)` when `W → 𝔸¹` is dominant. -/
theorem polyToFunctionField_eq (p : Polynomial ℂ) :
    polyToFunctionField g p = dominantFunctionFieldMap g
      ((aff1.germToFunctionField ⊤).hom
        ((Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv.hom p)) := by
  have h := appLE_germToFunctionField_commutes g (genericPoint _) ⊤ trivial ⊤ trivial le_top
  have h' : g.appLE ⊤ ⊤ le_top = g.appTop := by
    simp only [Scheme.Hom.appLE, Opens.map_top, homOfLE_refl, op_id,
      CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  rw [h'] at h
  exact congrArg (fun k => k ((Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv.hom p)) h

theorem polyToFunctionField_injective : Function.Injective (polyToFunctionField g) := by
  intro p q h
  rw [polyToFunctionField_eq, polyToFunctionField_eq] at h
  exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv).1
    (Scheme.germToFunctionField_injective aff1 ⊤ ((dominantFunctionFieldMap g).injective h))

/-- **The coordinate is transcendental** on an integral scheme dominating `𝔸¹`. -/
theorem transcendental_coordOf :
    letI := ffAlgebra g
    Transcendental ℂ (coordOf g) := by
  let := ffAlgebra g
  rw [transcendental_iff_injective]
  intro p q h
  refine polyToFunctionField_injective g ?_
  rw [← aeval_coordOf g]
  exact h

open IntermediateField in
/-- **`ℂ(W)` is finite over `ℂ(l)`**, the subfield generated by the coordinate, as soon as it
is finite over `ℂ(𝔸¹)`: the image of `ℂ(𝔸¹) = Frac ℂ[T]` lies in `ℂ(l)`. -/
theorem finiteDimensional_adjoin_coordOf
    (h : letI : Algebra aff1.functionField W.functionField :=
        (dominantFunctionFieldMap g).toAlgebra
      Module.Finite aff1.functionField W.functionField) :
    letI := ffAlgebra g
    FiniteDimensional ℂ⟮coordOf g⟯ W.functionField := by
  let := ffAlgebra g
  let : Algebra aff1.functionField W.functionField := (dominantFunctionFieldMap g).toAlgebra
  have hpoly : ∀ p : Polynomial ℂ, polyToFunctionField g p ∈ ℂ⟮coordOf g⟯ := fun p => by
    rw [← aeval_coordOf g]
    exact algebra_adjoin_le_adjoin ℂ _ (Polynomial.aeval_mem_adjoin_singleton ℂ (coordOf g))
  have hrange : ∀ z : aff1.functionField, dominantFunctionFieldMap g z ∈ ℂ⟮coordOf g⟯ := by
    intro z
    have := functionField_isFractionRing_of_isAffineOpen aff1 ⊤ (isAffineOpen_top _)
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := Γ(aff1, ⊤)) z
    have key : ∀ a : Γ(aff1, ⊤), dominantFunctionFieldMap g
        (algebraMap Γ(aff1, ⊤) aff1.functionField a) ∈ ℂ⟮coordOf g⟯ := fun a => by
      have h1 := hpoly ((Scheme.ΓSpecIso (.of (Polynomial ℂ))).hom.hom a)
      rw [polyToFunctionField_eq] at h1
      have h2 : (Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv.hom
          ((Scheme.ΓSpecIso (.of (Polynomial ℂ))).hom.hom a) = a := by
        simp
      rwa [h2] at h1
    rw [map_div₀]
    exact div_mem (key a) (key b)
  let : Algebra aff1.functionField ℂ⟮coordOf g⟯ :=
    ((dominantFunctionFieldMap g).codRestrict ℂ⟮coordOf g⟯.toSubfield hrange).toAlgebra
  have : IsScalarTower aff1.functionField ℂ⟮coordOf g⟯ W.functionField :=
    .of_algebraMap_eq fun _ => rfl
  exact Module.Finite.of_restrictScalars_finite aff1.functionField ℂ⟮coordOf g⟯ W.functionField

end Generic

variable {X : Over (Spec (.of ℂ))}

/-- The eigenvalue on `Z₀` is the restriction of the coordinate `T` of `X × 𝔸¹`. -/
theorem coordOf_redA (Z₀ : Closeds (fam X)) [IsIntegral (redSub Z₀)] :
    coordOf (redA Z₀) =
      ((redSub Z₀).germToFunctionField ⊤).hom ((redι Z₀).appTop.hom (coordT X)) := by
  rw [coordOf, coordT, Scheme.Hom.comp_appTop]
  rfl

variable [LocallyOfFiniteType X.hom]

/-- On an integral `Z₀` with finite fibres, the generic point is the only point over the
generic point of `𝔸¹`: another one would give a chain `{y} ⊊ closure {x} ⊊ Z₀`, and
`dim Z₀ ≤ 1`. -/
theorem eq_genericPoint_of_redA_eq (Z₀ : Closeds (fam X)) [IsIntegral (redSub Z₀)]
    (hfin : ∀ l : ℂ, {a | PtIn X Z₀ a l}.Finite) (x : redSub Z₀)
    (hx : (redA Z₀).base x = genericPoint aff1) : x = genericPoint (redSub Z₀) := by
  have hdim := topologicalKrullDim_redSub_le_one Z₀ hfin
  have hxcl : ¬ IsClosed ({x} : Set (redSub Z₀)) := fun h => by
    obtain ⟨l, hl⟩ := exists_redA_eq_of_isClosed Z₀ x h
    exact aff1Pt_ne_genericPoint l (hl.symm.trans hx)
  have : JacobsonSpace (redSub Z₀) :=
    LocallyOfFiniteType.jacobsonSpace (redι Z₀ ≫ famX X ≫ X.hom)
  obtain ⟨y, hy, hycl⟩ := nonempty_inter_closedPoints (Z := closure ({x} : Set (redSub Z₀)))
    ⟨x, subset_closure rfl⟩ isClosed_closure.isLocallyClosed
  let A : IrreducibleCloseds (redSub Z₀) :=
    ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
  rcases Order.krullDim_le_one_iff.1 hdim A with hmin | hmax
  · let B : IrreducibleCloseds (redSub Z₀) :=
      ⟨{y}, isIrreducible_singleton, mem_closedPoints_iff.1 hycl⟩
    have hBA : B ≤ A := fun z hz => by
      rw [Set.mem_singleton_iff.1 hz]
      exact hy
    have h1 : x ∈ ({y} : Set (redSub Z₀)) := hmin hBA (subset_closure rfl)
    rw [Set.mem_singleton_iff] at h1
    subst h1
    exact absurd (mem_closedPoints_iff.1 hycl) hxcl
  · let B : IrreducibleCloseds (redSub Z₀) :=
      ⟨Set.univ, IrreducibleSpace.isIrreducible_univ _, isClosed_univ⟩
    have hAB : A ≤ B := fun z _ => Set.mem_univ z
    have h1 : closure ({x} : Set (redSub Z₀)) = Set.univ :=
      Set.eq_univ_of_univ_subset (hmax hAB)
    exact IsGenericPoint.eq (isGenericPoint_def.2 h1) (genericPoint_spec _)

/-- **S3, finiteness.** On a component `Z₀` dominating `𝔸¹`, with finite fibres, `ℂ(Z₀)` is a
finite extension of `ℂ(𝔸¹) = ℂ(l)` (Stacks 02NX). -/
theorem finite_functionField (Z₀ : Closeds (fam X)) [IsIntegral (redSub Z₀)]
    [IsDominant (redA Z₀)] (hfin : ∀ l : ℂ, {a | PtIn X Z₀ a l}.Finite) :
    letI : Algebra aff1.functionField (redSub Z₀).functionField :=
      (dominantFunctionFieldMap (redA Z₀)).toAlgebra
    Module.Finite aff1.functionField (redSub Z₀).functionField :=
  (trdeg_functionField_eq_zero_iff_finite (redA Z₀)).1
    (trdeg_functionField_eq_zero_of_eq_genericPoint (redA Z₀)
      (eq_genericPoint_of_redA_eq Z₀ hfin))

end FunctionField

/-! ### S0–S3 together -/

section Main

variable {X : Over (Spec (.of ℂ))} [LocallyOfFiniteType X.hom] [CompactSpace X.left]

open IntermediateField in
/-- **From a closed set with finite fibres to a curve with a transcendental function.** Let
`Z ⊂ X × 𝔸¹` be closed, with finite fibres over the `ℂ`-points of `𝔸¹` and points over
infinitely many of them. Then `Z` has an irreducible component `Z₀` such that, with its reduced
structure, `Z₀` is integral of dimension `1`, `Z₀ → 𝔸¹` is dominant, the coordinate `l` of `𝔸¹`
is transcendental over `ℂ` in `ℂ(Z₀)`, and `ℂ(Z₀)` is finite over `ℂ(𝔸¹)` and over `ℂ(l)`. -/
theorem exists_curve_component (Z : Closeds (fam X))
    (hfin : ∀ l : ℂ, {a | PtIn X Z a l}.Finite)
    (hinf : {l : ℂ | ∃ a, PtIn X Z a l}.Infinite) :
    ∃ (Z₀ : Closeds (fam X)) (_ : IsIntegral (redSub Z₀)) (_ : IsDominant (redA Z₀)),
      Z₀ ≤ Z ∧ IsIrreducible (Z₀ : Set (fam X)) ∧
      (∀ V : Set (fam X), IsIrreducible V → V ⊆ Z → (Z₀ : Set (fam X)) ⊆ V →
        V = (Z₀ : Set (fam X))) ∧
      {l : ℂ | ∃ a, PtIn X Z₀ a l}.Infinite ∧
      topologicalKrullDim (redSub Z₀) = 1 ∧
      (letI := ffAlgebra (redA Z₀); Transcendental ℂ (coordOf (redA Z₀))) ∧
      (letI : Algebra aff1.functionField (redSub Z₀).functionField :=
          (dominantFunctionFieldMap (redA Z₀)).toAlgebra;
        Module.Finite aff1.functionField (redSub Z₀).functionField) ∧
      (letI := ffAlgebra (redA Z₀);
        FiniteDimensional ℂ⟮coordOf (redA Z₀)⟯ (redSub Z₀).functionField) := by
  obtain ⟨Z₀, hirr, hle, hmax, hinf₀⟩ := exists_component_infinite Z hinf
  have hfin₀ : ∀ l : ℂ, {a | PtIn X Z₀ a l}.Finite := fun l =>
    (hfin l).subset fun a ha => hle ha
  have hint := isIntegral_redSub Z₀ hirr
  have hdom := isDominant_redA Z₀ hinf₀
  have hfinite := finite_functionField Z₀ hfin₀
  exact ⟨Z₀, hint, hdom, hle, hirr, hmax, hinf₀,
    le_antisymm (topologicalKrullDim_redSub_le_one Z₀ hfin₀)
      (one_le_topologicalKrullDim_redSub Z₀ hirr hinf₀),
    transcendental_coordOf (redA Z₀), hfinite,
    finiteDimensional_adjoin_coordOf (redA Z₀) hfinite⟩

end Main

/-! ### The eigenvalue correspondence -/

section Eigen

open IntermediateField Stacks.Zeta
open scoped CategoryTheory.MonObj

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- **An eigenvalue correspondence contains a curve on which the eigenvalue is a transcendental
function**: `exists_curve_component` for the closed set `Z` of an `EigenCorrespondence`. -/
theorem EigenCorrespondence.exists_curve_component {t : Γ(L, ⊤)} [Smooth (curveOf X L t)]
    [IsCurve ℂ (curveOf X L t)]
    {D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ}
    {Z : Set (fam X)} (h : EigenCorrespondence X L t D K Z) :
    ∃ (Z₀ : Closeds (fam X)) (_ : IsIntegral (redSub Z₀)) (_ : IsDominant (redA Z₀)),
      (Z₀ : Set (fam X)) ⊆ Z ∧ IsIrreducible (Z₀ : Set (fam X)) ∧
      (∀ V : Set (fam X), IsIrreducible V → V ⊆ Z → (Z₀ : Set (fam X)) ⊆ V →
        V = (Z₀ : Set (fam X))) ∧
      {l : ℂ | ∃ a, PtIn X Z₀ a l}.Infinite ∧
      topologicalKrullDim (redSub Z₀) = 1 ∧
      (letI := ffAlgebra (redA Z₀); Transcendental ℂ (coordOf (redA Z₀))) ∧
      (letI : Algebra aff1.functionField (redSub Z₀).functionField :=
          (dominantFunctionFieldMap (redA Z₀)).toAlgebra;
        Module.Finite aff1.functionField (redSub Z₀).functionField) ∧
      (letI := ffAlgebra (redA Z₀);
        FiniteDimensional ℂ⟮coordOf (redA Z₀)⟯ (redSub Z₀).functionField) := by
  refine IncidenceScheme.exists_curve_component ⟨Z, h.isClosed⟩ h.fibre_finite
    (h.snd_image_infinite.mono ?_)
  rintro l ⟨p, ⟨-, hp⟩, rfl⟩
  exact ⟨p.1, hp⟩

end Eigen

end AbelianPetri.IncidenceScheme
