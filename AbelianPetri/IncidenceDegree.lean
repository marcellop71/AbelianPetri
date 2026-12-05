/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.IncidenceScheme
import AbelianPetri.DegreeFibre
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# The degree of `ℂ(Z₀)` over `ℂ(l)` is at most the number of points of a general fibre

Part of the second proof for pencils in degree `g - 1` (`paper/degree-g-1.pdf`, Remark
`rem:eigen` step 3, Lemma `lem:gonal`): the step between `IncidenceScheme.lean` (the integral
curve `Z₀ ⊂ X × 𝔸¹` dominating `𝔸¹`, with the coordinate `l = coordOf (redA Z₀)` transcendental
in `ℂ(Z₀)`) and `IncidenceCurve.fixedPoints_eq_adjoin`, which asks for
`finrank ℂ⟮l⟯ ℂ(Z₀) ≤ |G|`. The commutative algebra is
`DegreeFibre.finrank_le_of_infinite_fibres_of_aeval`; this file is its translation to schemes.

## Proved here

* `finrank_adjoin_coordOf_le_of_closedPoints`: for an integral scheme `W` with a dominant
  `g : W ⟶ 𝔸¹`, locally of finite type over `ℂ`, if over infinitely many `c : ℂ` at most `N`
  closed points of `W` map to the point `c` of `𝔸¹`, then `[ℂ(W) : ℂ(l)] ≤ N`, where
  `ℂ(l) = ℂ⟮coordOf g⟯` and the `ℂ`-structure of `ℂ(W)` is `ffAlgebra g`.
* `finrank_adjoin_coordOf_le`: **the target.** For `Z₀ ⊂ X × 𝔸¹` closed with `redSub Z₀`
  integral and `redA Z₀` dominant (`X` locally of finite type over `ℂ`), if for infinitely many
  `l` the fibre `{a | PtIn X Z₀ a l}` has at most `N` elements (`Set.encard ≤ N`), then
  `finrank ℂ⟮coordOf (redA Z₀)⟯ (redSub Z₀).functionField ≤ N`.
* `finrank_adjoin_coordOf_le_card`: the same with `N = Fintype.card G`, the form of the
  hypothesis `hdeg` of `IncidenceCurve.fixedPoints_eq_adjoin`.

The ingredients:

* `polyToSections g U : ℂ[T] →+* Γ(W, U)`, the pullback of polynomials to an open `U`, and the
  `ℂ`-algebra `sectionsAlgebra g U` it defines; `finiteType_sections`: of finite type for `U`
  affine; `algebraMap_polyToSections`: compatible with `polyToFunctionField`;
* `mem_asIdeal_of_polyToSections_mem`: for `U` affine, if the pullback of `r` lies in the prime
  `q` of `Γ(W, U)`, then `r` lies in the prime of `ℂ[T]` that is the image of `q` in `𝔸¹`;
* `eq_aff1Pt_of_mem`: a point of `𝔸¹` whose prime contains `T - c` is the `ℂ`-point `c`;
* `ℂ⟮coordOf g⟯` is a fraction field of `ℂ[T]` through `RatFunc.algEquivOfTranscendental`
  (inside the proof of `finrank_adjoin_coordOf_le_of_closedPoints`);
* a closed point of an affine open of `W` is closed in `W` (`W` is a Jacobson space).

## Not proved here

* Nothing bounds the fibres: that a general fibre `{a | PtIn X Z₀ a l}` is a single orbit of
  the stabiliser `H` of `Z₀`, hence has at most `|H|` points, is a hypothesis here.
* The action of `H` on `Z₀` and on `ℂ(Z₀)`, faithful, fixing `l`, is not constructed.
* Only the inequality: equality of the degree with the number of points of a general fibre is
  not proved (nor is it in `DegreeFibre.lean`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory TopologicalSpace
open Polynomial IntermediateField

namespace AbelianPetri.IncidenceDegree

open PencilFamily PencilIncidence DegreeGMinusOne IncidenceScheme

/-! ### Points of `𝔸¹` -/

/-- A point of `𝔸¹` whose prime ideal contains `T - c` is the `ℂ`-point `c`. -/
theorem eq_aff1Pt_of_mem (y : PrimeSpectrum ℂ[X]) (c : ℂ) (h : Polynomial.X - C c ∈ y.asIdeal) :
    y = (aff1Pt c).base (IsLocalRing.closedPoint ℂ) := by
  change y = PrimeSpectrum.comap (evalRingHom c) (IsLocalRing.closedPoint ℂ)
  refine PrimeSpectrum.ext (le_antisymm (fun p hp => ?_) fun p hp => ?_)
  · change eval c p ∈ IsLocalRing.maximalIdeal ℂ
    rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]
    by_contra h0
    obtain ⟨q, hq⟩ : Polynomial.X - C c ∣ p - C (eval c p) := X_sub_C_dvd_sub_C_eval
    have h1 : C (eval c p) ∈ y.asIdeal := by
      have h2 : p - (Polynomial.X - C c) * q ∈ y.asIdeal :=
        y.asIdeal.sub_mem hp (y.asIdeal.mul_mem_right q h)
      rwa [← hq, sub_sub_cancel] at h2
    exact y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 (isUnit_C.2 (Ne.isUnit h0)))
  · have h1 : eval c p ∈ IsLocalRing.maximalIdeal ℂ := hp
    rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot] at h1
    obtain ⟨q, rfl⟩ := dvd_iff_isRoot.2 h1
    exact y.asIdeal.mul_mem_right q h

/-! ### Sections over an open as a `ℂ[T]`-algebra -/

section Generic

variable {W : Scheme.{0}} [IsIntegral W] (g : W ⟶ aff1)

/-- `ℂ[T] → Γ(W, U)`: the pullback of polynomials by `g : W ⟶ 𝔸¹`, restricted to `U`. -/
noncomputable def polyToSections (U : W.Opens) : ℂ[X] →+* Γ(W, U) :=
  ((Scheme.ΓSpecIso (.of ℂ[X])).inv ≫ g.appTop ≫ W.presheaf.map (homOfLE le_top).op).hom

/-- The `ℂ`-algebra structure of `Γ(W, U)` for `W` over `𝔸¹`: the constants of `ℂ[T]`. -/
noncomputable abbrev sectionsAlgebra (U : W.Opens) : Algebra ℂ Γ(W, U) :=
  ((polyToSections g U).comp C).toAlgebra

/-- The pullback of polynomials to `U`, then to the function field, is
`polyToFunctionField`. -/
theorem algebraMap_polyToSections (U : W.Opens) [Nonempty U] (p : ℂ[X]) :
    algebraMap Γ(W, U) W.functionField (polyToSections g U p) = polyToFunctionField g p := by
  have h := W.presheaf.germ_res (homOfLE (le_top : U ≤ ⊤)) (genericPoint W)
    ((genericPoint_spec W).mem_open_set_iff U.isOpen |>.2 ⟨_, trivial, (Classical.arbitrary U).2⟩)
  exact congrArg (fun k => k.hom
    (g.appTop.hom ((Scheme.ΓSpecIso (.of ℂ[X])).inv.hom p))) h

omit [IsIntegral W] in
/-- With `sectionsAlgebra`, evaluation at the pullback of `T` is the pullback of
polynomials. -/
theorem aeval_polyToSections (U : W.Opens) :
    letI := sectionsAlgebra g U
    ((aeval (polyToSections g U Polynomial.X) : ℂ[X] →ₐ[ℂ] Γ(W, U)) : ℂ[X] →+* Γ(W, U)) =
      polyToSections g U := by
  let := sectionsAlgebra g U
  refine ringHom_ext (fun c => ?_) ?_
  · change aeval _ (C c) = _
    rw [aeval_C]
    rfl
  · change aeval _ Polynomial.X = _
    rw [aeval_X]

omit [IsIntegral W] in
/-- **Finite type.** For `W` locally of finite type over `ℂ` and `U` an affine open,
`Γ(W, U)` is a `ℂ`-algebra of finite type. -/
theorem finiteType_sections [LocallyOfFiniteType (g ≫ aff1Str)] {U : W.Opens}
    (hU : IsAffineOpen U) :
    letI := sectionsAlgebra g U
    Algebra.FiniteType ℂ Γ(W, U) := by
  have : LocallyOfFiniteType g := locallyOfFiniteType_of_comp g aff1Str
  have h1 : RingHom.FiniteType (g.appLE ⊤ U le_top).hom :=
    HasRingHomProperty.appLE @LocallyOfFiniteType g ‹_› ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ _
  have h2 : RingHom.FiniteType (Scheme.ΓSpecIso (.of ℂ[X])).inv.hom :=
    RingHom.FiniteType.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of ℂ[X])).inv).2
  have h3 : RingHom.FiniteType (C : ℂ →+* ℂ[X]) :=
    RingHom.finiteType_algebraMap.2 inferInstance
  exact (h1.comp h2).comp h3

omit [IsIntegral W] in
/-- For `U` affine, a polynomial whose pullback to `U` lies in a prime `q` of `Γ(W, U)` lies in
the prime of `ℂ[T]` that is the image in `𝔸¹` of the point `q` of `U`. -/
theorem mem_asIdeal_of_polyToSections_mem {U : W.Opens} (hU : IsAffineOpen U)
    (q : PrimeSpectrum Γ(W, U)) (r : ℂ[X]) (h : polyToSections g U r ∈ q.asIdeal) :
    r ∈ PrimeSpectrum.asIdeal (g.base (hU.fromSpec.base q)) := by
  by_contra hr
  have h1 : g.base (hU.fromSpec.base q) ∈
      aff1.basicOpen ((Scheme.ΓSpecIso (.of ℂ[X])).inv.hom r) := by
    rw [basicOpen_eq_of_affine]
    exact hr
  have h2 : hU.fromSpec.base q ∈
      W.basicOpen (g.appTop.hom ((Scheme.ΓSpecIso (.of ℂ[X])).inv.hom r)) := by
    have e := Scheme.preimage_basicOpen g ((Scheme.ΓSpecIso (.of ℂ[X])).inv.hom r)
    exact (congrArg (fun V : W.Opens => hU.fromSpec.base q ∈ V) e).mp h1
  have hxU : hU.fromSpec.base q ∈ U := by
    rw [← SetLike.mem_coe, ← hU.range_fromSpec]
    exact ⟨q, rfl⟩
  have h3 : hU.fromSpec.base q ∈ W.basicOpen (polyToSections g U r) := by
    change _ ∈ W.basicOpen (W.presheaf.map (homOfLE le_top).op _)
    rw [Scheme.basicOpen_res]
    exact ⟨hxU, h2⟩
  have h4 : q ∈ PrimeSpectrum.basicOpen (polyToSections g U r) := by
    rw [← hU.fromSpec_preimage_basicOpen]
    exact h3
  exact h4 h

/-! ### The degree and the closed points of a general fibre -/

/-- **The degree of `ℂ(W)` over `ℂ(l)` is at most the number of closed points of a general
fibre.** Let `W` be an integral scheme, locally of finite type over `ℂ`, with a dominant
`g : W ⟶ 𝔸¹`. If over infinitely many `c : ℂ` at most `N` closed points of `W` map to `c`,
then `[ℂ(W) : ℂ(l)] ≤ N`, `l = coordOf g`. -/
theorem finrank_adjoin_coordOf_le_of_closedPoints [IsDominant g]
    [LocallyOfFiniteType (g ≫ aff1Str)] (N : ℕ) (S : Set ℂ) (hS : S.Infinite)
    (h : ∀ c ∈ S, {w : W | IsClosed ({w} : Set W) ∧
      g.base w = (aff1Pt c).base (IsLocalRing.closedPoint ℂ)}.encard ≤ N) :
    letI := ffAlgebra g
    Module.finrank ℂ⟮coordOf g⟯ W.functionField ≤ N := by
  let _ := ffAlgebra g
  obtain ⟨U, hU, hne⟩ : ∃ U : W.Opens, IsAffineOpen U ∧ Nonempty U := by
    obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (genericPoint W)) isOpen_univ
    exact ⟨U, hU, ⟨⟨_, hx⟩⟩⟩
  let _ := sectionsAlgebra g U
  have hft := finiteType_sections g hU
  have htr := transcendental_coordOf g
  let e := RatFunc.algEquivOfTranscendental (coordOf g) htr
  let _ : Algebra ℂ[X] ℂ⟮coordOf g⟯ :=
    ((e : RatFunc ℂ →+* ℂ⟮coordOf g⟯).comp (algebraMap ℂ[X] (RatFunc ℂ))).toAlgebra
  have : IsFractionRing ℂ[X] ℂ⟮coordOf g⟯ :=
    IsLocalization.isLocalization_of_algEquiv _
      (AlgEquiv.ofRingEquiv (f := e.toRingEquiv) fun _ => rfl)
  have := functionField_isFractionRing_of_isAffineOpen W U hU
  have : JacobsonSpace W := LocallyOfFiniteType.jacobsonSpace (g ≫ aff1Str)
  refine DegreeFibre.finrank_le_of_infinite_fibres_of_aeval (polyToSections g U Polynomial.X)
    ℂ⟮coordOf g⟯ W.functionField (fun p => ?_) N S hS fun c hc => ?_
  · have h1 : algebraMap ℂ[X] ℂ⟮coordOf g⟯ p = aeval (AdjoinSimple.gen ℂ (coordOf g)) p :=
      RatFunc.algEquivOfTranscendental_algebraMap (coordOf g) htr p
    have h2 := congrArg (fun k : ℂ[X] →+* Γ(W, U) => k p) (aeval_polyToSections g U)
    have h3 := congrArg (fun k : ℂ[X] →+* W.functionField => k p) (aeval_coordOf g)
    simp only [RingHom.coe_coe] at h2 h3
    rw [h1, h2, algebraMap_polyToSections, ← h3]
    exact (aeval_algebraMap_apply W.functionField (AdjoinSimple.gen ℂ (coordOf g)) p).symm
  · refine le_trans ?_ (h c hc)
    let f : MaximalSpectrum Γ(W, U) → W := fun m =>
      hU.fromSpec.base ⟨m.asIdeal, m.isMaximal.isPrime⟩
    refine Set.encard_le_encard_of_injOn (f := f) (fun m hm => ⟨?_, ?_⟩)
      (fun m _ m' _ hmm => ?_)
    · have h1 : (⟨m.asIdeal, m.isMaximal.isPrime⟩ : ↥(Spec Γ(W, U))) ∈
          closedPoints ↥(Spec Γ(W, U)) :=
        mem_closedPoints_iff.2 ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2 m.isMaximal)
      rw [← hU.fromSpec.isOpenEmbedding.preimage_closedPoints] at h1
      exact mem_closedPoints_iff.1 h1
    · refine eq_aff1Pt_of_mem _ c
        (mem_asIdeal_of_polyToSections_mem g hU ⟨m.asIdeal, m.isMaximal.isPrime⟩ _ ?_)
      have h1 : polyToSections g U Polynomial.X - algebraMap ℂ Γ(W, U) c ∈ m.asIdeal := hm
      rwa [map_sub]
    · have h1 := hU.fromSpec.isOpenEmbedding.injective hmm
      exact MaximalSpectrum.ext (congrArg PrimeSpectrum.asIdeal h1)

end Generic

/-! ### The curve `Z₀` -/

section Curve

variable {X : Over (Spec (.of ℂ))} [LocallyOfFiniteType X.hom]

/-- **The degree of `ℂ(Z₀)` over `ℂ(l)` is at most the number of points of a general fibre.**
Let `Z₀ ⊂ X × 𝔸¹` be closed, integral with its reduced structure and dominating `𝔸¹`. If for
infinitely many `l : ℂ` the fibre `{a | (a, l) ∈ Z₀}` has at most `N` elements, then
`[ℂ(Z₀) : ℂ(l)] ≤ N`. -/
theorem finrank_adjoin_coordOf_le (Z₀ : Closeds (fam X)) [IsIntegral (redSub Z₀)]
    [IsDominant (redA Z₀)] (N : ℕ) (S : Set ℂ) (hS : S.Infinite)
    (h : ∀ l ∈ S, {a | PtIn X Z₀ a l}.encard ≤ N) :
    letI := ffAlgebra (redA Z₀)
    Module.finrank ℂ⟮coordOf (redA Z₀)⟯ (redSub Z₀).functionField ≤ N := by
  have : LocallyOfFiniteType (redA Z₀ ≫ aff1Str) := by
    rw [redA_str]
    infer_instance
  refine finrank_adjoin_coordOf_le_of_closedPoints (redA Z₀) N S hS fun c hc => ?_
  refine le_trans ?_ (h c hc)
  have key : ∀ w ∈ {w : redSub Z₀ | IsClosed ({w} : Set (redSub Z₀)) ∧
      (redA Z₀).base w = (aff1Pt c).base (IsLocalRing.closedPoint ℂ)},
      ∃ a, PtIn X Z₀ a c ∧
        (redι Z₀).base w = (incPt a c).base (IsLocalRing.closedPoint ℂ) := by
    rintro w ⟨hw, hwc⟩
    obtain ⟨a, l, h1, h2⟩ := exists_ptIn_of_isClosed Z₀ w hw
    have hl : l = c := by
      refine aff1Pt_apply_injective ?_
      rw [← hwc, ← famA_incPt_apply a l, ← h2]
      rfl
    subst hl
    exact ⟨a, h1, h2⟩
  rcases Set.eq_empty_or_nonempty {w : redSub Z₀ | IsClosed ({w} : Set (redSub Z₀)) ∧
      (redA Z₀).base w = (aff1Pt c).base (IsLocalRing.closedPoint ℂ)} with h0 | ⟨w₀, hw₀⟩
  · rw [h0]
    simp
  · obtain ⟨a₀, -⟩ := key w₀ hw₀
    have : Nonempty (𝟙_ (Over (Spec (.of ℂ))) ⟶ X) := ⟨a₀⟩
    choose! f hf using key
    refine Set.encard_le_encard_of_injOn (f := f) (fun w hw => (hf w hw).1)
      fun w hw w' hw' e => redι_injective Z₀ ?_
    rw [(hf w hw).2, (hf w' hw').2, e]

/-- The bound in the form `IncidenceCurve.fixedPoints_eq_adjoin` asks for: if for infinitely
many `l` the fibre `{a | (a, l) ∈ Z₀}` has at most `|G|` elements, then
`[ℂ(Z₀) : ℂ(l)] ≤ |G|`. -/
theorem finrank_adjoin_coordOf_le_card (Z₀ : Closeds (fam X)) [IsIntegral (redSub Z₀)]
    [IsDominant (redA Z₀)] (G : Type*) [Fintype G] (S : Set ℂ) (hS : S.Infinite)
    (h : ∀ l ∈ S, {a | PtIn X Z₀ a l}.encard ≤ Fintype.card G) :
    letI := ffAlgebra (redA Z₀)
    Module.finrank ℂ⟮coordOf (redA Z₀)⟯ (redSub Z₀).functionField ≤ Fintype.card G :=
  finrank_adjoin_coordOf_le Z₀ (Fintype.card G) S hS h

end Curve

end AbelianPetri.IncidenceDegree
