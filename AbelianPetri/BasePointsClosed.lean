/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.BaseLocusCount
import AbelianPetri.DegreeDivisibleProof
import AbelianPetri.CharZeroBertini
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.PositivityComponents
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.Components
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierComplement
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.ClosedPoint
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen

/-!
# The base points of `|L|` are closed

Every member `C = Z(s)` of `|L|` has exactly one curve component: `C·L = L² = 2χ(L)`, each
component `W` has `L·W > 0` divisible by `2χ(L)` (`NS = ℤL`, `dvd_curve`), so one component with
multiplicity one (`topDim_eq`). A non-closed base point `x` is the generic point of that component
for every member; a member through a closed point outside `\overline{x}` (`h⁰ ≥ 2`) contradicts
this (`basePointsClosed_of`).
-/

open AlgebraicGeometry CategoryTheory Opposite Stacks.Bertini Topology

namespace AbelianPetri.BasePointsClosedProof

/-- `i_* 𝒪_E` for a closed subscheme `E`. -/
noncomputable abbrev structSheaf {Y : Scheme.{0}} (E : Y.IdealSheafData) : Y.Modules :=
  (Scheme.Modules.pushforward E.subschemeι).obj (Stacks.Ample.unitModule E.subscheme)

section Setting

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  (hdim : topologicalKrullDim X.left = ((2 : ℕ) : WithBot ℕ∞))
  (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]

instance instInv : SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L :=
  (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).2
    (inferInstance : SheafOfModules.IsInvertible X.left.presheaf X.left.ringCatSheaf.2 L)

example : IsIntegral X.left := inferInstance
example : IsProper X.hom := inferInstance
example : LocallyOfFiniteType X.hom := inferInstance
example : IsLocallyNoetherian X.left := inferInstance
example : CompactSpace X.left := inferInstance
example : T0Space X.left := inferInstance
instance instJac : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom

include hdim in
/-- A member of `|L|` is a curve: `dim Z(s) = 1`. -/
theorem dim_zeroScheme (s : Γ(L, ⊤)) (hs : s ≠ 0) [Nonempty (zeroScheme X.left L s).subscheme] :
    topologicalKrullDim (zeroScheme X.left L s).subscheme = ((1 : ℕ) : WithBot ℕ∞) :=
  topologicalKrullDim_subscheme_of_isEffectiveCartierDivisor ℂ X.hom _
    (isEffectiveCartierDivisor_zeroScheme_of_ne_zero L s hs) (d := 1) (by rw [hdim])

omit [Stacks.Ample.IsInvertibleModule X.left L] in
include hdim in
/-- Closed points of the surface have coheight two. -/
theorem coheight_eq_two_of_isClosed {y : X.left} (hy : IsClosed ({y} : Set X.left)) :
    Order.coheight y = 2 := by
  have h1 := topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible ℂ X.left X.hom y
  have h2 := topologicalKrullDimAt_eq_krullDimOfRing_stalk ℂ X.left X.hom y hy
  rw [ringKrullDim_stalk_eq_coheight] at h2
  rw [hdim, h2] at h1
  have h3 : ((Order.coheight y : ℕ∞) : WithBot ℕ∞) = ((2 : ℕ∞) : WithBot ℕ∞) := by
    rw [← h1]; rfl
  exact_mod_cast h3

omit [GrpObj X] [IsAbelianVariety ℂ X] in
/-- A closed subscheme with dimension `≠ dim X` has proper support. -/
theorem support_ne_univ_of_dim (E : X.left.IdealSheafData) {a : ℕ}
    (hE : topologicalKrullDim E.subscheme = (a : WithBot ℕ∞)) (ha : a ≠ 2)
    (hX : topologicalKrullDim X.left = ((2 : ℕ) : WithBot ℕ∞)) :
    (E.support : Set X.left) ≠ Set.univ := by
  intro h
  have h1 := topologicalKrullDim_range_eq E.subschemeι
  rw [Scheme.IdealSheafData.range_subschemeι, h, hE,
    IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ X.left).isHomeomorph, hX] at h1
  exact ha (by exact_mod_cast h1.symm)

include hdim in
/-- **Purity**: a point of a member of `|L|` is a specialization of a point of that member of
coheight at most one (Krull's principal ideal theorem). -/
theorem exists_generalization (s : Γ(L, ⊤)) (hs : s ≠ 0) {y : X.left}
    (hy : y ∈ ((zeroScheme X.left L s).support : Set X.left)) :
    ∃ ξ ∈ ((zeroScheme X.left L s).support : Set X.left), ξ ⤳ y ∧ Order.coheight ξ ≤ 1 := by
  set E := zeroScheme X.left L s
  have hE := isEffectiveCartierDivisor_zeroScheme_of_ne_zero L s hs
  let S : Set X.left := {z | z ∈ (E.support : Set X.left) ∧ z ⤳ y}
  obtain ⟨c, ⟨ξ, hξS, rfl⟩, hmin⟩ := (wellFounded_lt (α := ℕ∞)).has_min (Order.coheight '' S)
    ⟨_, y, ⟨hy, specializes_rfl⟩, rfl⟩
  have hfin : ∀ z : X.left, Order.coheight z ≠ ⊤ := fun z => by
    have h2 : Order.coheight z ≤ 2 :=
      WithBot.coe_le_coe.mp ((coheight_le_topologicalKrullDim z).trans hdim.le)
    exact ne_top_of_le_ne_top (by decide) h2
  have hξmin : ∀ z ∈ (E.support : Set X.left), z ⤳ ξ → z = ξ := by
    intro z hz hzξ
    by_contra hne
    have hlt : ξ < z := lt_iff_le_not_ge.mpr ⟨Scheme.le_iff_specializes.mpr hzξ, fun h =>
      hne (inseparable_iff_specializes_and.mpr ⟨hzξ, Scheme.le_iff_specializes.mp h⟩).eq⟩
    have h1 := Order.coheight_add_one_le hlt
    have h2 := hmin _ ⟨z, ⟨hz, hzξ.trans hξS.2⟩, rfl⟩
    exact h2 ((ENat.add_one_le_iff (hfin z)).1 h1)
  have hk := Stacks.Divisors.ringKrullDim_stalk_le_one_of_isLocallyPrincipal
    (Stacks.Divisors.isLocallyPrincipal_of_isEffectiveCartierDivisor E hE) hξS.1 hξmin
  rw [ringKrullDim_stalk_eq_coheight] at hk
  exact ⟨ξ, hξS.1, hξS.2, by exact_mod_cast hk⟩

include hdim in
/-- **`C · L = L² = 2χ(L)` for a member `C = Z(s)` of `|L|`.** -/
theorem intersectionNumber_zeroScheme (hamp : Scheme.Modules.IsAmple X.left L) (s : Γ(L, ⊤))
    (hs : s ≠ 0) [Nonempty (zeroScheme X.left L s).subscheme] :
    intersectionNumber ℂ X.hom (zeroScheme X.left L s).subschemeι 1
      (dim_zeroScheme hdim L s hs).le (fun _ => L) = 2 * chi X L := by
  have hE := isEffectiveCartierDivisor_zeroScheme_of_ne_zero L s hs
  have hdim2 : topologicalKrullDim X.left = 2 := hdim
  let σ := Stacks.SheafOfModules.sectionsOfTop L s
  have hev : σ.eval (op ⊤) = s := Stacks.SheafOfModules.sectionsOfTop_eval_top _ _
  obtain ⟨e, -⟩ := (existsUnique_invertibleSheafIso_zeroScheme X.left L σ
    (isRegularSection_of_eval_top_ne_zero L σ (by rw [hev]; exact hs))).exists
  rw [hev] at e
  have h1 := intersectionNumber_one_eq_invertibleCurveDegree ℂ X.hom
    (zeroScheme X.left L s).subschemeι (dim_zeroScheme hdim L s hs).le L
  have h2 := Faltings.intersectionNumber_eq_invertibleCurveDegree_of_isEffectiveCartierDivisor
    ℂ X.hom hdim2 L L (zeroScheme X.left L s) e.symm
  have h3 := DegDiv.β_cls hdim.le L L
  have h4 := DegDiv.β_cls_self hdim.le hdim L hamp s hs
  exact h1.trans (h2.symm.trans (h3.symm.trans h4))

include hdim in
/-- **A member of `|L|` has a single curve component** (counted without multiplicity): every
curve has `L`-degree in `2χ(L) ℕ_{>0}` and the degrees, weighted by multiplicities `≥ 1`, add up
to `L² = 2χ(L)` (Stacks 0BES). -/
theorem topDim_eq (hamp : Scheme.Modules.IsAmple X.left L)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
      c - m • ExceptionalCurveContraction.cls L ∈ Faltings.picZero ℂ X)
    (s : Γ(L, ⊤)) (hs : s ≠ 0) [Nonempty (zeroScheme X.left L s).subscheme]
    : ∀ W W' : TopDimIntegralSubscheme (structSheaf (zeroScheme X.left L s)), W = W' := by
  classical
  set E := zeroScheme X.left L s
  intro W W'
  have hE1 := dim_zeroScheme hdim L s hs
  have hln : IsLocallyNoetherian X.left := inferInstance
  have hnoe : IsNoetherian X.left := ⟨⟩
  have hZcoh : (Stacks.Ample.unitModule E.subscheme).IsCoherent :=
    Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit ℂ (E.subschemeι ≫ X.hom)
  have hFcoh : (structSheaf E).IsCoherent :=
    isCoherent_pushforward_of_isClosedImmersion E.subschemeι (Stacks.Ample.unitModule E.subscheme)
  have hfin : Finite (TopDimIntegralSubscheme (structSheaf E)) :=
    finite_topDimIntegralSubscheme ℂ X.hom _
  have hft : Fintype (TopDimIntegralSubscheme (structSheaf E)) := Fintype.ofFinite _
  have hsum := intersectionNumber_eq_sum_topDimComponents ℂ X.hom E.subschemeι 1 hE1 (fun _ => L)
  rw [intersectionNumber_zeroScheme hdim L hamp s hs, finsum_eq_sum_of_fintype] at hsum
  have hχ : 0 < chi X L := by
    have := DegDiv.β_cls_pos hdim L L hamp hamp
    rw [DegDiv.β_cls_self hdim.le hdim L hamp s hs] at this
    omega
  have hdiv := DegDiv.dvd_β hdim L hamp s hs hNS
  have hsupp : topologicalKrullDim (_root_.SheafOfModules.supp (structSheaf E)) =
      ((1 : ℕ) : WithBot ℕ∞) := by
    rw [Stacks.Chow.supp_pushforwardStructureSheaf, topologicalKrullDim_range_eq, hE1]
  have hterm : ∀ V : TopDimIntegralSubscheme (structSheaf E),
      2 * chi X L ≤ Stacks.Chow.sheafMultiplicity (structSheaf E) V.genericPt *
        intersectionNumber ℂ X.hom V.1.subschemeι 1
          (topologicalKrullDim_subscheme_le_of_topDimIntegralSubscheme E.subschemeι hE1 V)
          (fun _ => L) := by
    intro V
    have hV1 : topologicalKrullDim V.1.subscheme = ((1 : ℕ) : WithBot ℕ∞) := V.2.2.2.trans hsupp
    have := V.2.1
    have hgen : V.1.subschemeι (genericPoint V.1.subscheme) ≠ genericPoint X.left := by
      intro h
      refine support_ne_univ_of_dim V.1 hV1 (by norm_num) hdim ?_
      refine Set.eq_univ_iff_forall.2 fun z => ?_
      have hcl : IsClosed (V.1.support : Set X.left) := V.1.support.isClosed
      refine ((genericPoint_spec X.left).specializes (Set.mem_univ z)).mem_closed hcl ?_
      rw [← h, ← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨_, rfl⟩
    have hpos := intersectionNumber_pos ℂ X.hom V.1.subschemeι 1 hV1 (fun _ => L) (fun _ => hamp)
    obtain ⟨k, hk⟩ := DegDiv.dvd_curve hdim L hdiv V.1 hV1 hgen
    have hm := sheafMultiplicity_genericPt_pos ℂ X.hom (structSheaf E) V
    change 2 * chi X L ≤ _ * intersectionNumber ℂ X.hom V.1.subschemeι 1 hV1.le (fun _ => L)
    rw [hk] at hpos ⊢
    have hk1 : 1 ≤ k := by
      by_contra h
      push Not at h
      nlinarith
    nlinarith
  by_contra hne
  have h2 := Finset.add_le_sum (s := Finset.univ) (f := fun V : TopDimIntegralSubscheme
      (structSheaf E) => Stacks.Chow.sheafMultiplicity (structSheaf E) V.genericPt *
        intersectionNumber ℂ X.hom V.1.subschemeι 1
          (topologicalKrullDim_subscheme_le_of_topDimIntegralSubscheme E.subschemeι hE1 V)
          (fun _ => L)) (fun V _ => by have := hterm V; omega) (Finset.mem_univ W)
    (Finset.mem_univ W') hne
  have h3 := hterm W
  have h4 := hterm W'
  have h5 : (2 : ℤ) * chi X L = _ := hsum
  rw [← h5] at h2
  omega

include hdim in
/-- **A non-closed point of a member `C` of `|L|` is the generic point of a curve component of
`C`.** -/
theorem exists_topDim_of_not_isClosed (s : Γ(L, ⊤)) (hs : s ≠ 0)
    [Nonempty (zeroScheme X.left L s).subscheme] {q : X.left}
    (hq : q ∈ ((zeroScheme X.left L s).support : Set X.left))
    (hqc : ¬ IsClosed ({q} : Set X.left)) :
    ∃ W : TopDimIntegralSubscheme (structSheaf (zeroScheme X.left L s)),
      (W.1.support : Set X.left) = closure {q} := by
  set E := zeroScheme X.left L s
  have hE1 := dim_zeroScheme hdim L s hs
  let Z := Scheme.IdealSheafData.vanishingIdeal
    (TopologicalSpace.Closeds.closure ({q} : Set X.left))
  have hZs : (Z.support : Set X.left) = closure {q} := by
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have hsub : closure {q} ⊆ (E.support : Set X.left) :=
    E.support.isClosed.closure_subset_iff.2 (Set.singleton_subset_iff.2 hq)
  have hsupp : _root_.SheafOfModules.supp (structSheaf E) = (E.support : Set X.left) := by
    rw [Stacks.Chow.supp_pushforwardStructureSheaf, Scheme.IdealSheafData.range_subschemeι]
  have hEdim : topologicalKrullDim (E.support : Set X.left) = ((1 : ℕ) : WithBot ℕ∞) := by
    rw [← Scheme.IdealSheafData.range_subschemeι, topologicalKrullDim_range_eq, hE1]
  have hle : topologicalKrullDim (closure ({q} : Set X.left)) ≤ ((1 : ℕ) : WithBot ℕ∞) :=
    hEdim ▸ (Topology.IsEmbedding.inclusion hsub).isInducing.topologicalKrullDim_le
  have hge : ((1 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim (closure ({q} : Set X.left)) := by
    obtain ⟨z, hz, hzc⟩ := isClosed_closure.exists_closed_singleton
      (⟨q, subset_closure rfl⟩ : (closure ({q} : Set X.left)).Nonempty)
    have hne : z ≠ q := fun h => hqc (h ▸ hzc)
    have hss : ({z} : Set X.left) ⊂ closure {q} :=
      (Set.ssubset_iff_of_subset (Set.singleton_subset_iff.2 hz)).2
        ⟨q, subset_closure rfl, fun h => hne (Set.mem_singleton_iff.1 h).symm⟩
    have hu : (Set.univ : Set ({z} : Set X.left)) = {⟨z, rfl⟩} :=
      Set.eq_singleton_iff_unique_mem.2 ⟨trivial, fun a _ => Subtype.ext a.2⟩
    let t : TopologicalSpace.IrreducibleCloseds ({z} : Set X.left) :=
      ⟨Set.univ, hu ▸ isIrreducible_singleton, isClosed_univ⟩
    have := succ_le_topologicalKrullDim_of_ssubset hzc isIrreducible_singleton.closure hss
      (RelSeries.singleton _ t)
    simpa using this
  have hcl : topologicalKrullDim (closure ({q} : Set X.left)) = ((1 : ℕ) : WithBot ℕ∞) :=
    le_antisymm hle hge
  have : IsIntegral Z.subscheme := Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal_closure
      q
  refine ⟨⟨Z, inferInstance, ?_, ?_⟩, hZs⟩
  · rw [hZs, hsupp]; exact hsub
  · rw [← topologicalKrullDim_range_eq Z.subschemeι, Scheme.IdealSheafData.range_subschemeι, hZs,
      hcl, hsupp, hEdim]

omit [GrpObj X] [IsAbelianVariety ℂ X] in
/-- **Through a closed point passes a member of `|L|`**, when `h⁰(L) ≥ 2`: two sections are
combined so that their value at the point cancels. -/
theorem exists_vanishing_section [FiniteDimensional ℂ (globalSections ℂ X.hom L)]
    (hsm : Smooth X.hom)
    (hr : 2 ≤ Module.finrank ℂ (globalSections ℂ X.hom L)) {y : X.left}
    (hy : IsClosed ({y} : Set X.left)) :
    ∃ w : (GenericAlg.sectionsFamily X L).V, w ≠ 0 ∧
      y ∈ (GenericAlg.sectionsFamily X L).divisorSet w := by
  classical
  set D := GenericAlg.sectionsFamily X L
  obtain ⟨c, -, hyc⟩ := D.exists_chart_le ⊤ y trivial
  let : Algebra ℂ Γ(c.U.toScheme, ⊤) := (FamilyDivisors.chartRingHom c.U).toAlgebra
  have : Smooth D.toBase := hsm
  have : Algebra.Smooth ℂ Γ(c.U.toScheme, ⊤) :=
    RingHom.smooth_algebraMap.1 (CharZeroBertini.smooth_chartRingHom D c.U)
  let y' : c.U.toScheme := ⟨y, hyc⟩
  let P : Ideal Γ(c.U.toScheme, ⊤) := (c.U.toScheme.toSpecΓ y').asIdeal
  have hPmax : P.IsMaximal := by
    have h2 : (c.U.ι : c.U.toScheme → D.X) ⁻¹' {c.U.ι y'} = {y'} := by
      ext a
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact c.U.ι.isOpenEmbedding.injective.eq_iff
    have hcly : IsClosed ({y'} : Set c.U.toScheme) := by
      rw [← h2]
      exact hy.preimage c.U.ι.continuous
    let hom := Scheme.homeoOfIso c.U.toScheme.isoSpec
    have h3 := hom.isClosedMap _ hcly
    rw [Set.image_singleton] at h3
    have h4 : hom y' = c.U.toScheme.toSpecΓ y' := by
      rw [← Scheme.isoSpec_hom]
      rfl
    rw [h4] at h3
    exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).1 h3
  obtain ⟨r, hr1, hr0⟩ := SimpleBertini.exists_residue (k := ℂ) P
  have hralg : ∀ a : ℂ, r (algebraMap ℂ Γ(c.U.toScheme, ⊤) a) = a := by
    intro a
    by_contra hne
    have h := hr1 (algebraMap ℂ Γ(c.U.toScheme, ⊤) a)
    rw [← map_sub] at h
    have hu : IsUnit (algebraMap ℂ Γ(c.U.toScheme, ⊤) (a - r (algebraMap ℂ _ a))) :=
      (isUnit_iff_ne_zero.2 (sub_ne_zero.2 (Ne.symm hne))).map _
    exact hPmax.ne_top (P.eq_top_of_isUnit_mem h hu)
  have hmem : ∀ w : D.V, FamilyDivisors.chartFunction c.triv w ∈ P → y ∈ D.divisorSet w := by
    intro w hw
    have := (FamilyDivisors.mem_divisorSet_iff c.triv w y').2 (by
      rw [← Scheme.toSpecΓ_preimage_zeroLocus]
      exact (PrimeSpectrum.mem_zeroLocus (c.U.toScheme.toSpecΓ y') _).2
        (Set.singleton_subset_iff.2 hw))
    exact this
  have hsmul : ∀ (a : ℂ) (w : D.V), FamilyDivisors.chartFunction c.triv (a • w) =
      algebraMap ℂ Γ(c.U.toScheme, ⊤) a * FamilyDivisors.chartFunction c.triv w :=
    fun a w => FamilyDivisors.chartFunction_smul c.triv a w
  have hrD : 2 ≤ Module.finrank D.k D.V := hr
  let i0 : Fin (Module.finrank D.k D.V) := ⟨0, by omega⟩
  let i1 : Fin (Module.finrank D.k D.V) := ⟨1, by omega⟩
  let f := fun w : D.V => FamilyDivisors.chartFunction c.triv w
  set a0 := r (f (D.basis i0))
  set a1 := r (f (D.basis i1))
  by_cases h0 : a0 = 0 ∧ a1 = 0
  · exact ⟨D.basis i0, D.basis.ne_zero i0, hmem _ ((hr0 _).1 h0.1)⟩
  · refine ⟨a1 • D.basis i0 - a0 • D.basis i1, ?_, hmem _ ((hr0 _).1 ?_)⟩
    · intro hz
      have hli : LinearIndependent ℂ ![D.basis i0, D.basis i1] := by
        have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
        have := D.basis.linearIndependent.comp ![i0, i1] (by
          intro a b hab
          fin_cases a <;> fin_cases b
          · rfl
          · exact absurd hab h01
          · exact absurd hab.symm h01
          · rfl)
        convert this using 1
        ext j
        fin_cases j <;> rfl
      have := (LinearIndependent.pair_iff.1 hli) a1 (-a0) (by
        rw [neg_smul, ← sub_eq_add_neg]; exact hz)
      exact h0 ⟨neg_eq_zero.1 this.2, this.1⟩
    · rw [sub_eq_add_neg, ← neg_smul, FamilyDivisors.chartFunction_add, hsmul, hsmul, map_add,
        map_mul, map_mul, hralg, hralg]
      change a1 * a0 + -a0 * a1 = 0
      ring

end Setting

end AbelianPetri.BasePointsClosedProof

namespace AbelianPetri

open BasePointsClosedProof

/-- **The base points of `|L|` are closed** (no fixed component), in the setting of
`OnEverySetting`. If a base point `x` were not closed, `Γ = {x}⁻` would be a curve component of
every member of `|L|`; members have a single curve component (`topDim_eq`: degrees in `2χ ℕ_{>0}`
summing to `L² = 2χ`), so every member would be supported on `Γ` up to points that, by Krull, lie
on curve components, i.e. on `Γ`. A member through a closed point off `Γ` exists as `h⁰ ≥ 2`. -/
theorem basePointsClosed_of (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]
    (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L)
    (n : ℕ) (hn : 2 ≤ n) (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) :
    BasePointsClosed X L := by
  intro _ x hx
  by_contra hxc
  have hdim' : topologicalKrullDim X.left = ((2 : ℕ) : WithBot ℕ∞) := hdim
  have hr : 2 ≤ Module.finrank ℂ (Stacks.Bertini.globalSections ℂ X.hom L) := by
    rw [GenericAlg.finrank_globalSections hh0]; exact hn
  have hsm : Smooth X.hom := smooth_hom X
  have hB : ∀ w : Γ(L, ⊤), x ∈ ((zeroScheme X.left L w).support : Set X.left) := fun w =>
      Set.mem_iInter.1 hx w
  -- a member `C₀` of `|L|`
  obtain ⟨z0, -, hz0⟩ := isClosed_univ.exists_closed_singleton (Set.univ_nonempty (α := X.left))
  obtain ⟨w0, hw0, -⟩ := exists_vanishing_section L hsm hr hz0
  have hne0 : ∀ w : Γ(L, ⊤), x ∈ ((zeroScheme X.left L w).support : Set X.left) →
      Nonempty (zeroScheme X.left L w).subscheme := fun w hw => by
    rw [← Scheme.IdealSheafData.range_subschemeι] at hw
    obtain ⟨a, -⟩ := hw
    exact ⟨a⟩
  have := hne0 w0 (hB w0)
  have hΓ : closure ({x} : Set X.left) ≠ Set.univ := by
    intro h
    refine support_ne_univ_of_dim _ (dim_zeroScheme hdim' L w0 hw0) (by norm_num) hdim' ?_
    exact Set.eq_univ_of_univ_subset
        (h ▸ (zeroScheme X.left L w0).support.isClosed.closure_subset_iff.2
      (Set.singleton_subset_iff.2 (hB w0)))
  -- a closed point `y ∉ Γ` and a member `C` through it
  obtain ⟨y, hyΓ, hycl⟩ := nonempty_inter_closedPoints (Z := (closure ({x} : Set X.left))ᶜ)
    (Set.nonempty_compl.2 hΓ) isClosed_closure.isOpen_compl.isLocallyClosed
  have hycl' : IsClosed ({y} : Set X.left) := hycl
  obtain ⟨w, hw, hyw⟩ := exists_vanishing_section L hsm hr hycl'
  have := hne0 w (hB w)
  obtain ⟨ξ, hξE, hξy, hξco⟩ := exists_generalization hdim' L w hw hyw
  have hξc : ¬ IsClosed ({ξ} : Set X.left) := by
    intro h
    have hyξ : y = ξ := by
      have := specializes_iff_mem_closure.1 hξy
      rw [h.closure_eq] at this
      exact this
    have h2 := coheight_eq_two_of_isClosed hdim' hycl'
    rw [hyξ] at h2
    rw [h2] at hξco
    exact absurd hξco (by decide)
  obtain ⟨Wξ, hWξ⟩ := exists_topDim_of_not_isClosed hdim' L w hw hξE hξc
  obtain ⟨Wx, hWx⟩ := exists_topDim_of_not_isClosed hdim' L w hw (hB w) hxc
  have heq := topDim_eq hdim' L hamp hNS w hw Wξ Wx
  have hy : y ∈ closure ({ξ} : Set X.left) := specializes_iff_mem_closure.1 hξy
  rw [← hWξ, heq, hWx] at hy
  exact hyΓ hy

/-- **`BaseLocus` on the setting**, from `BaseLengthBound` and `KLTranslations` alone:
`BasePointsClosed` is now proved. -/
theorem baseLocus_of_setting (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]
    (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L)
    (n : ℕ) (hn : 2 ≤ n) (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (hlen : BaseLengthBound X L n) (hK : KLTranslations X L n) : BaseLocus X L n :=
  baseLocus_of X L n (basePointsClosed_of X hdim L hamp n hn hh0 hNS) hlen hK

end AbelianPetri
