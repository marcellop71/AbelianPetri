/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Rank.Hypotheses
import AbelianPetri.Rank.RationalVertical

/-!
# Zero-sum for gonal curves of degree `2`, and verticality in degree `1`

`X` is an abelian surface over `ℂ`, `L` an invertible sheaf with `K(L)` finite, and
`Z₀ ⊂ X × 𝔸¹` a closed set with `IsGonal X L k Z₀` (`Rank/Hypotheses.lean`). This file treats
`k = 1` and `k = 2` only (k = 2 plan, W2c).

## What is proved

* `eq_of_classes_eventually_eq`: a closed `Γ ⊂ X × 𝔸¹`, integral with its reduced structure,
  with finite fibres, points over infinitely many `l`, and all the points of its fibre over all
  but finitely many `l` in one class of `Pic⁰`, is vertical: all its `ℂ`-points have the same
  `X`-coordinate. Two points of a general fibre differ by an element of `K(L)`, which then
  stabilises `Γ` (`exists_finite_mem_stab_of_finite`: in a finite group, `g Γ ⊆ Γ` gives
  `g Γ = Γ`, so no ambient `K(L)`-stable set is needed); hence `[ℂ(Γ) : ℂ(l)] ≤ |H|`, `Γ` is a
  rational quotient (`isRationalQuotient_of_finrank_le`), and
  `isVertical_of_rationalQuotient_translations` applies.
* `IsGonal.vertical_of_one`: `IsGonal X L 1 Z₀` with `Z₀` integral gives `Z₀` vertical.
* `IsGonal.zeroSum_two`: `IsGonal X L 2 Z₀` gives, for all but finitely many `l`,
  `fibreClasses X L Z₀ l = {c, -c}`. `Z₀` need not be integral. The proof works in the chart at
  `l = ∞` throughout. With `Z^∞` the closed set of the field `infty`, the pairs
  `{(a, a', u) : (a, u), (a', u) ∈ Z^∞}` form a closed set of `(X × X) × 𝔸¹` (`pairSet`), a
  finite union of irreducible closed sets `T`. For each `T` with points over infinitely many `u`
  and not contained in the closed set of pairs of equal classes (`diagSet`), the image `Γ` of `T`
  under `(a, a', u) ↦ (a a', u)` is closed (`X × X` proper, `isClosedMap_famHom`) and
  irreducible, and its general fibre lies in one class (the sum of the two classes of the fibre
  of `Z₀` over `u⁻¹`), so `Γ` is vertical. The image of `T` in `𝔸¹` is closed and infinite, so
  `T` has a point over `u = 0` (`exists_ptIn_zero`), where both coordinates lie in `K(L)` (field
  `infty`). Hence the constant `X`-coordinate of `Γ` lies in `K(L)`, and every pair of different
  classes on `T` has classes adding up to `0`. A general fibre of `Z₀` has two classes `x ≠ y`;
  the corresponding pair lies on one of the `T`, so `y = -x`.
* Tools: `famHom f = f × 𝟙` for `f : Y ⟶ X` (`famHom_pt`, `isClosedMap_famHom`), `ptIn_pairSet`,
  `ptIn_diagSet`, `comp_mul_eq`, `add_eq_add_of_ncard_eq_two`.

## What is not proved

* General `k`: only `k ∈ {1, 2}`.
* `vertical_of_one` does not conclude a contradiction: excluding `k = 1` (the vertical line
  lies over `K(L)`, against `degree`) needs the `φ`-tied `InftyChart.mem_kernelSet_of_vertical`
  and is left to `GonalTwo.lean`. The field `birational` of `IsGonal` is not used anywhere here,
  and `infty` only in `zeroSum_two`.
* Nothing about the `K(L) ⋊ {±1}`-saturation of `Z₀` or `IsRationalQuotient` for it (W3a).
* `K(L)` finite is a hypothesis (`hK`), as in `IncidenceAction.lean`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory TopologicalSpace
open CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace AbelianPetri.Rank

open PencilFamily PencilIncidence DegreeGMinusOne IncidenceScheme IncidenceAction
  IncidenceRational PencilIncidenceFibres

/-! ### `f × 𝟙` for a morphism between two schemes over `ℂ` -/

section FamHom

variable {X Y : Over (Spec (.of ℂ))}

/-- `f × 𝟙 : Y × 𝔸¹ ⟶ X × 𝔸¹`. -/
noncomputable def famHom (f : Y ⟶ X) : fam Y ⟶ fam X :=
  pullback.map Y.hom aff1Str X.hom aff1Str f.left (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans (Over.w f).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

@[reassoc]
theorem famHom_famX (f : Y ⟶ X) : famHom f ≫ famX X = famX Y ≫ f.left :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem famHom_famA (f : Y ⟶ X) : famHom f ≫ famA X = famA Y :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

theorem incPt_famHom (f : Y ⟶ X) (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ Y) (l : ℂ) :
    incPt a l ≫ famHom f = incPt (a ≫ f) l := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, famHom_famX, incPt_famX_assoc, incPt_famX, Over.comp_left]
  · rw [Category.assoc, famHom_famA, incPt_famA, incPt_famA]

/-- `f × 𝟙` sends the point `(a, l)` to `(a ≫ f, l)`. -/
theorem famHom_pt (f : Y ⟶ X) (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ Y) (l : ℂ) :
    (famHom f).base (pt a l) = pt (a ≫ f) l :=
  congrArg (fun k : Spec (.of ℂ) ⟶ fam X => k.base (IsLocalRing.closedPoint ℂ))
    (incPt_famHom f a l)

/-- `f × 𝟙` is a closed map when `Y` is proper and `X` separated. -/
theorem isClosedMap_famHom [IsProper Y.hom] [IsSeparated X.hom] (f : Y ⟶ X) :
    IsClosedMap (famHom f).base := by
  have : UniversallyClosed (famHom f ≫ famA X) := by
    rw [famHom_famA]
    infer_instance
  have := UniversallyClosed.of_comp_of_isSeparated (famHom f) (famA X)
  exact (famHom f).isClosedMap

end FamHom

/-! ### A curve whose general fibre lies in one class is vertical -/

section Vertical

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L]

omit [GrpObj X] [IsAbelianVariety ℂ X] in
/-- In a finite group acting on `X × 𝔸¹`, an element sending a closed set into itself
stabilises it: its inverse is one of its powers. -/
theorem mem_stab_of_image_subset_of_finite {G : Type*} [Group G] [Finite G]
    (ρ : G →* Aut (fam X)) {Z : Closeds (fam X)} {g : G}
    (hg : (ρ g).asIso.hom.base '' (Z : Set (fam X)) ⊆ Z) : g ∈ stab ρ Z := by
  have hpow : ∀ m : ℕ, (ρ (g ^ m)).asIso.hom.base '' (Z : Set (fam X)) ⊆ Z := by
    intro m
    induction m with
    | zero =>
      rintro _ ⟨y, hy, rfl⟩
      rw [pow_zero, ρ_one_apply]
      exact hy
    | succ m ih =>
      rintro _ ⟨y, hy, rfl⟩
      rw [pow_succ, ρ_mul_apply]
      exact ih ⟨_, hg ⟨y, hy, rfl⟩, rfl⟩
  have hinv : g ^ (orderOf g - 1) = g⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos g), pow_orderOf_eq_one]
  refine (mem_stab ρ).2 (subset_antisymm hg fun y hy => ⟨(ρ g⁻¹).asIso.hom.base y, ?_, ?_⟩)
  · rw [← hinv]
    exact hpow _ ⟨y, hy, rfl⟩
  · rw [← ρ_mul_apply, mul_inv_cancel, ρ_one_apply]

/-- Outside finitely many `l`, an element of a finite group sending a point of the irreducible
`Z₀` over `l` into `Z₀` stabilises `Z₀`. -/
theorem exists_finite_mem_stab_of_finite {G : Type*} [Group G] [Finite G]
    (ρ : G →* Aut (fam X)) (Z₀ : Closeds (fam X)) [IsIntegral (redSub Z₀)]
    (hfin : ∀ l : ℂ, {a | PtIn X Z₀ a l}.Finite) :
    ∃ B : Set ℂ, B.Finite ∧ ∀ (g : G) (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (l : ℂ), l ∉ B →
      PtIn X Z₀ a l → (ρ g).asIso.hom.base (pt a l) ∈ (Z₀ : Set (fam X)) → g ∈ stab ρ Z₀ := by
  let C : G → Closeds (fam X) := fun g =>
    ⟨(Z₀ : Set (fam X)) ∩ (ρ g).asIso.hom.base ⁻¹' (Z₀ : Set (fam X)),
      Z₀.isClosed.inter (Z₀.isClosed.preimage (ρ g).asIso.hom.continuous)⟩
  have hCne : ∀ g, g ∉ stab ρ Z₀ → C g ≠ Z₀ := by
    intro g hg h
    refine hg (mem_stab_of_image_subset_of_finite ρ ?_)
    rintro _ ⟨y, hy, rfl⟩
    have hy' : y ∈ (C g : Set (fam X)) := h ▸ hy
    exact hy'.2
  refine ⟨⋃ g ∈ {g : G | g ∉ stab ρ Z₀}, {l : ℂ | ∃ a, PtIn X (C g) a l},
    (Set.toFinite _).biUnion fun g hg =>
      finite_ptIn_of_lt Z₀ hfin (C g) (fun y hy => hy.1) (hCne g hg), ?_⟩
  intro g a l hl ha hga
  by_contra hg
  exact hl (Set.mem_biUnion (show g ∈ {g : G | g ∉ stab ρ Z₀} from hg) ⟨a, ha, hga⟩)

/-- **A curve in `X × 𝔸¹` whose general fibre lies in one class of `Pic⁰` is vertical.** Let
`Γ ⊂ X × 𝔸¹` be closed, integral with its reduced structure, with finite fibres and points over
infinitely many `l`, and suppose that for all but finitely many `l` all the points of `Γ` over
`l` have the same class `φ_L(a)`. Then all the `ℂ`-points of `Γ` have the same `X`-coordinate.

Two points of a general fibre differ by an element of `K(L)` that stabilises `Γ`
(`exists_finite_mem_stab_of_finite`), so the general fibre is one orbit of the stabiliser,
`[ℂ(Γ) : ℂ(l)] ≤ |H|` (`IncidenceDegree.finrank_adjoin_coordOf_le`), `ℂ(Γ)^H = ℂ(l)`
(`isRationalQuotient_of_finrank_le`), and `Γ` is vertical
(`isVertical_of_rationalQuotient_translations`). -/
theorem eq_of_classes_eventually_eq (hdim : topologicalKrullDim X.left = 2)
    (hK : (KL.kernelSet X L).Finite) (Γ : Closeds (fam X)) [IsIntegral (redSub Γ)]
    (hfin : ∀ l : ℂ, {a | PtIn X Γ a l}.Finite) (hinf : {l : ℂ | ∃ a, PtIn X Γ a l}.Infinite)
    (hone : ∀ᶠ l in Filter.cofinite, ∀ a a' : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X,
      PtIn X Γ a l → PtIn X Γ a' l → KL.phi X L a = KL.phi X L a')
    {a a' : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X} {l l' : ℂ} (ha : PtIn X Γ a l)
    (ha' : PtIn X Γ a' l') : a = a' := by
  have : Finite (klSubgroup X L) := hK.to_subtype
  have := isDominant_redA Γ hinf
  obtain ⟨B, hB, hstab⟩ := exists_finite_mem_stab_of_finite (transFam X (klSubgroup X L)) Γ hfin
  have hB₀ := Filter.eventually_cofinite.1 hone
  have hcard : ∀ l, l ∈ (B ∪ {l | ¬∀ a a' : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X,
      PtIn X Γ a l → PtIn X Γ a' l → KL.phi X L a = KL.phi X L a'})ᶜ →
      {a | PtIn X Γ a l}.ncard ≤ Nat.card (actGroup (transFam X (klSubgroup X L)) Γ) := by
    intro l hl
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hl
    rcases Set.eq_empty_or_nonempty {a | PtIn X Γ a l} with he | ⟨a₀, ha₀⟩
    · rw [he, Set.ncard_empty]
      exact Nat.zero_le _
    · have hinj : Function.Injective fun a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X => pt a l :=
        fun a a' haa => (incPt_apply_injective haa).1
      have hw : pt a₀ l ∈ Set.range (redι Γ).base := by
        rw [range_redι]
        exact ha₀
      obtain ⟨w₀, hw₀⟩ := hw
      rw [← Set.ncard_image_of_injective _ hinj, ← Set.ncard_univ]
      refine (Set.ncard_le_ncard (t := (fun σ : actGroup (transFam X (klSubgroup X L)) Γ =>
        (redι Γ).base (σ.1.asIso.hom.base w₀)) '' Set.univ) ?_ (Set.toFinite _)).trans
        (Set.ncard_image_le (Set.toFinite _))
      rintro _ ⟨b, hb, rfl⟩
      have hk : b⁻¹ * a₀ ∈ klSubgroup X L := by
        rw [mem_klSubgroup, KL.phi_mul, phi_inv, hl.2 b a₀ hb ha₀, neg_add_cancel]
      let k : klSubgroup X L := ⟨b⁻¹ * a₀, hk⟩
      have hkpt : (transFam X (klSubgroup X L) k).asIso.hom.base (pt a₀ l) = pt b l := by
        rw [transFam_pt]
        change pt (a₀ * (b⁻¹ * a₀)⁻¹) l = pt b l
        rw [mul_inv_rev, inv_inv, mul_inv_cancel_left]
      have hg := hstab k a₀ l hl.1 ha₀ (hkpt ▸ hb)
      refine ⟨⟨resAut _ Γ ⟨k, hg⟩, ⟨k, hg⟩, rfl⟩, Set.mem_univ _, ?_⟩
      change (redι Γ).base ((resAut _ Γ ⟨k, hg⟩).asIso.hom.base w₀) = pt b l
      rw [resAut_apply, hw₀]
      exact hkpt
  have hA := actGroup_redA (transFam X (klSubgroup X L)) Γ (transFam_famA X (klSubgroup X L))
  have hfd := finiteDimensional_adjoin_coordOf (redA Γ) (finite_functionField Γ hfin)
  have hrat : IsRationalQuotient (redA Γ) (actGroup (transFam X (klSubgroup X L)) Γ) :=
    isRationalQuotient_of_finrank_le (redA Γ) _ hA hfd
      (IncidenceDegree.finrank_adjoin_coordOf_le Γ _ _ (hB.union hB₀).infinite_compl
        fun l hl => by
          rw [← (hfin l).cast_ncard_eq]
          exact_mod_cast hcard l hl)
  exact isVertical_of_rationalQuotient_translations hdim (klSubgroup X L) Γ hfin hrat ha ha'

end Vertical

/-! ### Degree `1`: vertical -/

section One

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L] {Z₀ : Closeds (fam X)}

/-- **A gonal curve of degree `1` is vertical**: if `Z₀` is integral and `IsGonal X L 1 Z₀`, all
its `ℂ`-points have the same `X`-coordinate. (`infty` and `birational` are not used; with the
`X`-coordinate `a` fixed, `NoGonalSecondHomAt` then needs `a ∈ K(L)`, against `degree`: that is
`InftyChart.mem_kernelSet_of_vertical`, not done here.) -/
theorem IsGonal.vertical_of_one (hdim : topologicalKrullDim X.left = 2)
    (hK : (KL.kernelSet X L).Finite) [IsIntegral (redSub Z₀)] (h : IsGonal X L 1 Z₀)
    {a a' : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X} {l l' : ℂ} (ha : PtIn X Z₀ a l)
    (ha' : PtIn X Z₀ a' l') : a = a' := by
  refine eq_of_classes_eventually_eq hdim hK Z₀ h.fibre_finite h.dominant
    (h.degree.mono fun l hl b b' hb hb' => ?_) ha ha'
  obtain ⟨c, hc⟩ := Set.ncard_eq_one.1 hl.1
  have h1 : KL.phi X L b ∈ fibreClasses X L Z₀ l := ⟨b, hb, rfl⟩
  have h2 : KL.phi X L b' ∈ fibreClasses X L Z₀ l := ⟨b', hb', rfl⟩
  rw [hc, Set.mem_singleton_iff] at h1 h2
  rw [h1, h2]

end One

/-! ### Pairs of points of a fibre -/

section Pairs

variable {X : Over (Spec (.of ℂ))}

variable (X) in
/-- The closed set `{(a, a', u) : (a, u) ∈ Z, (a', u) ∈ Z}` of `(X × X) × 𝔸¹`. -/
def pairSet (Z : Closeds (fam X)) : Closeds (fam (X ⊗ X)) :=
  ⟨(famHom (fst X X)).base ⁻¹' (Z : Set (fam X)) ∩ (famHom (snd X X)).base ⁻¹' (Z : Set (fam X)),
    (Z.isClosed.preimage (famHom _).continuous).inter (Z.isClosed.preimage (famHom _).continuous)⟩

theorem ptIn_pairSet (Z : Closeds (fam X)) (q : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X ⊗ X) (u : ℂ) :
    PtIn (X ⊗ X) (pairSet X Z) q u ↔ PtIn X Z (q ≫ fst X X) u ∧ PtIn X Z (q ≫ snd X X) u := by
  change (famHom (fst X X)).base (pt q u) ∈ (Z : Set (fam X)) ∧
    (famHom (snd X X)).base (pt q u) ∈ (Z : Set (fam X)) ↔ _
  rw [famHom_pt, famHom_pt]
  rfl

/-- A point of `X × X` is determined by its two coordinates. -/
theorem pair_injective :
    Function.Injective fun q : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X ⊗ X => (q ≫ fst X X, q ≫ snd X X) :=
  fun _ _ h => CartesianMonoidalCategory.hom_ext _ _ (congrArg Prod.fst h) (congrArg Prod.snd h)

variable [GrpObj X]

/-- The product of the two coordinates. -/
theorem comp_mul_eq (q : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X ⊗ X) :
    q ≫ MonObj.mul = (q ≫ fst X X) * (q ≫ snd X X) := by
  rw [Hom.mul_def, ← comp_lift, lift_fst_snd, Category.comp_id]

/-- The quotient of the two coordinates. -/
theorem comp_div_eq (q : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X ⊗ X) :
    q ≫ (lift (fst X X ≫ GrpObj.inv) (snd X X) ≫ MonObj.mul) =
      (q ≫ fst X X)⁻¹ * (q ≫ snd X X) := by
  rw [← Category.assoc, comp_lift, Hom.mul_def, Hom.inv_def, Category.assoc]

variable [IsAbelianVariety ℂ X] (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]

/-- The closed set of pairs `(a, a', u)` with `a⁻¹ a' ∈ K(L)`, i.e. `φ_L(a) = φ_L(a')`. -/
def diagSet (hK : (KL.kernelSet X L).Finite) : Closeds (fam (X ⊗ X)) :=
  ⟨(famHom (lift (fst X X ≫ GrpObj.inv) (snd X X) ≫ MonObj.mul) ≫ famX X).base ⁻¹'
      ⋃ κ ∈ KL.kernelSet X L, {κ.left.base (IsLocalRing.closedPoint ℂ)},
    (hK.isClosed_biUnion fun κ _ =>
      (pointEquivClosedPoint X.hom ⟨κ.left, Over.w κ⟩).2).preimage (Scheme.Hom.continuous _)⟩

theorem ptIn_diagSet (hK : (KL.kernelSet X L).Finite) (q : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X ⊗ X)
    (u : ℂ) : PtIn (X ⊗ X) (diagSet L hK) q u ↔
      KL.phi X L (q ≫ fst X X) = KL.phi X L (q ≫ snd X X) := by
  have e1 : (famHom (lift (fst X X ≫ GrpObj.inv) (snd X X) ≫ MonObj.mul) ≫ famX X).base
      (pt q u) = ((q ≫ fst X X)⁻¹ * (q ≫ snd X X)).left.base (IsLocalRing.closedPoint ℂ) := by
    rw [Scheme.Hom.comp_apply, famHom_pt, comp_div_eq]
    exact congrArg (fun k : Spec (.of ℂ) ⟶ X.left => k.base (IsLocalRing.closedPoint ℂ))
      (incPt_famX _ u)
  have e2 : ∀ b : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X,
      b ∈ KL.kernelSet X L ↔ KL.phi X L b = 0 := KL.mem_kernelSet_iff X L
  change (famHom (lift (fst X X ≫ GrpObj.inv) (snd X X) ≫ MonObj.mul) ≫ famX X).base
    (pt q u) ∈ (⋃ κ ∈ KL.kernelSet X L, {κ.left.base (IsLocalRing.closedPoint ℂ)} :
      Set X.left) ↔ _
  rw [e1, Set.mem_iUnion₂]
  constructor
  · rintro ⟨κ, hκ, hb⟩
    have h1 : ((q ≫ fst X X)⁻¹ * (q ≫ snd X X)).left = κ.left :=
      ext_of_apply_closedPoint_eq X.hom (Over.w _) (Over.w κ) hb
    have h2 : (q ≫ fst X X)⁻¹ * (q ≫ snd X X) = κ := Over.OverMorphism.ext h1
    rw [e2, ← h2, KL.phi_mul, phi_inv] at hκ
    exact (neg_add_eq_zero.1 hκ)
  · intro h
    refine ⟨_, ?_, rfl⟩
    rw [e2, KL.phi_mul, phi_inv, h, neg_add_cancel]

end Pairs

/-! ### Degree `2`: zero-sum -/

section Two

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L] {Z₀ : Closeds (fam X)}

/-- In a set with two elements, two pairs of different elements have the same sum. -/
theorem add_eq_add_of_ncard_eq_two {A : Type*} [AddCommMonoid A] {S : Set A} (hS : S.ncard = 2)
    {x y x' y' : A} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) (hx' : x' ∈ S) (hy' : y' ∈ S)
    (hxy' : x' ≠ y') : x + y = x' + y' := by
  obtain ⟨s, t, -, rfl⟩ := Set.ncard_eq_two.1 hS
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy hx' hy'
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hx' with rfl | rfl <;>
    rcases hy' with rfl | rfl <;>
    first | exact absurd rfl hxy | exact absurd rfl hxy' | rfl | exact add_comm _ _

/-- A point of a closed set `T ⊂ (X × X) × 𝔸¹` over `u = 0`, when `T` has points over infinitely
many `u`: the image of `T` in `𝔸¹` is closed (`X × X` is proper). -/
theorem exists_ptIn_zero (T : Closeds (fam (X ⊗ X)))
    (hinf : {u : ℂ | ∃ q, PtIn (X ⊗ X) T q u}.Infinite) : ∃ q, PtIn (X ⊗ X) T q 0 := by
  have hcl : IsClosed ((famA (X ⊗ X)).base '' (T : Set (fam (X ⊗ X)))) :=
    (famA (X ⊗ X)).isClosedMap _ T.isClosed
  have huniv := eq_univ_of_infinite_aff1Pt _ hcl (hinf.mono (by
    rintro u ⟨q, hq⟩
    exact ⟨_, hq, famA_incPt_apply q u⟩))
  have h0 : (aff1Pt 0).base (IsLocalRing.closedPoint ℂ) ∈
      (famA (X ⊗ X)).base '' (T : Set (fam (X ⊗ X))) := huniv ▸ Set.mem_univ _
  have : JacobsonSpace (fam (X ⊗ X)) :=
    LocallyOfFiniteType.jacobsonSpace (famX (X ⊗ X) ≫ (X ⊗ X).hom)
  obtain ⟨y, ⟨hyT, hy0⟩, hycl⟩ := nonempty_inter_closedPoints
    (Z := (T : Set (fam (X ⊗ X))) ∩
      (famA (X ⊗ X)).base ⁻¹' {(aff1Pt 0).base (IsLocalRing.closedPoint ℂ)})
    (by obtain ⟨y, hy, hy'⟩ := h0; exact ⟨y, hy, hy'⟩)
    (T.isClosed.inter ((isClosed_aff1Pt 0).preimage (famA _).continuous)).isLocallyClosed
  obtain ⟨q, u, rfl⟩ := exists_incPt_of_isClosed y (mem_closedPoints_iff.1 hycl)
  have hu : u = 0 := aff1Pt_apply_injective ((famA_incPt_apply q u).symm.trans hy0)
  exact ⟨q, hu ▸ hyT⟩

/-- **Zero-sum for a gonal curve of degree `2`.** If `IsGonal X L 2 Z₀`, then for all but
finitely many `l` the two classes of the fibre over `l` are `c` and `-c`. -/
theorem IsGonal.zeroSum_two (hdim : topologicalKrullDim X.left = 2)
    (hK : (KL.kernelSet X L).Finite) (h : IsGonal X L 2 Z₀) :
    ∀ᶠ l in Filter.cofinite, ∃ c, fibreClasses X L Z₀ l = {c, -c} := by
  obtain ⟨Zinf, hZinf, hZinf0⟩ := h.infty
  have hfinInf : ∀ u : ℂ, {a | PtIn X Zinf a u}.Finite := by
    intro u
    by_cases hu : u = 0
    · subst hu
      exact hK.subset fun a ha => hZinf0 a ha
    · exact (h.fibre_finite u⁻¹).subset fun a ha => (hZinf a u hu).1 ha
  have hfin₂ : ∀ u : ℂ, {q | PtIn (X ⊗ X) (pairSet X Zinf) q u}.Finite := by
    intro u
    refine (((hfinInf u).prod (hfinInf u)).preimage pair_injective.injOn).subset ?_
    intro q hq
    exact (ptIn_pairSet Zinf q u).1 hq
  set Bdeg := {l : ℂ | ¬((fibreClasses X L Z₀ l).ncard = 2 ∧
    (0 : Stacks.Picard.ofScheme X.left) ∉ fibreClasses X L Z₀ l)} with hBdeg_def
  have hBdeg : Bdeg.Finite := Filter.eventually_cofinite.1 h.degree
  /- the classes of a pair of different classes over `u ≠ 0`, `u⁻¹ ∉ Bdeg`, add up to the sum of
  the two classes of the fibre of `Z₀` over `u⁻¹` -/
  have hsum : ∀ (q q' : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X ⊗ X) (u : ℂ), u ≠ 0 → u⁻¹ ∉ Bdeg →
      PtIn (X ⊗ X) (pairSet X Zinf) q u → PtIn (X ⊗ X) (pairSet X Zinf) q' u →
      KL.phi X L (q ≫ fst X X) ≠ KL.phi X L (q ≫ snd X X) →
      KL.phi X L (q' ≫ fst X X) ≠ KL.phi X L (q' ≫ snd X X) →
      KL.phi X L (q ≫ MonObj.mul) = KL.phi X L (q' ≫ MonObj.mul) := by
    intro q q' u hu hB hq hq' hne hne'
    rw [ptIn_pairSet] at hq hq'
    have hmem : ∀ b, PtIn X Zinf b u → KL.phi X L b ∈ fibreClasses X L Z₀ u⁻¹ :=
      fun b hb => ⟨b, (hZinf b u hu).1 hb, rfl⟩
    have h2 : (fibreClasses X L Z₀ u⁻¹).ncard = 2 := by
      by_contra hc
      exact hB fun h' => hc h'.1
    rw [comp_mul_eq, comp_mul_eq, KL.phi_mul, KL.phi_mul]
    exact add_eq_add_of_ncard_eq_two h2 (hmem _ hq.1) (hmem _ hq.2) hne (hmem _ hq'.1)
      (hmem _ hq'.2) hne'
  have : IsLocallyNoetherian (fam (X ⊗ X)) :=
    LocallyOfFiniteType.isLocallyNoetherian (famX (X ⊗ X) ≫ (X ⊗ X).hom)
  obtain ⟨S, hS, hirr, hW⟩ := NoetherianSpace.exists_finite_set_closeds_irreducible
    (pairSet X Zinf)
  /- on each component `T`, outside finitely many `u`, a pair of different classes sums to `0` -/
  have key : ∀ T ∈ S, ∃ B : Set ℂ, B.Finite ∧ ∀ (q : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X ⊗ X) (u : ℂ),
      u ∉ B → PtIn (X ⊗ X) T q u → KL.phi X L (q ≫ fst X X) ≠ KL.phi X L (q ≫ snd X X) →
      KL.phi X L (q ≫ fst X X) + KL.phi X L (q ≫ snd X X) = 0 := by
    intro T hT
    have hTW : T ≤ pairSet X Zinf := hW ▸ le_sSup hT
    have hfinT : ∀ u : ℂ, {q | PtIn (X ⊗ X) T q u}.Finite := fun u =>
      (hfin₂ u).subset fun q hq => hTW hq
    by_cases hinfT : {u : ℂ | ∃ q, PtIn (X ⊗ X) T q u}.Infinite
    swap
    · exact ⟨_, Set.not_infinite.1 hinfT, fun q u hu hq _ => absurd ⟨q, hq⟩ hu⟩
    by_cases hTΔ : T ≤ diagSet L hK
    · exact ⟨∅, Set.finite_empty, fun q u _ hq hne =>
        absurd ((ptIn_diagSet L hK q u).1 (hTΔ hq)) hne⟩
    refine ⟨∅, Set.finite_empty, fun q u _ hq _ => ?_⟩
    have := isIntegral_redSub T (hirr T hT)
    have hUΔ : {u : ℂ | ∃ q, PtIn (X ⊗ X) (T ⊓ diagSet L hK) q u}.Finite :=
      finite_ptIn_of_lt T hfinT (T ⊓ diagSet L hK) inf_le_left
        fun e => hTΔ (e ▸ inf_le_right)
    -- the image `Γ` of `T` under the product
    let m := famHom (MonObj.mul : X ⊗ X ⟶ X)
    let Γ : Closeds (fam X) := ⟨m.base '' (T : Set (fam (X ⊗ X))),
      isClosedMap_famHom _ _ T.isClosed⟩
    have : JacobsonSpace (fam (X ⊗ X)) :=
      LocallyOfFiniteType.jacobsonSpace (famX (X ⊗ X) ≫ (X ⊗ X).hom)
    have hΓpt : ∀ (c : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (u : ℂ),
        PtIn X Γ c u ↔ ∃ q, PtIn (X ⊗ X) T q u ∧ q ≫ MonObj.mul = c := by
      intro c u
      constructor
      · intro hc
        obtain ⟨y, hyT, hy⟩ := hc
        obtain ⟨y', ⟨hyT', hy'⟩, hycl⟩ := nonempty_inter_closedPoints
          (Z := (T : Set (fam (X ⊗ X))) ∩ m.base ⁻¹' {pt c u}) ⟨y, hyT, hy⟩
          (T.isClosed.inter ((isClosed_incPt c u).preimage m.continuous)).isLocallyClosed
        obtain ⟨q, u', rfl⟩ := exists_incPt_of_isClosed y' (mem_closedPoints_iff.1 hycl)
        have e := (famHom_pt _ q u').symm.trans hy'
        obtain ⟨e1, e2⟩ := incPt_apply_injective e
        subst e2
        exact ⟨q, hyT', e1⟩
      · rintro ⟨q, hq, rfl⟩
        exact ⟨_, hq, famHom_pt _ q u⟩
    have hΓirr : IsIrreducible (Γ : Set (fam X)) :=
      (hirr T hT).image _ m.continuous.continuousOn
    have := isIntegral_redSub Γ hΓirr
    have hΓfin : ∀ u : ℂ, {c | PtIn X Γ c u}.Finite := fun u =>
      ((hfinT u).image (· ≫ MonObj.mul)).subset fun c hc => by
        obtain ⟨q, hq, rfl⟩ := (hΓpt c u).1 hc
        exact ⟨q, hq, rfl⟩
    have hΓinf : {u : ℂ | ∃ c, PtIn X Γ c u}.Infinite :=
      hinfT.mono (by
        rintro u ⟨q, hq⟩
        exact ⟨_, (hΓpt _ u).2 ⟨q, hq, rfl⟩⟩)
    have hΓone : ∀ᶠ u in Filter.cofinite, ∀ c c' : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X,
        PtIn X Γ c u → PtIn X Γ c' u → KL.phi X L c = KL.phi X L c' := by
      refine Filter.eventually_cofinite.2 (((hUΔ.union (Set.finite_singleton 0)).union
        (hBdeg.image (·⁻¹))).subset fun u hu => ?_)
      by_contra hgood
      have hΔu : ∀ p, ¬PtIn (X ⊗ X) (T ⊓ diagSet L hK) p u := fun p hp =>
        hgood (Or.inl (Or.inl ⟨p, hp⟩))
      have hu0 : u ≠ 0 := fun h' => hgood (Or.inl (Or.inr h'))
      have hBu : u⁻¹ ∉ Bdeg := fun hb => hgood (Or.inr ⟨u⁻¹, hb, inv_inv u⟩)
      refine hu fun c c' hc hc' => ?_
      obtain ⟨q, hq, rfl⟩ := (hΓpt c u).1 hc
      obtain ⟨q', hq', rfl⟩ := (hΓpt c' u).1 hc'
      have hne : ∀ p, PtIn (X ⊗ X) T p u →
          KL.phi X L (p ≫ fst X X) ≠ KL.phi X L (p ≫ snd X X) := fun p hp he =>
        hΔu p ⟨hp, (ptIn_diagSet L hK p u).2 he⟩
      exact hsum q q' u hu0 hBu (hTW hq) (hTW hq')
        (hne q hq) (hne q' hq')
    obtain ⟨q₀, hq₀⟩ := exists_ptIn_zero T hinfT
    have hq₀' := (ptIn_pairSet Zinf q₀ 0).1 (hTW hq₀)
    have hv := eq_of_classes_eventually_eq hdim hK Γ hΓfin hΓinf hΓone
      ((hΓpt _ u).2 ⟨q, hq, rfl⟩) ((hΓpt _ 0).2 ⟨q₀, hq₀, rfl⟩)
    have h0 := congrArg (KL.phi X L) hv
    rw [comp_mul_eq, comp_mul_eq, KL.phi_mul, KL.phi_mul,
      (KL.mem_kernelSet_iff X L _).1 (hZinf0 _ hq₀'.1),
      (KL.mem_kernelSet_iff X L _).1 (hZinf0 _ hq₀'.2), add_zero] at h0
    exact h0
  choose! B hB hBkey using key
  refine Filter.eventually_cofinite.2 (((hBdeg.union (Set.finite_singleton 0)).union
    ((hS.biUnion fun T hT => hB T hT).image (·⁻¹))).subset fun l hl => ?_)
  by_contra hgood
  have hlB : l ∉ Bdeg := fun h' => hgood (Or.inl (Or.inl h'))
  have hl0 : l ≠ 0 := fun h' => hgood (Or.inl (Or.inr h'))
  have hlT : ∀ T ∈ S, l⁻¹ ∉ B T := fun T hT hb =>
    hgood (Or.inr ⟨l⁻¹, Set.mem_biUnion hT hb, inv_inv l⟩)
  have hl2 : (fibreClasses X L Z₀ l).ncard = 2 := by
    by_contra hc
    exact hlB fun h' => hc h'.1
  obtain ⟨x, y, hxy, hxyS⟩ := Set.ncard_eq_two.1 hl2
  have hx : x ∈ fibreClasses X L Z₀ l := hxyS ▸ Set.mem_insert _ _
  have hy : y ∈ fibreClasses X L Z₀ l := hxyS ▸ Set.mem_insert_of_mem _ rfl
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨a', ha', rfl⟩ := hy
  have hu0 : l⁻¹ ≠ 0 := inv_ne_zero hl0
  have hq : PtIn (X ⊗ X) (pairSet X Zinf) (lift a a') l⁻¹ := by
    rw [ptIn_pairSet, lift_fst, lift_snd]
    exact ⟨(hZinf a _ hu0).2 (by rwa [inv_inv]), (hZinf a' _ hu0).2 (by rwa [inv_inv])⟩
  -- the pair lies on a component `T`
  let U : Closeds (fam (X ⊗ X)) :=
    ⟨⋃ T ∈ S, (T : Set (fam (X ⊗ X))), hS.isClosed_biUnion fun T _ => T.2⟩
  have hU : pairSet X Zinf ≤ U := by
    rw [hW]
    exact sSup_le fun T hT => SetLike.coe_subset_coe.1 (Set.subset_biUnion_of_mem hT)
  obtain ⟨T, hT, hqT⟩ := Set.mem_iUnion₂.1 (show _ ∈ (U : Set (fam (X ⊗ X))) from hU hq)
  have hsum0 := hBkey T hT (lift a a') l⁻¹ (hlT T hT) hqT
    (by rwa [lift_fst, lift_snd])
  rw [lift_fst, lift_snd] at hsum0
  refine hl ⟨KL.phi X L a, ?_⟩
  rw [hxyS, eq_neg_of_add_eq_zero_right hsum0]

end Two

end AbelianPetri.Rank
