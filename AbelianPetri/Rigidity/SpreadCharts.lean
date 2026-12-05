/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Rigidity.AssemblyMain
import AbelianPetri.Rigidity.SpreadAlgebra
import AbelianPetri.Rigidity.FormsAction
import AbelianPetri.OpenPoints

/-!
# Spreading out: (F) ⟹ (D)

`X` an integral scheme over `ℂ`, `K` its function field. The charts of `SpreadAlgebra.lean` are
the rings of functions of finitely many affine opens.

## What is proved

* `chartAlg X U`: the image of `Γ(X, U)` in `K`, a `ℂ`-subalgebra; finitely generated for `U`
  affine and `X` locally of finite type (`chartAlg_fg`), with field of fractions `K`
  (`exists_div_chartAlg`), contained in `𝒪_{X,x}` for `x ∈ U` (`chartAlg_le_localRing`), and
  `𝒪_{X,x}` is a localization of it (`exists_loc_chartAlg`).
* `exists_affine_regular`: two forms regular at `x` are sums of `b d c` with `b`, `c` functions on
  one affine neighbourhood of `x`.
* `descends_localRing`: for `X` integral, locally of finite type over `ℂ` and quasi-compact, a
  basis of `Ω[K⁄ℂ]` regular at every point, on which a countable set `G` of endomorphisms of `K`
  over `ℂ` acts by a common sign, descends to a countable field: `Descends (localRing X) G`.
* `formsDescend_of_formsInvariant_of_countable`: (F) ⟹ (D) on an abelian variety when `K(L)` is
  countable. `formsDescend_of_formsInvariant`: (F) ⟹ (D) in the setting of the theorem (`K(L)`
  is finite: `openKLFinite`). This is the hypothesis `hS` of `rigidity`.
* `rigidity_of_forms`: `rigidity` with `hS` removed: (R) from (F), (Z), (E).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory TopologicalSpace

open KaehlerDifferential

namespace AbelianPetri.Rigidity

section Regular

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The forms `Σ b d c` with `b`, `c` in the subalgebra `A`. -/
noncomputable def regOn (A : Subalgebra k K) : AddSubgroup Ω[K⁄k] :=
  AddSubgroup.closure {η : Ω[K⁄k] | ∃ b ∈ A, ∃ c ∈ A, η = b • D k K c}

theorem regOn_mono {A B : Subalgebra k K} (h : A ≤ B) : regOn A ≤ regOn B :=
  AddSubgroup.closure_mono fun _ ⟨b, hb, c, hc, e⟩ ↦ ⟨b, h hb, c, h hc, e⟩

theorem smul_mem_regOn {A : Subalgebra k K} {a : K} (ha : a ∈ A) {η : Ω[K⁄k]}
    (hη : η ∈ regOn A) : a • η ∈ regOn A := by
  induction hη using AddSubgroup.closure_induction with
  | mem η hη =>
    obtain ⟨b, hb, c, hc, rfl⟩ := hη
    exact AddSubgroup.subset_closure ⟨a * b, mul_mem ha hb, c, hc, (smul_smul a b _)⟩
  | zero => rw [smul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | neg x _ hx => rw [smul_neg]; exact neg_mem hx

end Regular

section Charts

variable (X : Over (Spec (.of ℂ))) [IsIntegral X.left]

attribute [local instance] functionFieldAlgebra

/-- The constant functions on an open of `X`. -/
noncomputable def constOn (U : X.left.Opens) : ℂ →+* Γ(X.left, U) :=
  ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ X.hom.appLE ⊤ U (InvariantForms.le_pre X.hom U)).hom

/-- The constant functions on `U` are the constants of the function field. -/
theorem germToFunctionField_constOn (U : X.left.Opens) [Nonempty U] (c : ℂ) :
    (X.left.germToFunctionField U).hom (constOn X U c) = algebraMap ℂ X.left.functionField c := by
  have h : X.hom.appLE ⊤ U (InvariantForms.le_pre X.hom U) ≫ X.left.germToFunctionField U =
      X.hom.appTop ≫ X.left.germToFunctionField ⊤ := by
    rw [Scheme.Hom.appLE, Category.assoc]
    congr 1
    exact TopCat.Presheaf.germ_res _ _ _ _
  exact congrArg (fun k ↦ ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ k).hom c) h

/-- **A chart**: the functions on a nonempty open `U`, as a `ℂ`-subalgebra of the function
field. -/
noncomputable def chartAlg (U : X.left.Opens) [Nonempty U] :
    Subalgebra ℂ X.left.functionField :=
  { (X.left.germToFunctionField U).hom.range with
    algebraMap_mem' := fun c ↦ ⟨constOn X U c, germToFunctionField_constOn X U c⟩ }

variable {X}

theorem mem_chartAlg {U : X.left.Opens} [Nonempty U] {z : X.left.functionField} :
    z ∈ chartAlg X U ↔ ∃ a : Γ(X.left, U), (X.left.germToFunctionField U).hom a = z :=
  Iff.rfl

/-- A function on `U` is a function on a smaller open. -/
theorem chartAlg_mono {U W : X.left.Opens} [Nonempty U] [Nonempty W] (h : W ≤ U) :
    chartAlg X U ≤ chartAlg X W := by
  rintro _ ⟨a, rfl⟩
  exact ⟨(X.left.presheaf.map (homOfLE h).op).hom a,
    congrArg (fun k : Γ(X.left, U) ⟶ X.left.functionField ↦ k.hom a)
      (TopCat.Presheaf.germ_res X.left.presheaf (homOfLE h) _ _)⟩

/-- The functions on an affine open of a scheme locally of finite type over `ℂ` are a finitely
generated `ℂ`-algebra. -/
theorem chartAlg_fg [LocallyOfFiniteType X.hom] {U : X.left.Opens} [Nonempty U]
    (hU : IsAffineOpen U) : (chartAlg X U).FG := by
  have h1 : (constOn X U).FiniteType :=
    (X.hom.finiteType_appLE (isAffineOpen_top _) hU (InvariantForms.le_pre X.hom U)).comp
      (RingHom.FiniteType.of_surjective _
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of ℂ)).inv).2)
  let := (constOn X U).toAlgebra
  let φ : Γ(X.left, U) →ₐ[ℂ] X.left.functionField :=
    { (X.left.germToFunctionField U).hom with commutes' := germToFunctionField_constOn X U }
  have h2 : (⊤ : Subalgebra ℂ Γ(X.left, U)).FG := h1.out
  have h3 : chartAlg X U = (⊤ : Subalgebra ℂ Γ(X.left, U)).map φ := by
    ext z
    rw [mem_chartAlg, Subalgebra.mem_map]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, Algebra.mem_top, ha⟩, fun ⟨a, _, ha⟩ ↦ ⟨a, ha⟩⟩
  rw [h3]
  exact h2.map φ

/-- The function field is the field of fractions of the functions on an affine open. -/
theorem exists_div_chartAlg {U : X.left.Opens} [Nonempty U] (hU : IsAffineOpen U)
    (z : X.left.functionField) : ∃ a ∈ chartAlg X U, ∃ b ∈ chartAlg X U, z = a / b := by
  have := functionField_isFractionRing_of_isAffineOpen X.left U hU
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := Γ(X.left, U)) z
  exact ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩

/-- A function on a neighbourhood of `x` lies in the local ring of `x`. -/
theorem chartAlg_le_localRing {U : X.left.Opens} [Nonempty U] {x : X.left} (hx : x ∈ U) :
    chartAlg X U ≤ localRing X x := by
  rintro _ ⟨a, rfl⟩
  exact ⟨(X.left.presheaf.germ U x hx).hom a, InvariantForms.germ_tower hx a⟩

/-- The local ring of a point of an affine open `U` is a localization of the functions on `U`. -/
theorem exists_loc_chartAlg {U : X.left.Opens} [Nonempty U] (hU : IsAffineOpen U) {x : X.left}
    (hx : x ∈ U) (s : X.left.functionField) (hs : s ∈ localRing X x) :
    ∃ a ∈ chartAlg X U, ∃ b ∈ chartAlg X U, b ≠ 0 ∧ b⁻¹ ∈ localRing X x ∧ s * b = a := by
  obtain ⟨t, rfl⟩ := hs
  let : Algebra Γ(X.left, U) (X.left.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk X.left.presheaf ⟨x, hx⟩
  have : IsLocalization.AtPrime (X.left.presheaf.stalk x) (hU.primeIdealOf ⟨x, hx⟩).asIdeal :=
    hU.isLocalization_stalk ⟨x, hx⟩
  obtain ⟨⟨a, m⟩, ham⟩ :=
    IsLocalization.surj (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl t
  have ham' : t * (X.left.presheaf.germ U x hx).hom m = (X.left.presheaf.germ U x hx).hom a :=
    ham
  obtain ⟨u, hu⟩ : IsUnit ((X.left.presheaf.germ U x hx).hom m) :=
    IsLocalization.map_units (X.left.presheaf.stalk x) m
  have hb : (X.left.germToFunctionField U).hom m =
      algebraMap (X.left.presheaf.stalk x) X.left.functionField u := by
    rw [hu]; exact (InvariantForms.germ_tower hx (m : Γ(X.left, U))).symm
  refine ⟨_, ⟨a, rfl⟩, _, ⟨m, rfl⟩, ?_, ⟨(↑u⁻¹ : X.left.presheaf.stalk x), ?_⟩, ?_⟩
  · rw [hb]
    exact (u.isUnit.map (algebraMap (X.left.presheaf.stalk x) X.left.functionField)).ne_zero
  · rw [hb]
    refine eq_inv_of_mul_eq_one_left ?_
    change algebraMap (X.left.presheaf.stalk x) X.left.functionField ↑u⁻¹ *
      algebraMap (X.left.presheaf.stalk x) X.left.functionField u = 1
    rw [← map_mul, Units.inv_mul, map_one]
  · rw [← InvariantForms.germ_tower hx, ← InvariantForms.germ_tower hx, ← ham']
    exact (map_mul (algebraMap (X.left.presheaf.stalk x) X.left.functionField) _ _).symm

/-- A form regular at `x` is a sum of `b d c` with `b`, `c` functions on one neighbourhood of
`x`. -/
theorem exists_open_regular (x : X.left) {η : Ω[X.left.functionField⁄ℂ]}
    (hη : η ∈ Submodule.span (X.left.presheaf.stalk x)
      (Set.range fun g : X.left.presheaf.stalk x ↦
        D ℂ X.left.functionField (algebraMap _ X.left.functionField g))) :
    ∃ (U : X.left.Opens) (_ : Nonempty U), x ∈ U ∧ η ∈ regOn (chartAlg X U) := by
  induction hη using Submodule.span_induction with
  | mem η hη =>
    obtain ⟨g, rfl⟩ := hη
    obtain ⟨V, hV, t, rfl⟩ := X.left.presheaf.exists_germ_eq g
    have : Nonempty V := ⟨⟨x, hV⟩⟩
    refine ⟨V, this, hV, AddSubgroup.subset_closure ⟨1, one_mem _, _, ⟨t, rfl⟩, ?_⟩⟩
    exact ((one_smul _ _).trans (congrArg (D ℂ X.left.functionField)
      (InvariantForms.germ_tower hV t).symm)).symm
  | zero => exact ⟨⊤, ⟨⟨x, trivial⟩⟩, trivial, zero_mem _⟩
  | add y z _ _ hy hz =>
    obtain ⟨U, _, hxU, hy⟩ := hy
    obtain ⟨V, _, hxV, hz⟩ := hz
    have : Nonempty (U ⊓ V : X.left.Opens) := ⟨⟨x, hxU, hxV⟩⟩
    exact ⟨U ⊓ V, this, ⟨hxU, hxV⟩, add_mem (regOn_mono (chartAlg_mono inf_le_left) hy)
      (regOn_mono (chartAlg_mono inf_le_right) hz)⟩
  | smul s y _ hy =>
    obtain ⟨U, _, hxU, hy⟩ := hy
    obtain ⟨V, hxV, t, rfl⟩ := X.left.presheaf.exists_germ_eq s
    have : Nonempty V := ⟨⟨x, hxV⟩⟩
    have : Nonempty (U ⊓ V : X.left.Opens) := ⟨⟨x, hxU, hxV⟩⟩
    refine ⟨U ⊓ V, this, ⟨hxU, hxV⟩, ?_⟩
    have key : (X.left.germToFunctionField V).hom t • y ∈ regOn (chartAlg X (U ⊓ V)) :=
      smul_mem_regOn (chartAlg_mono inf_le_right ⟨t, rfl⟩)
        (regOn_mono (chartAlg_mono inf_le_left) hy)
    have e : (X.left.presheaf.germ V x hxV).hom t • y =
        (X.left.germToFunctionField V).hom t • y := by
      rw [← InvariantForms.germ_tower hxV t, algebraMap_smul]
    exact Eq.mpr (congrArg (· ∈ regOn (chartAlg X (U ⊓ V))) e) key

/-- Two forms regular at `x` are sums of `b d c` with `b`, `c` functions on one affine
neighbourhood of `x`. -/
theorem exists_affine_regular (x : X.left) (ω : Fin 2 → Ω[X.left.functionField⁄ℂ])
    (hω : ∀ i, ω i ∈ Submodule.span (X.left.presheaf.stalk x)
      (Set.range fun g : X.left.presheaf.stalk x ↦
        D ℂ X.left.functionField (algebraMap _ X.left.functionField g))) :
    ∃ (U : X.left.Opens) (_ : Nonempty U), IsAffineOpen U ∧ x ∈ U ∧
      ∀ i, ω i ∈ regOn (chartAlg X U) := by
  obtain ⟨U, _, hxU, h0⟩ := exists_open_regular x (hω 0)
  obtain ⟨V, _, hxV, h1⟩ := exists_open_regular x (hω 1)
  obtain ⟨W, hW, hxW, hWle⟩ := Opens.isBasis_iff_nbhd.mp X.left.isBasis_affineOpens
    (show x ∈ U ⊓ V from ⟨hxU, hxV⟩)
  have : Nonempty W := ⟨⟨x, hxW⟩⟩
  refine ⟨W, this, hW, hxW, fun i ↦ ?_⟩
  fin_cases i
  · exact regOn_mono (chartAlg_mono (hWle.trans inf_le_left)) h0
  · exact regOn_mono (chartAlg_mono (hWle.trans inf_le_right)) h1

variable (X)

/-- **Spreading out, for a variety.** `X` integral, locally of finite type over `ℂ` and
quasi-compact; `G` a countable set of endomorphisms of the function field `K` over `ℂ`; `ω` a
basis of `Ω[K⁄ℂ]` regular at every point, which every element of `G` multiplies by a common
sign. Then the forms, the local rings of `X` and `G` are defined over a countable field. -/
theorem descends_localRing [LocallyOfFiniteType X.hom] [CompactSpace X.left]
    (G : Set (X.left.functionField →+* X.left.functionField)) (hG : G.Countable)
    (hGk : ∀ σ ∈ G, ∀ c : ℂ,
      σ (algebraMap ℂ X.left.functionField c) = algebraMap ℂ X.left.functionField c)
    (ω : Module.Basis (Fin 2) X.left.functionField Ω[X.left.functionField⁄ℂ])
    (hreg : ∀ (i : Fin 2) (x : X.left),
      letI := stalkAlgebra X x
      haveI := isScalarTower_stalk X x
      ω i ∈ LinearMap.range (KaehlerDifferential.map ℂ ℂ (X.left.presheaf.stalk x)
        X.left.functionField))
    (hinv : ∀ σ ∈ G, ∀ T : Ω[X.left.functionField⁄ℂ] →+ Ω[X.left.functionField⁄ℂ],
      (∀ (a : X.left.functionField) (η : Ω[X.left.functionField⁄ℂ]), T (a • η) = σ a • T η) →
      (∀ a : X.left.functionField, T (D ℂ _ a) = D ℂ _ (σ a)) →
      ((∀ i, T (ω i) = ω i) ∨ ∀ i, T (ω i) = -ω i)) :
    Descends (localRing X) G := by
  have h1 : ∀ x : X.left, ∃ (U : X.left.Opens) (_ : Nonempty U), IsAffineOpen U ∧ x ∈ U ∧
      ∀ i, ω i ∈ regOn (chartAlg X U) := fun x ↦ exists_affine_regular x ω fun i ↦ by
    let := stalkAlgebra X x
    have := isScalarTower_stalk X x
    have h := hreg i x
    rwa [InvariantForms.range_map_eq_span] at h
  choose U hne hUaff hxU hUreg using h1
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun x ↦ (U x : Set X.left))
    fun x _ ↦ (U x).isOpen.mem_nhds (hxU x)
  have hcov : ∀ x : X.left, ∃ p ∈ t, x ∈ U p := fun x ↦ by
    simpa using ht (Set.mem_univ x)
  have : Nonempty t := by
    obtain ⟨p, hp, -⟩ := hcov (genericPoint X.left)
    exact ⟨⟨p, hp⟩⟩
  refine descends_of_charts (I := t) (localRing X) G hG hGk (fun p ↦ chartAlg X (U p))
    (fun p ↦ chartAlg_fg (hUaff p)) (fun p z ↦ exists_div_chartAlg (hUaff p) z) ω
    (fun x ↦ ?_) hinv
  obtain ⟨p, hp, hx⟩ := hcov x
  exact ⟨⟨p, hp⟩, chartAlg_le_localRing hx, exists_loc_chartAlg (hUaff p) hx, hUreg p⟩

end Charts

section Abelian

open IncidenceAction

variable (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]

attribute [local instance] functionFieldAlgebra

/-- `K(L) ⋊ {±1}` is countable when `K(L)` is. -/
theorem pmFieldMaps_countable (hK : (KL.kernelSet X L).Countable) :
    (pmFieldMaps X L).Countable := by
  classical
  have h1 : (pmMaps X L).Countable := by
    refine ((hK.image fun k ↦ (transAut X k).asIso.hom.left).union
      (hK.image fun k ↦ (transAut X k * invAut X).asIso.hom.left)).mono ?_
    rintro f ⟨k, hk, hf | hf⟩
    · exact Or.inl ⟨k, hk, hf.symm⟩
    · exact Or.inr ⟨k, hk, hf.symm⟩
  refine (h1.image fun f ↦ if h : IsDominant f then dominantFunctionFieldMap f
    else RingHom.id _).mono ?_
  rintro σ ⟨f, hf, hdom, rfl⟩
  exact ⟨f, hf, by simp only [hdom, ↓reduceDIte]⟩

/-- The elements of `K(L) ⋊ {±1}` fix the constants. -/
theorem pmFieldMaps_algebraMap {σ : X.left.functionField →+* X.left.functionField}
    (hσ : σ ∈ pmFieldMaps X L) (c : ℂ) :
    σ (algebraMap ℂ X.left.functionField c) = algebraMap ℂ X.left.functionField c := by
  obtain ⟨f, ⟨k, -, rfl | rfl⟩, hdom, rfl⟩ := hσ
  · exact ffMap_algebraMap X _ (Over.w (transAut X k).asIso.hom) c
  · exact ffMap_algebraMap X _ (Over.w (transAut X k * invAut X).asIso.hom) c

variable {X L}

/-- **(F) ⟹ (D), for `K(L)` countable.** Regular forms invariant up to a common sign under
`K(L) ⋊ {±1}` descend to a countable field. -/
theorem formsDescend_of_formsInvariant_of_countable (hK : (KL.kernelSet X L).Countable) :
    FormsInvariant X L → FormsDescend X L := by
  rintro ⟨b, hreg, hinv⟩
  exact descends_localRing X (pmFieldMaps X L) (pmFieldMaps_countable X L hK)
    (fun σ hσ ↦ pmFieldMaps_algebraMap X L hσ) b hreg hinv

/-- **(F) ⟹ (D): spreading out**, in the setting of the theorem (abelian surface, `L` ample,
`NS = ℤ[L]`; `K(L)` is finite by `openKLFinite`). The hypothesis `hS` of
`rigidity`. -/
theorem formsDescend_of_formsInvariant (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) {n : ℕ} (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) :
    FormsInvariant X L → FormsDescend X L :=
  formsDescend_of_formsInvariant_of_countable
    (openKLFinite X hdim L hamp n hn hh0 hNS).countable

/-- **Rigidity (R) from (F), (Z), (E)**, on an abelian surface with `NS = ℤ[L]`: `rigidity` with
(F) ⟹ (D) proved. -/
theorem rigidity_of_forms (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) {n : ℕ} (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (hF : FormsInvariant X L) (hZ : CountableZeroCurves X) (hE : DualCurveDetermined X L n) :
    CountSplit.Rigidity X L n :=
  rigidity hdim hamp hn hh0 hNS hF (formsDescend_of_formsInvariant hdim hamp hn hh0 hNS) hZ hE

end Abelian

end AbelianPetri.Rigidity
