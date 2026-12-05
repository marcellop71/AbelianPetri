/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.DoubleCoverScheme
import AbelianPetri.Sheaves
import StacksFrontier.AlgebraicGeometry.TwoAffineCech.Fibre

/-!
# Cohomology of the double cover `Σ` by its two charts

`Spectral/DoubleCoverScheme.lean` glues the scheme `Sigma m hf`. Here its cohomology over the
base field (`cohomologyOverField`, the groups `AbelianPetri.chi` is made of) is compared with
the two-chart Čech complex of `Spectral/LineCharts.lean`.

## Two charts, in general (`AbelianPetri.Spectral.TwoChart`)

* `Model g U F d`: for a scheme `X` over `Spec A`, a cover `U` by two opens and a module `F`,
  three `A`-modules `M₀`, `M₁`, `M₀₁` identified with the sections of `F` on the two opens and
  on the intersection, such that `d : M₀ × M₁ →ₗ[A] M₀₁` is the difference of the restrictions.
* `Model.kerEquiv`, `Model.cokerEquiv`: the kernel and the cokernel of the Čech differential
  `Stacks.TwoAffineCech.cechD` of Stacks' alternating complex are the kernel and cokernel of `d`.
* `unitModel`: if the two opens are `Spec R₀`, `Spec R₁` and their intersection `Spec R₀₁`,
  the three rings are a model of the structure sheaf, with `d (a, b) = φ₀ a - φ₁ b`.

## The double cover

* `chartCover m hf`, `top_eq_iSup_chartCover`, `isAffineOpen_chartCover`.
* For every quasi-coherent `F` on `Sigma m hf`: `cohomologyZeroEquiv` (`H⁰` is the kernel of the
  Čech differential of the two charts), `cohomologyOneEquiv` (`H¹` is its cokernel),
  `isZero_cohomology_of_two_le` (`Hⁿ = 0` for `n ≥ 2`).
* `unitModel m hf`: the structure sheaf is modelled by `structureGluing m hf`. Hence
  `cohomologyZeroUnitEquiv : H⁰(Σ, 𝒪) ≃ₗ[k] (structureGluing m hf).sections`,
  `cohomologyOneUnitEquiv : H¹(Σ, 𝒪) ≃ₗ[k] (structureGluing m hf).H1`,
  `finrank_cohomology_zero_unit`, `finrank_cohomology_one_unit`, and over `ℂ`
  `chi_unit : chi (Over.mk (Sigma m hf ↘ Spec (.of ℂ))) 𝒪 = 2 - m`.

## Not proved here

* No `Model` is constructed for a sheaf other than the structure sheaf. In particular the
  quasi-coherent sheaf of a general `LineGluing` with `SheafData` and `IsLocalizing` is not
  constructed on `Sigma m hf`, and the twists by the pullback of `𝒪(d)` are not treated: for
  them only the statements for an arbitrary quasi-coherent `F` above are available, together
  with `Model.kerEquiv` / `Model.cokerEquiv` once a `Model` is supplied.
* Finite-dimensionality of `Hⁱ(Σ, F)` for coherent `F` is not derived here (it follows from
  `isProper_over` and Stacks' finiteness theorem, not from the charts).
* Nothing on the product of `Sigma m hf` with another scheme.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial LaurentPolynomial QuadraticAlgebra
open Stacks.TwoAffineCech Opposite

universe u

namespace AbelianPetri.Spectral.TwoChart

/-- The ordered pair `(0, 1)` of indices of the two-element cover. -/
def idx01 : CechCochains.OrdIndex (I := Cover.{u}) 1 :=
  ⟨![⟨0⟩, ⟨1⟩], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | decide⟩

/-- The index `0`, as the face of `idx01` omitting the entry `1`. -/
def idx0 : CechCochains.OrdIndex (I := Cover.{u}) 0 :=
  ⟨idx01.1 ∘ (1 : Fin 2).succAbove, CechCochains.strictMono_omit idx01.2 1⟩

/-- The index `1`, as the face of `idx01` omitting the entry `0`. -/
def idx1 : CechCochains.OrdIndex (I := Cover.{u}) 0 :=
  ⟨idx01.1 ∘ (0 : Fin 2).succAbove, CechCochains.strictMono_omit idx01.2 0⟩

theorem idx0_ne_idx1 : (idx0 : CechCochains.OrdIndex (I := Cover.{u}) 0) ≠ idx1 := by
  intro h
  have := congrArg (fun i : CechCochains.OrdIndex (I := Cover.{u}) 0 => (i.1 0).down) h
  revert this
  decide

theorem ordIndex_zero (i : CechCochains.OrdIndex (I := Cover.{u}) 0) : i = idx0 ∨ i = idx1 := by
  obtain ⟨i, hi⟩ := i
  rcases hi0 : i 0 with ⟨a⟩
  fin_cases a
  · left
    refine Subtype.ext (funext fun j => ?_)
    fin_cases j
    exact hi0
  · right
    refine Subtype.ext (funext fun j => ?_)
    fin_cases j
    exact hi0

theorem ordIndex_one (i : CechCochains.OrdIndex (I := Cover.{u}) 1) : i = idx01 := by
  obtain ⟨i, hi⟩ := i
  have h01 : i 0 < i 1 := hi (by decide)
  rcases h0 : i 0 with ⟨a⟩
  rcases h1 : i 1 with ⟨b⟩
  rw [h0, h1] at h01
  have hab : a < b := h01
  refine Subtype.ext (funext fun j => ?_)
  fin_cases a <;> fin_cases b <;>
    first | exact absurd hab (by decide) | (fin_cases j; exacts [h0, h1])

/-- A dependent function on a type with exactly two elements is the pair of its values. -/
theorem bijective_eval_pair {ι : Type*} (β : ι → Type*) {i₀ i₁ : ι} (hne : i₀ ≠ i₁)
    (hall : ∀ i, i = i₀ ∨ i = i₁) :
    Function.Bijective (fun t : ∀ i, β i => (t i₀, t i₁)) := by
  classical
  constructor
  · intro s t h
    funext i
    rcases hall i with rfl | rfl
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  · rintro ⟨x, y⟩
    refine ⟨fun i => if h : i = i₀ then cast (congrArg β h.symm) x
      else cast (congrArg β ((hall i).resolve_left h).symm) y, ?_⟩
    refine Prod.ext ?_ ?_
    · simp
    · have h : ¬ i₁ = i₀ := fun h => hne h.symm
      simp [h]

section Model

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (g : X ⟶ Spec (.of A))
  (U : Cover.{u} → X.Opens) (F : X.Modules)

/-- The first open of the cover, as the Čech complex names it. -/
abbrev op0 : X.Opens := CechCochains.inter U (idx0.{u}).1

/-- The second open of the cover, as the Čech complex names it. -/
abbrev op1 : X.Opens := CechCochains.inter U (idx1.{u}).1

/-- The intersection of the two opens of the cover, as the Čech complex names it. -/
abbrev op01 : X.Opens := CechCochains.inter U (idx01.{u}).1

theorem op01_le_op0 : op01 U ≤ op0 U := CechCochains.inter_le_omit U (idx01.{u}).1 1

theorem op01_le_op1 : op01 U ≤ op1 U := CechCochains.inter_le_omit U (idx01.{u}).1 0

variable {M₀ M₁ M₀₁ : Type u} [AddCommGroup M₀] [AddCommGroup M₁] [AddCommGroup M₀₁]
  [Module A M₀] [Module A M₁] [Module A M₀₁]

/-- A model of the sections of `F` on the two opens of a cover and on their intersection: three
`A`-modules with additive bijections from the sections, compatible with the action of `A`, and
a linear map `d : M₀ × M₁ → M₀₁` that is the difference of the two restrictions. -/
structure Model (d : M₀ × M₁ →ₗ[A] M₀₁) where
  /-- Sections over the first open. -/
  a₀ : Γ(F, op0 U) ≃+ M₀
  /-- Sections over the second open. -/
  a₁ : Γ(F, op1 U) ≃+ M₁
  /-- Sections over the intersection. -/
  a₀₁ : Γ(F, op01 U) ≃+ M₀₁
  smul₀ : ∀ (c : A) (s : Γ(F, op0 U)),
    a₀ ((Stacks.Cech.baseRingHom g (op0 U)).hom c • s) = c • a₀ s
  smul₁ : ∀ (c : A) (s : Γ(F, op1 U)),
    a₁ ((Stacks.Cech.baseRingHom g (op1 U)).hom c • s) = c • a₁ s
  smul₀₁ : ∀ (c : A) (s : Γ(F, op01 U)),
    a₀₁ ((Stacks.Cech.baseRingHom g (op01 U)).hom c • s) = c • a₀₁ s
  res₀ : ∀ s : Γ(F, op0 U),
    a₀₁ (CechCochains.restr F.presheaf (op01_le_op0 U) s) = d (a₀ s, 0)
  res₁ : ∀ s : Γ(F, op1 U),
    a₀₁ (CechCochains.restr F.presheaf (op01_le_op1 U) s) = - d (0, a₁ s)

variable {g U F} {d : M₀ × M₁ →ₗ[A] M₀₁} (D : Model g U F d)

namespace Model

/-- The Čech `0`-cochains, in the model. -/
def e₀ : (Stacks.Cech.alternatingCechModuleComplex g U F).X 0 →ₗ[A] M₀ × M₁ where
  toFun c := (D.a₀ (c.1 idx0.1), D.a₁ (c.1 idx1.1))
  map_add' _ _ := by
    refine Prod.ext ?_ ?_
    · exact map_add D.a₀ _ _
    · exact map_add D.a₁ _ _
  map_smul' r _ := by
    refine Prod.ext ?_ ?_
    · exact D.smul₀ r _
    · exact D.smul₁ r _

/-- The Čech `1`-cochains, in the model. -/
def e₁ : (Stacks.Cech.alternatingCechModuleComplex g U F).X 1 →ₗ[A] M₀₁ where
  toFun c := D.a₀₁ (c.1 idx01.1)
  map_add' _ _ := map_add D.a₀₁ _ _
  map_smul' r _ := D.smul₀₁ r _

theorem e₀_bijective : Function.Bijective D.e₀ := by
  have h1 := Stacks.Cech.piLinear_bijective g U F 0
  have h2 := bijective_eval_pair
    (fun i : CechCochains.OrdIndex (I := Cover.{u}) 0 => Γ(F, CechCochains.inter U i.1))
    idx0_ne_idx1 ordIndex_zero
  have h3 : Function.Bijective (Prod.map D.a₀ D.a₁) := D.a₀.bijective.prodMap D.a₁.bijective
  exact h3.comp (h2.comp h1)

theorem e₁_bijective : Function.Bijective D.e₁ := by
  have h1 := Stacks.Cech.piLinear_bijective g U F 1
  have h2 : Function.Bijective
      (fun t : CechCochains.OrdCochain U F.presheaf 1 => t idx01) := by
    constructor
    · intro s t h
      funext i
      obtain rfl := ordIndex_one i
      exact h
    · intro x
      exact ⟨fun i => cast (by rw [ordIndex_one i]) x, rfl⟩
  exact D.a₀₁.bijective.comp (h2.comp h1)

theorem e₁_cechD (c : (Stacks.Cech.alternatingCechModuleComplex g U F).X 0) :
    D.e₁ (cechD g U F c) = - d (D.e₀ c) := by
  have h : (Stacks.Cech.alternatingCechModuleComplex g U F).d 0 1 =
      Stacks.Cech.alternatingCechModuleDiff g U F 0 := by
    simp
  have hc : (cechD g U F c).1 = CechCochains.cechD U F.presheaf 0 c.1 := by
    change ((ModuleCat.Hom.hom ((Stacks.Cech.alternatingCechModuleComplex g U F).d 0 1)) c).1 = _
    rw [h]
    rfl
  have h2 : (cechD g U F c).1 idx01.1 =
      CechCochains.restr F.presheaf (op01_le_op1 U) (c.1 idx1.1) -
        CechCochains.restr F.presheaf (op01_le_op0 U) (c.1 idx0.1) := by
    rw [hc]
    change ∑ j : Fin 2, ((-1 : ℤ) ^ (j : ℕ)) • CechCochains.restr F.presheaf
      (CechCochains.inter_le_omit U idx01.1 j) (c.1 (idx01.1 ∘ j.succAbove)) = _
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul]
    exact (sub_eq_add_neg _ _).symm
  change D.a₀₁ ((cechD g U F c).1 idx01.1) = - d (D.a₀ (c.1 idx0.1), D.a₁ (c.1 idx1.1))
  rw [h2, map_sub, D.res₀, D.res₁, ← neg_add', ← map_add, Prod.mk_add_mk, zero_add, add_zero]

/-- The Čech `0`-cochains are `M₀ × M₁`. -/
def E₀ : (Stacks.Cech.alternatingCechModuleComplex g U F).X 0 ≃ₗ[A] M₀ × M₁ :=
  LinearEquiv.ofBijective D.e₀ D.e₀_bijective

/-- The Čech `1`-cochains are `M₀₁`. -/
def E₁ : (Stacks.Cech.alternatingCechModuleComplex g U F).X 1 ≃ₗ[A] M₀₁ :=
  LinearEquiv.ofBijective D.e₁ D.e₁_bijective

/-- The kernel of the Čech differential is the kernel of `d`. -/
def kerEquiv : LinearMap.ker (cechD g U F) ≃ₗ[A] LinearMap.ker d :=
  (LinearEquiv.ofEq _ _ (by
    ext c
    rw [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.mem_ker,
      ← D.E₁.injective.eq_iff, map_zero]
    change D.e₁ (cechD g U F c) = 0 ↔ d (D.e₀ c) = 0
    rw [D.e₁_cechD, neg_eq_zero])).trans
    (LinearEquiv.ofSubmodule' D.E₀ (LinearMap.ker d))

/-- The cokernel of the Čech differential is the cokernel of `d`. -/
def cokerEquiv :
    ((Stacks.Cech.alternatingCechModuleComplex g U F).X 1 ⧸ LinearMap.range (cechD g U F))
      ≃ₗ[A] (M₀₁ ⧸ LinearMap.range d) :=
  Submodule.Quotient.equiv _ _ D.E₁ (by
    ext z
    constructor
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      exact ⟨- D.e₀ c, by rw [map_neg]; exact (D.e₁_cechD c).symm⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨c, hc⟩ := D.e₀_bijective.2 (-x)
      exact ⟨_, ⟨c, rfl⟩, by
        change D.e₁ (cechD g U F c) = _
        rw [D.e₁_cechD, hc, map_neg, neg_neg]⟩)

end Model

end Model

section Unit

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (g : X ⟶ Spec (.of A))

/-- Sections of the structure sheaf on an open containing the image of an affine scheme. -/
def secHom {R : Type u} [CommRing R] (j : Spec (.of R) ⟶ X) (W : X.Opens) (e : ⊤ ≤ j ⁻¹ᵁ W) :
    Γ(X, W) →+* R :=
  (j.appLE W ⊤ e ≫ (Scheme.ΓSpecIso (.of R)).hom).hom

theorem secHom_bijective {R : Type u} [CommRing R] (j : Spec (.of R) ⟶ X) [IsOpenImmersion j]
    (W : X.Opens) (hW : W = j ''ᵁ ⊤) (e : ⊤ ≤ j ⁻¹ᵁ W) : Function.Bijective (secHom j W e) := by
  subst hW
  have h : IsIso (j.appLE (j ''ᵁ ⊤) ⊤ e) := by
    have h2 := j.appIso_inv_appLE (U := ⊤) (V := ⊤) e
    rw [Iso.inv_comp_eq] at h2
    rw [h2, Subsingleton.elim (homOfLE _) (𝟙 (⊤ : (Spec (.of R)).Opens))]
    infer_instance
  exact (ConcreteCategory.isIso_iff_bijective _).1
    (inferInstanceAs (IsIso (j.appLE (j ''ᵁ ⊤) ⊤ e ≫ (Scheme.ΓSpecIso (.of R)).hom)))

theorem secHom_map {R : Type u} [CommRing R] (j : Spec (.of R) ⟶ X) {W W' : X.Opens}
    (h : W ≤ W') (e : ⊤ ≤ j ⁻¹ᵁ W) (e' : ⊤ ≤ j ⁻¹ᵁ W') (s : Γ(X, W')) :
    secHom j W e (X.presheaf.map (homOfLE h).op s) = secHom j W' e' s := by
  change (X.presheaf.map (homOfLE h).op ≫ j.appLE W ⊤ _ ≫ (Scheme.ΓSpecIso (.of R)).hom).hom s
    = _
  rw [Scheme.Hom.map_appLE_assoc]
  rfl

theorem appLE_top_top {Y Z : Scheme.{u}} (f : Y ⟶ Z) (e : ⊤ ≤ f ⁻¹ᵁ ⊤) :
    f.appLE ⊤ ⊤ e = f.appTop :=
  (congrArg (fun t => f.app ⊤ ≫ t) (Y.presheaf.map_id (op ⊤))).trans (Category.comp_id _)

theorem appLE_top_ΓSpecIso {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (e : ⊤ ≤ Spec.map (CommRingCat.ofHom φ) ⁻¹ᵁ ⊤) :
    (Spec.map (CommRingCat.ofHom φ)).appLE ⊤ ⊤ e ≫ (Scheme.ΓSpecIso (.of S)).hom =
      (Scheme.ΓSpecIso (.of R)).hom ≫ CommRingCat.ofHom φ := by
  rw [appLE_top_top]
  exact Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ)

theorem secHom_comp {R S : Type u} [CommRing R] [CommRing S] (j : Spec (.of R) ⟶ X)
    (φ : R →+* S) (W : X.Opens) (e : ⊤ ≤ j ⁻¹ᵁ W)
    (e' : ⊤ ≤ (Spec.map (CommRingCat.ofHom φ) ≫ j) ⁻¹ᵁ W) (s : Γ(X, W)) :
    secHom (Spec.map (CommRingCat.ofHom φ) ≫ j) W e' s = φ (secHom j W e s) := by
  have h : (Spec.map (CommRingCat.ofHom φ) ≫ j).appLE W ⊤ e' ≫ (Scheme.ΓSpecIso (.of S)).hom =
      (j.appLE W ⊤ e ≫ (Scheme.ΓSpecIso (.of R)).hom) ≫ CommRingCat.ofHom φ := by
    rw [Category.assoc, ← appLE_top_ΓSpecIso φ
      (show ⊤ ≤ Spec.map (CommRingCat.ofHom φ) ⁻¹ᵁ ⊤ from le_top),
      Scheme.Hom.appLE_comp_appLE_assoc]
  exact congrArg (fun ψ : Γ(X, W) ⟶ CommRingCat.of S => ψ.hom s) h

theorem secHom_baseRingHom {R : Type u} [CommRing R] [Algebra A R] (j : Spec (.of R) ⟶ X)
    (hj : j ≫ g = Spec.map (CommRingCat.ofHom (algebraMap A R)))
    (W : X.Opens) (e : ⊤ ≤ j ⁻¹ᵁ W) (c : A) :
    secHom j W e ((Stacks.Cech.baseRingHom g W).hom c) = algebraMap A R c := by
  have e0 : ⊤ ≤ g ⁻¹ᵁ ⊤ := le_top
  have hb : Stacks.Cech.baseRingHom g W = (Scheme.ΓSpecIso (.of A)).inv ≫
      g.appLE ⊤ ⊤ e0 ≫ X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op := by
    rw [appLE_top_top]
    rfl
  have key : Stacks.Cech.baseRingHom g W ≫ j.appLE W ⊤ e ≫ (Scheme.ΓSpecIso (.of R)).hom =
      CommRingCat.ofHom (algebraMap A R) := by
    rw [hb, Category.assoc, Category.assoc, Scheme.Hom.appLE_map_assoc,
      Scheme.Hom.appLE_comp_appLE_assoc]
    have h2 : ∀ (q : Spec (.of R) ⟶ Spec (.of A)) (_ : q = j ≫ g) (e2 : ⊤ ≤ (j ≫ g) ⁻¹ᵁ ⊤),
        (j ≫ g).appLE ⊤ ⊤ e2 = q.appLE ⊤ ⊤ (show ⊤ ≤ q ⁻¹ᵁ ⊤ from le_top) := by
      rintro q rfl e2
      rfl
    rw [h2 _ hj.symm, appLE_top_ΓSpecIso, Iso.inv_hom_id_assoc]
  exact congrArg (fun φ : CommRingCat.of A ⟶ CommRingCat.of R => φ.hom c) key

theorem secHom_congr {R : Type u} [CommRing R] {j j' : Spec (.of R) ⟶ X} (h : j = j')
    (W : X.Opens) (e : ⊤ ≤ j ⁻¹ᵁ W) (e' : ⊤ ≤ j' ⁻¹ᵁ W) (s : Γ(X, W)) :
    secHom j W e s = secHom j' W e' s := by
  subst h
  rfl

variable (U : Cover.{u} → X.Opens) {R₀ R₁ R₀₁ : Type u} [CommRing R₀] [CommRing R₁]
  [CommRing R₀₁] [Algebra A R₀] [Algebra A R₁] [Algebra A R₀₁]
  (j₀ : Spec (.of R₀) ⟶ X) (j₁ : Spec (.of R₁) ⟶ X) [IsOpenImmersion j₀] [IsOpenImmersion j₁]
  (φ₀ : R₀ →+* R₀₁) (φ₁ : R₁ →+* R₀₁)
  [IsOpenImmersion (Spec.map (CommRingCat.ofHom φ₀) ≫ j₀)]

/-- **The structure sheaf on two affine charts.** If `X` is covered by two affine open
subschemes `Spec R₀`, `Spec R₁` with intersection `Spec R₀₁`, over `Spec A`, then the three
rings with `d (a, b) = φ₀ a - φ₁ b` are a model of the structure sheaf on the cover. -/
def unitModel (hφ : Spec.map (CommRingCat.ofHom φ₀) ≫ j₀ = Spec.map (CommRingCat.ofHom φ₁) ≫ j₁)
    (h0 : op0 U = j₀ ''ᵁ ⊤) (h1 : op1 U = j₁ ''ᵁ ⊤)
    (h01 : op01 U = (Spec.map (CommRingCat.ofHom φ₀) ≫ j₀) ''ᵁ ⊤)
    (hj₀ : j₀ ≫ g = Spec.map (CommRingCat.ofHom (algebraMap A R₀)))
    (hj₁ : j₁ ≫ g = Spec.map (CommRingCat.ofHom (algebraMap A R₁)))
    (hφ₀ : φ₀.comp (algebraMap A R₀) = algebraMap A R₀₁)
    (d : R₀ × R₁ →ₗ[A] R₀₁) (hd : ∀ x, d x = φ₀ x.1 - φ₁ x.2) :
    Model g U (SheafOfModules.unit X.ringCatSheaf) d :=
  have e0 : ⊤ ≤ j₀ ⁻¹ᵁ op0 U := by rw [h0, j₀.preimage_image_eq]
  have e1 : ⊤ ≤ j₁ ⁻¹ᵁ op1 U := by rw [h1, j₁.preimage_image_eq]
  have e01 : ⊤ ≤ (Spec.map (CommRingCat.ofHom φ₀) ≫ j₀) ⁻¹ᵁ op01 U := by
    rw [h01, Scheme.Hom.preimage_image_eq]
  have e01' : ⊤ ≤ (Spec.map (CommRingCat.ofHom φ₁) ≫ j₁) ⁻¹ᵁ op01 U := hφ ▸ e01
  { a₀ := (RingEquiv.ofBijective (secHom j₀ (op0 U) e0)
      (secHom_bijective j₀ _ h0 e0)).toAddEquiv
    a₁ := (RingEquiv.ofBijective (secHom j₁ (op1 U) e1)
      (secHom_bijective j₁ _ h1 e1)).toAddEquiv
    a₀₁ := (RingEquiv.ofBijective (secHom (Spec.map (CommRingCat.ofHom φ₀) ≫ j₀) (op01 U) e01)
      (secHom_bijective _ _ h01 e01)).toAddEquiv
    smul₀ := fun c s => by
      have key : ∀ t : Γ(X, op0 U), secHom j₀ (op0 U) e0
          ((Stacks.Cech.baseRingHom g (op0 U)).hom c * t) = c • secHom j₀ (op0 U) e0 t :=
        fun t => by rw [map_mul, secHom_baseRingHom g j₀ hj₀, Algebra.smul_def]
      exact key s
    smul₁ := fun c s => by
      have key : ∀ t : Γ(X, op1 U), secHom j₁ (op1 U) e1
          ((Stacks.Cech.baseRingHom g (op1 U)).hom c * t) = c • secHom j₁ (op1 U) e1 t :=
        fun t => by rw [map_mul, secHom_baseRingHom g j₁ hj₁, Algebra.smul_def]
      exact key s
    smul₀₁ := fun c s => by
      have key : ∀ t : Γ(X, op01 U), secHom (Spec.map (CommRingCat.ofHom φ₀) ≫ j₀) (op01 U) e01
          ((Stacks.Cech.baseRingHom g (op01 U)).hom c * t) =
            c • secHom (Spec.map (CommRingCat.ofHom φ₀) ≫ j₀) (op01 U) e01 t :=
        fun t => by
          have hj : (Spec.map (CommRingCat.ofHom φ₀) ≫ j₀) ≫ g =
              Spec.map (CommRingCat.ofHom (algebraMap A R₀₁)) := by
            rw [Category.assoc, hj₀, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hφ₀]
          rw [map_mul, secHom_baseRingHom g _ hj, Algebra.smul_def]
      exact key s
    res₀ := fun s => by
      have key : ∀ t : Γ(X, op0 U), secHom (Spec.map (CommRingCat.ofHom φ₀) ≫ j₀) (op01 U) e01
          (X.presheaf.map (homOfLE (op01_le_op0 U)).op t) = d (secHom j₀ (op0 U) e0 t, 0) :=
        fun t => by
          rw [secHom_map _ (op01_le_op0 U) e01 (e01.trans (Scheme.Hom.preimage_mono _
            (op01_le_op0 U))), secHom_comp j₀ φ₀ (op0 U) e0, hd, map_zero, sub_zero]
      exact key s
    res₁ := fun s => by
      have key : ∀ t : Γ(X, op1 U), secHom (Spec.map (CommRingCat.ofHom φ₀) ≫ j₀) (op01 U) e01
          (X.presheaf.map (homOfLE (op01_le_op1 U)).op t) = - d (0, secHom j₁ (op1 U) e1 t) :=
        fun t => by
          rw [secHom_congr hφ (op01 U) e01 e01', secHom_map _ (op01_le_op1 U) e01'
            (e01'.trans (Scheme.Hom.preimage_mono _ (op01_le_op1 U))),
            secHom_comp j₁ φ₁ (op1 U) e1, hd, map_zero, zero_sub, neg_neg]
      exact key s }

end Unit

end AbelianPetri.Spectral.TwoChart

namespace AbelianPetri.Spectral.DoubleCover

variable {k : Type u} [Field k] (m : ℕ) {f : k[X]} (hf : f.natDegree ≤ 2 * m)

/-- The cover of `Σ` by its two charts, indexed as Stacks' two-term Čech complex wants it. -/
def chartCover : Cover.{u} → (Sigma m hf).Opens :=
  fun i => ![(ι₀ m hf).opensRange, (ι₁ m hf).opensRange] i.down

theorem top_eq_iSup_chartCover : (⊤ : (Sigma m hf).Opens) = ⨆ i, chartCover m hf i := by
  refine le_antisymm (fun x _ => ?_) le_top
  rw [TopologicalSpace.Opens.mem_iSup]
  rcases (Set.eq_univ_iff_forall.1 (range_ι₀_union_range_ι₁ m hf) x) with h | h
  · exact ⟨⟨0⟩, h⟩
  · exact ⟨⟨1⟩, h⟩

theorem isAffineOpen_chartCover (i : Cover.{u}) : IsAffineOpen (chartCover m hf i) := by
  obtain ⟨i⟩ := i
  fin_cases i
  · exact isAffineOpen_opensRange (ι₀ m hf)
  · exact isAffineOpen_opensRange (ι₁ m hf)

variable (F : (Sigma m hf).Modules) [F.IsQuasicoherent]

/-- `H⁰(Σ, F)` is the kernel of the Čech differential of the two charts. -/
def cohomologyZeroEquiv :
    cohomologyOverField k (Sigma m hf ↘ Spec (.of k)) F 0 ≃ₗ[k]
      LinearMap.ker (cechD (Sigma m hf ↘ Spec (.of k)) (chartCover m hf) F) :=
  (eqToIso (Stacks.TwoAffineCech.cohomologyOverField_eq (Sigma m hf ↘ Spec (.of k)) F 0) ≪≫
    cohomologyZeroIso (Sigma m hf ↘ Spec (.of k)) (chartCover m hf) F
      (top_eq_iSup_chartCover m hf) (isAffineOpen_chartCover m hf)).toLinearEquiv

/-- `H¹(Σ, F)` is the cokernel of the Čech differential of the two charts. -/
def cohomologyOneEquiv :
    cohomologyOverField k (Sigma m hf ↘ Spec (.of k)) F 1 ≃ₗ[k]
      ((Stacks.Cech.alternatingCechModuleComplex (Sigma m hf ↘ Spec (.of k))
          (chartCover m hf) F).X 1 ⧸
        LinearMap.range (cechD (Sigma m hf ↘ Spec (.of k)) (chartCover m hf) F)) :=
  (eqToIso (Stacks.TwoAffineCech.cohomologyOverField_eq (Sigma m hf ↘ Spec (.of k)) F 1) ≪≫
    cohomologyOneIso (Sigma m hf ↘ Spec (.of k)) (chartCover m hf) F
      (top_eq_iSup_chartCover m hf) (isAffineOpen_chartCover m hf)).toLinearEquiv

/-- `Hⁿ(Σ, F) = 0` for `n ≥ 2`. -/
theorem isZero_cohomology_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    Limits.IsZero (cohomologyOverField k (Sigma m hf ↘ Spec (.of k)) F n) := by
  rw [Stacks.TwoAffineCech.cohomologyOverField_eq]
  exact Stacks.TwoAffineCech.isZero_cohomology_of_two_le (Sigma m hf ↘ Spec (.of k))
    (chartCover m hf) F (top_eq_iSup_chartCover m hf) (isAffineOpen_chartCover m hf) hn


/-! ### The structure sheaf -/

theorem op0_chartCover : TwoChart.op0 (chartCover m hf) = (ι₀ m hf) ''ᵁ ⊤ := by
  rw [Scheme.Hom.image_top_eq_opensRange]
  exact le_antisymm (iInf_le _ 0) (le_iInf fun j => by fin_cases j; exact le_rfl)

theorem op1_chartCover : TwoChart.op1 (chartCover m hf) = (ι₁ m hf) ''ᵁ ⊤ := by
  rw [Scheme.Hom.image_top_eq_opensRange]
  exact le_antisymm (iInf_le _ 0) (le_iInf fun j => by fin_cases j; exact le_rfl)

theorem op01_chartCover :
    TwoChart.op01 (chartCover m hf) = (overlapChart₀ f ≫ ι₀ m hf) ''ᵁ ⊤ := by
  rw [Scheme.Hom.image_top_eq_opensRange]
  have h1 : TwoChart.op01 (chartCover m hf) = (ι₀ m hf).opensRange ⊓ (ι₁ m hf).opensRange :=
    le_antisymm (le_inf (iInf_le _ 0) (iInf_le _ 1))
      (le_iInf fun j => by fin_cases j; exacts [inf_le_left, inf_le_right])
  rw [h1]
  refine TopologicalSpace.Opens.ext ?_
  have hpb := isPullback_charts m hf
  have h2 : overlapChart₀ f ≫ ι₀ m hf =
      hpb.isoPullback.hom ≫ Limits.pullback.fst (ι₀ m hf) (ι₁ m hf) ≫ ι₀ m hf := by
    rw [hpb.isoPullback_hom_fst_assoc]
  have h3 := IsOpenImmersion.range_pullback_to_base_of_left (ι₀ m hf) (ι₁ m hf)
  change Set.range (ι₀ m hf) ∩ Set.range (ι₁ m hf) = Set.range (overlapChart₀ f ≫ ι₀ m hf)
  rw [h2, ← h3]
  exact (hpb.isoPullback.hom.surjective.range_comp _).symm

/-- The structure sheaf of `Σ` on the two charts is `structureGluing m hf`. -/
def unitModel : TwoChart.Model (Sigma m hf ↘ Spec (.of k)) (chartCover m hf)
    (SheafOfModules.unit (Sigma m hf).ringCatSheaf) (structureGluing m hf).cech :=
  TwoChart.unitModel (Sigma m hf ↘ Spec (.of k)) (chartCover m hf) (ι₀ m hf) (ι₁ m hf)
    (toOverlap₀ f) (toOverlap₁ m hf) (isPullback_charts m hf).w
    (op0_chartCover m hf) (op1_chartCover m hf) (op01_chartCover m hf)
    (ι₀_over m hf) (ι₁_over m hf)
    (RingHom.ext fun c => QuadraticAlgebra.ext
      (show toLaurent (Polynomial.C c) = LaurentPolynomial.C c from Polynomial.toLaurent_C c)
      (show toLaurent (0 : k[X]) = 0 from map_zero _))
    (structureGluing m hf).cech (fun _ => rfl)

/-- `H⁰(Σ, 𝒪_Σ)` is the space of sections of `structureGluing m hf`. -/
def cohomologyZeroUnitEquiv :
    cohomologyOverField k (Sigma m hf ↘ Spec (.of k))
      (SheafOfModules.unit (Sigma m hf).ringCatSheaf) 0 ≃ₗ[k] (structureGluing m hf).sections :=
  (cohomologyZeroEquiv m hf _).trans (unitModel m hf).kerEquiv

/-- `H¹(Σ, 𝒪_Σ)` is the `H¹` of `structureGluing m hf`. -/
def cohomologyOneUnitEquiv :
    cohomologyOverField k (Sigma m hf ↘ Spec (.of k))
      (SheafOfModules.unit (Sigma m hf).ringCatSheaf) 1 ≃ₗ[k] (structureGluing m hf).H1 :=
  (cohomologyOneEquiv m hf _).trans (unitModel m hf).cokerEquiv

/-- `h⁰(Σ, 𝒪_Σ) = 1 + max (1 - m) 0`. -/
theorem finrank_cohomology_zero_unit :
    Module.finrank k (cohomologyOverField k (Sigma m hf ↘ Spec (.of k))
      (SheafOfModules.unit (Sigma m hf).ringCatSheaf) 0) = 1 + (1 - (m : ℤ)).toNat :=
  (cohomologyZeroUnitEquiv m hf).finrank_eq.trans (finrank_sections m hf)

/-- `h¹(Σ, 𝒪_Σ) = m - 1` (truncated subtraction: `0` for `m = 0`). -/
theorem finrank_cohomology_one_unit :
    Module.finrank k (cohomologyOverField k (Sigma m hf ↘ Spec (.of k))
      (SheafOfModules.unit (Sigma m hf).ringCatSheaf) 1) = m - 1 :=
  (cohomologyOneUnitEquiv m hf).finrank_eq.trans (finrank_H1 m hf)

/-- **`χ(𝒪_Σ) = 2 - m`**, for the Euler characteristic of `AbelianPetri/Sheaves.lean`. -/
theorem chi_unit (m : ℕ) {f : ℂ[X]} (hf : f.natDegree ≤ 2 * m) :
    AbelianPetri.chi (Over.mk (Sigma m hf ↘ Spec (.of ℂ)))
      (SheafOfModules.unit (Sigma m hf).ringCatSheaf) = 2 - (m : ℤ) := by
  have hsupp : (Function.support fun i : ℕ => (-1 : ℤ) ^ i *
      (hi (Over.mk (Sigma m hf ↘ Spec (.of ℂ)))
        (SheafOfModules.unit (Sigma m hf).ringCatSheaf) i : ℤ)) ⊆
      (({0, 1} : Finset ℕ) : Set ℕ) := by
    intro i hi'
    by_contra hne
    have h2 : 2 ≤ i := by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or] at hne
      lia
    have hz := isZero_cohomology_of_two_le m hf
      (SheafOfModules.unit (Sigma m hf).ringCatSheaf) h2
    have : Subsingleton (cohomologyOverField ℂ (Sigma m hf ↘ Spec (.of ℂ))
        (SheafOfModules.unit (Sigma m hf).ringCatSheaf) i) :=
      ModuleCat.subsingleton_of_isZero hz
    exact hi' (by
      change (-1 : ℤ) ^ i * ((Module.finrank ℂ (cohomologyOverField ℂ
        (Sigma m hf ↘ Spec (.of ℂ)) (SheafOfModules.unit (Sigma m hf).ringCatSheaf) i) : ℕ) : ℤ)
          = 0
      rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero])
  refine (finsum_eq_sum_of_support_subset _ hsupp).trans ?_
  rw [Finset.sum_pair (by decide)]
  change (-1 : ℤ) ^ 0 * ((Module.finrank ℂ (cohomologyOverField ℂ (Sigma m hf ↘ Spec (.of ℂ))
      (SheafOfModules.unit (Sigma m hf).ringCatSheaf) 0) : ℕ) : ℤ) +
    (-1 : ℤ) ^ 1 * ((Module.finrank ℂ (cohomologyOverField ℂ (Sigma m hf ↘ Spec (.of ℂ))
      (SheafOfModules.unit (Sigma m hf).ringCatSheaf) 1) : ℕ) : ℤ) = _
  rw [finrank_cohomology_zero_unit, finrank_cohomology_one_unit]
  lia

end AbelianPetri.Spectral.DoubleCover
