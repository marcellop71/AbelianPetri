/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.IncidenceScheme
import AbelianPetri.IncidenceCurve
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport

/-!
# The group acting on the incidence curve `Z₀ ⊂ X × 𝔸¹` and on its function field

Part of the second proof for pencils in degree `g - 1` (`paper/degree-g-1.pdf`, Remark
`rem:eigen` step 3, Lemma `lem:gonal`): steps S5–S6 of the plan of `IncidenceCurve.lean`, between
the curve `Z₀` of `IncidenceScheme.lean` and the field theory of `IncidenceCurve.lean`. A group
`G` acts on `X × 𝔸¹ = fam X` by automorphisms over `𝔸¹` (`ρ : G →* Aut (fam X)`); the statements
are first for such a `ρ`, then for `G = K(L)` acting by translations and for
`G = K(L) ⋊ {±1}` (`pmGroup`), with `x ↦ x⁻¹`.

## Proved here

* **A.** `famMap f = f × 𝟙` on `X × 𝔸¹`, functorial (`famAut : Aut X →* Aut (fam X)`), over `𝔸¹`
  (`famMap_famA`), sending the point `(a, l)` to `(a ≫ f, l)` (`famMap_pt`). `transAut`: the
  translations as a homomorphism from the `ℂ`-points to `Aut X` (`k ↦ t_{k⁻¹}`, so that it is a
  homomorphism for `Aut`'s multiplication without commutativity; on points `a ↦ a k⁻¹`,
  `transFam_pt`). `invAut`: `x ↦ x⁻¹`, with `ι² = 1` (`invAut_mul_self`) and
  `ι t_k = t_{k⁻¹} ι` (`invAut_mul_transAut`, `X` commutative). `pmGroup X K`: the subgroup
  `{t_k, t_k ι : k ∈ K}` of `Aut (fam X)` (`dihedral`), finite when `K` is.
* **B.** `image_subset_of_ptIn`: a morphism of `X × 𝔸¹` sending the `ℂ`-points of a closed `Z`
  into `Z` sends `Z` into `Z` (closed points are dense in closed subsets: Jacobson).
  `stab ρ Z`, the stabiliser of the closed set; `stab_eq_top`. `resAut ρ Z : stab ρ Z →*
  Aut (redSub Z)`, the action on the reduced subscheme, over `𝔸¹` (`resAut_redA`).
* **C.** `ffAction φ`: a group acting on an integral scheme `W` by `φ : H →* Aut W` acts on
  `W.functionField` (`MulSemiringAction`); if the action is over `g : W ⟶ 𝔸¹` it fixes
  `coordOf g` (`smul_coordOf`) and commutes with `ℂ` (`smulCommClass_ffAction`). For
  `H = stab ρ Z₀`: `ffStabAction`, `stab_smul_coordOf`, `smulCommClass_stab`.
* **D.** `eq_of_ffMap_eq`: two dominant morphisms of integral schemes over a separated `Y ⟶ S`
  with the same map on function fields are equal. Hence `faithfulSMul_ffAction` (`φ` injective),
  `faithfulSMul_stab` (every `g ≠ 1` of the stabiliser moves a point of `Z₀`; for translations,
  `transFam_free`) and `faithfulSMul_subgroup`: a subgroup of `Aut W` over `g` is faithful on
  `ℂ(W)`. The group that acts faithfully in general is the image `actGroup ρ Z₀` of the
  stabiliser in `Aut (redSub Z₀)`: a reflection `x ↦ x⁻¹ k` may fix `Z₀` pointwise.
* **E.** `finite_ptIn_of_lt`: a proper closed subset of `Z₀` (irreducible, finite fibres) has
  points over finitely many `l`. `exists_finite_mem_stab`: for `l` outside a finite set, an
  element of `G` sending a point of `Z₀` over `l` into `Z₀` stabilises `Z₀` (`Z₀` an irreducible
  component of a `G`-stable `Z`, `G` finite). `exists_finite_orbit`,
  `exists_finite_ncard_le_actGroup`: if the fibres of `Z` are single `G`-orbits, the fibre of
  `Z₀` over a general `l` is one orbit of the stabiliser, so has at most `|actGroup ρ Z₀|` points.
* `nonempty_algEquiv_ratFunc`: for a finite subgroup `H` of `Aut W` over `g : W ⟶ 𝔸¹` dominant
  and separated, `[ℂ(W) : ℂ(l)] ≤ |H|` gives `E' ≅ ℂ(t)` for every `ℂ ⊊ E' ⊆ ℂ(W)^H`
  (`IncidenceCurve.nonempty_algEquiv_of_le_fixedPoints` with the instances of C and D).
* `EigenCorrespondence.exists_component_action`: for an `EigenCorrespondence` `Z` and `K(L)`
  finite, the closed set `Z ∪ ι Z` (`symmClosed`) is stable under `K(L) ⋊ {±1}`
  (`stab_pmGroup_eq_top`), its fibres are single orbits (`exists_pmGroup_apply`, from `fibre_pm`),
  and it has a component `Z₀`, an integral curve dominating `𝔸¹`, with a finite group `H` of
  automorphisms over `𝔸¹`, faithful on `ℂ(Z₀)`, fixing `l`, commuting with `ℂ`, such that the
  general fibre of `l` on `Z₀` has at most `|H|` points.

## Not proved here

* The degree `[ℂ(Z₀) : ℂ(l)]` bounded by the number of points of a general fibre (S4): it is the
  hypothesis `hdeg` of `nonempty_algEquiv_ratFunc`, to be combined with the bound of E.
* `Z₀` is a component of `Z ∪ ι Z`, not of `Z`: the field `inv` of `EigenCorrespondence` (stable
  under `x ↦ x⁻¹` away from `2 φ_L = 0`) is not used, and `Z` itself is not shown stable under
  `K(L) ⋊ {±1}`. For the translations alone `Z` is stable (`stab_transFam_eq_top`), but its
  fibres are two orbits.
* `K(L)` finite is a hypothesis (`OpenPoints.openKLFinite` in the setting of the theorem).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory TopologicalSpace

namespace AbelianPetri.IncidenceAction

open PencilFamily PencilIncidence DegreeGMinusOne IncidenceScheme

section FunctionField

variable {W : Scheme.{0}} [IsIntegral W]

/-- Every rational function is the germ of a section over a nonempty open. -/
theorem exists_germToFunctionField (f : W.functionField) :
    ∃ (U : W.Opens) (_ : Nonempty U) (s : Γ(W, U)), (W.germToFunctionField U).hom s = f := by
  obtain ⟨U, hU, s, hs⟩ := W.presheaf.exists_germ_eq (x := genericPoint W) f
  exact ⟨U, ⟨⟨_, hU⟩⟩, s, hs⟩

/-- The map on function fields depends on the morphism only. -/
theorem ffMap_congr {a b : W ⟶ W} [IsDominant a] [IsDominant b] (h : a = b) :
    dominantFunctionFieldMap a = dominantFunctionFieldMap b := by
  subst h
  rfl

/-- The identity induces the identity on the function field. -/
theorem ffMap_id : dominantFunctionFieldMap (𝟙 W) = RingHom.id W.functionField := by
  ext f
  obtain ⟨U, hU, s, rfl⟩ := exists_germToFunctionField f
  obtain ⟨⟨x, hx⟩⟩ := id hU
  have := dominantFunctionFieldMap_germToFunctionField_of_mem (𝟙 W) x U hx U hx le_rfl s
  have h : (𝟙 W : W ⟶ W).appLE U U le_rfl = 𝟙 _ :=
    (Scheme.Hom.appLE_eq_app (𝟙 W)).trans (Scheme.Hom.id_app U)
  rw [this, h]
  rfl

/-- The map on function fields, on the germ of a global section. -/
theorem ffMap_germ_top (σ : W ⟶ W) [IsDominant σ] (s : Γ(W, ⊤)) :
    dominantFunctionFieldMap σ ((W.germToFunctionField ⊤).hom s) =
      (W.germToFunctionField ⊤).hom (σ.appTop.hom s) := by
  have := dominantFunctionFieldMap_germToFunctionField_of_mem σ (genericPoint W) ⊤ trivial ⊤
    trivial le_top s
  rw [this]
  congr 2
  simp only [Scheme.Hom.appLE, Opens.map_top, homOfLE_refl, op_id,
    CategoryTheory.Functor.map_id]
  rfl

variable {H : Type*} [Group H]

/-- **The action on the function field** of a group acting on an integral scheme `W` by
`φ : H →* Aut W`: `h • f = (φ h)⁻¹^* f`. -/
noncomputable abbrev ffAction (φ : H →* Aut W) : MulSemiringAction H W.functionField where
  smul h f := dominantFunctionFieldMap (φ h).asIso.inv f
  one_smul f := by
    change dominantFunctionFieldMap (φ 1).asIso.inv f = f
    rw [ffMap_congr (b := 𝟙 W) (by rw [map_one]; rfl), ffMap_id]
    rfl
  mul_smul g h f := by
    change dominantFunctionFieldMap (φ (g * h)).asIso.inv f =
      dominantFunctionFieldMap (φ g).asIso.inv (dominantFunctionFieldMap (φ h).asIso.inv f)
    rw [ffMap_congr (b := (φ g).asIso.inv ≫ (φ h).asIso.inv) (by rw [map_mul]; rfl),
      Stacks.Chow.dominantFunctionFieldMap_comp]
    rfl
  smul_zero h := map_zero (dominantFunctionFieldMap (φ h).asIso.inv)
  smul_add h := map_add (dominantFunctionFieldMap (φ h).asIso.inv)
  smul_one h := map_one (dominantFunctionFieldMap (φ h).asIso.inv)
  smul_mul h := map_mul (dominantFunctionFieldMap (φ h).asIso.inv)

/-- The definition of the action. -/
theorem ffAction_smul (φ : H →* Aut W) (h : H) (f : W.functionField) :
    letI := ffAction φ
    h • f = dominantFunctionFieldMap (φ h).asIso.inv f := rfl


section Invariant

variable (g : W ⟶ aff1)

/-- An endomorphism over `𝔸¹` fixes the coordinate. -/
theorem ffMap_coordOf (σ : W ⟶ W) [IsDominant σ] (hσ : σ ≫ g = g) :
    dominantFunctionFieldMap σ (coordOf g) = coordOf g := by
  rw [coordOf, ffMap_germ_top]
  congr 1
  conv_rhs => rw [← hσ]
  rw [Scheme.Hom.comp_appTop]
  rfl

/-- An endomorphism over `𝔸¹` fixes the constants. -/
theorem ffMap_algebraMap (σ : W ⟶ W) [IsDominant σ] (hσ : σ ≫ g = g) (c : ℂ) :
    dominantFunctionFieldMap σ ((ffAlgebra g).algebraMap c) = (ffAlgebra g).algebraMap c := by
  change dominantFunctionFieldMap σ ((W.germToFunctionField ⊤).hom
      ((g ≫ aff1Str).appTop.hom ((Scheme.ΓSpecIso (.of ℂ)).inv.hom c))) =
    (W.germToFunctionField ⊤).hom
      ((g ≫ aff1Str).appTop.hom ((Scheme.ΓSpecIso (.of ℂ)).inv.hom c))
  rw [ffMap_germ_top]
  congr 1
  conv_rhs => rw [← hσ, Category.assoc]
  rw [Scheme.Hom.comp_appTop]
  rfl

variable (φ : H →* Aut W)

omit [IsIntegral W] in
/-- If the group acts over `s`, so do the inverses. -/
theorem inv_comp_of_hom_comp {S : Scheme.{0}} (s : W ⟶ S)
    (hφ : ∀ h, (φ h).asIso.hom ≫ s = s) (h : H) : (φ h).asIso.inv ≫ s = s :=
  (Iso.inv_comp_eq _).2 (hφ h).symm

/-- **The coordinate `l` is invariant** under a group acting over `𝔸¹`. -/
theorem smul_coordOf (hφ : ∀ h, (φ h).asIso.hom ≫ g = g) (h : H) :
    letI := ffAction φ
    h • coordOf g = coordOf g :=
  ffMap_coordOf g _ (inv_comp_of_hom_comp φ g hφ h)

/-- The constants are invariant under a group acting over `𝔸¹`. -/
theorem smul_algebraMap (hφ : ∀ h, (φ h).asIso.hom ≫ g = g) (h : H) (c : ℂ) :
    letI := ffAction φ
    h • (ffAlgebra g).algebraMap c = (ffAlgebra g).algebraMap c :=
  ffMap_algebraMap g _ (inv_comp_of_hom_comp φ g hφ h) c

/-- **The action commutes with `ℂ`.** -/
theorem smulCommClass_ffAction (hφ : ∀ h, (φ h).asIso.hom ≫ g = g) :
    letI := ffAction φ
    letI := ffAlgebra g
    SMulCommClass H ℂ W.functionField := by
  let := ffAction φ
  let := ffAlgebra g
  refine ⟨fun h c f => ?_⟩
  rw [Algebra.smul_def, Algebra.smul_def, smul_mul']
  congr 1
  exact smul_algebraMap g φ hφ h c

end Invariant

section Faithful

/-- `SpecMap_stalkMap_fromSpecStalk`, with the stalk map transported along `f x = z`. -/
theorem SpecMap_cast_fromSpecStalk {X Y : Scheme.{0}} (f : X ⟶ Y) (x : X) {z : Y}
    (h : f.base x = z) :
    Spec.map (h ▸ f.stalkMap x) ≫ Y.fromSpecStalk z = X.fromSpecStalk x ≫ f := by
  cases h
  exact Scheme.SpecMap_stalkMap_fromSpecStalk f

/-- The generic point `Spec 𝒪_{W, η} ⟶ W` is dominant. -/
instance isDominant_fromSpecStalk_genericPoint :
    IsDominant (W.fromSpecStalk (genericPoint W)) := by
  refine ⟨dense_iff_closure_eq.2 (Set.eq_univ_of_univ_subset ?_)⟩
  rw [← genericPoint_closure W]
  exact closure_mono (Set.singleton_subset_iff.2 ⟨_, Scheme.fromSpecStalk_closedPoint⟩)

/-- Morphisms with the same map on function fields agree on the generic point. -/
theorem fromSpecStalk_comp_eq {Y : Scheme.{0}} [IsIntegral Y] (f g : W ⟶ Y) [IsDominant f]
    [IsDominant g] (h : dominantFunctionFieldMap f = dominantFunctionFieldMap g) :
    W.fromSpecStalk (genericPoint W) ≫ f = W.fromSpecStalk (genericPoint W) ≫ g := by
  have hf : f.base (genericPoint W) = genericPoint Y :=
    ((tfae_isDominant_of_isIntegral f).out 1 2).mp (inferInstance : IsDominant _)
  have hg : g.base (genericPoint W) = genericPoint Y :=
    ((tfae_isDominant_of_isIntegral g).out 1 2).mp (inferInstance : IsDominant _)
  rw [← SpecMap_cast_fromSpecStalk f _ hf, ← SpecMap_cast_fromSpecStalk g _ hg]
  congr 2
  exact CommRingCat.hom_ext h

/-- **A dominant morphism of integral schemes into a separated one is determined by its map on
function fields.** -/
theorem eq_of_ffMap_eq {Y S : Scheme.{0}} [IsIntegral Y] (f g : W ⟶ Y) [IsDominant f]
    [IsDominant g] (s : Y ⟶ S) [IsSeparated s] (hs : f ≫ s = g ≫ s)
    (h : dominantFunctionFieldMap f = dominantFunctionFieldMap g) : f = g :=
  ext_of_isDominant_of_isSeparated s hs (W.fromSpecStalk (genericPoint W))
    (fromSpecStalk_comp_eq f g h)

/-- **Faithfulness on the function field**: an injective `φ : H →* Aut W` over a separated
`s : W ⟶ S` gives a faithful action on `ℂ(W)`. -/
theorem faithfulSMul_ffAction (φ : H →* Aut W) (hinj : Function.Injective φ) {S : Scheme.{0}}
    (s : W ⟶ S) [IsSeparated s] (hs : ∀ h, (φ h).asIso.hom ≫ s = s) :
    letI := ffAction φ
    FaithfulSMul H W.functionField := by
  let := ffAction φ
  refine ⟨fun {h h'} hh => ?_⟩
  have h1 : dominantFunctionFieldMap (φ h).asIso.inv = dominantFunctionFieldMap (φ h').asIso.inv :=
    RingHom.ext hh
  have h2 := eq_of_ffMap_eq _ _ s
    ((inv_comp_of_hom_comp φ s hs h).trans (inv_comp_of_hom_comp φ s hs h').symm) h1
  have h3 : φ h⁻¹ = φ h'⁻¹ := by
    rw [map_inv, map_inv]
    exact Aut.ext (Iso.ext h2)
  exact inv_injective (hinj h3)

end Faithful

end FunctionField

section Restrict

variable {X : Over (Spec (.of ℂ))}

/-- The closed point `(a, l)` of `X × 𝔸¹`. -/
noncomputable abbrev pt (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (l : ℂ) : fam X :=
  (incPt a l).base (IsLocalRing.closedPoint ℂ)

/-- **B.** A morphism sending the `ℂ`-points of a closed `Z` into `Z` sends `Z` into `Z`:
the closed points of `Z` are dense in `Z`. -/
theorem image_subset_of_ptIn [LocallyOfFiniteType X.hom] (σ : fam X ⟶ fam X)
    (Z : Closeds (fam X)) (h : ∀ a l, PtIn X Z a l → σ.base (pt a l) ∈ (Z : Set (fam X))) :
    σ.base '' (Z : Set (fam X)) ⊆ Z := by
  have : JacobsonSpace (fam X) := LocallyOfFiniteType.jacobsonSpace (famX X ≫ X.hom)
  have h1 : closure ((Z : Set (fam X)) ∩ closedPoints (fam X)) = Z :=
    JacobsonSpace.closure_inter_closedPoints Z.isClosed
  have h2 : σ.base '' ((Z : Set (fam X)) ∩ closedPoints (fam X)) ⊆ Z := by
    rintro _ ⟨y, ⟨hyZ, hy⟩, rfl⟩
    obtain ⟨a, l, rfl⟩ := exists_incPt_of_isClosed y (mem_closedPoints_iff.1 hy)
    exact h a l hyZ
  calc σ.base '' (Z : Set (fam X))
      = σ.base '' closure ((Z : Set (fam X)) ∩ closedPoints (fam X)) := by rw [h1]
    _ ⊆ closure (σ.base '' ((Z : Set (fam X)) ∩ closedPoints (fam X))) :=
        image_closure_subset_closure_image σ.continuous
    _ ⊆ Z := closure_minimal h2 Z.isClosed

/-- The restriction to the reduced subscheme on `Z` of a morphism sending `Z` into `Z`. -/
noncomputable def resHom (Z : Closeds (fam X)) (σ : fam X ⟶ fam X)
    (h : σ.base '' (Z : Set (fam X)) ⊆ Z) : redSub Z ⟶ redSub Z :=
  Scheme.IdealSheafData.subschemeMap _ _ σ (by
    rw [Scheme.IdealSheafData.map_vanishingIdeal]
    exact Scheme.IdealSheafData.vanishingIdeal_antimono (Closeds.closure_le.2 h))

/-- The restriction commutes with the immersion. -/
@[reassoc]
theorem resHom_ι (Z : Closeds (fam X)) (σ : fam X ⟶ fam X)
    (h : σ.base '' (Z : Set (fam X)) ⊆ Z) : resHom Z σ h ≫ redι Z = redι Z ≫ σ :=
  Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _

variable {G : Type*} [Group G] (ρ : G →* Aut (fam X))

/-- The action on points: `1`. -/
theorem ρ_one_apply (y : fam X) : (ρ 1).asIso.hom.base y = y := by
  rw [map_one]
  rfl

/-- The action on points: products. -/
theorem ρ_mul_apply (g h : G) (y : fam X) :
    (ρ (g * h)).asIso.hom.base y = (ρ g).asIso.hom.base ((ρ h).asIso.hom.base y) := by
  rw [map_mul]
  rfl

/-- The action of `g⁻¹`. -/
theorem ρ_inv_hom (g : G) : (ρ g⁻¹).asIso.hom = (ρ g).asIso.inv := by
  rw [map_inv]
  rfl

/-- The action on points: inverses. -/
theorem ρ_inv_apply (g : G) (y : fam X) : (ρ g⁻¹).asIso.hom.base ((ρ g).asIso.hom.base y) = y := by
  rw [← ρ_mul_apply, inv_mul_cancel, ρ_one_apply]

/-- **The stabiliser** of a closed set `Z ⊂ X × 𝔸¹` in a group acting on `X × 𝔸¹`. -/
def stab (Z : Closeds (fam X)) : Subgroup G where
  carrier := {g | (ρ g).asIso.hom.base '' (Z : Set (fam X)) = Z}
  one_mem' := by
    change (ρ 1).asIso.hom.base '' (Z : Set (fam X)) = Z
    exact (Set.image_congr fun y _ => ρ_one_apply ρ y).trans (Set.image_id' _)
  mul_mem' {g h} hg hh := by
    have hg' : (ρ g).asIso.hom.base '' (Z : Set (fam X)) = Z := hg
    have hh' : (ρ h).asIso.hom.base '' (Z : Set (fam X)) = Z := hh
    change (ρ (g * h)).asIso.hom.base '' (Z : Set (fam X)) = Z
    conv_rhs => rw [← hg', ← hh', Set.image_image]
    exact Set.image_congr fun y _ => ρ_mul_apply ρ g h y
  inv_mem' {g} hg := by
    have hg' : (ρ g).asIso.hom.base '' (Z : Set (fam X)) = Z := hg
    change (ρ g⁻¹).asIso.hom.base '' (Z : Set (fam X)) = Z
    conv_lhs => rw [← hg', Set.image_image]
    exact (Set.image_congr fun y _ => ρ_inv_apply ρ g y).trans (Set.image_id' _)

/-- Membership in the stabiliser. -/
theorem mem_stab {Z : Closeds (fam X)} {g : G} :
    g ∈ stab ρ Z ↔ (ρ g).asIso.hom.base '' (Z : Set (fam X)) = Z := Iff.rfl

/-- An element of the stabiliser sends `Z` into `Z`. -/
theorem stab_hom_subset {Z : Closeds (fam X)} (g : stab ρ Z) :
    (ρ g).asIso.hom.base '' (Z : Set (fam X)) ⊆ Z := g.2.subset

/-- So does its inverse. -/
theorem stab_inv_subset {Z : Closeds (fam X)} (g : stab ρ Z) :
    (ρ g).asIso.inv.base '' (Z : Set (fam X)) ⊆ Z := by
  rw [← ρ_inv_hom]
  exact ((stab ρ Z).inv_mem g.2).subset

/-- **The stabiliser of `Z` acts on the reduced subscheme on `Z`.** -/
noncomputable def resAut (Z : Closeds (fam X)) : stab ρ Z →* Aut (redSub Z) where
  toFun g := .of
    { hom := resHom Z (ρ g).asIso.hom (stab_hom_subset ρ g)
      inv := resHom Z (ρ g).asIso.inv (stab_inv_subset ρ g)
      hom_inv_id := by
        rw [← cancel_mono (redι Z)]
        simp [resHom_ι, resHom_ι_assoc]
      inv_hom_id := by
        rw [← cancel_mono (redι Z)]
        simp [resHom_ι, resHom_ι_assoc] }
  map_one' := by
    refine Aut.ext (Iso.ext ?_)
    rw [← cancel_mono (redι Z)]
    refine (resHom_ι Z _ (stab_hom_subset ρ 1)).trans ?_
    rw [OneMemClass.coe_one, map_one]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  map_mul' g h := by
    refine Aut.ext (Iso.ext ?_)
    rw [← cancel_mono (redι Z)]
    refine (resHom_ι Z _ (stab_hom_subset ρ (g * h))).trans ?_
    have e1 := resHom_ι Z (ρ h).asIso.hom (stab_hom_subset ρ h)
    have e2 := resHom_ι Z (ρ g).asIso.hom (stab_hom_subset ρ g)
    rw [Subgroup.coe_mul, map_mul]
    change redι Z ≫ ((ρ h).asIso.hom ≫ (ρ g).asIso.hom) =
      (resHom Z (ρ h).asIso.hom (stab_hom_subset ρ h) ≫
        resHom Z (ρ g).asIso.hom (stab_hom_subset ρ g)) ≫ redι Z
    rw [Category.assoc, e2, reassoc_of% e1]

/-- The action on `Z` commutes with the immersion. -/
@[reassoc]
theorem resAut_ι (Z : Closeds (fam X)) (g : stab ρ Z) :
    (resAut ρ Z g).asIso.hom ≫ redι Z = redι Z ≫ (ρ g).asIso.hom :=
  resHom_ι Z _ (stab_hom_subset ρ g)

/-- The action on `Z` is over `𝔸¹` when that on `X × 𝔸¹` is. -/
theorem resAut_redA (Z : Closeds (fam X)) (hA : ∀ g, (ρ g).asIso.hom ≫ famA X = famA X)
    (g : stab ρ Z) : (resAut ρ Z g).asIso.hom ≫ redA Z = redA Z := by
  rw [resAut_ι_assoc, hA]

/-- The action on `Z` on points. -/
theorem resAut_apply (Z : Closeds (fam X)) (g : stab ρ Z) (w : redSub Z) :
    (redι Z).base ((resAut ρ Z g).asIso.hom.base w) = (ρ g).asIso.hom.base ((redι Z).base w) :=
  congrArg (fun k => k.base w) (resAut_ι ρ Z g)

/-- The action on `Z` is faithful when every `g ≠ 1` of the stabiliser moves a point of `Z`. -/
theorem resAut_injective (Z : Closeds (fam X))
    (hfree : ∀ g ∈ stab ρ Z, g ≠ 1 → ∃ y ∈ (Z : Set (fam X)), (ρ g).asIso.hom.base y ≠ y) :
    Function.Injective (resAut ρ Z) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  by_contra hne
  obtain ⟨y, hy, hgy⟩ := hfree g g.2 (fun h => hne (Subtype.ext h))
  rw [← range_redι Z] at hy
  obtain ⟨w, rfl⟩ := hy
  refine hgy ?_
  rw [← resAut_apply, hg]
  rfl

end Restrict

section Main

variable {X : Over (Spec (.of ℂ))} {G : Type*} [Group G] (ρ : G →* Aut (fam X))
  (Z₀ : Closeds (fam X)) [IsIntegral (redSub Z₀)]

/-- **C. The stabiliser of `Z₀` acts on the function field `ℂ(Z₀)`.** -/
noncomputable abbrev ffStabAction : MulSemiringAction (stab ρ Z₀) (redSub Z₀).functionField :=
  ffAction (resAut ρ Z₀)

variable (hA : ∀ g, (ρ g).asIso.hom ≫ famA X = famA X)
include hA

/-- **C.** The stabiliser fixes the eigenvalue `l`. -/
theorem stab_smul_coordOf (h : stab ρ Z₀) :
    letI := ffStabAction ρ Z₀
    h • coordOf (redA Z₀) = coordOf (redA Z₀) :=
  smul_coordOf (redA Z₀) (resAut ρ Z₀) (resAut_redA ρ Z₀ hA) h

/-- **C.** The action of the stabiliser commutes with `ℂ`. -/
theorem smulCommClass_stab :
    letI := ffStabAction ρ Z₀
    letI := ffAlgebra (redA Z₀)
    SMulCommClass (stab ρ Z₀) ℂ (redSub Z₀).functionField :=
  smulCommClass_ffAction (redA Z₀) (resAut ρ Z₀) (resAut_redA ρ Z₀ hA)

/-- **D.** The stabiliser acts faithfully on `ℂ(Z₀)` when every `g ≠ 1` in it moves a point of
`Z₀`. -/
theorem faithfulSMul_stab [IsSeparated X.hom]
    (hfree : ∀ g ∈ stab ρ Z₀, g ≠ 1 → ∃ y ∈ (Z₀ : Set (fam X)), (ρ g).asIso.hom.base y ≠ y) :
    letI := ffStabAction ρ Z₀
    FaithfulSMul (stab ρ Z₀) (redSub Z₀).functionField :=
  faithfulSMul_ffAction (resAut ρ Z₀) (resAut_injective ρ Z₀ hfree) (redA Z₀)
    (resAut_redA ρ Z₀ hA)

end Main

section Orbits

variable {X : Over (Spec (.of ℂ))} [LocallyOfFiniteType X.hom] {G : Type*} [Group G]
  (ρ : G →* Aut (fam X))

/-- **B.** A closed set whose `ℂ`-points are stable under the group is stable. -/
theorem stab_eq_top (Z : Closeds (fam X))
    (h : ∀ g a l, PtIn X Z a l → (ρ g).asIso.hom.base (pt a l) ∈ (Z : Set (fam X))) :
    stab ρ Z = ⊤ := by
  refine eq_top_iff.2 fun g _ => ?_
  have hsub : ∀ g : G, (ρ g).asIso.hom.base '' (Z : Set (fam X)) ⊆ Z := fun g =>
    image_subset_of_ptIn _ Z (h g)
  refine subset_antisymm (hsub g) fun y hy => ⟨(ρ g⁻¹).asIso.hom.base y, hsub g⁻¹ ⟨y, hy, rfl⟩, ?_⟩
  rw [← ρ_mul_apply, mul_inv_cancel, ρ_one_apply]

omit [LocallyOfFiniteType X.hom] in
/-- An element of `G` sending the irreducible component `Z₀` of a stable `Z` into itself
stabilises it. -/
theorem mem_stab_of_image_subset {Z Z₀ : Closeds (fam X)} (hZ₀Z : Z₀ ≤ Z)
    (hirr : IsIrreducible (Z₀ : Set (fam X)))
    (hmax : ∀ V : Set (fam X), IsIrreducible V → V ⊆ Z → (Z₀ : Set (fam X)) ⊆ V →
      V = (Z₀ : Set (fam X)))
    (hZ : stab ρ Z = ⊤) {g : G}
    (hg : (ρ g).asIso.hom.base '' (Z₀ : Set (fam X)) ⊆ Z₀) : g ∈ stab ρ Z₀ := by
  have hZ' : ∀ g : G, (ρ g).asIso.hom.base '' (Z : Set (fam X)) = Z := fun g =>
    (mem_stab ρ).1 (hZ ▸ Subgroup.mem_top g)
  have h1 : (ρ g⁻¹).asIso.hom.base '' (Z₀ : Set (fam X)) = Z₀ := by
    refine hmax _ (hirr.image _ (ρ g⁻¹).asIso.hom.continuous.continuousOn) ?_ ?_
    · exact (Set.image_mono hZ₀Z).trans (hZ' g⁻¹).subset
    · intro y hy
      exact ⟨(ρ g).asIso.hom.base y, hg ⟨y, hy, rfl⟩, ρ_inv_apply ρ g y⟩
  exact (Subgroup.inv_mem_iff _).1 h1

end Orbits

section Fibres

variable {X : Over (Spec (.of ℂ))} [LocallyOfFiniteType X.hom] [CompactSpace X.left]
  (Z₀ : Closeds (fam X)) [IsIntegral (redSub Z₀)]

/-- A proper closed subset of the curve `Z₀` is finite: its points are closed (`dim Z₀ ≤ 1`),
and it is a finite union of irreducible closed sets, each the closure of a closed point. -/
theorem finite_of_isClosed_of_ne_univ (hfin : ∀ l : ℂ, {a | PtIn X Z₀ a l}.Finite)
    (C : Set (redSub Z₀)) (hC : IsClosed C) (hne : C ≠ Set.univ) : C.Finite := by
  have hdim := topologicalKrullDim_redSub_le_one Z₀ hfin
  have : JacobsonSpace (redSub Z₀) :=
    LocallyOfFiniteType.jacobsonSpace (redι Z₀ ≫ famX X ≫ X.hom)
  have hcl : ∀ x ∈ C, IsClosed ({x} : Set (redSub Z₀)) := by
    intro x hxC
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
      exact mem_closedPoints_iff.1 hycl
    · let B : IrreducibleCloseds (redSub Z₀) :=
        ⟨Set.univ, IrreducibleSpace.isIrreducible_univ _, isClosed_univ⟩
      have hAB : A ≤ B := fun z _ => Set.mem_univ z
      have h1 : (Set.univ : Set (redSub Z₀)) ⊆ closure {x} := hmax hAB
      exact absurd (Set.eq_univ_of_univ_subset
        (h1.trans (closure_minimal (Set.singleton_subset_iff.2 hxC) hC))) hne
  have : IsLocallyNoetherian (redSub Z₀) :=
    LocallyOfFiniteType.isLocallyNoetherian (redι Z₀ ≫ famX X ≫ X.hom)
  have : CompactSpace (redSub Z₀) := (redι Z₀).isClosedEmbedding.compactSpace
  obtain ⟨S, hS, hirr, hZ⟩ :=
    NoetherianSpace.exists_finite_set_closeds_irreducible (⟨C, hC⟩ : Closeds (redSub Z₀))
  have hle : ∀ T ∈ S, (T : Set (redSub Z₀)) ⊆ C := fun T hT =>
    SetLike.coe_subset_coe.2 (hZ ▸ le_sSup hT : T ≤ ⟨C, hC⟩)
  have hsing : ∀ T ∈ S, (T : Set (redSub Z₀)).Finite := by
    intro T hT
    obtain ⟨η, hη⟩ := QuasiSober.sober (hirr T hT) T.isClosed
    have h1 : (T : Set (redSub Z₀)) = {η} := by
      rw [← hη.def, (hcl η (hle T hT hη.mem)).closure_eq]
    rw [h1]
    exact Set.finite_singleton η
  let U : Closeds (redSub Z₀) :=
    ⟨⋃ T ∈ S, (T : Set (redSub Z₀)), hS.isClosed_biUnion fun T _ => T.2⟩
  have hU : (⟨C, hC⟩ : Closeds (redSub Z₀)) ≤ U := by
    rw [hZ]
    exact sSup_le fun T hT => SetLike.coe_subset_coe.1 (Set.subset_biUnion_of_mem hT)
  exact (hS.biUnion hsing).subset (SetLike.coe_subset_coe.2 hU)

/-- **E.** A proper closed subset of `Z₀` has points over finitely many `l`. -/
theorem finite_ptIn_of_lt (hfin : ∀ l : ℂ, {a | PtIn X Z₀ a l}.Finite) (C : Closeds (fam X))
    (hC : C ≤ Z₀) (hne : C ≠ Z₀) : {l : ℂ | ∃ a, PtIn X C a l}.Finite := by
  have h1 : ((redι Z₀).base ⁻¹' (C : Set (fam X))).Finite := by
    refine finite_of_isClosed_of_ne_univ Z₀ hfin _ (C.isClosed.preimage (redι Z₀).continuous) ?_
    intro h
    refine hne (le_antisymm hC fun y hy => ?_)
    have hy' : y ∈ Set.range (redι Z₀).base := by
      rw [range_redι]
      exact hy
    obtain ⟨w, rfl⟩ := hy'
    exact (h ▸ Set.mem_univ w : w ∈ (redι Z₀).base ⁻¹' (C : Set (fam X)))
  have h2 : (C : Set (fam X)).Finite := by
    refine (h1.image (redι Z₀).base).subset fun y hy => ?_
    have hy' : y ∈ Set.range (redι Z₀).base := by
      rw [range_redι]
      exact hC hy
    obtain ⟨w, rfl⟩ := hy'
    exact ⟨w, hy, rfl⟩
  refine (h2.biUnion (t := fun y => {l : ℂ | ∃ a, pt a l = y}) fun y _ => ?_).subset ?_
  · refine Set.Subsingleton.finite ?_
    rintro l ⟨a, ha⟩ l' ⟨a', ha'⟩
    exact (incPt_apply_injective (ha.trans ha'.symm)).2
  · rintro l ⟨a, ha⟩
    exact Set.mem_biUnion ha ⟨a, rfl⟩

variable {G : Type*} [Group G] [Finite G] (ρ : G →* Aut (fam X))

/-- **E.** Outside finitely many `l`, an element of `G` sending a point of `Z₀` over `l` into `Z₀`
stabilises `Z₀`: otherwise the point lies on `Z₀ ∩ g⁻¹ Z₀`, a proper closed subset. -/
theorem exists_finite_mem_stab (hfin : ∀ l : ℂ, {a | PtIn X Z₀ a l}.Finite)
    {Z : Closeds (fam X)} (hZ₀Z : Z₀ ≤ Z) (hirr : IsIrreducible (Z₀ : Set (fam X)))
    (hmax : ∀ V : Set (fam X), IsIrreducible V → V ⊆ Z → (Z₀ : Set (fam X)) ⊆ V →
      V = (Z₀ : Set (fam X)))
    (hZ : stab ρ Z = ⊤) :
    ∃ B : Set ℂ, B.Finite ∧ ∀ (g : G) (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (l : ℂ), l ∉ B →
      PtIn X Z₀ a l → (ρ g).asIso.hom.base (pt a l) ∈ (Z₀ : Set (fam X)) → g ∈ stab ρ Z₀ := by
  let C : G → Closeds (fam X) := fun g =>
    ⟨(Z₀ : Set (fam X)) ∩ (ρ g).asIso.hom.base ⁻¹' (Z₀ : Set (fam X)),
      Z₀.isClosed.inter (Z₀.isClosed.preimage (ρ g).asIso.hom.continuous)⟩
  have hCne : ∀ g, g ∉ stab ρ Z₀ → C g ≠ Z₀ := by
    intro g hg h
    refine hg (mem_stab_of_image_subset ρ hZ₀Z hirr hmax hZ ?_)
    rintro _ ⟨y, hy, rfl⟩
    have hy' : y ∈ (C g : Set (fam X)) := h ▸ hy
    exact hy'.2
  refine ⟨⋃ g ∈ {g : G | g ∉ stab ρ Z₀}, {l : ℂ | ∃ a, PtIn X (C g) a l},
    (Set.toFinite _).biUnion fun g hg =>
      finite_ptIn_of_lt Z₀ hfin (C g) (fun y hy => hy.1) (hCne g hg), ?_⟩
  intro g a l hl ha hga
  by_contra hg
  exact hl (Set.mem_biUnion (show g ∈ {g : G | g ∉ stab ρ Z₀} from hg) ⟨a, ha, hga⟩)

/-- **E. Transitivity on general fibres.** If the fibres of `Z` over `l ∉ B₀` are single
`G`-orbits, those of the component `Z₀` over a general `l` are single orbits of its stabiliser. -/
theorem exists_finite_orbit (hfin : ∀ l : ℂ, {a | PtIn X Z₀ a l}.Finite)
    {Z : Closeds (fam X)} (hZ₀Z : Z₀ ≤ Z) (hirr : IsIrreducible (Z₀ : Set (fam X)))
    (hmax : ∀ V : Set (fam X), IsIrreducible V → V ⊆ Z → (Z₀ : Set (fam X)) ⊆ V →
      V = (Z₀ : Set (fam X)))
    (hZ : stab ρ Z = ⊤) {B₀ : Set ℂ} (hB₀ : B₀.Finite)
    (horb : ∀ (l : ℂ) (a a' : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X), l ∉ B₀ → PtIn X Z a l →
      PtIn X Z a' l → ∃ g : G, (ρ g).asIso.hom.base (pt a l) = pt a' l) :
    ∃ B : Set ℂ, B.Finite ∧ ∀ (l : ℂ) (a a' : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X), l ∉ B →
      PtIn X Z₀ a l → PtIn X Z₀ a' l →
        ∃ g ∈ stab ρ Z₀, (ρ g).asIso.hom.base (pt a l) = pt a' l := by
  obtain ⟨B, hB, h⟩ := exists_finite_mem_stab Z₀ ρ hfin hZ₀Z hirr hmax hZ
  refine ⟨B ∪ B₀, hB.union hB₀, fun l a a' hl ha ha' => ?_⟩
  obtain ⟨g, hg⟩ := horb l a a' (fun h => hl (Or.inr h)) (hZ₀Z ha) (hZ₀Z ha')
  exact ⟨g, h g a l (fun h => hl (Or.inl h)) ha (hg ▸ ha'), hg⟩

/-- **E.** The general fibre of `Z₀ → 𝔸¹` has at most `|stab Z₀|` points. -/
theorem exists_finite_ncard_le (hfin : ∀ l : ℂ, {a | PtIn X Z₀ a l}.Finite)
    {Z : Closeds (fam X)} (hZ₀Z : Z₀ ≤ Z) (hirr : IsIrreducible (Z₀ : Set (fam X)))
    (hmax : ∀ V : Set (fam X), IsIrreducible V → V ⊆ Z → (Z₀ : Set (fam X)) ⊆ V →
      V = (Z₀ : Set (fam X)))
    (hZ : stab ρ Z = ⊤) {B₀ : Set ℂ} (hB₀ : B₀.Finite)
    (horb : ∀ (l : ℂ) (a a' : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X), l ∉ B₀ → PtIn X Z a l →
      PtIn X Z a' l → ∃ g : G, (ρ g).asIso.hom.base (pt a l) = pt a' l) :
    ∃ B : Set ℂ, B.Finite ∧ ∀ l : ℂ, l ∉ B →
      {a | PtIn X Z₀ a l}.ncard ≤ Nat.card (stab ρ Z₀) := by
  obtain ⟨B, hB, h⟩ := exists_finite_orbit Z₀ ρ hfin hZ₀Z hirr hmax hZ hB₀ horb
  refine ⟨B, hB, fun l hl => ?_⟩
  rcases Set.eq_empty_or_nonempty {a | PtIn X Z₀ a l} with he | ⟨a₀, ha₀⟩
  · rw [he, Set.ncard_empty]
    exact Nat.zero_le _
  · have hinj : Function.Injective fun a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X => pt a l :=
      fun a a' haa => (incPt_apply_injective haa).1
    rw [← Set.ncard_image_of_injective _ hinj, ← Set.ncard_univ]
    refine (Set.ncard_le_ncard (t := (fun g : stab ρ Z₀ => (ρ g).asIso.hom.base (pt a₀ l)) ''
      Set.univ) ?_ (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨g, hg, hga⟩ := h l a₀ a hl ha₀ ha
    exact ⟨⟨g, hg⟩, Set.mem_univ _, hga⟩

end Fibres

section Range

open IntermediateField Module

variable {W : Scheme.{0}} [IsIntegral W] (g : W ⟶ aff1) (H : Subgroup (Aut W))

/-- **D.** A subgroup of `Aut W` acting over a separated `g : W ⟶ 𝔸¹` is faithful on `ℂ(W)`. -/
theorem faithfulSMul_subgroup [IsSeparated g] (hH : ∀ σ : H, (H.subtype σ).asIso.hom ≫ g = g) :
    letI := ffAction H.subtype
    FaithfulSMul H W.functionField :=
  faithfulSMul_ffAction H.subtype H.subtype_injective g hH

/-- **The quotient and its subquotients are rational**, from the degree bound: for a finite
group `H` of automorphisms of the integral `W` over `g : W ⟶ 𝔸¹` (dominant, separated) with
`[ℂ(W) : ℂ(l)] ≤ |H|`, every `ℂ ⊊ E' ⊆ ℂ(W)^H` is `≅ ℂ(t)`. -/
theorem nonempty_algEquiv_ratFunc [IsDominant g] [IsSeparated g] [Finite H]
    (hH : ∀ σ : H, (H.subtype σ).asIso.hom ≫ g = g) :
    letI := ffAlgebra g
    letI := ffAction H.subtype
    haveI := smulCommClass_ffAction g H.subtype hH
    ∀ [FiniteDimensional ℂ⟮coordOf g⟯ W.functionField],
      finrank ℂ⟮coordOf g⟯ W.functionField ≤ Nat.card H →
      ∀ E' : IntermediateField ℂ W.functionField,
        E' ≤ FixedPoints.intermediateField H → E' ≠ ⊥ → Nonempty (E' ≃ₐ[ℂ] RatFunc ℂ) := by
  let := ffAlgebra g
  let := ffAction H.subtype
  have := smulCommClass_ffAction g H.subtype hH
  have := faithfulSMul_subgroup g H hH
  let := Fintype.ofFinite H
  intro _ hdeg E' hE' hne
  exact IncidenceCurve.nonempty_algEquiv_of_le_fixedPoints H (coordOf g)
    (smul_coordOf g H.subtype hH) (transcendental_coordOf g)
    (by rwa [← Nat.card_eq_fintype_card]) hE' hne

end Range

section ActGroup

variable {X : Over (Spec (.of ℂ))} {G : Type*} [Group G] (ρ : G →* Aut (fam X))
  (Z₀ : Closeds (fam X))

/-- **The group acting on `Z₀`**: the image of the stabiliser in `Aut (redSub Z₀)`. -/
noncomputable def actGroup : Subgroup (Aut (redSub Z₀)) := (resAut ρ Z₀).range

/-- The group acting on `Z₀` is finite when `G` is. -/
instance finite_actGroup [Finite G] : Finite (actGroup ρ Z₀) :=
  Set.finite_coe_iff.2 (Set.finite_range _)

/-- The group acting on `Z₀` acts over `𝔸¹`. -/
theorem actGroup_redA (hA : ∀ g, (ρ g).asIso.hom ≫ famA X = famA X) (σ : actGroup ρ Z₀) :
    ((actGroup ρ Z₀).subtype σ).asIso.hom ≫ redA Z₀ = redA Z₀ := by
  obtain ⟨_, g, rfl⟩ := σ
  exact resAut_redA ρ Z₀ hA g

variable [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsIntegral (redSub Z₀)] [Finite G]

/-- **E.** The general fibre of `Z₀ → 𝔸¹` has at most `|actGroup ρ Z₀|` points. -/
theorem exists_finite_ncard_le_actGroup (hfin : ∀ l : ℂ, {a | PtIn X Z₀ a l}.Finite)
    {Z : Closeds (fam X)} (hZ₀Z : Z₀ ≤ Z) (hirr : IsIrreducible (Z₀ : Set (fam X)))
    (hmax : ∀ V : Set (fam X), IsIrreducible V → V ⊆ Z → (Z₀ : Set (fam X)) ⊆ V →
      V = (Z₀ : Set (fam X)))
    (hZ : stab ρ Z = ⊤) {B₀ : Set ℂ} (hB₀ : B₀.Finite)
    (horb : ∀ (l : ℂ) (a a' : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X), l ∉ B₀ → PtIn X Z a l →
      PtIn X Z a' l → ∃ g : G, (ρ g).asIso.hom.base (pt a l) = pt a' l) :
    ∃ B : Set ℂ, B.Finite ∧ ∀ l : ℂ, l ∉ B →
      {a | PtIn X Z₀ a l}.ncard ≤ Nat.card (actGroup ρ Z₀) := by
  obtain ⟨B, hB, h⟩ := exists_finite_orbit Z₀ ρ hfin hZ₀Z hirr hmax hZ hB₀ horb
  refine ⟨B, hB, fun l hl => ?_⟩
  rcases Set.eq_empty_or_nonempty {a | PtIn X Z₀ a l} with he | ⟨a₀, ha₀⟩
  · rw [he, Set.ncard_empty]
    exact Nat.zero_le _
  · have hinj : Function.Injective fun a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X => pt a l :=
      fun a a' haa => (incPt_apply_injective haa).1
    have hw : pt a₀ l ∈ Set.range (redι Z₀).base := by
      rw [range_redι]
      exact ha₀
    obtain ⟨w₀, hw₀⟩ := hw
    rw [← Set.ncard_image_of_injective _ hinj, ← Set.ncard_univ]
    refine (Set.ncard_le_ncard (t := (fun σ : actGroup ρ Z₀ =>
      (redι Z₀).base (σ.1.asIso.hom.base w₀)) '' Set.univ) ?_ (Set.toFinite _)).trans
      (Set.ncard_image_le (Set.toFinite _))
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨g, hg, hga⟩ := h l a₀ a hl ha₀ ha
    refine ⟨⟨resAut ρ Z₀ ⟨g, hg⟩, ⟨g, hg⟩, rfl⟩, Set.mem_univ _, ?_⟩
    change (redι Z₀).base ((resAut ρ Z₀ ⟨g, hg⟩).asIso.hom.base w₀) = pt a l
    rw [resAut_apply, hw₀]
    exact hga

end ActGroup

section Dihedral

variable {A K : Type*} [Group A] [Group K] (T : K →* A) (I : A)

/-- The subgroup `{T k, T k · I}` for an involution `I` with `I · T k = T k⁻¹ · I`. -/
def dihedral (hI : I * I = 1) (hIT : ∀ k, I * T k = T k⁻¹ * I) : Subgroup A where
  carrier := {σ | ∃ k, σ = T k ∨ σ = T k * I}
  one_mem' := ⟨1, Or.inl (map_one T).symm⟩
  mul_mem' := by
    rintro _ _ ⟨k, rfl | rfl⟩ ⟨k', rfl | rfl⟩
    · exact ⟨k * k', Or.inl (map_mul T k k').symm⟩
    · exact ⟨k * k', Or.inr (by rw [map_mul, mul_assoc])⟩
    · exact ⟨k * k'⁻¹, Or.inr (by rw [map_mul, mul_assoc, hIT, mul_assoc])⟩
    · exact ⟨k * k'⁻¹, Or.inl (by
        rw [map_mul, mul_assoc, ← mul_assoc I, hIT, mul_assoc, hI, mul_one])⟩
  inv_mem' := by
    rintro _ ⟨k, rfl | rfl⟩
    · exact ⟨k⁻¹, Or.inl (map_inv T k).symm⟩
    · refine ⟨k, Or.inr ?_⟩
      rw [mul_inv_rev, ← map_inv, inv_eq_of_mul_eq_one_right hI, hIT, inv_inv]

/-- Membership in `dihedral`. -/
theorem mem_dihedral (hI : I * I = 1) (hIT : ∀ k, I * T k = T k⁻¹ * I) {σ : A} :
    σ ∈ dihedral T I hI hIT ↔ ∃ k, σ = T k ∨ σ = T k * I := Iff.rfl

/-- `dihedral` is finite when `K` is. -/
instance finite_dihedral [Finite K] (hI : I * I = 1) (hIT : ∀ k, I * T k = T k⁻¹ * I) :
    Finite (dihedral T I hI hIT) := by
  refine Set.finite_coe_iff.2 (((Set.finite_range T).union
    (Set.finite_range fun k => T k * I)).subset ?_)
  rintro σ ⟨k, rfl | rfl⟩
  · exact Or.inl ⟨k, rfl⟩
  · exact Or.inr ⟨k, rfl⟩

end Dihedral

section Concrete

open scoped CategoryTheory.MonObj
open CartesianMonoidalCategory

variable (X : Over (Spec (.of ℂ)))

/-- **A.** `f × 𝟙 : X × 𝔸¹ ⟶ X × 𝔸¹`. -/
noncomputable def famMap (f : X ⟶ X) : fam X ⟶ fam X :=
  pullback.map X.hom aff1Str X.hom aff1Str f.left (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans (Over.w f).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- `f × 𝟙` over `f`. -/
@[reassoc]
theorem famMap_famX (f : X ⟶ X) : famMap X f ≫ famX X = famX X ≫ f.left :=
  pullback.lift_fst _ _ _

/-- **A.** `f × 𝟙` is over `𝔸¹`. -/
@[reassoc]
theorem famMap_famA (f : X ⟶ X) : famMap X f ≫ famA X = famA X :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

/-- `𝟙 × 𝟙 = 𝟙`. -/
theorem famMap_id : famMap X (𝟙 X) = 𝟙 (fam X) := by
  refine pullback.hom_ext ?_ ?_
  · rw [famMap_famX, Category.id_comp]
    exact Category.comp_id _
  · rw [famMap_famA, Category.id_comp]

/-- `(f ≫ g) × 𝟙 = (f × 𝟙) ≫ (g × 𝟙)`. -/
theorem famMap_comp (f g : X ⟶ X) : famMap X (f ≫ g) = famMap X f ≫ famMap X g := by
  refine pullback.hom_ext ?_ ?_
  · rw [famMap_famX, Category.assoc, famMap_famX, famMap_famX_assoc, Over.comp_left]
  · rw [famMap_famA, Category.assoc, famMap_famA, famMap_famA]

/-- **A.** `f × 𝟙` sends the `ℂ`-point `(a, l)` to `(a ≫ f, l)`. -/
theorem incPt_famMap (f : X ⟶ X) (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (l : ℂ) :
    incPt a l ≫ famMap X f = incPt (a ≫ f) l := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, famMap_famX, incPt_famX_assoc, incPt_famX, Over.comp_left]
  · rw [Category.assoc, famMap_famA, incPt_famA, incPt_famA]

/-- **A.** `f × 𝟙` on the closed point `(a, l)`. -/
theorem famMap_pt (f : X ⟶ X) (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (l : ℂ) :
    (famMap X f).base (pt a l) = pt (a ≫ f) l :=
  congrArg (fun k : Spec (.of ℂ) ⟶ fam X => k.base (IsLocalRing.closedPoint ℂ))
    (incPt_famMap X f a l)

/-- **A.** `σ ↦ σ × 𝟙`, as a homomorphism `Aut X →* Aut (X × 𝔸¹)`. -/
noncomputable def famAut : Aut X →* Aut (fam X) where
  toFun σ := .of
    { hom := famMap X σ.asIso.hom
      inv := famMap X σ.asIso.inv
      hom_inv_id := by rw [← famMap_comp, Iso.hom_inv_id, famMap_id]
      inv_hom_id := by rw [← famMap_comp, Iso.inv_hom_id, famMap_id] }
  map_one' := Aut.ext (Iso.ext (famMap_id X))
  map_mul' σ τ := Aut.ext (Iso.ext (famMap_comp X _ _))

/-- `σ × 𝟙` is over `𝔸¹`. -/
theorem famAut_famA (σ : Aut X) : (famAut X σ).asIso.hom ≫ famA X = famA X :=
  famMap_famA X _

/-- `σ × 𝟙` on the closed point `(a, l)`. -/
theorem famAut_pt (σ : Aut X) (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (l : ℂ) :
    (famAut X σ).asIso.hom.base (pt a l) = pt (a ≫ σ.asIso.hom) l :=
  famMap_pt X _ a l

variable [GrpObj X]

/-- **A.** Translations: `k ↦ t_{k⁻¹}` is a homomorphism to `Aut X` (`a ↦ a k⁻¹` on points). -/
noncomputable def transAut : (𝟙_ (Over (Spec (.of ℂ))) ⟶ X) →* Aut X where
  toFun k := .of
    { hom := translate X k⁻¹
      inv := translate X k
      hom_inv_id := by rw [KL.translate_comp_translate, inv_mul_cancel, KL.translate_one]
      inv_hom_id := by rw [KL.translate_comp_translate, mul_inv_cancel, KL.translate_one] }
  map_one' := Aut.ext (Iso.ext (by
    change translate X 1⁻¹ = 𝟙 X
    rw [inv_one, KL.translate_one]))
  map_mul' k k' := Aut.ext (Iso.ext (by
    change translate X (k * k')⁻¹ = translate X k'⁻¹ ≫ translate X k⁻¹
    rw [KL.translate_comp_translate, mul_inv_rev]))

/-- `transAut k` sends the point `a` to `a k⁻¹`. -/
theorem comp_transAut (a k : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    a ≫ (transAut X k).asIso.hom = a * k⁻¹ :=
  KL.comp_translate X a k⁻¹

/-- `ι ∘ ι = 𝟙`. -/
theorem inv_comp_inv : (GrpObj.inv : X ⟶ X) ≫ GrpObj.inv = 𝟙 X := by
  rw [← Hom.inv_def, GrpObj.inv_eq_inv, inv_inv]

/-- **A.** `x ↦ x⁻¹` as an automorphism of `X`. -/
noncomputable def invAut : Aut X := .of
  { hom := GrpObj.inv
    inv := GrpObj.inv
    hom_inv_id := inv_comp_inv X
    inv_hom_id := inv_comp_inv X }

/-- `invAut` sends the point `a` to `a⁻¹`. -/
theorem comp_invAut (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) : a ≫ (invAut X).asIso.hom = a⁻¹ := rfl

/-- **A.** `ι² = 1`. -/
theorem invAut_mul_self : invAut X * invAut X = 1 := Aut.ext (Iso.ext (inv_comp_inv X))

/-- **A.** `ι ∘ t_k = t_{k⁻¹} ∘ ι` on a commutative group. -/
theorem invAut_mul_transAut [IsCommMonObj X] (k : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    invAut X * transAut X k = transAut X k⁻¹ * invAut X := by
  refine Aut.ext (Iso.ext ?_)
  change translate X k⁻¹ ≫ GrpObj.inv = GrpObj.inv ≫ translate X (k⁻¹)⁻¹
  rw [inv_inv, KL.comp_translate_gen, ← Hom.inv_def, translate, mul_inv_rev,
    ← GrpObj.comp_inv, inv_inv, GrpObj.inv_eq_inv, mul_comm]

/-- **A.** The translations by a subgroup `K` of the `ℂ`-points, acting on `X × 𝔸¹`. -/
noncomputable def transFam (K : Subgroup (𝟙_ (Over (Spec (.of ℂ))) ⟶ X)) : K →* Aut (fam X) :=
  ((famAut X).comp (transAut X)).comp K.subtype

/-- **A.** The translation by `k ∈ K` sends `(a, l)` to `(a k⁻¹, l)`. -/
theorem transFam_pt (K : Subgroup (𝟙_ (Over (Spec (.of ℂ))) ⟶ X)) (k : K)
    (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (l : ℂ) :
    (transFam X K k).asIso.hom.base (pt a l) = pt (a * (k : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)⁻¹) l :=
  (famAut_pt X _ a l).trans (congrArg (fun b => pt b l) (comp_transAut X a k))

/-- **A.** The translations are over `𝔸¹`. -/
theorem transFam_famA (K : Subgroup (𝟙_ (Over (Spec (.of ℂ))) ⟶ X)) (k : K) :
    (transFam X K k).asIso.hom ≫ famA X = famA X :=
  famAut_famA X _

/-- **A.** `ι × 𝟙` sends `(a, l)` to `(a⁻¹, l)`. -/
theorem invFam_pt (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (l : ℂ) :
    (famAut X (invAut X)).asIso.hom.base (pt a l) = pt a⁻¹ l :=
  famAut_pt X _ a l

/-- **D.** A translation `≠ 1` moves every `ℂ`-point. -/
theorem transFam_free [LocallyOfFiniteType X.hom] (K : Subgroup (𝟙_ (Over (Spec (.of ℂ))) ⟶ X))
    (Z₀ : Closeds (fam X)) (hne : ∃ a l, PtIn X Z₀ a l) (k : K) (hk : k ≠ 1) :
    ∃ y ∈ (Z₀ : Set (fam X)), (transFam X K k).asIso.hom.base y ≠ y := by
  obtain ⟨a, l, ha⟩ := hne
  refine ⟨pt a l, ha, fun h => hk ?_⟩
  rw [transFam_pt] at h
  have h1 := (incPt_apply_injective h).1
  exact Subtype.ext (inv_eq_one.1 (mul_eq_left.1 h1))

variable [IsCommMonObj X]

/-- **A.** `K ⋊ {±1}` acting on `X × 𝔸¹`: the subgroup `{t_k × 𝟙, (t_k ∘ ι) × 𝟙 : k ∈ K}`. -/
noncomputable def pmGroup (K : Subgroup (𝟙_ (Over (Spec (.of ℂ))) ⟶ X)) :
    Subgroup (Aut (fam X)) :=
  dihedral (transFam X K) (famAut X (invAut X))
    (by rw [← map_mul, invAut_mul_self, map_one])
    (fun k => by
      change famAut X (invAut X) * famAut X (transAut X k) =
        famAut X (transAut X (k : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)⁻¹) * famAut X (invAut X)
      rw [← map_mul, ← map_mul, invAut_mul_transAut])

/-- `K ⋊ {±1}` is finite when `K` is. -/
instance finite_pmGroup (K : Subgroup (𝟙_ (Over (Spec (.of ℂ))) ⟶ X)) [Finite K] :
    Finite (pmGroup X K) :=
  finite_dihedral _ _ _ _

variable {X} in
/-- An element of `K ⋊ {±1}` is `a ↦ a k` or `a ↦ a⁻¹ k` on points. -/
theorem pmGroup_cases {K : Subgroup (𝟙_ (Over (Spec (.of ℂ))) ⟶ X)} (σ : pmGroup X K) :
    ∃ k ∈ K, (∀ a l, (σ : Aut (fam X)).asIso.hom.base (pt a l) = pt (a * k) l) ∨
      (∀ a l, (σ : Aut (fam X)).asIso.hom.base (pt a l) = pt (a⁻¹ * k) l) := by
  obtain ⟨σ, k, rfl | rfl⟩ := σ
  · exact ⟨_, K.inv_mem k.2, Or.inl fun a l => transFam_pt X K k a l⟩
  · refine ⟨_, K.inv_mem k.2, Or.inr fun a l => ?_⟩
    change (transFam X K k).asIso.hom.base ((famAut X (invAut X)).asIso.hom.base (pt a l)) = _
    rw [invFam_pt, transFam_pt]

variable {X} in
/-- The element `a ↦ a k` of `K ⋊ {±1}`. -/
theorem exists_pmGroup_trans {K : Subgroup (𝟙_ (Over (Spec (.of ℂ))) ⟶ X)}
    {k : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X} (hk : k ∈ K) :
    ∃ σ : pmGroup X K, ∀ a l, (σ : Aut (fam X)).asIso.hom.base (pt a l) = pt (a * k) l := by
  refine ⟨⟨transFam X K ⟨k⁻¹, K.inv_mem hk⟩, ⟨k⁻¹, K.inv_mem hk⟩, Or.inl rfl⟩, fun a l => ?_⟩
  rw [transFam_pt, inv_inv]

variable {X} in
/-- The element `a ↦ a⁻¹ k` of `K ⋊ {±1}`. -/
theorem exists_pmGroup_refl {K : Subgroup (𝟙_ (Over (Spec (.of ℂ))) ⟶ X)}
    {k : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X} (hk : k ∈ K) :
    ∃ σ : pmGroup X K, ∀ a l, (σ : Aut (fam X)).asIso.hom.base (pt a l) = pt (a⁻¹ * k) l := by
  refine ⟨⟨transFam X K ⟨k⁻¹, K.inv_mem hk⟩ * famAut X (invAut X), ⟨k⁻¹, K.inv_mem hk⟩,
    Or.inr rfl⟩, fun a l => ?_⟩
  change (transFam X K ⟨k⁻¹, K.inv_mem hk⟩).asIso.hom.base
    ((famAut X (invAut X)).asIso.hom.base (pt a l)) = _
  rw [invFam_pt, transFam_pt, inv_inv]

/-- **A.** `K ⋊ {±1}` acts over `𝔸¹`. -/
theorem pmGroup_famA (K : Subgroup (𝟙_ (Over (Spec (.of ℂ))) ⟶ X)) (σ : pmGroup X K) :
    ((pmGroup X K).subtype σ).asIso.hom ≫ famA X = famA X := by
  obtain ⟨σ, k, rfl | rfl⟩ := σ
  · exact transFam_famA X K k
  · change ((famAut X (invAut X)).asIso.hom ≫ (transFam X K k).asIso.hom) ≫ famA X = famA X
    rw [Category.assoc, transFam_famA, famAut_famA]

/-- `Z ∪ ι Z`, for `ι = (x ↦ x⁻¹) × 𝟙`. -/
noncomputable def symmClosed (Z : Closeds (fam X)) : Closeds (fam X) :=
  Z ⊔ ⟨(famAut X (invAut X)).asIso.hom.base ⁻¹' (Z : Set (fam X)),
    Z.isClosed.preimage (famAut X (invAut X)).asIso.hom.continuous⟩

/-- The `ℂ`-points of `Z ∪ ι Z`. -/
theorem ptIn_symmClosed (Z : Closeds (fam X)) (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (l : ℂ) :
    PtIn X (symmClosed X Z) a l ↔ PtIn X Z a l ∨ PtIn X Z a⁻¹ l := by
  change pt a l ∈ (Z : Set (fam X)) ∪ (famAut X (invAut X)).asIso.hom.base ⁻¹' (Z : Set (fam X)) ↔ _
  rw [Set.mem_union, Set.mem_preimage, invFam_pt]
  rfl

end Concrete

section Eigen

open scoped CategoryTheory.MonObj
open IntermediateField PencilIncidenceFibres Stacks.Zeta

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]

variable (X) in
/-- **`K(L)` as a subgroup** of the `ℂ`-points (`KL.kernelSet_eq_ker`). -/
def klSubgroup : Subgroup (𝟙_ (Over (Spec (.of ℂ))) ⟶ X) where
  carrier := KL.kernelSet X L
  one_mem' := (KL.mem_kernelSet_iff X L 1).2 (phi_one L)
  mul_mem' {a b} ha hb := by
    rw [KL.mem_kernelSet_iff] at ha hb ⊢
    rw [KL.phi_mul, ha, hb, add_zero]
  inv_mem' {a} ha := by
    rw [KL.mem_kernelSet_iff] at ha ⊢
    rw [phi_inv, ha, neg_zero]

/-- Membership in `K(L)`: `φ_L = 0`. -/
theorem mem_klSubgroup {a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X} :
    a ∈ klSubgroup X L ↔ KL.phi X L a = 0 := KL.mem_kernelSet_iff X L a

variable {L}
variable {t : Γ(L, ⊤)} [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
  {D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ}
  {Z : Set (fam X)}

/-- **B.** The closed set of an `EigenCorrespondence` is stable under the translations by
`K(L)`. -/
theorem EigenCorrespondence.stab_transFam_eq_top (h : EigenCorrespondence X L t D K Z) :
    stab (transFam X (klSubgroup X L)) ⟨Z, h.isClosed⟩ = ⊤ := by
  refine stab_eq_top _ _ fun k a l ha => ?_
  rw [transFam_pt]
  exact h.mul_kernel a _ l ((klSubgroup X L).inv_mem k.2) ha

/-- **B.** `Z ∪ ι Z` is stable under `K(L) ⋊ {±1}`. -/
theorem EigenCorrespondence.stab_pmGroup_eq_top (h : EigenCorrespondence X L t D K Z) :
    stab (pmGroup X (klSubgroup X L)).subtype (symmClosed X ⟨Z, h.isClosed⟩) = ⊤ := by
  refine stab_eq_top _ _ fun σ a l ha => ?_
  rw [ptIn_symmClosed] at ha
  obtain ⟨k, hk, hσ | hσ⟩ := pmGroup_cases σ
  · rw [Subgroup.subtype_apply, hσ]
    change PtIn X (symmClosed X ⟨Z, h.isClosed⟩) (a * k) l
    rw [ptIn_symmClosed]
    rcases ha with ha | ha
    · exact Or.inl (h.mul_kernel a k l hk ha)
    · refine Or.inr ?_
      rw [mul_inv_rev, mul_comm]
      exact h.mul_kernel a⁻¹ k⁻¹ l ((klSubgroup X L).inv_mem hk) ha
  · rw [Subgroup.subtype_apply, hσ]
    change PtIn X (symmClosed X ⟨Z, h.isClosed⟩) (a⁻¹ * k) l
    rw [ptIn_symmClosed]
    rcases ha with ha | ha
    · refine Or.inr ?_
      rw [mul_inv_rev, inv_inv, mul_comm]
      exact h.mul_kernel a k⁻¹ l ((klSubgroup X L).inv_mem hk) ha
    · exact Or.inl (h.mul_kernel a⁻¹ k l hk ha)

/-- **S5 on `ℂ`-points.** A fibre of `Z ∪ ι Z` over `l` is one orbit of `K(L) ⋊ {±1}`. -/
theorem EigenCorrespondence.exists_pmGroup_apply (h : EigenCorrespondence X L t D K Z) (l : ℂ)
    (a a' : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (ha : PtIn X (symmClosed X ⟨Z, h.isClosed⟩) a l)
    (ha' : PtIn X (symmClosed X ⟨Z, h.isClosed⟩) a' l) :
    ∃ σ : pmGroup X (klSubgroup X L),
      ((pmGroup X (klSubgroup X L)).subtype σ).asIso.hom.base (pt a l) = pt a' l := by
  obtain ⟨c, hc⟩ := h.fibre_pm l
  have key : ∀ b, PtIn X (symmClosed X ⟨Z, h.isClosed⟩) b l →
      KL.phi X L b = c ∨ KL.phi X L b = -c := by
    intro b hb
    rcases (ptIn_symmClosed X _ b l).1 hb with hb | hb
    · exact hc b hb
    · rcases hc b⁻¹ hb with h1 | h1
      · exact Or.inr (by rw [← h1, phi_inv, neg_neg])
      · exact Or.inl (by rw [phi_inv] at h1; exact neg_injective h1)
  have hpm : KL.phi X L a' = KL.phi X L a ∨ KL.phi X L a' = -KL.phi X L a := by
    rcases key a ha with h1 | h1 <;> rcases key a' ha' with h2 | h2
    · exact Or.inl (h2.trans h1.symm)
    · exact Or.inr (by rw [h2, h1])
    · exact Or.inr (by rw [h2, h1, neg_neg])
    · exact Or.inl (h2.trans h1.symm)
  rcases hpm with h1 | h1
  · obtain ⟨σ, hσ⟩ := exists_pmGroup_trans (K := klSubgroup X L) (k := a⁻¹ * a') (by
      rw [mem_klSubgroup, KL.phi_mul, phi_inv, h1, neg_add_cancel])
    exact ⟨σ, by rw [Subgroup.subtype_apply, hσ, mul_inv_cancel_left]⟩
  · obtain ⟨σ, hσ⟩ := exists_pmGroup_refl (K := klSubgroup X L) (k := a * a') (by
      rw [mem_klSubgroup, KL.phi_mul, h1, add_neg_cancel])
    exact ⟨σ, by rw [Subgroup.subtype_apply, hσ, inv_mul_cancel_left]⟩

/-- **The curve, its group and the orbit bound.** For an `EigenCorrespondence` `Z` (and `K(L)`
finite), `Z ∪ ι Z` has an irreducible component `Z₀`, an integral curve dominating `𝔸¹`, and
there is a finite group `H` of automorphisms of `Z₀` over `𝔸¹` (the image of the stabiliser of
`Z₀` in `K(L) ⋊ {±1}`) acting faithfully on `ℂ(Z₀)`, fixing `l` and commuting with `ℂ`, such
that the fibre of `Z₀` over all but finitely many `l` has at most `|H|` points. -/
theorem EigenCorrespondence.exists_component_action (h : EigenCorrespondence X L t D K Z)
    (hK : (KL.kernelSet X L).Finite) :
    ∃ (Z₀ : Closeds (fam X)) (_ : IsIntegral (redSub Z₀)) (_ : IsDominant (redA Z₀))
      (H : Subgroup (Aut (redSub Z₀))) (_ : Finite H),
      Z₀ ≤ symmClosed X ⟨Z, h.isClosed⟩ ∧ IsIrreducible (Z₀ : Set (fam X)) ∧
      {l : ℂ | ∃ a, PtIn X Z₀ a l}.Infinite ∧
      (∀ σ : H, (H.subtype σ).asIso.hom ≫ redA Z₀ = redA Z₀) ∧
      (letI := ffAlgebra (redA Z₀); Transcendental ℂ (coordOf (redA Z₀))) ∧
      (letI := ffAlgebra (redA Z₀);
        FiniteDimensional ℂ⟮coordOf (redA Z₀)⟯ (redSub Z₀).functionField) ∧
      (letI := ffAction H.subtype; ∀ σ : H, σ • coordOf (redA Z₀) = coordOf (redA Z₀)) ∧
      (letI := ffAction H.subtype; letI := ffAlgebra (redA Z₀);
        SMulCommClass H ℂ (redSub Z₀).functionField) ∧
      (letI := ffAction H.subtype; FaithfulSMul H (redSub Z₀).functionField) ∧
      ∃ B : Set ℂ, B.Finite ∧ ∀ l : ℂ, l ∉ B → {a | PtIn X Z₀ a l}.ncard ≤ Nat.card H := by
  have : Finite (klSubgroup X L) := hK.to_subtype
  have hfin' : ∀ l : ℂ, {a | PtIn X (symmClosed X ⟨Z, h.isClosed⟩) a l}.Finite := fun l => by
    refine ((h.fibre_finite l).union
      ((h.fibre_finite l).preimage inv_injective.injOn)).subset fun a ha => ?_
    exact (ptIn_symmClosed X _ a l).1 ha
  have hinf' : {l : ℂ | ∃ a, PtIn X (symmClosed X ⟨Z, h.isClosed⟩) a l}.Infinite :=
    h.snd_image_infinite.mono (by
      rintro l ⟨p, ⟨-, hp⟩, rfl⟩
      exact ⟨p.1, (ptIn_symmClosed X _ _ _).2 (Or.inl hp)⟩)
  obtain ⟨Z₀, hint, hdom, hle, hirr, hmax, hinf, -, htr, -, hfd⟩ :=
    IncidenceScheme.exists_curve_component _ hfin' hinf'
  have hA := actGroup_redA (pmGroup X (klSubgroup X L)).subtype Z₀ (pmGroup_famA X _)
  have hfin₀ : ∀ l : ℂ, {a | PtIn X Z₀ a l}.Finite := fun l =>
    (hfin' l).subset fun a ha => hle ha
  exact ⟨Z₀, hint, hdom, actGroup (pmGroup X (klSubgroup X L)).subtype Z₀, inferInstance, hle,
    hirr, hinf, hA, htr, hfd, smul_coordOf (redA Z₀) _ hA,
    smulCommClass_ffAction (redA Z₀) _ hA, faithfulSMul_subgroup (redA Z₀) _ hA,
    exists_finite_ncard_le_actGroup _ Z₀ hfin₀ hle hirr hmax
      (EigenCorrespondence.stab_pmGroup_eq_top h)
      Set.finite_empty fun l a a' _ ha ha' =>
        EigenCorrespondence.exists_pmGroup_apply h l a a' ha ha'⟩

end Eigen

end AbelianPetri.IncidenceAction
