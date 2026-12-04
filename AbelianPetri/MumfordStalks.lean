/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.KLBaseChange
import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.BaseChangeTopDegreeConclusion
import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.ProperFibreDimensionVanishing
import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPushforward.HigherDirectImageModels
import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.PullbackStalk


/-!
# `h⁰(R² pr₁_* M) ≤ |K(L)|`: stalks of length at most one

`H⁰` of a sheaf with finite support injects into the product of its stalks, so `h⁰(R²) ≤ Σ` of the
stalk lengths (`mumfordRTwoH0Le_of_pieces`). Top-degree base change (Stacks 0EX3(c),
`mumfordTopBaseChange`) gives `R_x/𝔪R_x ≅ H²` of the fibre, of dimension `h²(𝒪) = 1` over
`x ∈ K(L)`: each stalk is cyclic and nonzero there (`mumfordRTwoFiberCyclic`,
`mumfordRTwoSuppSuper`). A cyclic stalk killed by `𝔪` has length `≤ 1`
(`MumfordRTwoStalkReduced`, the reducedness of `K(L)`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

namespace AbelianPetri.KL

section Pieces

variable (X : Over (Spec (.of ℂ))) [GrpObj X] (L : X.left.Modules)

/-- `R² pr₁_* M`. -/
noncomputable abbrev R2 : X.left.Modules := RPush (fst X X).left 2 (mumfordBundle X L)

/-- `ℂ → Γ(X, 𝒪_X)`. -/
noncomputable abbrev scal : ℂ →+* Γ(X.left, ⊤) :=
  ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ X.hom.appLE ⊤ ⊤ (by simp)).hom

/-- `ℂ` acting on a stalk through `Γ(X, 𝒪_X)`. -/
noncomputable abbrev stalkC (F : X.left.Modules) (x : X.left) :
    Module ℂ ((Scheme.Modules.presheaf F).stalk x) :=
  Module.compHom _ (((X.left.presheaf.Γgerm x).hom : Γ(X.left, ⊤) →+* _).comp (scal X))

/-- **Support**: `R² pr₁_* M` lives on the `ℂ`-points of `K(L)`. -/
def MumfordRTwoSuppSub : Prop :=
  ∀ x ∈ _root_.SheafOfModules.supp (R2 X L), ∃ a ∈ kernelSet X L, ∃ p, a.left p = x

/-- **`K(L)` is finite.** -/
def KernelSetFinite : Prop := (kernelSet X L).Finite

/-- **Each stalk of `R² pr₁_* M` has `ℂ`-length `≤ 1`.** -/
def MumfordRTwoStalkLength : Prop :=
  ∀ x : X.left, letI := stalkC X (R2 X L) x
    Module.length ℂ ((Scheme.Modules.presheaf (R2 X L)).stalk x) ≤ 1

theorem card_supp_le (hsub : MumfordRTwoSuppSub X L) (hK : KernelSetFinite X L) :
    Finite (_root_.SheafOfModules.supp (R2 X L)) ∧
      Nat.card (_root_.SheafOfModules.supp (R2 X L)) ≤ Nat.card (kernelSet X L) := by
  choose g hg p hp using fun x : _root_.SheafOfModules.supp (R2 X L) => hsub x.1 x.2
  let g' : _root_.SheafOfModules.supp (R2 X L) → kernelSet X L := fun x => ⟨g x, hg x⟩
  have hinj : Function.Injective g' := by
    intro x y hxy
    have h1 : g x = g y := congrArg Subtype.val hxy
    have hs : Subsingleton ↥(𝟙_ (Over (Spec (.of ℂ)))).left :=
      (inferInstance : Subsingleton (PrimeSpectrum ℂ))
    apply Subtype.ext
    rw [← hp x, ← hp y, h1, Subsingleton.elim (p x) (p y)]
  have : Finite (kernelSet X L) := hK.to_subtype
  exact ⟨Finite.of_injective g' hinj, Nat.card_le_card_of_injective g' hinj⟩

theorem mumfordRTwoH0Le_of_pieces (hsub : MumfordRTwoSuppSub X L)
    (hK : KernelSetFinite X L) (hl : MumfordRTwoStalkLength X L) : MumfordRTwoH0Le X L := by
  obtain ⟨hfin, hcard⟩ := card_supp_le X L hsub hK
  have : Fintype (_root_.SheafOfModules.supp (R2 X L)) := Fintype.ofFinite _
  let : Module ℂ Γ(R2 X L, ⊤) := Module.compHom _ (scal X)
  let : ∀ x : X.left, Module ℂ ((Scheme.Modules.presheaf (R2 X L)).stalk x) := fun x =>
    stalkC X (R2 X L) x
  let φ : Γ(R2 X L, ⊤) →ₗ[ℂ] ∀ x : _root_.SheafOfModules.supp (R2 X L),
      (Scheme.Modules.presheaf (R2 X L)).stalk x.1 :=
    { toFun := suppGermHom (R2 X L)
      map_add' := (suppGermHom (R2 X L)).map_add
      map_smul' := fun a s => by
        funext x
        exact PresheafOfModules.germ_smul (R2 X L).val x.1 ⊤ trivial (scal X a) s }
  have hinj : Function.Injective φ := injective_suppGermHom (R2 X L)
  have hfr : hi X (R2 X L) 0 = Module.finrank ℂ Γ(R2 X L, ⊤) :=
    LinearEquiv.finrank_eq (cohomologyOverFieldZeroIso ℂ X.hom (R2 X L)).toLinearEquiv
  have hle1 : (Module.finrank ℂ Γ(R2 X L, ⊤) : ℕ∞) ≤ Module.length ℂ Γ(R2 X L, ⊤) := by
    by_cases hf : Module.Finite ℂ Γ(R2 X L, ⊤)
    · rw [Module.length_eq_finrank]
    · rw [Module.finrank_of_not_finite hf]
      exact bot_le
  have hle2 : Module.length ℂ Γ(R2 X L, ⊤) ≤
      Module.length ℂ (∀ x : _root_.SheafOfModules.supp (R2 X L),
        (Scheme.Modules.presheaf (R2 X L)).stalk x.1) :=
    Module.length_le_of_injective φ hinj
  have hle3 : Module.length ℂ (∀ x : _root_.SheafOfModules.supp (R2 X L),
      (Scheme.Modules.presheaf (R2 X L)).stalk x.1) ≤
      (Nat.card (_root_.SheafOfModules.supp (R2 X L)) : ℕ∞) := by
    rw [Module.length_pi_of_fintype]
    calc _ ≤ ∑ _x : _root_.SheafOfModules.supp (R2 X L), (1 : ℕ∞) :=
          Finset.sum_le_sum fun x _ => hl x.1
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
            Nat.card_eq_fintype_card]
  unfold MumfordRTwoH0Le
  rw [hfr]
  have h3 : (Module.finrank ℂ Γ(R2 X L, ⊤) : ℕ∞) ≤ (Nat.card (kernelSet X L) : ℕ∞) :=
    hle1.trans (hle2.trans (hle3.trans (by exact_mod_cast hcard)))
  exact_mod_cast h3

end Pieces

section Compose

variable (X : Over (Spec (.of ℂ))) [GrpObj X] (L : X.left.Modules)
variable [IsAbelianVariety ℂ X] [Stacks.Ample.IsInvertibleModule X.left L]

end Compose

section Residue

variable (X : Over (Spec (.of ℂ))) [GrpObj X]

omit [GrpObj X] in
theorem stalkMap_Γgerm_scal (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (p : (𝟙_ (Over (Spec (.of ℂ)))).left) (c : ℂ) :
    a.left.stalkMap p (X.left.presheaf.Γgerm (a.left p) (scal X c)) =
      (𝟙_ (Over (Spec (.of ℂ)))).left.presheaf.Γgerm p ((Scheme.ΓSpecIso (.of ℂ)).inv c) := by
  have hw : a.left ≫ X.hom = 𝟙 _ := Over.w a
  have key : X.hom.appLE ⊤ ⊤ (Scheme.Hom.preimage_top X.hom).ge ≫ a.left.app ⊤ =
      (𝟙_ (Over (Spec (.of ℂ)))).left.presheaf.map (homOfLE le_top : a.left ⁻¹ᵁ ⊤ ⟶ ⊤).op := by
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    simp only [Scheme.Hom.appLE]
    rw [Scheme.Hom.congr_app hw]
    erw [Category.id_comp]
    rfl
  have h1 := Scheme.Hom.germ_stalkMap_apply a.left ⊤ p trivial (scal X c)
  refine h1.trans ?_
  have h2 := congrArg (fun t => (𝟙_ (Over (Spec (.of ℂ)))).left.presheaf.germ (a.left ⁻¹ᵁ ⊤) p
    trivial t) (ConcreteCategory.congr_hom key ((Scheme.ΓSpecIso (.of ℂ)).inv c))
  refine h2.trans ?_
  exact TopCat.Presheaf.germ_res_apply _ _ _ _ _

theorem exists_Γgerm_unit (p : (𝟙_ (Over (Spec (.of ℂ)))).left)
    (s : (𝟙_ (Over (Spec (.of ℂ)))).left.presheaf.stalk p) :
    ∃ c : ℂ, s = (𝟙_ (Over (Spec (.of ℂ)))).left.presheaf.Γgerm p
      ((Scheme.ΓSpecIso (.of ℂ)).inv c) := by
  have hs : Subsingleton ↥(𝟙_ (Over (Spec (.of ℂ)))).left :=
    (inferInstance : Subsingleton (PrimeSpectrum ℂ))
  obtain ⟨U, hU, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ s
  obtain rfl : U = ⊤ := by
    ext q
    simp only [TopologicalSpace.Opens.coe_top, Set.mem_univ, iff_true]
    rw [Subsingleton.elim q p]
    exact hU
  refine ⟨(Scheme.ΓSpecIso (.of ℂ)).hom t, ?_⟩
  have h1 : (Scheme.ΓSpecIso (.of ℂ)).inv ((Scheme.ΓSpecIso (.of ℂ)).hom t) = t :=
    (Scheme.ΓSpecIso (.of ℂ)).hom_inv_id_apply t
  rw [h1]
  rfl

omit [GrpObj X] in
theorem exists_sub_mem_maximalIdeal (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (p : (𝟙_ (Over (Spec (.of ℂ)))).left) (r : X.left.presheaf.stalk (a.left p)) :
    ∃ c : ℂ, r - X.left.presheaf.Γgerm (a.left p) (scal X c) ∈
      IsLocalRing.maximalIdeal (X.left.presheaf.stalk (a.left p)) := by
  obtain ⟨c, hc⟩ := exists_Γgerm_unit p (a.left.stalkMap p r)
  refine ⟨c, (IsLocalRing.mem_maximalIdeal _).2 fun hu => ?_⟩
  have h0 : a.left.stalkMap p (r - X.left.presheaf.Γgerm (a.left p) (scal X c)) = 0 := by
    rw [map_sub, stalkMap_Γgerm_scal, ← hc, sub_self]
  have := hu.map (a.left.stalkMap p).hom
  rw [h0] at this
  exact not_isUnit_zero this

omit [GrpObj X] in
theorem stalkClosedPointTo_Γgerm_scal (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (c : ℂ) :
    Scheme.stalkClosedPointTo (show Spec (.of ℂ) ⟶ X.left from a.left)
      (X.left.presheaf.Γgerm _ (scal X c)) = c := by
  have h := stalkMap_Γgerm_scal X a (IsLocalRing.closedPoint (CommRingCat.of ℂ)) c
  change (stalkClosedPointIso (.of ℂ)).hom
    (a.left.stalkMap _ (X.left.presheaf.Γgerm _ (scal X c))) = c
  rw [h]
  have h2 := ConcreteCategory.congr_hom (germ_stalkClosedPointIso_hom (.of ℂ))
    ((Scheme.ΓSpecIso (.of ℂ)).inv c)
  refine h2.trans ?_
  exact (Scheme.ΓSpecIso (.of ℂ)).inv_hom_id_apply c

omit [GrpObj X] in
/-- Two local homomorphisms `𝒪_{X,x} → ℂ` over `ℂ` agree, at a point that is the image of a
`ℂ`-point. -/
theorem localHom_ext (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (p : (𝟙_ (Over (Spec (.of ℂ)))).left) (φ ψ : X.left.presheaf.stalk (a.left p) →+* ℂ)
    [IsLocalHom φ] [IsLocalHom ψ]
    (hφ : ∀ c, φ (X.left.presheaf.Γgerm _ (scal X c)) = c)
    (hψ : ∀ c, ψ (X.left.presheaf.Γgerm _ (scal X c)) = c) : φ = ψ := by
  ext r
  obtain ⟨c, hc⟩ := exists_sub_mem_maximalIdeal X a p r
  have hm : ∀ χ : X.left.presheaf.stalk (a.left p) →+* ℂ, IsLocalHom χ →
      χ (r - X.left.presheaf.Γgerm _ (scal X c)) = 0 := by
    intro χ hχ
    by_contra hne
    exact (IsLocalRing.mem_maximalIdeal _).1 hc (isUnit_of_map_unit χ _ (Ne.isUnit hne))
  have h1 := hm φ inferInstance
  have h2 := hm ψ inferInstance
  rw [map_sub, hφ, sub_eq_zero] at h1
  rw [map_sub, hψ, sub_eq_zero] at h2
  rw [h1, h2]

omit [GrpObj X] in
/-- **Two `ℂ`-points with the same image are equal.** -/
theorem eq_of_apply_eq (a b : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (p q : (𝟙_ (Over (Spec (.of ℂ)))).left) (h : a.left p = b.left q) : a = b := by
  have hs : Subsingleton ↥(𝟙_ (Over (Spec (.of ℂ)))).left :=
    (inferInstance : Subsingleton (PrimeSpectrum ℂ))
  apply Over.OverMorphism.ext
  let a' : Spec (.of ℂ) ⟶ X.left := a.left
  let b' : Spec (.of ℂ) ⟶ X.left := b.left
  change a' = b'
  let cp := IsLocalRing.closedPoint (CommRingCat.of ℂ)
  have hcp : a' cp = b' cp := by
    rw [Subsingleton.elim cp p]
    exact h.trans (congrArg b' (Subsingleton.elim q p))
  apply (SpecToEquivOfLocalRing X.left (CommRingCat.of ℂ)).injective
  rw [SpecToEquivOfLocalRing_eq_iff]
  refine ⟨hcp, ?_⟩
  apply CommRingCat.hom_ext
  have hb := stalkClosedPointTo_Γgerm_scal X b
  refine @localHom_ext X a cp _ _ ((SpecToEquivOfLocalRing X.left (CommRingCat.of ℂ)) a').2.2
    ?_ (stalkClosedPointTo_Γgerm_scal X a) (fun c => ?_)
  · have := ((SpecToEquivOfLocalRing X.left (CommRingCat.of ℂ)) b').2.2
    have := isLocalHom_of_iso (X.left.presheaf.stalkCongr (Inseparable.of_eq hcp))
    exact CommRingCat.isLocalHom_comp _ _
  rw [CommRingCat.hom_comp]
  erw [RingHom.comp_apply]
  refine Eq.trans ?_ (hb c)
  congr 1
  rw [TopCat.Presheaf.stalkCongr_hom]
  exact TopCat.Presheaf.germ_stalkSpecializes_apply _ _ _ _

end Residue

section Stalks

variable (X : Over (Spec (.of ℂ))) [GrpObj X] (L : X.left.Modules)

/-- **Cyclic stalks** (top-degree base change `R²pr₁_*M ⊗ κ(x) ≅ H²(M|_{x×X})`, of dimension
`≤ 1`, and Nakayama). -/
def MumfordRTwoStalkCyclic : Prop :=
  ∀ x ∈ _root_.SheafOfModules.supp (R2 X L), ∃ e : (Scheme.Modules.presheaf (R2 X L)).stalk x,
    ∀ f : (Scheme.Modules.presheaf (R2 X L)).stalk x, ∃ r : X.left.presheaf.stalk x, f = r • e

/-- **Reduced stalks**: the maximal ideal kills each stalk (`K(L)` reduced, characteristic `0`). -/
def MumfordRTwoStalkReduced : Prop :=
  ∀ x ∈ _root_.SheafOfModules.supp (R2 X L),
    ∀ r ∈ IsLocalRing.maximalIdeal (X.left.presheaf.stalk x),
      ∀ f : (Scheme.Modules.presheaf (R2 X L)).stalk x, r • f = 0

theorem stalkLength_of_cyclic_reduced (hsub : MumfordRTwoSuppSub X L)
    (hcyc : MumfordRTwoStalkCyclic X L) (hred : MumfordRTwoStalkReduced X L) :
    MumfordRTwoStalkLength X L := by
  intro x
  let : Module ℂ ((Scheme.Modules.presheaf (R2 X L)).stalk x) := stalkC X (R2 X L) x
  by_cases hx : x ∈ _root_.SheafOfModules.supp (R2 X L)
  · obtain ⟨e, he⟩ := hcyc x hx
    have hspan : ∀ f : (Scheme.Modules.presheaf (R2 X L)).stalk x, ∃ c : ℂ, c • e = f := by
      obtain ⟨a, -, p, rfl⟩ := hsub x hx
      intro f
      obtain ⟨r, rfl⟩ := he f
      obtain ⟨c, hc⟩ := exists_sub_mem_maximalIdeal X a p r
      refine ⟨c, ?_⟩
      have h0 := hred _ hx _ hc e
      rw [sub_smul, sub_eq_zero] at h0
      exact h0.symm
    let g : ℂ →ₗ[ℂ] (Scheme.Modules.presheaf (R2 X L)).stalk x := LinearMap.toSpanSingleton ℂ _ e
    have hg : Function.Surjective g := fun f => hspan f
    calc Module.length ℂ ((Scheme.Modules.presheaf (R2 X L)).stalk x) ≤ Module.length ℂ ℂ :=
          Module.length_le_of_surjective g hg
      _ = 1 := by rw [Module.length_eq_finrank, Module.finrank_self]; rfl
  · have := subsingleton_stalk_of_notMem_supp (R2 X L) hx
    rw [Module.length_eq_zero]
    exact zero_le_one

/-- **The fibre of each stalk is cyclic**: `R² pr₁_* M ⊗ κ(x)` is spanned by one vector (top-degree
base change `R² pr₁_* M ⊗ κ(x) ≅ H²(M|_{x × X})`, a space of dimension `≤ 1`). -/
def MumfordRTwoFiberCyclic : Prop :=
  ∀ x ∈ _root_.SheafOfModules.supp (R2 X L), ∃ e : (Scheme.Modules.presheaf (R2 X L)).stalk x,
    ∀ f : (Scheme.Modules.presheaf (R2 X L)).stalk x, ∃ r : X.left.presheaf.stalk x,
      f - r • e ∈ (IsLocalRing.maximalIdeal (X.left.presheaf.stalk x) •
        (⊤ : Submodule (X.left.presheaf.stalk x) ((Scheme.Modules.presheaf (R2 X L)).stalk x)))

theorem stalkCyclic_of_fiber (hfib : MumfordRTwoFiberCyclic X L)
    (hred : MumfordRTwoStalkReduced X L) : MumfordRTwoStalkCyclic X L := by
  intro x hx
  obtain ⟨e, he⟩ := hfib x hx
  refine ⟨e, fun f => ?_⟩
  obtain ⟨r, hr⟩ := he f
  refine ⟨r, ?_⟩
  have hle : (IsLocalRing.maximalIdeal (X.left.presheaf.stalk x) •
      (⊤ : Submodule (X.left.presheaf.stalk x) ((Scheme.Modules.presheaf (R2 X L)).stalk x))) ≤ ⊥ :=
    Submodule.smul_le.2 fun r hr f _ => (Submodule.mem_bot _).2 (hred x hx r hr f)
  have := hle hr
  rw [Submodule.mem_bot, sub_eq_zero] at this
  exact this

end Stalks

section Finite

variable (X : Over (Spec (.of ℂ))) [GrpObj X] (L : X.left.Modules)

/-- **`K(L)` lies in the support** (for `a ∈ K(L)`, `M|_{a × X} ≅ 𝒪_X` has `H² ≠ 0`). -/
def MumfordRTwoSuppSuper : Prop :=
  ∀ a ∈ kernelSet X L, ∀ p, a.left p ∈ _root_.SheafOfModules.supp (R2 X L)

theorem kernelSetFinite_of_supp (hfin : (_root_.SheafOfModules.supp (R2 X L)).Finite)
    (hsup : MumfordRTwoSuppSuper X L) : KernelSetFinite X L := by
  let p0 : (𝟙_ (Over (Spec (.of ℂ)))).left := IsLocalRing.closedPoint (CommRingCat.of ℂ)
  let f : kernelSet X L → _root_.SheafOfModules.supp (R2 X L) := fun a =>
    ⟨a.1.left p0, hsup a.1 a.2 p0⟩
  have hinj : Function.Injective f := fun a b hab =>
    Subtype.ext (eq_of_apply_eq X a.1 b.1 p0 p0 (congrArg Subtype.val hab))
  have : Finite (_root_.SheafOfModules.supp (R2 X L)) := hfin.to_subtype
  have : Finite (kernelSet X L) := Finite.of_injective f hinj
  exact Set.toFinite _

variable [IsAbelianVariety ℂ X] [Stacks.Ample.IsInvertibleModule X.left L]

/-- **`MumfordRTwoH0Le` from the support and the stalks**: `supp R² pr₁_* M` is the set of
`ℂ`-points of `K(L)` (both inclusions), it is zero-dimensional, and each stalk is cyclic and
killed by the maximal ideal. -/
theorem mumfordRTwoH0Le_of_stalks (hs : MumfordRTwoSuppDim X L)
    (hsub : MumfordRTwoSuppSub X L) (hsup : MumfordRTwoSuppSuper X L)
    (hfib : MumfordRTwoFiberCyclic X L) (hred : MumfordRTwoStalkReduced X L) :
    MumfordRTwoH0Le X L := by
  have hcyc := stalkCyclic_of_fiber X L hfib hred
  have : (R2 X L).IsCoherent := isCoherent_RPush_mumford X L 2
  have hfin := finite_supp_of_supp_le_zero ℂ X.hom (R2 X L) hs
  exact mumfordRTwoH0Le_of_pieces X L hsub (kernelSetFinite_of_supp X L hfin hsup)
    (stalkLength_of_cyclic_reduced X L hsub hcyc hred)

end Finite

end AbelianPetri.KL

/-! ### Chart lemmas (general, for merging with the `MumfordBaseChange` bookkeeping) -/

namespace AbelianPetri.KL.Chart

/-- A fibre of a morphism of schemes has dimension at most that of the source. -/
theorem topologicalKrullDim_fiber_le {X Y : Scheme.{0}} (f : X ⟶ Y) {d : WithBot ℕ∞}
    (h : topologicalKrullDim X ≤ d) (y : Y) : topologicalKrullDim (f.fiber y) ≤ d := by
  have hi : Topology.IsInducing (Subtype.val ∘ (f.fiberHomeo y)) :=
    Topology.IsInducing.subtypeVal.comp (f.fiberHomeo y).isInducing
  exact hi.topologicalKrullDim_le.trans h

section Point

variable (X : Over (Spec (.of ℂ))) [GrpObj X]

/-- The fibre `G_x / 𝔪 G_x` of the stalk of a module. -/
noncomputable abbrev fibreOf (G : X.left.Modules) (x : X.left) :=
  (Scheme.Modules.presheaf G).stalk x ⧸
    (IsLocalRing.maximalIdeal (X.left.presheaf.stalk x) •
      (⊤ : Submodule (X.left.presheaf.stalk x) ((Scheme.Modules.presheaf G).stalk x)))

/-- `ℂ` acting on `G_x / 𝔪 G_x` through `Γ(X, 𝒪_X)`. -/
noncomputable abbrev fibreOfC (G : X.left.Modules) (x : X.left) : Module ℂ (fibreOf X G x) :=
  Module.compHom _ (((X.left.presheaf.Γgerm x).hom : Γ(X.left, ⊤) →+* _).comp (scal X))

/-- `ℂ → Γ(Spec ℂ, 𝒪)`, as in `globalSectionsOverField` over the identity. -/
noncomputable abbrev scalPt : ℂ →+* Γ((𝟙_ (Over (Spec (.of ℂ)))).left, ⊤) :=
  ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (𝟙_ (Over (Spec (.of ℂ)))).hom.appLE ⊤ ⊤ (by simp)).hom

theorem Γgerm_scalPt (p : (𝟙_ (Over (Spec (.of ℂ)))).left) (c : ℂ) :
    (𝟙_ (Over (Spec (.of ℂ)))).left.presheaf.Γgerm p (scalPt c) =
      (𝟙_ (Over (Spec (.of ℂ)))).left.presheaf.Γgerm p ((Scheme.ΓSpecIso (.of ℂ)).inv c) := by
  simp only [scalPt, Scheme.Hom.appLE, CommRingCat.hom_comp, RingHom.comp_apply]
  erw [Scheme.Hom.id_app]
  exact TopCat.Presheaf.germ_res_apply _ _ _ _ _

omit [GrpObj X] in
theorem stalkMap_surjective (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (p : (𝟙_ (Over (Spec (.of ℂ)))).left) : Function.Surjective (a.left.stalkMap p).hom := by
  intro k
  obtain ⟨c, rfl⟩ := exists_Γgerm_unit p k
  exact ⟨X.left.presheaf.Γgerm (a.left p) (scal X c), stalkMap_Γgerm_scal X a p c⟩

omit [GrpObj X] in
theorem ker_stalkMap (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (p : (𝟙_ (Over (Spec (.of ℂ)))).left) :
    RingHom.ker (a.left.stalkMap p).hom = IsLocalRing.maximalIdeal _ := by
  ext r
  rw [RingHom.mem_ker, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro h hu
    have := hu.map (a.left.stalkMap p).hom
    rw [h] at this
    exact not_isUnit_zero this
  · intro hr
    obtain ⟨c, hc⟩ := exists_Γgerm_unit p ((a.left.stalkMap p).hom r)
    by_cases h0 : c = 0
    · rw [hc, h0, map_zero, map_zero]
    · exfalso
      refine hr (isUnit_of_map_unit (a.left.stalkMap p).hom r ?_)
      rw [hc]
      exact ((Ne.isUnit h0).map (Scheme.ΓSpecIso (.of ℂ)).inv.hom).map
        ((𝟙_ (Over (Spec (.of ℂ)))).left.presheaf.Γgerm p).hom

omit [GrpObj X] in
/-- **Top-degree base change at a `ℂ`-point, the stalk half**: `G_x / 𝔪 G_x ≅ Γ(Spec ℂ, a^* G)`
(Stacks 0098: `(a^* G)_p = κ ⊗ G_x`, `κ = 𝒪_x / 𝔪`, and `Spec ℂ` is a point), so its dimension
is `dim Γ(Spec ℂ, a^* G)`. -/
theorem rank_fibreOf_eq (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (p : (𝟙_ (Over (Spec (.of ℂ)))).left)
    (G : X.left.Modules)
    [FiniteDimensional ℂ (globalSectionsOverField ℂ (𝟙_ (Over (Spec (.of ℂ)))).hom
      ((Scheme.Modules.pullback a.left).obj G))] :
    letI := fibreOfC X G (a.left p)
    Module.rank ℂ (fibreOf X G (a.left p)) =
      Module.finrank ℂ (globalSectionsOverField ℂ (𝟙_ (Over (Spec (.of ℂ)))).hom
        ((Scheme.Modules.pullback a.left).obj G)) := by
  let := fibreOfC X G (a.left p)
  let P := (𝟙_ (Over (Spec (.of ℂ)))).left
  let N := (Scheme.Modules.pullback a.left).obj G
  let A := X.left.presheaf.stalk (a.left p)
  let K := P.presheaf.stalk p
  let alg : Algebra A K := (a.left.stalkMap p).hom.toAlgebra
  have hsurj : Function.Surjective (Algebra.ofId A K) := stalkMap_surjective X a p
  have hI : RingHom.ker (Algebra.ofId A K) = IsLocalRing.maximalIdeal A := ker_stalkMap X a p
  let E1 := Scheme.Modules.pullbackStalkEquiv a.left G p
  let E2 := (TensorProduct.congr (Ideal.quotientKerAlgEquivOfSurjective hsurj).symm.toLinearEquiv
      (LinearEquiv.refl A ((Scheme.Modules.presheaf G).stalk (a.left p)))).trans
    ((TensorProduct.quotTensorEquivQuotSMul _ (RingHom.ker (Algebra.ofId A K))).trans
      (Submodule.quotEquivOfEq _ _ (by rw [hI])))
  let : Module ℂ ((Scheme.Modules.presheaf N).stalk p) :=
    Module.compHom _ ((P.presheaf.Γgerm p).hom.comp scalPt)
  let ψ := E1.toAddEquiv.trans E2.toAddEquiv
  let Φ : (Scheme.Modules.presheaf N).stalk p ≃ₗ[ℂ] fibreOf X G (a.left p) :=
    { toFun := ψ
      invFun := ψ.symm
      left_inv := ψ.left_inv
      right_inv := ψ.right_inv
      map_add' := ψ.map_add
      map_smul' := fun c n => by
        have hk : P.presheaf.Γgerm p (scalPt c) =
            algebraMap A K (X.left.presheaf.Γgerm (a.left p) (scal X c)) := by
          rw [Γgerm_scalPt]
          exact (stalkMap_Γgerm_scal X a p c).symm
        change E2 (E1 (P.presheaf.Γgerm p (scalPt c) • n)) =
          X.left.presheaf.Γgerm (a.left p) (scal X c) • E2 (E1 n)
        rw [hk]
        erw [E1.map_smul]
        rw [algebraMap_smul]
        exact E2.map_smul _ _ }
  let : Module ℂ Γ(N, ⊤) := Module.compHom _ scalPt
  let gm : Γ(N, ⊤) →ₗ[ℂ] (Scheme.Modules.presheaf N).stalk p :=
    { toFun := fun s => (Scheme.Modules.presheaf N).germ ⊤ p trivial s
      map_add' := fun s t => map_add _ s t
      map_smul' := fun c s => PresheafOfModules.germ_smul N.val p ⊤ trivial (scalPt c) s }
  have hγ : Function.Surjective gm := by
    intro n
    have hs : Subsingleton P := (inferInstance : Subsingleton (PrimeSpectrum ℂ))
    obtain ⟨U, hU, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ n
    obtain rfl : U = ⊤ := by
      ext q
      simp only [TopologicalSpace.Opens.coe_top, Set.mem_univ, iff_true]
      rw [Subsingleton.elim q p]
      exact hU
    exact ⟨t, rfl⟩
  have hγi : Function.Injective gm := by
    intro s t hst
    have hs : Subsingleton P := (inferInstance : Subsingleton (PrimeSpectrum ℂ))
    obtain ⟨W, hW, iU, iV, e⟩ :=
      TopCat.Presheaf.germ_eq (Scheme.Modules.presheaf N) (U := ⊤) (V := ⊤) p trivial
          trivial s t hst
    obtain rfl : W = ⊤ := by
      ext q
      simp only [TopologicalSpace.Opens.coe_top, Set.mem_univ, iff_true]
      rw [Subsingleton.elim q p]
      exact hW
    have h1 : iU = 𝟙 _ := Subsingleton.elim _ _
    have h2 : iV = 𝟙 _ := Subsingleton.elim _ _
    rw [h1, h2] at e
    simpa using e
  have hfd : FiniteDimensional ℂ Γ(N, ⊤) := ‹_›
  calc Module.rank ℂ (fibreOf X G (a.left p)) =
      Module.rank ℂ ((Scheme.Modules.presheaf N).stalk p) :=
        Φ.symm.rank_eq
    _ = Module.rank ℂ Γ(N, ⊤) := (LinearEquiv.ofBijective gm ⟨hγi, hγ⟩).rank_eq.symm
    _ = Module.finrank ℂ Γ(N, ⊤) := (Module.finrank_eq_rank ℂ _).symm

omit [GrpObj X] in
theorem rank_fibreOf_le (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (p : (𝟙_ (Over (Spec (.of ℂ)))).left)
    (G : X.left.Modules)
    [FiniteDimensional ℂ (globalSectionsOverField ℂ (𝟙_ (Over (Spec (.of ℂ)))).hom
      ((Scheme.Modules.pullback a.left).obj G))] :
    letI := fibreOfC X G (a.left p)
    Module.rank ℂ (fibreOf X G (a.left p)) ≤
      Module.finrank ℂ (globalSectionsOverField ℂ (𝟙_ (Over (Spec (.of ℂ)))).hom
        ((Scheme.Modules.pullback a.left).obj G)) :=
  (rank_fibreOf_eq X a p G).le

end Point

section Product

open Stacks.AlgebraicGeometry.TopDegreeBaseChange in
/-- The top-degree base-change situation of `pr₁ : X × X ⟶ X`, base change of `X ⟶ Spec ℂ`
(whose higher direct images vanish above `2`, Stacks 0E7D, the fibre being `X`). -/
noncomputable abbrev situation (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]
    (hdim : topologicalKrullDim X.left = 2) :
    Stacks.AlgebraicGeometry.TopDegreeBaseChangeSituation.{0} where
  X := X.left
  Y := Spec (.of ℂ)
  f := X.hom
  d := 2
  isCompact_X := inferInstance
  isQuasiSeparated_X := quasiSeparatedSpace_of_quasiSeparated X.hom
  isCompact_Y := inferInstance
  isQuasiSeparated_Y := inferInstance
  vanishes_above := fun i hi F hF =>
    have := hF
    isZero_rightDerivedPlus_pushforward_of_forall_fiber_dim_le X.hom
      (fun y => topologicalKrullDim_fiber_le X.hom (le_of_eq (by rw [hdim]; rfl)) y) F i hi
  X' := (X ⊗ X).left
  Y' := X.left
  g' := (snd X X).left
  f' := (fst X X).left
  g := X.hom
  isPullback := (isPullback_fst_snd X).flip

/-- The fibre of `pr₁` over a `ℂ`-point `a` is `X`, via `y ↦ (a, y)`. -/
theorem isPullback_fibre (X : Over (Spec (.of ℂ))) [GrpObj X] (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    IsPullback (KLVanish.fibreSection X a).left X.hom (fst X X).left a.left := by
  refine IsPullback.of_right (h₁₂ := (snd X X).left) (h₂₂ := X.hom) (v₁₃ := X.hom) ?_ ?_
    (isPullback_fst_snd X).flip
  · have h1 : (KLVanish.fibreSection X a).left ≫ (snd X X).left = 𝟙 _ :=
      KLVanish.fibreSection_snd X a
    have h2 : a.left ≫ X.hom = 𝟙 _ := Over.w a
    rw [h1, h2]
    exact IsPullback.id_horiz X.hom
  · rw [← Over.comp_left, lift_fst, Over.comp_left]
    rfl

variable (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]
  (hdim : topologicalKrullDim X.left = 2)

open Stacks.AlgebraicGeometry.TopDegreeBaseChange
  Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces in
/-- **Top-degree base change along `pr₁`, any cartesian square** (Stacks 0EX3 (c)): for
`T ⟶ X` and `X'' = T ×_X (X × X)`, `h^* R² pr₁_* F ≅ R² f''_* (h')^* F` for quasi-coherent `F`.
Over `T = Spec ℂ` this is the fibre statement below; over `T = Spec ℂ[ε]` it is the
first-order input of the reducedness argument. -/
noncomputable def topBaseChangeIsoOf {T X'' : Scheme.{0}} (h : T ⟶ X.left)
    (h' : X'' ⟶ (X ⊗ X).left) (f'' : X'' ⟶ T) (sq : IsPullback h' f'' (fst X X).left h)
    (F : (X ⊗ X).left.Modules) [F.IsQuasicoherent] :
    (Scheme.Modules.pullback h).obj (RPush (fst X X).left 2 F) ≅
      RPush f'' 2 ((Scheme.Modules.pullback h').obj F) :=
  (Scheme.Modules.pullback h).mapIso
      (homologyDerivedPushforwardSingleIso (fst X X).left.toLRSHom.toShHom ((2 : ℕ) : ℤ) F).symm ≪≫
    @asIso _ _ _ _ (topDirectImageBaseChangeMap (situation X hdim) F h' f'' h
      (toShHom_comm_of_isPullback _ _ _ sq))
      (isIso_topDirectImageBaseChangeMap (situation X hdim) F h' f'' h sq) ≪≫
    homologyDerivedPushforwardSingleIso f''.toLRSHom.toShHom ((2 : ℕ) : ℤ) _

/-- **Top-degree base change along `pr₁` at a `ℂ`-point**:
`a^* R² pr₁_* F ≅ R² (X ⟶ Spec ℂ)_* ((a, 𝟙)^* F)` for quasi-coherent `F` on `X × X`. -/
noncomputable def topBaseChangeIso (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (F : (X ⊗ X).left.Modules) [F.IsQuasicoherent] :
    (Scheme.Modules.pullback a.left).obj (RPush (fst X X).left 2 F) ≅
      RPush X.hom 2 ((Scheme.Modules.pullback (KLVanish.fibreSection X a).left).obj F) :=
  topBaseChangeIsoOf X hdim a.left (KLVanish.fibreSection X a).left X.hom (isPullback_fibre X a) F

include hdim in
/-- **`dim Γ(Spec ℂ, a^* R² pr₁_* F) = h²(X, (a,𝟙)^* F)`**, and it is finite. -/
theorem finrank_pullback_RPush (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (F : (X ⊗ X).left.Modules) [F.IsQuasicoherent]
    (hG : ((Scheme.Modules.pullback (KLVanish.fibreSection X a).left).obj F).IsCoherent) :
    FiniteDimensional ℂ (globalSectionsOverField ℂ (𝟙_ (Over (Spec (.of ℂ)))).hom
        ((Scheme.Modules.pullback a.left).obj (RPush (fst X X).left 2 F))) ∧
      Module.finrank ℂ (globalSectionsOverField ℂ (𝟙_ (Over (Spec (.of ℂ)))).hom
        ((Scheme.Modules.pullback a.left).obj (RPush (fst X X).left 2 F))) =
        hi X ((Scheme.Modules.pullback (KLVanish.fibreSection X a).left).obj F) 2 := by
  let G := (Scheme.Modules.pullback (KLVanish.fibreSection X a).left).obj F
  let g := (𝟙_ (Over (Spec (.of ℂ)))).hom
  have : IsProper g := show IsProper (𝟙 (Spec (.of ℂ))) from inferInstance
  have hRc : ∀ q : ℕ, (RPush X.hom q G).IsCoherent := fun q =>
    ProperCoherenceWitness.higherDirectImageIsCoherent _ _ _ inferInstance inferInstance _ hG q
  let e := topBaseChangeIso X hdim a F
  let N := (Scheme.Modules.pullback a.left).obj (RPush (fst X X).left 2 F)
  let e' : globalSectionsOverField ℂ g N ≅ cohomologyOverField ℂ g (RPush X.hom 2 G) 0 :=
    (cohomologyOverFieldZeroIso ℂ g N).symm ≪≫ cohomologyOverFieldIso ℂ g e 0
  have := hRc 2
  have := finiteDimensional_cohomologyOverField_of_isProper ℂ g (RPush X.hom 2 G) 0
  refine ⟨LinearEquiv.finiteDimensional e'.toLinearEquiv.symm, ?_⟩
  rw [e'.toLinearEquiv.finrank_eq]
  have hsupp : ∀ q : ℕ, topologicalKrullDim (_root_.SheafOfModules.supp (RPush X.hom q G)) ≤ 0 :=
    fun q => (topologicalKrullDim_subspace_le _ _).trans (by
      rw [show topologicalKrullDim (Spec (.of ℂ)) = ringKrullDim ℂ from
        PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim ℂ, ringKrullDim_eq_zero_of_field])
  have hvan : ∀ p q : ℕ, 0 < p → IsZero (cohomologyOverField ℂ g (RPush X.hom q G) p) :=
    fun p q hp => by
      have := hRc q
      exact isZero_cohomologyOverField_of_topologicalKrullDim_supp_le_zero ℂ g _ (hsupp q) p hp
  have hl := lerayEdgeLinear X.left (𝟙_ (Over (Spec (.of ℂ)))).left X.hom g G hvan 2
  have hc : X.hom ≫ g = X.hom := Category.comp_id _
  rw [hc] at hl
  exact hl.symm

end Product

end AbelianPetri.KL.Chart

namespace AbelianPetri.KL


section TopBaseChange

open AbelianPetri.KLVanish Stacks.SheafOfModules.Invertible ExceptionalCurveContraction

variable (X : Over (Spec (.of ℂ))) [GrpObj X] (L : X.left.Modules)

/-- The fibre `R² pr₁_* M ⊗ κ(x) = R_x / 𝔪 R_x` of a stalk. -/
noncomputable abbrev stalkFibre (x : X.left) := Chart.fibreOf X (R2 X L) x

/-- `ℂ` acting on `R_x / 𝔪 R_x` through `Γ(X, 𝒪_X)`. -/
noncomputable abbrev stalkFibreC (x : X.left) : Module ℂ (stalkFibre X L x) :=
  Chart.fibreOfC X (R2 X L) x

/-- **Named: top-degree cohomology and base change along `pr₁`, inequality form**
(Hartshorne III.12.11(a) in the top degree `2` = fibre dimension, where `φ²(a)` is always
surjective, hence an isomorphism; Mumford §5 Cor. 2): at a `ℂ`-point `a`,
`dim_ℂ R² pr₁_* M ⊗ κ(a) ≤ h²(M|_{a × X})`. Same bookkeeping as `KLVanish.MumfordBaseChange`
(affine chart, flatness of `M` over the base, fibre over `κ(a) = ℂ` identified with
`(a,𝟙)^* M`), applied to the right-exact top degree instead of the vanishing statement. -/
def MumfordTopBaseChange : Prop :=
  ∀ (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (p : (𝟙_ (Over (Spec (.of ℂ)))).left),
    letI := stalkFibreC X L (a.left p)
    Module.rank ℂ (stalkFibre X L (a.left p)) ≤
      (hi X ((Scheme.Modules.pullback (fibreSection X a).left).obj (mumfordBundle X L)) 2 :
        Cardinal)

variable [IsAbelianVariety ℂ X] [Stacks.Ample.IsInvertibleModule X.left L]
  (hdim : topologicalKrullDim X.left = 2) (hamp : Scheme.Modules.IsAmple X.left L)

include hdim hamp in
/-- **The fibre over `a ∈ K(L)` has `h² = 1`**: `M|_{a × X} ≅ t_a^* L ⊗ L⁻¹ ≅ 𝒪_X`
(`mumfordFibreIso`, `φ_L(a) = 0`) and `h²(𝒪_X) = 1` (Serre duality, `K_X ≅ 𝒪_X`). -/
theorem hi_fibre_two_of_mem (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (ha : a ∈ kernelSet X L) :
    hi X ((Scheme.Modules.pullback (fibreSection X a).left).obj (mumfordBundle X L)) 2 = 1 := by
  obtain ⟨e₁⟩ := mumfordFibreIso X L a
  have := isInvertibleModule_fibreBundle L a
  have h0 : cls (fibreBundle L a) = 0 := by
    rw [cls_fibreBundle]; exact (mem_kernelSet_iff X L a).1 ha
  obtain ⟨e₂⟩ := (Stacks.SheafOfModules.picardClass_eq_zero_iff _ _ _ _).1 h0
  unfold hi
  rw [finrank_cohomologyOverField_eq_of_iso ℂ X.hom (e₁ ≪≫ e₂)]
  exact hi_unit_two X L hamp hdim

include hdim hamp in
/-- **`MumfordRTwoFiberCyclic` from top-degree base change.** -/
theorem fiberCyclic_of_topBaseChange (hsub : MumfordRTwoSuppSub X L)
    (htop : MumfordTopBaseChange X L) : MumfordRTwoFiberCyclic X L := by
  intro x hx
  obtain ⟨a, ha, p, rfl⟩ := hsub x hx
  let := stalkFibreC X L (a.left p)
  have hr : Module.rank ℂ (stalkFibre X L (a.left p)) ≤ 1 := by
    have := htop a p
    rw [hi_fibre_two_of_mem X L hdim hamp a ha, Nat.cast_one] at this
    exact this
  obtain ⟨v₀, hv⟩ := rank_le_one_iff.1 hr
  obtain ⟨e, rfl⟩ := Submodule.Quotient.mk_surjective _ v₀
  refine ⟨e, fun f => ?_⟩
  obtain ⟨c, hc⟩ := hv (Submodule.Quotient.mk f)
  refine ⟨(X.left.presheaf.Γgerm (a.left p)).hom (scal X c), ?_⟩
  rw [← Submodule.Quotient.eq]
  exact hc.symm.trans (Submodule.Quotient.mk_smul _ _ _).symm

include hdim hamp in
/-- **`MumfordRTwoH0Le` with the fibre piece discharged** by `MumfordTopBaseChange`. -/
theorem mumfordRTwoH0Le_of_topBaseChange (hs : MumfordRTwoSuppDim X L)
    (hsub : MumfordRTwoSuppSub X L) (hsup : MumfordRTwoSuppSuper X L)
    (htop : MumfordTopBaseChange X L) (hred : MumfordRTwoStalkReduced X L) :
    MumfordRTwoH0Le X L :=
  mumfordRTwoH0Le_of_stalks X L hs hsub hsup (fiberCyclic_of_topBaseChange X L hdim hamp hsub htop)
    hred

include hdim in
/-- **`MumfordTopBaseChange` holds** (Stacks 0EX3 (c) along `pr₁`, Stacks 0098 at the stalk). -/
theorem mumfordTopBaseChange : MumfordTopBaseChange X L := by
  intro a p
  let := stalkFibreC X L (a.left p)
  have hM : (mumfordBundle X L).IsCoherent := mumfordBundle_isCoherent X L
  have := (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent
    (mumfordBundle X L)).1
  have := mumfordBundle_rank_one X L
  have := isFiniteLocallyFreeOfRank_pullback (KLVanish.fibreSection X a).left (mumfordBundle X L) 1
  have hG : ((Scheme.Modules.pullback (KLVanish.fibreSection X a).left).obj
      (mumfordBundle X L)).IsCoherent :=
          AlgebraicGeometry.isCoherent_of_isFiniteLocallyFreeOfRank _ 1
  obtain ⟨hfd, hfr⟩ := Chart.finrank_pullback_RPush X hdim a (mumfordBundle X L) hG
  have h := Chart.rank_fibreOf_le X a p (R2 X L)
  rw [hfr] at h
  exact h

include hdim hamp in
/-- **`MumfordRTwoSuppSuper` holds**: over `a ∈ K(L)` the fibre of `R² pr₁_* M` is
`H²(X, 𝒪_X) ≠ 0` (top-degree base change), so its stalk is nonzero. -/
theorem mumfordRTwoSuppSuper : MumfordRTwoSuppSuper X L := by
  intro a ha p
  let := stalkFibreC X L (a.left p)
  have hM : (mumfordBundle X L).IsCoherent := mumfordBundle_isCoherent X L
  have := (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent
    (mumfordBundle X L)).1
  have := mumfordBundle_rank_one X L
  have := isFiniteLocallyFreeOfRank_pullback (KLVanish.fibreSection X a).left (mumfordBundle X L) 1
  have hG : ((Scheme.Modules.pullback (KLVanish.fibreSection X a).left).obj
      (mumfordBundle X L)).IsCoherent :=
          AlgebraicGeometry.isCoherent_of_isFiniteLocallyFreeOfRank _ 1
  obtain ⟨hfd, hfr⟩ := Chart.finrank_pullback_RPush X hdim a (mumfordBundle X L) hG
  have h := Chart.rank_fibreOf_eq X a p (R2 X L)
  rw [hfr, hi_fibre_two_of_mem X L hdim hamp a ha, Nat.cast_one] at h
  by_contra hns
  have hsub := subsingleton_stalk_of_notMem_supp (R2 X L) hns
  have hq : Subsingleton (stalkFibre X L (a.left p)) := by
    refine ⟨fun u v => ?_⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    rw [Subsingleton.elim x y]
  rw [rank_zero_iff.2 hq] at h
  exact zero_ne_one h

include hdim hamp in
/-- **`MumfordRTwoFiberCyclic` holds** given the support inclusion. -/
theorem mumfordRTwoFiberCyclic (hsub : MumfordRTwoSuppSub X L) : MumfordRTwoFiberCyclic X L :=
  fiberCyclic_of_topBaseChange X L hdim hamp hsub (mumfordTopBaseChange X L hdim)

include hdim hamp in
/-- **`MumfordRTwoH0Le` from the support pieces and reducedness alone.** -/
theorem mumfordRTwoH0Le_of_reduced (hs : MumfordRTwoSuppDim X L)
    (hsub : MumfordRTwoSuppSub X L) (hred : MumfordRTwoStalkReduced X L) :
    MumfordRTwoH0Le X L :=
  mumfordRTwoH0Le_of_topBaseChange X L hdim hamp hs hsub (mumfordRTwoSuppSuper X L hdim hamp)
    (mumfordTopBaseChange X L hdim) hred

end TopBaseChange

section DualNumbers

open InfBN

variable (X : Over (Spec (.of ℂ))) [GrpObj X]

/-- The closed fibre `X ⟶ X[ε] = X ×_ℂ Spec ℂ[ε]`. -/
noncomputable abbrev closedFibre : X.left ⟶ pullback X.hom dualStructure :=
  pullback.lift (𝟙 X.left) (X.hom ≫ dualClosedPoint) (by
    rw [Category.id_comp, Category.assoc, dualClosedPoint_comp_dualStructure', Category.comp_id])

/-- **Named (narrow): Serre duality on `X[ε]/ℂ[ε]`, in the form the reducedness argument uses.**
An invertible `P` on `X[ε]` that is trivial on the closed fibre and whose top cohomology
`Γ(Spec ℂ[ε], R² p_* P)` has length `2` over `ℂ[ε]` (free of rank one) is trivial. Duality with
`ω_{X[ε]/ℂ[ε]} ≅ 𝒪` makes `H⁰(P⁻¹)` free of rank one; a generator restricts to a nonzero constant
on the closed fibre, so it is a unit, and `P ≅ 𝒪`. -/
def DualTopTrivial : Prop :=
  ∀ (P : (pullback X.hom dualStructure).Modules) [Stacks.Ample.IsInvertibleModule _ P],
    Nonempty ((Scheme.Modules.pullback (closedFibre X)).obj P ≅ structureModule X.left) →
    Module.length Γ(Spec (.of (DualNumber ℂ)), ⊤)
        Γ(RPush (pullback.snd X.hom dualStructure) 2 P, ⊤) = 2 →
    Nonempty (P ≅ structureModule _)

end DualNumbers

end AbelianPetri.KL
