/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.ReconstructM5ZeroPlan

/-!
# `PencilConst`: the constant configuration of a pencil is a constant matrix configuration

For a pencil `φ, q : E ⟶ Q` and a `ℂ`-point `x` of `X` off the curve (`Q` vanishes on a
neighbourhood `U` of `x`) with a basis `b` of the fibre `E(x)`, the constant configuration
`constConfig (Over.homMk x hx) (Config.ofPencil φ q …)` (the configuration restricted to
`{x} × ℙ¹` and pulled back to `X × ℙ¹` along the projection) is isomorphic, as a `Config`, to
`matConfig X m (coeffs m N)`, `N = FibreMatrix.lineMatrix φ q x hx U hxU hU hQ h h' b Y₀`.

The statement `PencilConst X` of `ReconstructM5ZeroPlan` is true as given (no normalisation
change): the entries of `N` have degree `≤ m`, so `mat m (coeffs m N) = N`, and
`matInf m (coeffs m N) = N.map (reflect m)` is the matrix of `Y₁` on the chart `l'`
(`lineMatrix_natDegree_le_and_reflect`); the gluing on the line is the identity of `E(x) ⊗ 𝒪`
in the bases `1 ⊗ b j` of the two charts (`overlapEquiv_res₀`, `overlapEquiv_res₁`).

## Main results

* `pencilConst : PencilConst X`.
* `tinv`, `tinv_comm`: on `𝔸¹`, the map `𝒪² → K`, `e_j ↦ 1 ⊗ b j`, for a trivialisation
  `K ≅ aff1Str^* V`, is an isomorphism (`isIso_tinv`, via `Γ`) under which an endomorphism `Y`
  of `K` becomes `rMatHom (matOf b … (gammaMap Y))`.
* `lglue`: in these bases the gluing `lineGlue` of the restricted kernels is the identity
  gluing `gmUnit2Glue` of `𝒪²` on `𝔾_m`.
* `pullConfig_glue_spread`, `spread_nat`: the gluing of a configuration pulled back along a map
  `X × ℙ¹ → X × ℙ¹` through the line `{x} × ℙ¹` is spread from the gluing on the line.
* `c2`: the spread of the identity gluing of `𝒪²` from `ℙ¹` is `famO2Glue`, through
  `famUnit2Iso : famA^* 𝒪² ≅ famO ⊞ famO`.
* `isoOfLine`: the general isomorphism `pullConfig P C ≅ matConfig X m c` from a
  trivialisation of `C` on the line in which `Y₀`, `Y₁` are `mat m c`, `matInf m c` and the
  gluing is the identity.

Kernel-cost note: several statements are proved over abstract schemes (`scalar_gen`,
`iso_flip`, `isoOfLine`) and only instantiated, because the kernel times out comparing `𝒪` of
`𝔸¹` written as an abbreviation with its unfolding inside compositions.

## Not proved here

Nothing of the brief is left open. The other inputs of `ReconstructM5ZeroPlan` (`PtPull`,
`PullTwist`, `PullFold`, `PullComp`, `MatTwist`) are not touched.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct

noncomputable section

namespace AbelianPetri.Spectral.Reconstruct

open SpecLocus PencilFamily PencilChart PencilEnd LaurentPolynomial FibreLine FibreMatrix
open PencilEndFibre Stacks.RegularSequence

attribute [local instance] AlgebraicGeometry.modulesLinear famLinear famGmLinear

section Gen

variable {Z W W' : Scheme.{0}}

/-- `𝒪_W`. -/
abbrev Ounit (W : Scheme.{0}) : W.Modules := SheafOfModules.unit W.ringCatSheaf

/-- The section `1` of `𝒪_W`. -/
abbrev gOne (W : Scheme.{0}) : Γ(Ounit W, ⊤) := (1 : Γ(W, ⊤))

theorem unit_hom_ext' {M : W.Modules} (φ ψ : Ounit W ⟶ M)
    (h : Scheme.Modules.Hom.app φ ⊤ (gOne W) = Scheme.Modules.Hom.app ψ ⊤ (gOne W)) :
    φ = ψ := by
  apply (SheafOfModules.unitHomEquiv _).injective
  apply Subtype.ext
  funext U
  have g : op (⊤ : W.Opens) ⟶ U := (homOfLE (le_top : U.unop ≤ ⊤)).op
  rw [← ((SheafOfModules.unitHomEquiv _) φ).2 g, ← ((SheafOfModules.unitHomEquiv _) ψ).2 g]
  congr 1

theorem adj_app_top (f : Z ⟶ W) {N : W.Modules} {M : Z.Modules}
    (α : (Scheme.Modules.pullback f).obj N ⟶ M) (n : Γ(N, ⊤)) :
    ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv N M α).app ⊤ n =
      α.app ⊤ (unitTop f N n) := by
  rw [Adjunction.homEquiv_unit]
  rfl

/-- Morphisms out of `f^* 𝒪` agree once they agree on the pulled-back `1`. -/
theorem gen_ext (f : Z ⟶ W) {M : Z.Modules}
    (α α' : (Scheme.Modules.pullback f).obj (Ounit W) ⟶ M)
    (h : α.app ⊤ (unitTop f _ (gOne W)) = α'.app ⊤ (unitTop f _ (gOne W))) : α = α' := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).injective
  apply unit_hom_ext'
  exact (adj_app_top f α (gOne W)).trans (h.trans (adj_app_top f α' (gOne W)).symm)

/-- Morphisms out of `g^* f^* 𝒪` agree once they agree on the pulled-back `1`. -/
theorem gen_ext₂ {V : Scheme.{0}} (g : V ⟶ Z) (f : Z ⟶ W) {M : V.Modules}
    (α α' : (Scheme.Modules.pullback g).obj
      ((Scheme.Modules.pullback f).obj (Ounit W)) ⟶ M)
    (h : α.app ⊤ (unitTop g _ (unitTop f _ (gOne W))) =
      α'.app ⊤ (unitTop g _ (unitTop f _ (gOne W)))) : α = α' := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).injective
  apply gen_ext f
  exact (adj_app_top g α _).trans (h.trans (adj_app_top g α' _).symm)

/-- The morphism `f^* 𝒪 → g^* 𝒪` sending the pulled-back `1` to the pulled-back `1`. -/
def genHom (f : Z ⟶ W) (g : Z ⟶ W') :
    (Scheme.Modules.pullback f).obj (Ounit W) ⟶
      (Scheme.Modules.pullback g).obj (Ounit W') :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm
    (SheafOfModules.unitHomEquiv _ |>.symm
      (sectionOfGlobalValue ((Scheme.Modules.pushforward f).obj
        ((Scheme.Modules.pullback g).obj (Ounit W')))
        (unitTop g _ (gOne W'))))

theorem genHom_app (f : Z ⟶ W) (g : Z ⟶ W') :
    (genHom f g).app ⊤ (unitTop f _ (gOne W)) = unitTop g _ (gOne W') := by
  refine (adj_app_top f (genHom f g) (gOne W)).symm.trans ?_
  rw [genHom]
  erw [Equiv.apply_symm_apply]
  have e2 := congrArg (fun σ : ((Scheme.Modules.pushforward f).obj
      ((Scheme.Modules.pullback g).obj (Ounit W'))).sections =>
        σ.val (op ⊤))
    ((SheafOfModules.unitHomEquiv _).apply_symm_apply (sectionOfGlobalValue
      ((Scheme.Modules.pushforward f).obj
        ((Scheme.Modules.pullback g).obj (Ounit W')))
        (unitTop g _ (gOne W'))))
  exact e2.trans (sectionOfGlobalValue_eval_top _ _)

/-- `f^* 𝒪 ≅ g^* 𝒪`, the pulled-back `1` to the pulled-back `1`. -/
def genIso (f : Z ⟶ W) (g : Z ⟶ W') :
    (Scheme.Modules.pullback f).obj (Ounit W) ≅
      (Scheme.Modules.pullback g).obj (Ounit W') where
  hom := genHom f g
  inv := genHom g f
  hom_inv_id := gen_ext f _ _ (by
    rw [comp_app_apply]
    erw [genHom_app, genHom_app]
    rfl)
  inv_hom_id := gen_ext g _ _ (by
    rw [comp_app_apply]
    erw [genHom_app, genHom_app]
    rfl)

end Gen

section Affine

theorem isIso_of_bijective_top {R : Type} [CommRing R] {K K' : (Spec (.of R)).Modules}
    [K.IsQuasicoherent] [K'.IsQuasicoherent] (f : K ⟶ K')
    (hf : Function.Bijective (f.app ⊤)) : IsIso f := by
  have h1 : IsIso (moduleSpecΓFunctor.map f) := (ConcreteCategory.isIso_iff_bijective _).2 hf
  have n := (Scheme.Modules.fromTildeΓNatTrans (R := CommRingCat.of R)).naturality f
  simp only [Functor.comp_map, Functor.id_map] at n
  have : IsIso ((Scheme.Modules.fromTildeΓNatTrans (R := CommRingCat.of R)).app K) :=
    inferInstanceAs (IsIso K.fromTildeΓ)
  have : IsIso ((Scheme.Modules.fromTildeΓNatTrans (R := CommRingCat.of R)).app K') :=
    inferInstanceAs (IsIso K'.fromTildeΓ)
  have e : f = inv ((Scheme.Modules.fromTildeΓNatTrans (R := CommRingCat.of R)).app K) ≫
      (tilde.functor _).map (moduleSpecΓFunctor.map f) ≫
      (Scheme.Modules.fromTildeΓNatTrans (R := CommRingCat.of R)).app K' := by
    rw [n, IsIso.inv_hom_id_assoc]
  rw [e]
  infer_instance

/-- The `ℂ[l]`-linear structure on sheaves on `𝔸¹`. -/
abbrev aff1Linear : Linear (Polynomial ℂ) aff1.Modules := Scheme.Modules.linearOverBase (𝟙 aff1)

theorem smul_app_top (a : Polynomial ℂ) {M N : aff1.Modules} (u : M ⟶ N) (y : Γ(M, ⊤)) :
    letI := aff1Linear
    (a • u).app ⊤ y = a • u.app ⊤ y := by
  let := aff1Linear
  rw [smul_eq_comp_globalSmulCenter (𝟙 aff1)]
  refine (globalSmulCenter_app_app _ _ _ _ _).trans ?_
  refine Eq.trans ?_ (Scheme.Modules.smul_Spec_def (R := .of (Polynomial ℂ)) _ _).symm
  simp
  rfl

/-- A section of `𝒪_W`, as a function. -/
def unitRing (W : Scheme.{0}) (a : Γ(SheafOfModules.unit W.ringCatSheaf, ⊤)) : Γ(W, ⊤) := a

theorem unit_app_smul {W : Scheme.{0}} {M : W.Modules}
    (φ : SheafOfModules.unit W.ringCatSheaf ⟶ M) (a : Γ(SheafOfModules.unit W.ringCatSheaf, ⊤)) :
    Scheme.Modules.Hom.app φ ⊤ a = unitRing W a • Scheme.Modules.Hom.app φ ⊤ (gOne W) := by
  have h := Scheme.Modules.Hom.app_smul φ (unitRing W a) (gOne W)
  refine Eq.trans ?_ h
  congr 1
  exact (mul_one (unitRing W a)).symm

theorem aff1_smul_eq (r : Γ(aff1, ⊤)) {M : aff1.Modules} (m : Γ(M, ⊤)) :
    r • m = (Scheme.ΓSpecIso (.of (Polynomial ℂ))).hom r • m := by
  rw [Scheme.Modules.smul_Spec_def (R := .of (Polynomial ℂ))]
  congr 1
  have h1 : (⊤ : aff1.Opens).leTop = 𝟙 _ := Subsingleton.elim _ _
  rw [h1]
  simp

end Affine

/-! ### A trivialised sheaf on the line, as `𝒪²` -/

/- `𝒪` on `𝔸¹`. -/
local notation "O1" => Ounit aff1

section Triv

variable (V : (Spec (.of ℂ)).Modules) [V.IsQuasicoherent] {K : aff1.Modules}
  (u : K ⟶ (Scheme.Modules.pullback aff1Str).obj V) [IsIso u]
  (b : Module.Basis (Fin 2) ℂ (fibreModule V))

/-- The section `1 ⊗ b j` of `K`. -/
def tvec (j : Fin 2) : Γ(K, ⊤) := chartEquiv V u (1 ⊗ₜ[ℂ] b j)

/-- `𝒪 → K`, `1 ↦ 1 ⊗ b j`. -/
def tmap (j : Fin 2) : O1 ⟶ K :=
  (SheafOfModules.unitHomEquiv _).symm (sectionOfGlobalValue K (tvec V u b j))

theorem tmap_app (j : Fin 2) :
    Scheme.Modules.Hom.app (tmap V u b j) ⊤ (gOne aff1) = tvec V u b j := by
  have e2 := congrArg (fun σ : K.sections => σ.val (op ⊤))
    ((SheafOfModules.unitHomEquiv _).apply_symm_apply (sectionOfGlobalValue K (tvec V u b j)))
  exact e2.trans (sectionOfGlobalValue_eval_top K _)

/-- `𝒪² → K`, the basis `1 ⊗ b`. -/
def tinv : O1 ⊞ O1 ⟶ K := biprod.desc (tmap V u b 0) (tmap V u b 1)

theorem tinv_app (s : Γ(O1 ⊞ O1, ⊤)) :
    Scheme.Modules.Hom.app (tinv V u b) ⊤ s =
      (Scheme.ΓSpecIso (.of (Polynomial ℂ))).hom
          (unitRing aff1 (Scheme.Modules.Hom.app (biprod.fst : O1 ⊞ O1 ⟶ O1) ⊤ s)) •
            tvec V u b 0 +
        (Scheme.ΓSpecIso (.of (Polynomial ℂ))).hom
          (unitRing aff1 (Scheme.Modules.Hom.app (biprod.snd : O1 ⊞ O1 ⟶ O1) ⊤ s)) •
            tvec V u b 1 := by
  have htot : s = Scheme.Modules.Hom.app (biprod.inl : O1 ⟶ O1 ⊞ O1) ⊤
        (Scheme.Modules.Hom.app (biprod.fst : O1 ⊞ O1 ⟶ O1) ⊤ s) +
      Scheme.Modules.Hom.app (biprod.inr : O1 ⟶ O1 ⊞ O1) ⊤
        (Scheme.Modules.Hom.app (biprod.snd : O1 ⊞ O1 ⟶ O1) ⊤ s) :=
    (congrArg (fun k : O1 ⊞ O1 ⟶ O1 ⊞ O1 => Scheme.Modules.Hom.app k ⊤ s) biprod.total).symm
  have h0 : ∀ a, Scheme.Modules.Hom.app (tinv V u b) ⊤
      (Scheme.Modules.Hom.app (biprod.inl : O1 ⟶ O1 ⊞ O1) ⊤ a) =
        Scheme.Modules.Hom.app (tmap V u b 0) ⊤ a := fun a => by
    rw [← comp_app_apply, tinv, biprod.inl_desc]
  have h1 : ∀ a, Scheme.Modules.Hom.app (tinv V u b) ⊤
      (Scheme.Modules.Hom.app (biprod.inr : O1 ⟶ O1 ⊞ O1) ⊤ a) =
        Scheme.Modules.Hom.app (tmap V u b 1) ⊤ a := fun a => by
    rw [← comp_app_apply, tinv, biprod.inr_desc]
  conv_lhs => rw [htot]
  rw [map_add, h0, h1, unit_app_smul (tmap V u b 0), unit_app_smul (tmap V u b 1), tmap_app,
    tmap_app, aff1_smul_eq, aff1_smul_eq]

instance : (Ounit aff1).IsQuasicoherent :=
  Stacks.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit _

instance : (O1 ⊞ O1).IsQuasicoherent :=
  Stacks.AlgebraicGeometry.RelativeMayerVietoris.isQuasicoherent_biprod _ _ inferInstance
    inferInstance

include u in
theorem isQuasicoherent_triv : K.IsQuasicoherent :=
  have : ((Scheme.Modules.pullback aff1Str).obj V).IsQuasicoherent :=
    Stacks.AlgebraicGeometry.AffineBaseChange.isQuasicoherent_pullback _ _
  isQuasicoherent_of_iso (asIso u)

/-- The basis `1 ⊗ b j` of the sections of `K`. -/
def tbasis : Module.Basis (Fin 2) (Polynomial ℂ) Γ(K, ⊤) :=
  (Algebra.TensorProduct.basis (Polynomial ℂ) b).map (chartEquiv V u)

theorem tbasis_apply (j : Fin 2) : tbasis V u b j = tvec V u b j := by
  rw [tbasis, Module.Basis.map_apply, Algebra.TensorProduct.basis_apply]
  rfl

theorem app_inl_fst (a : Γ(O1, ⊤)) :
    Scheme.Modules.Hom.app (biprod.fst : O1 ⊞ O1 ⟶ O1) ⊤
      (Scheme.Modules.Hom.app (biprod.inl : O1 ⟶ O1 ⊞ O1) ⊤ a) = a := by
  rw [← comp_app_apply, biprod.inl_fst]
  rfl

theorem app_inr_fst (a : Γ(O1, ⊤)) :
    Scheme.Modules.Hom.app (biprod.fst : O1 ⊞ O1 ⟶ O1) ⊤
      (Scheme.Modules.Hom.app (biprod.inr : O1 ⟶ O1 ⊞ O1) ⊤ a) = 0 := by
  rw [← comp_app_apply, biprod.inr_fst]
  rfl

theorem app_inl_snd (a : Γ(O1, ⊤)) :
    Scheme.Modules.Hom.app (biprod.snd : O1 ⊞ O1 ⟶ O1) ⊤
      (Scheme.Modules.Hom.app (biprod.inl : O1 ⟶ O1 ⊞ O1) ⊤ a) = 0 := by
  rw [← comp_app_apply, biprod.inl_snd]
  rfl

theorem app_inr_snd (a : Γ(O1, ⊤)) :
    Scheme.Modules.Hom.app (biprod.snd : O1 ⊞ O1 ⟶ O1) ⊤
      (Scheme.Modules.Hom.app (biprod.inr : O1 ⟶ O1 ⊞ O1) ⊤ a) = a := by
  rw [← comp_app_apply, biprod.inr_snd]
  rfl

theorem bijective_tinv : Function.Bijective (Scheme.Modules.Hom.app (tinv V u b) ⊤) := by
  have hli := (tbasis V u b).linearIndependent
  rw [Fintype.linearIndependent_iff] at hli
  constructor
  · rw [injective_iff_map_eq_zero]
    intro s hs
    rw [tinv_app] at hs
    have h := hli ![(Scheme.ΓSpecIso (.of (Polynomial ℂ))).hom
        (unitRing aff1 (Scheme.Modules.Hom.app (biprod.fst : O1 ⊞ O1 ⟶ O1) ⊤ s)),
      (Scheme.ΓSpecIso (.of (Polynomial ℂ))).hom
        (unitRing aff1 (Scheme.Modules.Hom.app (biprod.snd : O1 ⊞ O1 ⟶ O1) ⊤ s))] (by
      rw [Fin.sum_univ_two, tbasis_apply, tbasis_apply]
      exact hs)
    have h0 := h 0
    have h1 := h 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have h0' : Scheme.Modules.Hom.app (biprod.fst : O1 ⊞ O1 ⟶ O1) ⊤ s = 0 :=
      (Scheme.ΓSpecIso (.of (Polynomial ℂ))).commRingCatIsoToRingEquiv.injective
        (h0.trans (map_zero _).symm)
    have h1' : Scheme.Modules.Hom.app (biprod.snd : O1 ⊞ O1 ⟶ O1) ⊤ s = 0 :=
      (Scheme.ΓSpecIso (.of (Polynomial ℂ))).commRingCatIsoToRingEquiv.injective
        (h1.trans (map_zero _).symm)
    have htot : s = Scheme.Modules.Hom.app (biprod.inl : O1 ⟶ O1 ⊞ O1) ⊤
          (Scheme.Modules.Hom.app (biprod.fst : O1 ⊞ O1 ⟶ O1) ⊤ s) +
        Scheme.Modules.Hom.app (biprod.inr : O1 ⟶ O1 ⊞ O1) ⊤
          (Scheme.Modules.Hom.app (biprod.snd : O1 ⊞ O1 ⟶ O1) ⊤ s) :=
      (congrArg (fun k : O1 ⊞ O1 ⟶ O1 ⊞ O1 => Scheme.Modules.Hom.app k ⊤ s) biprod.total).symm
    rw [htot, h0', h1', map_zero, map_zero, add_zero]
  · intro y
    let c := (tbasis V u b).repr y
    let a0 : Γ(O1, ⊤) := (Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv (c 0)
    let a1 : Γ(O1, ⊤) := (Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv (c 1)
    refine ⟨Scheme.Modules.Hom.app (biprod.inl : O1 ⟶ O1 ⊞ O1) ⊤ a0 +
      Scheme.Modules.Hom.app (biprod.inr : O1 ⟶ O1 ⊞ O1) ⊤ a1, ?_⟩
    rw [tinv_app, map_add, map_add, app_inl_fst, app_inr_fst, app_inl_snd, app_inr_snd,
      add_zero, zero_add]
    have e0 : (Scheme.ΓSpecIso (.of (Polynomial ℂ))).hom (unitRing aff1 a0) = c 0 :=
      (Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv_hom_id_apply (c 0)
    have e1 : (Scheme.ΓSpecIso (.of (Polynomial ℂ))).hom (unitRing aff1 a1) = c 1 :=
      (Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv_hom_id_apply (c 1)
    rw [e0, e1, ← tbasis_apply, ← tbasis_apply, ← Fin.sum_univ_two (fun i => c i • tbasis V u b i)]
    exact (tbasis V u b).sum_repr y

omit [V.IsQuasicoherent] in
theorem matOf_sum {A : Type*} [CommRing A] [Algebra ℂ A] {W M : Type*} [AddCommGroup W]
    [Module ℂ W] [AddCommGroup M] [Module A M] (b : Module.Basis (Fin 2) ℂ W)
    (e : A ⊗[ℂ] W ≃ₗ[A] M) (w : M →ₗ[A] M) (i : Fin 2) :
    w (e (1 ⊗ₜ[ℂ] b i)) = ∑ j, matOf b e w j i • e (1 ⊗ₜ[ℂ] b j) := by
  have h := (Algebra.TensorProduct.basis A b).sum_repr (e.symm (w (e (1 ⊗ₜ[ℂ] b i))))
  have h2 := congrArg e h
  rw [LinearEquiv.apply_symm_apply] at h2
  rw [← h2, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearEquiv.map_smul, matOf_apply, Algebra.TensorProduct.basis_apply]

theorem add_app_apply {W : Scheme.{0}} {M N : W.Modules} (φ ψ : M ⟶ N) (y : Γ(M, ⊤)) :
    Scheme.Modules.Hom.app (φ + ψ) ⊤ y =
      Scheme.Modules.Hom.app φ ⊤ y + Scheme.Modules.Hom.app ψ ⊤ y := rfl

/-- **The matrix of an endomorphism**: through `𝒪² ≅ K`, an endomorphism `Y` of `K` is the
constant-free matrix `N` of its sections in the basis `1 ⊗ b`. -/
theorem tinv_comm (Y : K ⟶ K) :
    letI := aff1Linear
    tinv V u b ≫ Y = rMatHom (matOf b (chartEquiv V u) (gammaMap Y)) O1 ≫ tinv V u b := by
  let := aff1Linear
  have key : ∀ i : Fin 2, Scheme.Modules.Hom.app Y ⊤ (tvec V u b i) =
      ∑ j, matOf b (chartEquiv V u) (gammaMap Y) j i • tvec V u b j :=
    fun i => matOf_sum b (chartEquiv V u) (gammaMap Y) i
  have L0 : biprod.inl ≫ tinv V u b ≫ Y = tmap V u b 0 ≫ Y := by
    rw [← Category.assoc, tinv, biprod.inl_desc]
  have L1 : biprod.inr ≫ tinv V u b ≫ Y = tmap V u b 1 ≫ Y := by
    rw [← Category.assoc, tinv, biprod.inr_desc]
  have R0 : biprod.inl ≫ rMatHom (matOf b (chartEquiv V u) (gammaMap Y)) O1 ≫ tinv V u b =
      matOf b (chartEquiv V u) (gammaMap Y) 0 0 • tmap V u b 0 +
        matOf b (chartEquiv V u) (gammaMap Y) 1 0 • tmap V u b 1 := by
    rw [rMatHom, ← Category.assoc, Biprod.inl_ofComponents, Preadditive.add_comp, Category.assoc,
      Category.assoc, tinv, biprod.inl_desc, biprod.inr_desc, Linear.smul_comp, Linear.smul_comp,
      Category.id_comp, Category.id_comp]
  have R1 : biprod.inr ≫ rMatHom (matOf b (chartEquiv V u) (gammaMap Y)) O1 ≫ tinv V u b =
      matOf b (chartEquiv V u) (gammaMap Y) 0 1 • tmap V u b 0 +
        matOf b (chartEquiv V u) (gammaMap Y) 1 1 • tmap V u b 1 := by
    rw [rMatHom, ← Category.assoc, Biprod.inr_ofComponents, Preadditive.add_comp, Category.assoc,
      Category.assoc, tinv, biprod.inl_desc, biprod.inr_desc, Linear.smul_comp, Linear.smul_comp,
      Category.id_comp, Category.id_comp]
  apply biprod.hom_ext'
  · apply unit_hom_ext'
    refine (congrArg (fun k => Scheme.Modules.Hom.app k ⊤ (gOne aff1)) L0).trans ?_
    refine Eq.trans ?_ (congrArg (fun k => Scheme.Modules.Hom.app k ⊤ (gOne aff1)) R0).symm
    refine (comp_app_apply _ _ _).trans ?_
    refine (congrArg _ (tmap_app V u b 0)).trans ?_
    refine (key 0).trans ?_
    refine Eq.trans ?_ (add_app_apply _ _ _).symm
    rw [Fin.sum_univ_two]
    exact congrArg₂ (· + ·)
      ((congrArg _ (tmap_app V u b 0).symm).trans (smul_app_top _ _ _).symm)
      ((congrArg _ (tmap_app V u b 1).symm).trans (smul_app_top _ _ _).symm)
  · apply unit_hom_ext'
    refine (congrArg (fun k => Scheme.Modules.Hom.app k ⊤ (gOne aff1)) L1).trans ?_
    refine Eq.trans ?_ (congrArg (fun k => Scheme.Modules.Hom.app k ⊤ (gOne aff1)) R1).symm
    refine (comp_app_apply _ _ _).trans ?_
    refine (congrArg _ (tmap_app V u b 1)).trans ?_
    refine (key 1).trans ?_
    refine Eq.trans ?_ (add_app_apply _ _ _).symm
    rw [Fin.sum_univ_two]
    exact congrArg₂ (· + ·)
      ((congrArg _ (tmap_app V u b 0).symm).trans (smul_app_top _ _ _).symm)
      ((congrArg _ (tmap_app V u b 1).symm).trans (smul_app_top _ _ _).symm)

instance isIso_tinv : IsIso (tinv V u b) :=
  have := isQuasicoherent_triv V u
  isIso_of_bijective_top _ (bijective_tinv V u b)

end Triv

/-! ### Biproducts under a functor -/

section BiprodF

variable {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] [Preadditive 𝒞] [Preadditive 𝒟]
  [HasBinaryBiproducts 𝒞] (F : 𝒞 ⥤ 𝒟) [F.PreservesZeroMorphisms]
  [PreservesBinaryBiproducts F]

theorem map_biprod_ext {A B : 𝒞} {T : 𝒟} {f g : F.obj (A ⊞ B) ⟶ T}
    (h1 : F.map biprod.inl ≫ f = F.map biprod.inl ≫ g)
    (h2 : F.map biprod.inr ≫ f = F.map biprod.inr ≫ g) : f = g := by
  rw [← cancel_epi (F.mapBiprod A B).inv, Functor.mapBiprod_inv]
  apply biprod.hom_ext'
  · rw [biprod.inl_desc_assoc, biprod.inl_desc_assoc]
    exact h1
  · rw [biprod.inr_desc_assoc, biprod.inr_desc_assoc]
    exact h2

@[reassoc]
theorem fmap_inl_mapBiprod_hom (A B : 𝒞) :
    F.map biprod.inl ≫ (F.mapBiprod A B).hom = biprod.inl := by
  rw [← Iso.eq_comp_inv, Functor.mapBiprod_inv, biprod.inl_desc]

@[reassoc]
theorem fmap_inr_mapBiprod_hom (A B : 𝒞) :
    F.map biprod.inr ≫ (F.mapBiprod A B).hom = biprod.inr := by
  rw [← Iso.eq_comp_inv, Functor.mapBiprod_inv, biprod.inr_desc]

@[reassoc]
theorem finl_mapBiprod_inv (A B : 𝒞) :
    biprod.inl ≫ (F.mapBiprod A B).inv = F.map biprod.inl := by
  rw [Functor.mapBiprod_inv, biprod.inl_desc]

@[reassoc]
theorem finr_mapBiprod_inv (A B : 𝒞) :
    biprod.inr ≫ (F.mapBiprod A B).inv = F.map biprod.inr := by
  rw [Functor.mapBiprod_inv, biprod.inr_desc]

theorem map2_biprod_ext {ℰ : Type*} [Category ℰ] [Preadditive ℰ] (G : 𝒟 ⥤ ℰ)
    [G.PreservesZeroMorphisms] [PreservesBinaryBiproducts G] [HasBinaryBiproducts 𝒟]
    {A B : 𝒞} {T : ℰ} {f g : G.obj (F.obj (A ⊞ B)) ⟶ T}
    (h1 : G.map (F.map biprod.inl) ≫ f = G.map (F.map biprod.inl) ≫ g)
    (h2 : G.map (F.map biprod.inr) ≫ f = G.map (F.map biprod.inr) ≫ g) : f = g := by
  rw [← cancel_epi (G.map (F.mapBiprod A B).inv)]
  apply map_biprod_ext G
  · rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, finl_mapBiprod_inv]
    exact h1
  · rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, finr_mapBiprod_inv]
    exact h2

end BiprodF

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryCoproducts

/-! ### The line through a point off the curve, as `𝒪²` -/

section LineMat

variable {X : Over (Spec (.of ℂ))} [LocallyOfFiniteType X.hom] {E Q : X.left.Modules}
  [E.IsQuasicoherent] [Q.IsQuasicoherent] (φ q : E ⟶ Q) (x : Spec (.of ℂ) ⟶ X.left)
  (hx : x ≫ X.hom = 𝟙 _) (U : X.left.Opens) (hxU : Set.range x.base ⊆ U)
  (hU : IsZero ((Scheme.Modules.pullback U.ι).obj Q)) (hQ : Q.IsFiniteType)
  (h : ∀ l : ℂ, Epi (φ - l • q)) (h' : ∀ l : ℂ, Epi (q - l • φ))
  (b : Module.Basis (Fin 2) ℂ (fibreAt x E))

/-- `𝒪² ≅ ker` on `{x} × 𝔸¹`, chart `l`. -/
def pinv₀ : O1 ⊞ O1 ⟶ lineKerZero φ q x hx :=
  haveI := isIso_lineTrivZero φ q x hx U hxU hU
  tinv _ (lineTrivZero φ q x hx) b

/-- `𝒪² ≅ ker` on `{x} × 𝔸¹`, chart `l'`. -/
def pinv₁ : O1 ⊞ O1 ⟶ lineKerInf φ q x hx :=
  haveI := isIso_lineTrivInf φ q x hx U hxU hU
  tinv _ (lineTrivInf φ q x hx) b

instance isIso_pinv₀ : IsIso (pinv₀ φ q x hx U hxU hU b) :=
  haveI := isIso_lineTrivZero φ q x hx U hxU hU
  isIso_tinv _ _ _

instance isIso_pinv₁ : IsIso (pinv₁ φ q x hx U hxU hU b) :=
  haveI := isIso_lineTrivInf φ q x hx U hxU hU
  isIso_tinv _ _ _

set_option maxRecDepth 2000 in
theorem lineGlue_tvec (j : Fin 2) :
    haveI := isIso_lineTrivZero φ q x hx U hxU hU
    haveI := isIso_lineTrivInf φ q x hx U hxU hU
    (lineGlue φ q x hx hQ h h').hom.app ⊤
        (unitTop specInf _ (tvec _ (lineTrivInf φ q x hx) b j)) =
      unitTop specZero _ (tvec _ (lineTrivZero φ q x hx) b j) := by
  have := isIso_lineTrivZero φ q x hx U hxU hU
  have := isIso_lineTrivInf φ q x hx U hxU hU
  have := isIso_overlapTrivZero φ q x hx
  have e0 := overlapEquiv_res₀ φ q x hx hQ h h' (b j)
  have e1 := overlapEquiv_res₁ φ q x hx hQ h h' (b j)
  exact e1.symm.trans e0

/-- The identity gluing of `𝒪` on `𝔾_m`. -/
def gmUnitGlue :
    (Scheme.Modules.pullback specInf).obj O1 ≅ (Scheme.Modules.pullback specZero).obj O1 :=
  genIso specInf specZero

/-- The identity gluing of `𝒪²` on `𝔾_m`. -/
def gmUnit2Glue : (Scheme.Modules.pullback specInf).obj (O1 ⊞ O1) ≅
    (Scheme.Modules.pullback specZero).obj (O1 ⊞ O1) :=
  (Scheme.Modules.pullback specInf).mapBiprod O1 O1 ≪≫ biprod.mapIso gmUnitGlue gmUnitGlue ≪≫
    ((Scheme.Modules.pullback specZero).mapBiprod O1 O1).symm

theorem map_inl_gamA :
    (Scheme.Modules.pullback specInf).map biprod.inl ≫ gmUnit2Glue.hom =
      gmUnitGlue.hom ≫ (Scheme.Modules.pullback specZero).map biprod.inl := by
  simp only [gmUnit2Glue, Iso.trans_hom, Iso.symm_hom, biprod.mapIso_hom]
  rw [fmap_inl_mapBiprod_hom_assoc, biprod.inl_map_assoc, finl_mapBiprod_inv]

theorem map_inr_gamA :
    (Scheme.Modules.pullback specInf).map biprod.inr ≫ gmUnit2Glue.hom =
      gmUnitGlue.hom ≫ (Scheme.Modules.pullback specZero).map biprod.inr := by
  simp only [gmUnit2Glue, Iso.trans_hom, Iso.symm_hom, biprod.mapIso_hom]
  rw [fmap_inr_mapBiprod_hom_assoc, biprod.inr_map_assoc, finr_mapBiprod_inv]

theorem lglue_aux (j : Fin 2) :
    haveI := isIso_lineTrivZero φ q x hx U hxU hU
    haveI := isIso_lineTrivInf φ q x hx U hxU hU
    (Scheme.Modules.pullback specInf).map (tmap _ (lineTrivInf φ q x hx) b j) ≫
        (lineGlue φ q x hx hQ h h').hom =
      gmUnitGlue.hom ≫
        (Scheme.Modules.pullback specZero).map (tmap _ (lineTrivZero φ q x hx) b j) := by
  have := isIso_lineTrivZero φ q x hx U hxU hU
  have := isIso_lineTrivInf φ q x hx U hxU hU
  refine gen_ext specInf _ _ ?_
  refine ((comp_app_apply _ _ _).trans (congrArg _
    (unitTop_naturality specInf (tmap _ (lineTrivInf φ q x hx) b j) (gOne aff1)).symm)).trans ?_
  refine (congrArg (fun z => (lineGlue φ q x hx hQ h h').hom.app ⊤ (unitTop specInf _ z))
    (tmap_app _ (lineTrivInf φ q x hx) b j)).trans ?_
  refine (lineGlue_tvec φ q x hx U hxU hU hQ h h' b j).trans ?_
  refine Eq.trans ?_ (comp_app_apply _ _ _).symm
  refine Eq.trans ?_ (congrArg _ (genHom_app specInf specZero).symm)
  refine Eq.trans ?_ (unitTop_naturality specZero (tmap _ (lineTrivZero φ q x hx) b j) (gOne aff1))
  exact congrArg _ (tmap_app _ (lineTrivZero φ q x hx) b j).symm

/-- **The gluing on the line is the identity of `𝒪²`.** -/
theorem lglue :
    (Scheme.Modules.pullback specInf).map (pinv₁ φ q x hx U hxU hU b) ≫
        (lineGlue φ q x hx hQ h h').hom =
      gmUnit2Glue.hom ≫ (Scheme.Modules.pullback specZero).map (pinv₀ φ q x hx U hxU hU b) := by
  apply map_biprod_ext (Scheme.Modules.pullback specInf)
  · rw [← Category.assoc, ← Functor.map_comp, pinv₁, tinv, biprod.inl_desc, ← Category.assoc,
      map_inl_gamA, Category.assoc, ← Functor.map_comp, pinv₀, tinv, biprod.inl_desc]
    exact lglue_aux φ q x hx U hxU hU hQ h h' b 0
  · rw [← Category.assoc, ← Functor.map_comp, pinv₁, tinv, biprod.inr_desc, ← Category.assoc,
      map_inr_gamA, Category.assoc, ← Functor.map_comp, pinv₀, tinv, biprod.inr_desc]
    exact lglue_aux φ q x hx U hxU hU hQ h h' b 1

end LineMat

/-! ### Spreading a configuration on the line over `X × ℙ¹` -/

section Spread

theorem iso_flip {𝒞 : Type*} [Category 𝒞] {P Q R S T U V W : 𝒞} (a : P ≅ Q) (b : Q ≅ R)
    (c : R ≅ S) (d : T ≅ S) (e : U ≅ T) (f : P ≅ V) (g : V ≅ W) (k : W ≅ U)
    (H : a.hom ≫ b.hom ≫ c.hom ≫ d.inv ≫ e.inv = f.hom ≫ g.hom ≫ k.hom) :
    (e.hom ≫ d.hom ≫ c.inv) ≫ b.inv = k.inv ≫ g.inv ≫ f.inv ≫ a.hom := by
  rw [Iso.eq_inv_comp, Iso.eq_inv_comp, Iso.eq_inv_comp, ← reassoc_of% H]
  simp

variable (X : Over (Spec (.of ℂ)))

theorem chartSq₀ : chart X (T 1) ≫ famA X = famGmA X ≫ specZero := by
  rw [chart_famA, gmTo_T_one]

theorem chartSq₁ : chart X (T (-1)) ≫ famA X = famGmA X ≫ specInf := by
  rw [chart_famA, gmTo_T_neg_one]

variable {X}

/-- The gluing over `X × 𝔾_m` of the pull-backs along `X × ℙ¹ → ℙ¹` of a gluing on the line. -/
def spreadGlue {A₀ A₁ : aff1.Modules}
    (gl : (Scheme.Modules.pullback specInf).obj A₁ ≅ (Scheme.Modules.pullback specZero).obj A₀) :
    (Scheme.Modules.pullback (chart X (T 1))).obj ((Scheme.Modules.pullback (famA X)).obj A₀) ≅
      (Scheme.Modules.pullback (chart X (T (-1)))).obj
        ((Scheme.Modules.pullback (famA X)).obj A₁) :=
  (squareIso (chartSq₀ X) A₀).symm ≪≫ (Scheme.Modules.pullback (famGmA X)).mapIso gl.symm ≪≫
    squareIso (chartSq₁ X) A₁

theorem spread_nat {A₀ A₁ B₀ B₁ : aff1.Modules} (ε₀ : A₀ ⟶ B₀) (ε₁ : A₁ ⟶ B₁)
    (gl : (Scheme.Modules.pullback specInf).obj A₁ ≅ (Scheme.Modules.pullback specZero).obj A₀)
    (gl' : (Scheme.Modules.pullback specInf).obj B₁ ≅ (Scheme.Modules.pullback specZero).obj B₀)
    (hc : (Scheme.Modules.pullback specInf).map ε₁ ≫ gl'.hom =
      gl.hom ≫ (Scheme.Modules.pullback specZero).map ε₀) :
    (spreadGlue (X := X) gl).hom ≫
        (Scheme.Modules.pullback (chart X (T (-1)))).map
          ((Scheme.Modules.pullback (famA X)).map ε₁) =
      (Scheme.Modules.pullback (chart X (T 1))).map ((Scheme.Modules.pullback (famA X)).map ε₀) ≫
        (spreadGlue (X := X) gl').hom := by
  have hc' : gl.inv ≫ (Scheme.Modules.pullback specInf).map ε₁ =
      (Scheme.Modules.pullback specZero).map ε₀ ≫ gl'.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hc, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  simp only [spreadGlue, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  rw [← squareIso_hom_naturality, ← Functor.map_comp_assoc, hc', Functor.map_comp_assoc,
    ← reassoc_of% (squareIso_inv_naturality (chartSq₀ X) ε₀)]

variable (x : Spec (.of ℂ) ⟶ X.left) (hx : x ≫ X.hom = 𝟙 _)

/-- The gluing of a configuration restricted to the line through `x`. -/
def lglueOf (C : Config X) :
    (Scheme.Modules.pullback specInf).obj ((Scheme.Modules.pullback (lineAt x hx)).obj C.G₁) ≅
      (Scheme.Modules.pullback specZero).obj ((Scheme.Modules.pullback (lineAt x hx)).obj C.G₀) :=
  squareIso (lineGmAt_chartInf x hx) C.G₁ ≪≫
    (Scheme.Modules.pullback (lineGmAt x hx)).mapIso C.glue.symm ≪≫
      (squareIso (lineGmAt_chartZero x hx) C.G₀).symm

/-- **The pull-back along a map factoring through the line `{x} × ℙ¹`** has the spread gluing. -/
theorem pullConfig_glue_spread (C : Config X) (P : PostMap X)
    (el : famA X ≫ lineAt x hx = P.ψ) (eg : famGmA X ≫ lineGmAt x hx = P.ψg) :
    (squareIso P.zero C.G₀ ≪≫ (Scheme.Modules.pullback P.ψg).mapIso C.glue ≪≫
        (squareIso P.inf C.G₁).symm).hom ≫
        (Scheme.Modules.pullback (chart X (T (-1)))).map
          (comp2 (famA X) (lineAt x hx) el C.G₁).inv =
      (Scheme.Modules.pullback (chart X (T 1))).map (comp2 (famA X) (lineAt x hx) el C.G₀).inv ≫
        (spreadGlue (lglueOf x hx C)).hom := by
  have GC := glue_cube (chartSq₀ X) (chartSq₁ X) (lineGmAt_chartZero x hx)
    (lineGmAt_chartInf x hx) el eg
    P.zero P.inf C.glue.inv
  have R := iso_flip
    (squareIso (chartSq₁ X) ((Scheme.Modules.pullback (lineAt x hx)).obj C.G₁))
    ((Scheme.Modules.pullback (chart X (T (-1)))).mapIso (comp2 (famA X) (lineAt x hx) el C.G₁))
    (squareIso P.inf C.G₁) ((Scheme.Modules.pullback P.ψg).mapIso C.glue)
    (squareIso P.zero C.G₀)
    ((Scheme.Modules.pullback (famGmA X)).mapIso (lglueOf x hx C))
    (squareIso (chartSq₀ X) ((Scheme.Modules.pullback (lineAt x hx)).obj C.G₀))
    ((Scheme.Modules.pullback (chart X (T 1))).mapIso (comp2 (famA X) (lineAt x hx) el C.G₀)) GC
  simp only [Functor.mapIso_hom, Functor.mapIso_inv, Category.assoc] at R
  simp only [spreadGlue, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  exact R

end Spread

/-! ### `𝒪²` on `X × 𝔸¹`, pulled back from the line and from `X` -/

section Kap

variable (X : Over (Spec (.of ℂ)))

/-- `𝒪` pulled back from `𝔸¹` is `𝒪` pulled back from `X`. -/
def famUnitIso : (Scheme.Modules.pullback (famA X)).obj O1 ≅ famO X := genIso (famA X) (famX X)

/-- `𝒪²` pulled back from `𝔸¹` is `𝒪²` pulled back from `X`. -/
def famUnit2Iso : (Scheme.Modules.pullback (famA X)).obj (O1 ⊞ O1) ≅ famO X ⊞ famO X :=
  (Scheme.Modules.pullback (famA X)).mapBiprod O1 O1 ≪≫ biprod.mapIso (famUnitIso X) (famUnitIso X)

theorem famOGlue_eq : famOGlue X =
    squareIso (chart_famX_eq X).symm (SheafOfModules.unit X.left.ringCatSheaf) := rfl

theorem iso_inv_app_of {Z : Scheme.{0}} {P P' : Z.Modules} (e : P ≅ P') {y : Γ(P, ⊤)}
    {z : Γ(P', ⊤)} (h : e.hom.app ⊤ y = z) : e.inv.app ⊤ z = y := by
  rw [← h]
  exact ConcreteCategory.congr_hom (congrArg (fun k => Scheme.Modules.Hom.app k ⊤) e.hom_inv_id) y

theorem scalar_gen {G F A W V : Scheme.{0}} (c₀ c₁ : G ⟶ F) (a : F ⟶ A) (w : G ⟶ W)
    (s₀ s₁ : W ⟶ A) (v : F ⟶ V) (h₀ : c₀ ≫ a = w ≫ s₀) (h₁ : c₁ ≫ a = w ≫ s₁)
    (hv : c₁ ≫ v = c₀ ≫ v) (M : V.Modules) (m : Γ(M, ⊤))
    (κ : (Scheme.Modules.pullback a).obj (Ounit A) ⟶ (Scheme.Modules.pullback v).obj M)
    (hκ : κ.app ⊤ (unitTop a _ (gOne A)) = unitTop v M m)
    (γ : (Scheme.Modules.pullback s₀).obj (Ounit A) ⟶ (Scheme.Modules.pullback s₁).obj (Ounit A))
    (hγ : γ.app ⊤ (unitTop s₀ _ (gOne A)) = unitTop s₁ _ (gOne A)) :
    (squareIso h₀ (Ounit A)).inv ≫ (Scheme.Modules.pullback w).map γ ≫
        (squareIso h₁ (Ounit A)).hom ≫ (Scheme.Modules.pullback c₁).map κ =
      (Scheme.Modules.pullback c₀).map κ ≫ (squareIso hv M).hom := by
  refine gen_ext₂ c₀ a _ _ ?_
  have a1 := iso_inv_app_of _ (squareIso_unitTop h₀ (Ounit A) (gOne A))
  have a3 := squareIso_unitTop h₁ (Ounit A) (gOne A)
  have b1 := squareIso_unitTop hv M m
  have g1 := hγ
  refine Eq.trans ?_ (comp_app_apply _ _ _).symm
  refine Eq.trans ?_ (congrArg (fun z => (squareIso hv M).hom.app ⊤ z)
    (unitTop_naturality c₀ κ _))
  refine Eq.trans ?_ ((congrArg (fun z => (squareIso hv M).hom.app ⊤ (unitTop _ _ z)) hκ).symm)
  refine Eq.trans ?_ b1.symm
  refine (comp_app_apply _ _ _).trans ?_
  refine (congrArg _ a1).trans ?_
  refine (comp_app_apply _ _ _).trans ?_
  refine (congrArg _ (unitTop_naturality w γ _).symm).trans ?_
  refine (congrArg (fun z => Scheme.Modules.Hom.app ((squareIso h₁ _).hom ≫
    (Scheme.Modules.pullback c₁).map κ) ⊤ (unitTop _ _ z)) g1).trans ?_
  refine (comp_app_apply _ _ _).trans ?_
  refine (congrArg (fun z => (Scheme.Modules.pullback c₁).map κ |>.app ⊤ z) a3).trans ?_
  refine (unitTop_naturality c₁ κ _).symm.trans ?_
  exact congrArg _ hκ

theorem gam_inv_app : gmUnitGlue.inv.app ⊤ (unitTop specZero O1 (gOne aff1)) =
    unitTop specInf O1 (gOne aff1) :=
  genHom_app specZero specInf

theorem kk_app : (famUnitIso X).hom.app ⊤ (unitTop (famA X) O1 (gOne aff1)) =
    unitTop (famX X) (SheafOfModules.unit X.left.ringCatSheaf) (gOne X.left) :=
  genHom_app (famA X) (famX X)

theorem c2_scalar :
    (squareIso (chartSq₀ X) O1).inv ≫ (Scheme.Modules.pullback (famGmA X)).map gmUnitGlue.inv ≫
        (squareIso (chartSq₁ X) O1).hom ≫
          (Scheme.Modules.pullback (chart X (T (-1)))).map (famUnitIso X).hom =
      (Scheme.Modules.pullback (chart X (T 1))).map (famUnitIso X).hom ≫
        (squareIso (chart_famX_eq X).symm (SheafOfModules.unit X.left.ringCatSheaf)).hom :=
  scalar_gen (chart X (T 1)) (chart X (T (-1))) (famA X) (famGmA X) specZero specInf (famX X)
    (chartSq₀ X) (chartSq₁ X) (chart_famX_eq X).symm _ _ (famUnitIso X).hom (kk_app X)
    gmUnitGlue.inv gam_inv_app

theorem famA_inl_kap :
    (Scheme.Modules.pullback (famA X)).map biprod.inl ≫ (famUnit2Iso X).hom =
      (famUnitIso X).hom ≫ biprod.inl := by
  rw [famUnit2Iso, Iso.trans_hom, fmap_inl_mapBiprod_hom_assoc, biprod.mapIso_hom, biprod.inl_map]

theorem famA_inr_kap :
    (Scheme.Modules.pullback (famA X)).map biprod.inr ≫ (famUnit2Iso X).hom =
      (famUnitIso X).hom ≫ biprod.inr := by
  rw [famUnit2Iso, Iso.trans_hom, fmap_inr_mapBiprod_hom_assoc, biprod.mapIso_hom, biprod.inr_map]

theorem inl_gamA_inv :
    (Scheme.Modules.pullback specZero).map biprod.inl ≫ gmUnit2Glue.inv =
      gmUnitGlue.inv ≫ (Scheme.Modules.pullback specInf).map biprod.inl := by
  simp only [gmUnit2Glue, Iso.trans_inv, Iso.symm_inv, biprod.mapIso_inv, Category.assoc]
  rw [fmap_inl_mapBiprod_hom_assoc, biprod.inl_map_assoc, finl_mapBiprod_inv]

theorem inr_gamA_inv :
    (Scheme.Modules.pullback specZero).map biprod.inr ≫ gmUnit2Glue.inv =
      gmUnitGlue.inv ≫ (Scheme.Modules.pullback specInf).map biprod.inr := by
  simp only [gmUnit2Glue, Iso.trans_inv, Iso.symm_inv, biprod.mapIso_inv, Category.assoc]
  rw [fmap_inr_mapBiprod_hom_assoc, biprod.inr_map_assoc, finr_mapBiprod_inv]

theorem inl_famO2Glue :
    (Scheme.Modules.pullback (chart X (T 1))).map biprod.inl ≫ (famO2Glue X).hom =
      (famOGlue X).hom ≫ (Scheme.Modules.pullback (chart X (T (-1)))).map biprod.inl := by
  rw [famO2Glue, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, biprod.mapIso_hom,
    fmap_inl_mapBiprod_hom_assoc, biprod.inl_map_assoc, finl_mapBiprod_inv]

theorem inr_famO2Glue :
    (Scheme.Modules.pullback (chart X (T 1))).map biprod.inr ≫ (famO2Glue X).hom =
      (famOGlue X).hom ≫ (Scheme.Modules.pullback (chart X (T (-1)))).map biprod.inr := by
  rw [famO2Glue, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, biprod.mapIso_hom,
    fmap_inr_mapBiprod_hom_assoc, biprod.inr_map_assoc, finr_mapBiprod_inv]

theorem c2_comp {j : O1 ⟶ O1 ⊞ O1} {j' : famO X ⟶ famO X ⊞ famO X}
    (hk : (Scheme.Modules.pullback (famA X)).map j ≫ (famUnit2Iso X).hom = (famUnitIso X).hom ≫ j')
    (hg : (Scheme.Modules.pullback specZero).map j ≫ gmUnit2Glue.inv =
      gmUnitGlue.inv ≫ (Scheme.Modules.pullback specInf).map j) :
    (Scheme.Modules.pullback (chart X (T 1))).map ((Scheme.Modules.pullback (famA X)).map j) ≫
        (spreadGlue (X := X) gmUnit2Glue).hom ≫
          (Scheme.Modules.pullback (chart X (T (-1)))).map (famUnit2Iso X).hom =
      (squareIso (chartSq₀ X) O1).inv ≫ (Scheme.Modules.pullback (famGmA X)).map gmUnitGlue.inv ≫
        (squareIso (chartSq₁ X) O1).hom ≫
          (Scheme.Modules.pullback (chart X (T (-1)))).map (famUnitIso X).hom ≫
          (Scheme.Modules.pullback (chart X (T (-1)))).map j' := by
  have n0 := squareIso_inv_naturality (chartSq₀ X) j
  have n1 := squareIso_hom_naturality (chartSq₁ X) j
  simp only [spreadGlue, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  rw [← reassoc_of% n0, ← Functor.map_comp_assoc, hg, Functor.map_comp_assoc,
    reassoc_of% n1, ← Functor.map_comp, hk, Functor.map_comp]

/-- **(C2)**: the spread of the identity gluing of `𝒪²` is the identity gluing `famO2Glue`. -/
theorem c2 : (spreadGlue (X := X) gmUnit2Glue).hom ≫
      (Scheme.Modules.pullback (chart X (T (-1)))).map (famUnit2Iso X).hom =
    (Scheme.Modules.pullback (chart X (T 1))).map (famUnit2Iso X).hom ≫ (famO2Glue X).hom := by
  apply map2_biprod_ext (Scheme.Modules.pullback (famA X))
    (Scheme.Modules.pullback (chart X (T 1)))
  · rw [c2_comp X (famA_inl_kap X) inl_gamA_inv, ← Functor.map_comp_assoc, famA_inl_kap,
      Functor.map_comp_assoc, inl_famO2Glue, famOGlue_eq, ← reassoc_of% (c2_scalar X)]
  · rw [c2_comp X (famA_inr_kap X) inr_gamA_inv, ← Functor.map_comp_assoc, famA_inr_kap,
      Functor.map_comp_assoc, inr_famO2Glue, famOGlue_eq, ← reassoc_of% (c2_scalar X)]

theorem famA_map_smul (a : Polynomial ℂ) {M N : aff1.Modules} (u : M ⟶ N) :
    letI := aff1Linear
    (Scheme.Modules.pullback (famA X)).map (a • u) =
      a • (Scheme.Modules.pullback (famA X)).map u := by
  have w : famA X ≫ 𝟙 aff1 = famA X ≫ Spec.map (CommRingCat.ofHom (RingHom.id (Polynomial ℂ))) := by
    rw [CommRingCat.ofHom_id, Spec.map_id]
  exact pullback_map_smul (𝟙 aff1) (famA X) (famA X) (RingHom.id _) w a u

theorem kap_rMat (M : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) :
    letI := aff1Linear
    (Scheme.Modules.pullback (famA X)).map (rMatHom M O1) ≫ (famUnit2Iso X).hom =
      (famUnit2Iso X).hom ≫ rMatHom M (famO X) := by
  let := aff1Linear
  have h := map_rMatHom (Scheme.Modules.pullback (famA X)) (RingHom.id _)
    (fun a _ _ u => famA_map_smul X a u) M O1
  have e : (Scheme.Modules.pullback (famA X)).biprodComparison O1 O1 =
      ((Scheme.Modules.pullback (famA X)).mapBiprod O1 O1).hom := rfl
  rw [e, RingHom.coe_id, Matrix.map_id] at h
  rw [famUnit2Iso, Iso.trans_hom, reassoc_of% h, biprod.mapIso_hom, rMatHom_naturality,
    Category.assoc]

end Kap

/-! ### A configuration trivial on the line, pulled back along a map through the line -/

section Assemble

attribute [local instance] aff1Linear

variable {X : Over (Spec (.of ℂ))} (x : Spec (.of ℂ) ⟶ X.left) (hx : x ≫ X.hom = 𝟙 _)

theorem comp2_inv_naturality {A B C : Scheme.{0}} (f : A ⟶ B) (g : B ⟶ C) {k : A ⟶ C}
    (e : f ≫ g = k) {M M' : C.Modules} (a : M ⟶ M') :
    (Scheme.Modules.pullback k).map a ≫ (comp2 f g e M').inv =
      (comp2 f g e M).inv ≫
        (Scheme.Modules.pullback f).map ((Scheme.Modules.pullback g).map a) := by
  rw [Iso.eq_inv_comp, ← reassoc_of% (comp2_naturality f g e a), Iso.hom_inv_id, Category.comp_id]

theorem pull_mat_comm (P : PostMap X) {G : (fam X).Modules} (el : famA X ≫ lineAt x hx = P.ψ)
    (Y : G ⟶ G) (ε : (Scheme.Modules.pullback (lineAt x hx)).obj G ≅ O1 ⊞ O1)
    (M : Matrix (Fin 2) (Fin 2) (Polynomial ℂ))
    (hY : (Scheme.Modules.pullback (lineAt x hx)).map Y ≫ ε.hom = ε.hom ≫ rMatHom M O1) :
    (Scheme.Modules.pullback P.ψ).map Y ≫
        ((comp2 (famA X) (lineAt x hx) el G).symm ≪≫ (Scheme.Modules.pullback (famA X)).mapIso ε ≪≫
          famUnit2Iso X).hom =
      ((comp2 (famA X) (lineAt x hx) el G).symm ≪≫ (Scheme.Modules.pullback (famA X)).mapIso ε ≪≫
          famUnit2Iso X).hom ≫ rMatHom M (famO X) := by
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  rw [reassoc_of% (comp2_inv_naturality (famA X) (lineAt x hx) el Y), ← Functor.map_comp_assoc, hY,
    Functor.map_comp_assoc, kap_rMat]

theorem glue_comm (C : Config X) (P : PostMap X) (el : famA X ≫ lineAt x hx = P.ψ)
    (eg : famGmA X ≫ lineGmAt x hx = P.ψg)
    (ε₀ : (Scheme.Modules.pullback (lineAt x hx)).obj C.G₀ ≅ O1 ⊞ O1)
    (ε₁ : (Scheme.Modules.pullback (lineAt x hx)).obj C.G₁ ≅ O1 ⊞ O1)
    (hc : (Scheme.Modules.pullback specInf).map ε₁.hom ≫ gmUnit2Glue.hom =
      (lglueOf x hx C).hom ≫ (Scheme.Modules.pullback specZero).map ε₀.hom) :
    (squareIso P.zero C.G₀ ≪≫ (Scheme.Modules.pullback P.ψg).mapIso C.glue ≪≫
        (squareIso P.inf C.G₁).symm).hom ≫ (Scheme.Modules.pullback (chart X (T (-1)))).map
        ((comp2 (famA X) (lineAt x hx) el C.G₁).symm ≪≫
          (Scheme.Modules.pullback (famA X)).mapIso ε₁ ≪≫ famUnit2Iso X).hom =
      (Scheme.Modules.pullback (chart X (T 1))).map
        ((comp2 (famA X) (lineAt x hx) el C.G₀).symm ≪≫
          (Scheme.Modules.pullback (famA X)).mapIso ε₀ ≪≫ famUnit2Iso X).hom ≫
        (famO2Glue X).hom := by
  have S := pullConfig_glue_spread x hx C P el eg
  have N := spread_nat (X := X) ε₀.hom ε₁.hom (lglueOf x hx C) gmUnit2Glue hc
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp,
    Category.assoc] at S ⊢
  rw [reassoc_of% S, reassoc_of% N, c2 X]

/-- **The isomorphism with the constant matrix configuration**, from a trivialisation of the
restriction to the line in which `Y₀`, `Y₁` are the matrices `mat m c`, `matInf m c` and the gluing
is the identity of `𝒪²`. -/
def isoOfLine (C : Config X) (P : PostMap X) (el : famA X ≫ lineAt x hx = P.ψ)
    (eg : famGmA X ≫ lineGmAt x hx = P.ψg)
    (ε₀ : (Scheme.Modules.pullback (lineAt x hx)).obj C.G₀ ≅ O1 ⊞ O1)
    (ε₁ : (Scheme.Modules.pullback (lineAt x hx)).obj C.G₁ ≅ O1 ⊞ O1) (m : ℕ)
    (c : Fin (dim m) → ℂ)
    (hY₀ : (Scheme.Modules.pullback (lineAt x hx)).map C.Y₀ ≫ ε₀.hom =
      ε₀.hom ≫ rMatHom (mat m c) O1)
    (hY₁ : (Scheme.Modules.pullback (lineAt x hx)).map C.Y₁ ≫ ε₁.hom =
      ε₁.hom ≫ rMatHom (matInf m c) O1)
    (hc : (Scheme.Modules.pullback specInf).map ε₁.hom ≫ gmUnit2Glue.hom =
      (lglueOf x hx C).hom ≫ (Scheme.Modules.pullback specZero).map ε₀.hom) :
    Config.Iso (pullConfig P C) (matConfig X m c) where
  e₀ := (comp2 (famA X) (lineAt x hx) el C.G₀).symm ≪≫
    (Scheme.Modules.pullback (famA X)).mapIso ε₀ ≪≫ famUnit2Iso X
  e₁ := (comp2 (famA X) (lineAt x hx) el C.G₁).symm ≪≫
    (Scheme.Modules.pullback (famA X)).mapIso ε₁ ≪≫ famUnit2Iso X
  hY₀ := pull_mat_comm x hx P el C.Y₀ ε₀ (mat m c) hY₀
  hY₁ := pull_mat_comm x hx P el C.Y₁ ε₁ (matInf m c) hY₁
  hglue := glue_comm x hx C P el eg ε₀ ε₁ hc

theorem toUnit_left_eq : (toUnit X).left = X.hom := by
  have h := Over.w (toUnit X)
  exact h

theorem el_const :
    famA X ≫ lineAt x hx = (gPost (toUnit X ≫ (Over.homMk x hx : unitOver ⟶ X))).ψ := by
  apply pullback.hom_ext
  · simp only [gPost, Category.assoc, lineAt_famX, pullback.lift_fst, Over.comp_left,
      Over.homMk_left, toUnit_left_eq]
    rw [← Category.assoc, ← Category.assoc, famX, famA, pullback.condition]
  · simp only [gPost, Category.assoc, lineAt_famA, pullback.lift_snd, Category.comp_id]

theorem eg_const :
    famGmA X ≫ lineGmAt x hx = (gPost (toUnit X ≫ (Over.homMk x hx : unitOver ⟶ X))).ψg := by
  apply pullback.hom_ext
  · simp only [gPost, Category.assoc, lineGmAt_famGmX, pullback.lift_fst, Over.comp_left,
      Over.homMk_left, toUnit_left_eq]
    rw [← Category.assoc, ← Category.assoc, famGmX, famGmA, pullback.condition]
  · simp only [gPost, Category.assoc, lineGmAt_famGmA, pullback.lift_snd, Category.comp_id]

end Assemble

/-! ### The pencil -/

section Final

attribute [local instance] aff1Linear

variable {X : Over (Spec (.of ℂ))} [LocallyOfFiniteType X.hom] {E Q : X.left.Modules}
  [E.IsQuasicoherent] [Q.IsQuasicoherent] (φ q : E ⟶ Q) (x : Spec (.of ℂ) ⟶ X.left)
  (hx : x ≫ X.hom = 𝟙 _) (U : X.left.Opens) (hxU : Set.range x.base ⊆ U)
  (hU : IsZero ((Scheme.Modules.pullback U.ι).obj Q)) (hQ : Q.IsFiniteType)
  (h : ∀ l : ℂ, Epi (φ - l • q)) (h' : ∀ l : ℂ, Epi (q - l • φ))
  (b : Module.Basis (Fin 2) ℂ (fibreAt x E))

theorem lineMatrix_eq (Y : kernel (pencilFamily φ q) ⟶ kernel (pencilFamily φ q)) :
    haveI := isIso_lineTrivZero φ q x hx U hxU hU
    lineMatrix φ q x hx U hxU hU hQ h h' b Y =
      matOf b (chartEquiv _ (lineTrivZero φ q x hx))
        (gammaMap ((Scheme.Modules.pullback (lineAt x hx)).map Y)) := rfl

theorem lineMatrixInf_eq (Y : kernel (pencilFamilyInfty φ q) ⟶ kernel (pencilFamilyInfty φ q)) :
    haveI := isIso_lineTrivInf φ q x hx U hxU hU
    lineMatrixInf φ q x hx U hxU hU hQ h h' b Y =
      matOf b (chartEquiv _ (lineTrivInf φ q x hx))
        (gammaMap ((Scheme.Modules.pullback (lineAt x hx)).map Y)) := rfl

theorem pinv₀_comm (Y : kernel (pencilFamily φ q) ⟶ kernel (pencilFamily φ q)) :
    pinv₀ φ q x hx U hxU hU b ≫ (Scheme.Modules.pullback (lineAt x hx)).map Y =
      rMatHom (lineMatrix φ q x hx U hxU hU hQ h h' b Y) O1 ≫ pinv₀ φ q x hx U hxU hU b := by
  have := isIso_lineTrivZero φ q x hx U hxU hU
  rw [lineMatrix_eq]
  exact tinv_comm _ (lineTrivZero φ q x hx) b _

theorem pinv₁_comm (Y : kernel (pencilFamilyInfty φ q) ⟶ kernel (pencilFamilyInfty φ q)) :
    pinv₁ φ q x hx U hxU hU b ≫ (Scheme.Modules.pullback (lineAt x hx)).map Y =
      rMatHom (lineMatrixInf φ q x hx U hxU hU hQ h h' b Y) O1 ≫ pinv₁ φ q x hx U hxU hU b := by
  have := isIso_lineTrivInf φ q x hx U hxU hU
  rw [lineMatrixInf_eq]
  exact tinv_comm _ (lineTrivInf φ q x hx) b _

theorem inv_comm {𝒞 : Type*} [Category 𝒞] {A B : 𝒞} (p : A ⟶ B) [IsIso p] (f : B ⟶ B)
    (g : A ⟶ A) (e : p ≫ f = g ≫ p) : f ≫ (asIso p).symm.hom = (asIso p).symm.hom ≫ g := by
  rw [Iso.symm_hom, asIso_inv, IsIso.eq_inv_comp, reassoc_of% e, IsIso.hom_inv_id,
    Category.comp_id]

/-- The trivialisation of `ker` on `{x} × 𝔸¹`, chart `l`. -/
def eps₀ : lineKerZero φ q x hx ≅ O1 ⊞ O1 := (asIso (pinv₀ φ q x hx U hxU hU b)).symm

/-- The trivialisation of `ker` on `{x} × 𝔸¹`, chart `l'`. -/
def eps₁ : lineKerInf φ q x hx ≅ O1 ⊞ O1 := (asIso (pinv₁ φ q x hx U hxU hU b)).symm

theorem eps₀_comm (Y : kernel (pencilFamily φ q) ⟶ kernel (pencilFamily φ q)) :
    (Scheme.Modules.pullback (lineAt x hx)).map Y ≫ (eps₀ φ q x hx U hxU hU b).hom =
      (eps₀ φ q x hx U hxU hU b).hom ≫ rMatHom (lineMatrix φ q x hx U hxU hU hQ h h' b Y) O1 :=
  inv_comm _ _ _ (pinv₀_comm φ q x hx U hxU hU hQ h h' b Y)

theorem eps₁_comm (Y : kernel (pencilFamilyInfty φ q) ⟶ kernel (pencilFamilyInfty φ q)) :
    (Scheme.Modules.pullback (lineAt x hx)).map Y ≫ (eps₁ φ q x hx U hxU hU b).hom =
      (eps₁ φ q x hx U hxU hU b).hom ≫
        rMatHom (lineMatrixInf φ q x hx U hxU hU hQ h h' b Y) O1 :=
  inv_comm _ _ _ (pinv₁_comm φ q x hx U hxU hU hQ h h' b Y)

theorem hc_line :
    (Scheme.Modules.pullback specInf).map (eps₁ φ q x hx U hxU hU b).hom ≫ gmUnit2Glue.hom =
      (lineGlue φ q x hx hQ h h').hom ≫
        (Scheme.Modules.pullback specZero).map (eps₀ φ q x hx U hxU hU b).hom := by
  have L := lglue φ q x hx U hxU hU hQ h h' b
  rw [← cancel_epi ((Scheme.Modules.pullback specInf).map (pinv₁ φ q x hx U hxU hU b)),
    reassoc_of% L, eps₀, eps₁, Iso.symm_hom, Iso.symm_hom, asIso_inv, asIso_inv,
    ← Functor.map_comp_assoc,
    ← Functor.map_comp, IsIso.hom_inv_id, IsIso.hom_inv_id, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

end Final

/-- **`PencilConst`**: off the curve, the constant configuration of a pencil at `x` is the
constant matrix configuration of the matrix of `Y₀` on the line `{x} × ℙ¹`. -/
theorem pencilConst (X : Over (Spec (.of ℂ))) [LocallyOfFiniteType X.hom] : PencilConst X := by
  intro E Q _ _ φ q hQ h h' Y₀ Y₁ m rel _ _ hft x hx U hxU hU b
  have hd := lineMatrix_natDegree_le_and_reflect φ q x hx U hxU hU hQ h h' b Y₀ Y₁ m rel
  have h0 : mat m (coeffs m (lineMatrix φ q x hx U hxU hU hQ h h' b Y₀)) =
      lineMatrix φ q x hx U hxU hU hQ h h' b Y₀ := mat_coeffs m _ (fun i j => (hd i j).1)
  have h1 : matInf m (coeffs m (lineMatrix φ q x hx U hxU hU hQ h h' b Y₀)) =
      lineMatrixInf φ q x hx U hxU hU hQ h h' b Y₁ := by
    rw [matInf_eq_reflect, h0]
    ext i j
    rw [Matrix.map_apply, (hd i j).2]
  have hc := hc_line φ q x hx U hxU hU hQ h h' b
  refine ⟨isoOfLine x hx (Config.ofPencil φ q hQ h h' Y₀ Y₁ m rel hft) _ (el_const x hx)
    (eg_const x hx) (eps₀ φ q x hx U hxU hU b)
    (eps₁ φ q x hx U hxU hU b) m _ ?_ ?_ hc⟩
  · rw [h0]
    exact eps₀_comm φ q x hx U hxU hU hQ h h' b Y₀
  · rw [h1]
    exact eps₁_comm φ q x hx U hxU hU hQ h h' b Y₁

end AbelianPetri.Spectral.Reconstruct
