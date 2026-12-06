/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.ReconstructConfig
import AbelianPetri.Spectral.Count
import AbelianPetri.Spectral.FibreMatrixLM
import AbelianPetri.SurfaceDuality
import AbelianPetri.Spectral.KInv.Stabiliser
import StacksFrontier.AlgebraicGeometry.AffineQcohPushforward.Colimits
import StacksFrontier.AlgebraicGeometry.RelativeMayerVietoris.Qcoh
import StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.FiniteTypeSubobjects
import StacksFrontier.AlgebraicGeometry.Modules.StalkSupport

/-!
# Reconstruction, part 3: the twist of a configuration, the reference, the assembly

## Proved here

* **(M3) The `N`-twist as a configuration.** `twMat N Y = N ⊗ 1 - 1 ⊗ Y` on `G ⊞ G`
  (`Biprod.ofComponents`), `twEnd N Y` the endomorphism induced by `Y ⊞ Y` on its cokernel.
  `twistConfig C c : Config X` has charts `cokernel (twMat (mat C.m c) C.Y₀)` and
  `cokernel (twMat (matInf C.m c) C.Y₁)`, endomorphisms `twEnd`, the same `m`, and gluing
  `twGlue C c` (pull-back preserves cokernels; `glue ⊞ glue` on the target, `T^m (glue ⊞ glue)`
  on the source, `map_twMat` + `C.rel`); `rel`, quasi-coherence and finite type are proved.
* **(M3) The twist on a line.** `twistLineEquiv C c z : LineEquiv
  (((lineAtPt z).gluing C).specTwist ((lineAtPt z).specEnd C) c)
  ((lineAtPt z).gluing (twistConfig C c))`: sections of the cokernel are the cokernel of
  sections (`twSecEquiv`: right exactness of the pull-back to an affine line and exactness of
  `Γ` on quasi-coherent sheaves, `FibreLine.exists_app_top_eq_of_exact`), the restrictions by
  `pairSec_unitTop`, the gluing by `line_glue_naturality` with `glue_inv_inl_π`,
  `glue_inv_inr_π`.
* **(M1) The reference.** `foldConfig C k` multiplies the gluing by `T^k` (charts, `Y`, `m`
  unchanged); `refConfig P a N := foldConfig (twistConfig (translateConfig a P)
  (coeffs P.m (-N))) P.m`, the `𝒪(-m)` folded into the gluing; `refConfig_m : (refConfig P a N).m
  = P.m`; `refConfig_Y₀_sq`: `P.Y₀ ≫ P.Y₀ = f • 𝟙` gives the same for the reference
  (`twEnd_sq`, `translateConfig_Y₀_sq`).
* **Assembly.** `locusRelation_of_lines` (hypothesis: a `LineEquiv` on every line through
  every `z`, for every `a` off `C_t`, every neighbourhood `U` of `a` off `C_t`, every basis of
  `E(a)`), `locusRelation_of_iso` (hypothesis: `Config.Iso (translateConfig a (ofPencil …))
  (twistConfig C' (coeffs C'.m N_a))`, the lines by (M4) and (M3)) and
  `locusRelation_refConfig` (the same with `C' = refConfig P₀ a₀ N₀`), each concluding
  `Count.LocusRelation X L C' (-1) f t` with `Z = C_t` (`¬ IsSquare f` from `NotSquare`, `N`,
  degree, `N² = f`, trace `0` from `FibreMatrix.lineMatrix_lmE`, the locus from
  `cLocus_conj_eq_translate_lmE`). One `C'` serves every `a` off `C_t`.

## Not proved here

* **(M5)** The hypothesis `H` of `locusRelation_of_iso` / `locusRelation_refConfig`: for every
  `a` off `C_t`, `U`, `b`, `Nonempty (Config.Iso (translateConfig a (Config.ofPencil …))
  (twistConfig (refConfig P₀ a₀ N₀) (coeffs P₀.m N_a)))`, `N_a` the matrix of `Y₀` at `a` in
  the basis `b`. It needs the chart theorem, G3's sign on both charts (the overlap), the
  evaluation at the origin and the normalisation half of step 6; none is used here.
* Cyclicity of the reference, and `Y₀² = f` for `Config.ofPencil` from `b₀ 1 * b₀ 1 = f • 1`
  (`refConfig_Y₀_sq` takes it as a hypothesis).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj

noncomputable section

namespace AbelianPetri.Spectral.Reconstruct

open SpecLocus

section Generic

variable {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] [HasBinaryBiproducts 𝒞]
  {A : Type*} [CommRing A] [Linear A 𝒞]

/-- `N ⊗ 1 - 1 ⊗ Y` on `G ⊞ G`: the `i`-th component of the image of `(v₀, v₁)` is
`∑ⱼ N i j vⱼ - Y vᵢ`. -/
def twMat (N : Matrix (Fin 2) (Fin 2) A) {G : 𝒞} (Y : G ⟶ G) : G ⊞ G ⟶ G ⊞ G :=
  Biprod.ofComponents (N 0 0 • 𝟙 G - Y) (N 1 0 • 𝟙 G) (N 0 1 • 𝟙 G) (N 1 1 • 𝟙 G - Y)

theorem twMat_naturality (N : Matrix (Fin 2) (Fin 2) A) {G G' : 𝒞} {Y : G ⟶ G} {Y' : G' ⟶ G'}
    (e : G ⟶ G') (he : Y ≫ e = e ≫ Y') :
    twMat N Y ≫ biprod.map e e = biprod.map e e ≫ twMat N Y' := by
  apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
    simp [twMat, Biprod.ofComponents, Preadditive.sub_comp, Preadditive.comp_sub, he]

theorem twMat_smul (u : A) (N : Matrix (Fin 2) (Fin 2) A) {G : 𝒞} (Y : G ⟶ G) :
    twMat (u • N) (u • Y) = u • twMat N Y := by
  apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
    simp [twMat, Biprod.ofComponents, Preadditive.sub_comp, smul_sub, mul_smul]

/-- `Y ⊞ Y` commutes with `twMat N Y`. -/
theorem twMat_comm (N : Matrix (Fin 2) (Fin 2) A) {G : 𝒞} (Y : G ⟶ G) :
    twMat N Y ≫ biprod.map Y Y = biprod.map Y Y ≫ twMat N Y :=
  twMat_naturality N Y rfl

variable {𝒟 : Type*} [Category 𝒟] [Preadditive 𝒟] [HasBinaryBiproducts 𝒟]
  {B : Type*} [CommRing B] [Linear B 𝒟]

theorem map_twMat (F : 𝒞 ⥤ 𝒟) [F.Additive] (χ : A →+* B)
    (hF : ∀ (a : A) {M N : 𝒞} (u : M ⟶ N), F.map (a • u) = χ a • F.map u)
    (N : Matrix (Fin 2) (Fin 2) A) {G : 𝒞} (Y : G ⟶ G) :
    F.map (twMat N Y) ≫ F.biprodComparison G G =
      F.biprodComparison G G ≫ twMat (N.map χ) (F.map Y) := by
  simp only [twMat]
  apply biprod.hom_ext
  · rw [Category.assoc, Functor.biprodComparison_fst, ← F.map_comp, Biprod.ofComponents_fst,
      Category.assoc, Biprod.ofComponents_fst, Preadditive.comp_add,
      Functor.biprodComparison_fst_assoc, Functor.biprodComparison_snd_assoc]
    simp only [F.map_add, F.map_comp, F.map_sub, hF, F.map_id, Matrix.map_apply]
  · rw [Category.assoc, Functor.biprodComparison_snd, ← F.map_comp, Biprod.ofComponents_snd,
      Category.assoc, Biprod.ofComponents_snd, Preadditive.comp_add,
      Functor.biprodComparison_fst_assoc, Functor.biprodComparison_snd_assoc]
    simp only [F.map_add, F.map_comp, F.map_sub, hF, F.map_id, Matrix.map_apply]

/-- The endomorphism induced by `Y ⊞ Y` on the cokernel of `twMat N Y`. -/
def twEnd (N : Matrix (Fin 2) (Fin 2) A) {G : 𝒞} (Y : G ⟶ G) [HasCokernel (twMat N Y)] :
    cokernel (twMat N Y) ⟶ cokernel (twMat N Y) :=
  cokernel.map _ _ (biprod.map Y Y) (biprod.map Y Y) (twMat_comm N Y)

@[reassoc]
theorem π_twEnd (N : Matrix (Fin 2) (Fin 2) A) {G : 𝒞} (Y : G ⟶ G) [HasCokernel (twMat N Y)] :
    cokernel.π (twMat N Y) ≫ twEnd N Y = biprod.map Y Y ≫ cokernel.π (twMat N Y) :=
  cokernel.π_desc _ _ _

/-- Multiplication by a unit of `A`, as an isomorphism. -/
@[simps]
def unitSmulIso (u v : A) (h : u * v = 1) (M : 𝒞) : M ≅ M where
  hom := u • 𝟙 M
  inv := v • 𝟙 M
  hom_inv_id := by rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul,
    h, one_smul]
  inv_hom_id := by rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul, mul_comm,
    h, one_smul]

omit [HasBinaryBiproducts 𝒞] in
@[reassoc]
theorem map_π_preservesCokernel_iso {D : Type*} [Category D] [Preadditive D] (F : 𝒞 ⥤ D)
    [F.PreservesZeroMorphisms] {M N : 𝒞} (f : M ⟶ N) [HasCokernel f] [HasCokernel (F.map f)]
    [PreservesColimit (parallelPair f 0) F] :
    F.map (cokernel.π f) ≫ (PreservesCokernel.iso F f).hom = cokernel.π (F.map f) := by
  rw [← Iso.eq_comp_inv, PreservesCokernel.iso_inv, π_comp_cokernelComparison]

omit [HasBinaryBiproducts 𝒞] in
@[reassoc]
theorem π_preservesCokernel_iso_inv {D : Type*} [Category D] [Preadditive D] (F : 𝒞 ⥤ D)
    [F.PreservesZeroMorphisms] {M N : 𝒞} (f : M ⟶ N) [HasCokernel f] [HasCokernel (F.map f)]
    [PreservesColimit (parallelPair f 0) F] :
    cokernel.π (F.map f) ≫ (PreservesCokernel.iso F f).inv = F.map (cokernel.π f) := by
  rw [PreservesCokernel.iso_inv, π_comp_cokernelComparison]

theorem biprod_map_smul (u : A) {M M' N N' : 𝒞} (f : M ⟶ N) (g : M' ⟶ N') :
    biprod.map (u • f) (u • g) = u • biprod.map f g := by
  apply biprod.hom_ext <;> simp

@[reassoc]
theorem map_biprod_map_mapBiprod {D : Type*} [Category D] [Preadditive D] [HasBinaryBiproducts D]
    (F : 𝒞 ⥤ D) [F.PreservesZeroMorphisms] [PreservesBinaryBiproducts F] {M N : 𝒞}
    (f : M ⟶ M) (g : N ⟶ N) :
    F.map (biprod.map f g) ≫ (F.mapBiprod M N).hom =
      (F.mapBiprod M N).hom ≫ biprod.map (F.map f) (F.map g) := by
  apply biprod.hom_ext
  · rw [Category.assoc, Functor.mapBiprod_hom, biprod.lift_fst, ← F.map_comp, biprod.map_fst,
      Category.assoc, biprod.map_fst, biprod.lift_fst_assoc, F.map_comp]
  · rw [Category.assoc, Functor.mapBiprod_hom, biprod.lift_snd, ← F.map_comp, biprod.map_snd,
      Category.assoc, biprod.map_snd, biprod.lift_snd_assoc, F.map_comp]

omit [Linear A 𝒞] in
@[reassoc]
theorem biprod_map_comp_map {M M' N N' P P' : 𝒞} (f : M ⟶ N) (g : M' ⟶ N') (f' : N ⟶ P)
    (g' : N' ⟶ P') : biprod.map f g ≫ biprod.map f' g' = biprod.map (f ≫ f') (g ≫ g') := by
  apply biprod.hom_ext <;> simp

omit [HasBinaryBiproducts 𝒞] in
theorem smul_id_comm (u : A) {M : 𝒞} (Y : M ⟶ M) : (u • 𝟙 M) ≫ Y = Y ≫ (u • 𝟙 M) := by
  rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

/-- The square of the induced endomorphism: `Y² = f` gives `(twEnd N Y)² = f`. -/
theorem twEnd_sq (N : Matrix (Fin 2) (Fin 2) A) {G : 𝒞} (Y : G ⟶ G) [HasCokernel (twMat N Y)]
    (f : A) (h : Y ≫ Y = f • 𝟙 G) : twEnd N Y ≫ twEnd N Y = f • 𝟙 _ := by
  refine coequalizer.hom_ext ?_
  change cokernel.π _ ≫ _ = cokernel.π _ ≫ _
  rw [π_twEnd_assoc, π_twEnd, ← Category.assoc, biprod_map_comp_map, h, biprod_map_smul,
    show biprod.map (𝟙 G) (𝟙 G) = 𝟙 _ by apply biprod.hom_ext <;> simp, Linear.smul_comp,
    Category.id_comp, Linear.comp_smul, Category.comp_id]

end Generic

/-! ### The twist of a configuration -/

section TwistConfig

open SpecLocus PencilFamily PencilChart PencilEnd LaurentPolynomial

attribute [local instance] AlgebraicGeometry.modulesLinear famLinear famGmLinear
attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryCoproducts

variable {X : Over (Spec (.of ℂ))}

theorem pullback_chart_one_smul (a : Polynomial ℂ) {M N : (fam X).Modules} (u : M ⟶ N) :
    (Scheme.Modules.pullback (chart X (T 1))).map (a • u) =
      chartZero ℂ a • (Scheme.Modules.pullback (chart X (T 1))).map u :=
  PencilEndFibre.pullback_map_smul (famA X) (famGmA X) _ _ (by rw [chart_famA, gmTo_T_one]) a u

theorem pullback_chart_neg_one_smul (a : Polynomial ℂ) {M N : (fam X).Modules} (u : M ⟶ N) :
    (Scheme.Modules.pullback (chart X (T (-1)))).map (a • u) =
      chartInf ℂ a • (Scheme.Modules.pullback (chart X (T (-1)))).map u :=
  PencilEndFibre.pullback_map_smul (famA X) (famGmA X) _ _ (by rw [chart_famA, gmTo_T_neg_one])
    a u

theorem mat_map_chartZero (m : ℕ) (c : Fin (dim m) → ℂ) :
    (mat m c).map (chartZero ℂ) = matGm m c := by
  ext1 i j
  rw [Matrix.map_apply, chartZero_mat, one_mul]

theorem matInf_map_chartInf (m : ℕ) (c : Fin (dim m) → ℂ) :
    (matInf m c).map (chartInf ℂ) = (T (-(m : ℤ)) : LaurentPolynomial ℂ) • matGm m c := by
  ext1 i j
  rw [Matrix.map_apply, chartInf_matInf, Matrix.smul_apply, smul_eq_mul]

variable (C : Config X) (c : Fin (dim C.m) → ℂ)

/-- The chart `l` of the twist: `G₀ ⊞ G₀` modulo `N ⊗ 1 - 1 ⊗ Y₀`, `N = mat C.m c`. -/
abbrev tw₀ : C.G₀ ⊞ C.G₀ ⟶ C.G₀ ⊞ C.G₀ := twMat (mat C.m c) C.Y₀

/-- The chart `l'` of the twist, with the matrix on the chart at infinity. -/
abbrev tw₁ : C.G₁ ⊞ C.G₁ ⟶ C.G₁ ⊞ C.G₁ := twMat (matInf C.m c) C.Y₁

/-- `glue ⊞ glue`, through the pull-backs of the biproducts. -/
def glue2 : (Scheme.Modules.pullback (chart X (T 1))).obj (C.G₀ ⊞ C.G₀) ≅
    (Scheme.Modules.pullback (chart X (T (-1)))).obj (C.G₁ ⊞ C.G₁) :=
  (Scheme.Modules.pullback (chart X (T 1))).mapBiprod C.G₀ C.G₀ ≪≫
    biprod.mapIso C.glue C.glue ≪≫
      ((Scheme.Modules.pullback (chart X (T (-1)))).mapBiprod C.G₁ C.G₁).symm

theorem glue_hom_Y₁ : C.glue.hom ≫ (Scheme.Modules.pullback (chart X (T (-1)))).map C.Y₁ =
    ((T (-(C.m : ℤ)) : LaurentPolynomial ℂ) •
      (Scheme.Modules.pullback (chart X (T 1))).map C.Y₀) ≫ C.glue.hom := by
  rw [← C.rel, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem T_mul_T_neg (m : ℕ) :
    (T (m : ℤ) : LaurentPolynomial ℂ) * T (-(m : ℤ)) = 1 := by
  rw [← T_add, add_neg_cancel, T_zero]

theorem tw₀_glue2 : (Scheme.Modules.pullback (chart X (T 1))).map (tw₀ C c) ≫ (glue2 C).hom =
    ((T (C.m : ℤ) : LaurentPolynomial ℂ) • (glue2 C).hom) ≫
      (Scheme.Modules.pullback (chart X (T (-1)))).map (tw₁ C c) := by
  have h1 := map_twMat (Scheme.Modules.pullback (chart X (T 1))) (chartZero ℂ)
    (fun a _ _ u => pullback_chart_one_smul a u) (mat C.m c) C.Y₀
  have h2 := map_twMat (Scheme.Modules.pullback (chart X (T (-1)))) (chartInf ℂ)
    (fun a _ _ u => pullback_chart_neg_one_smul a u) (matInf C.m c) C.Y₁
  rw [mat_map_chartZero] at h1
  rw [matInf_map_chartInf] at h2
  have hn := twMat_naturality ((T (-(C.m : ℤ)) : LaurentPolynomial ℂ) • matGm C.m c)
    C.glue.hom (glue_hom_Y₁ C).symm
  rw [twMat_smul] at hn
  have e1 : (Scheme.Modules.pullback (chart X (T 1))).biprodComparison C.G₀ C.G₀ =
      ((Scheme.Modules.pullback (chart X (T 1))).mapBiprod C.G₀ C.G₀).hom := rfl
  have e2 : (Scheme.Modules.pullback (chart X (T (-1)))).biprodComparison C.G₁ C.G₁ =
      ((Scheme.Modules.pullback (chart X (T (-1)))).mapBiprod C.G₁ C.G₁).hom := rfl
  rw [e1] at h1
  rw [e2, ← Iso.eq_comp_inv, Category.assoc] at h2
  simp only [glue2, Iso.trans_hom, Iso.symm_hom, biprod.mapIso_hom]
  rw [h2, reassoc_of% h1]
  simp only [Linear.smul_comp, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← reassoc_of% hn]
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, T_mul_T_neg, one_smul]

/-- `T^m · (glue ⊞ glue)`, the comparison on the sources of the two presentations. -/
def glue2T : (Scheme.Modules.pullback (chart X (T 1))).obj (C.G₀ ⊞ C.G₀) ≅
    (Scheme.Modules.pullback (chart X (T (-1)))).obj (C.G₁ ⊞ C.G₁) :=
  glue2 C ≪≫ unitSmulIso (T (C.m : ℤ) : LaurentPolynomial ℂ) (T (-(C.m : ℤ))) (T_mul_T_neg C.m) _

theorem glue2T_hom : (glue2T C).hom = (T (C.m : ℤ) : LaurentPolynomial ℂ) • (glue2 C).hom := by
  rw [glue2T, Iso.trans_hom, unitSmulIso_hom, Linear.comp_smul, Category.comp_id]

/-- **The gluing of the twist**: the cokernels of `N ⊗ 1 - 1 ⊗ Y` on the two charts agree over
`X × 𝔾_m`, through `glue ⊞ glue` (pull-back preserves cokernels; on the overlap the two
presentations differ by the unit `T^{-m}`). -/
def twGlue : (Scheme.Modules.pullback (chart X (T 1))).obj (cokernel (tw₀ C c)) ≅
    (Scheme.Modules.pullback (chart X (T (-1)))).obj (cokernel (tw₁ C c)) :=
  PreservesCokernel.iso (Scheme.Modules.pullback (chart X (T 1))) (tw₀ C c) ≪≫
    cokernel.mapIso _ _ (glue2T C) (glue2 C) (by rw [tw₀_glue2, glue2T_hom]) ≪≫
      (PreservesCokernel.iso (Scheme.Modules.pullback (chart X (T (-1)))) (tw₁ C c)).symm

@[reassoc]
theorem map_π_twGlue_hom :
    (Scheme.Modules.pullback (chart X (T 1))).map (cokernel.π (tw₀ C c)) ≫ (twGlue C c).hom =
      (glue2 C).hom ≫ (Scheme.Modules.pullback (chart X (T (-1)))).map (cokernel.π (tw₁ C c)) := by
  rw [twGlue, Iso.trans_hom, Iso.trans_hom, map_π_preservesCokernel_iso_assoc, Iso.symm_hom,
    cokernel.mapIso_hom]
  erw [cokernel.π_desc_assoc]
  rw [Category.assoc, π_preservesCokernel_iso_inv]

theorem glue2_hom_Y : (Scheme.Modules.pullback (chart X (T 1))).map (biprod.map C.Y₀ C.Y₀) ≫
      (glue2 C).hom =
    (T (C.m : ℤ) : LaurentPolynomial ℂ) • ((glue2 C).hom ≫
      (Scheme.Modules.pullback (chart X (T (-1)))).map (biprod.map C.Y₁ C.Y₁)) := by
  have hY : (Scheme.Modules.pullback (chart X (T 1))).map C.Y₀ ≫ C.glue.hom =
      (T (C.m : ℤ) : LaurentPolynomial ℂ) •
        (C.glue.hom ≫ (Scheme.Modules.pullback (chart X (T (-1)))).map C.Y₁) := by
    rw [glue_hom_Y₁, Linear.smul_comp, smul_smul, T_mul_T_neg, one_smul]
  have h1 := map_biprod_map_mapBiprod (Scheme.Modules.pullback (chart X (T 1))) C.Y₀ C.Y₀
  have h2 := map_biprod_map_mapBiprod (Scheme.Modules.pullback (chart X (T (-1)))) C.Y₁ C.Y₁
  rw [← Iso.eq_comp_inv, Category.assoc] at h2
  simp only [glue2, Iso.trans_hom, Iso.symm_hom, biprod.mapIso_hom]
  rw [h2, reassoc_of% h1]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [biprod_map_comp_map_assoc, biprod_map_comp_map_assoc, hY, biprod_map_smul,
    Linear.smul_comp, Linear.comp_smul]

theorem twGlue_hom_twEnd :
    (twGlue C c).hom ≫ (Scheme.Modules.pullback (chart X (T (-1)))).map
        (twEnd (matInf C.m c) C.Y₁) =
      ((T (-(C.m : ℤ)) : LaurentPolynomial ℂ) •
        (Scheme.Modules.pullback (chart X (T 1))).map (twEnd (mat C.m c) C.Y₀)) ≫
          (twGlue C c).hom := by
  rw [← cancel_epi ((Scheme.Modules.pullback (chart X (T 1))).map (cokernel.π (tw₀ C c))),
    map_π_twGlue_hom_assoc, ← Functor.map_comp, π_twEnd, Functor.map_comp,
    Linear.smul_comp, Linear.comp_smul, ← Functor.map_comp_assoc, π_twEnd, Functor.map_comp,
    Category.assoc, map_π_twGlue_hom, reassoc_of% (glue2_hom_Y C), Linear.smul_comp, smul_smul,
    mul_comm, T_mul_T_neg, one_smul, Category.assoc]

/-- **(M3) The `N`-twist of a configuration**, `N = mat C.m c` on the chart `l` (the coefficients
`c` read as in `SpecLocus`): on each chart the cokernel of `N ⊗ 1 - 1 ⊗ Y` on `G ⊞ G` (on the
chart `l'` with `matInf`), with the endomorphism induced by `Y ⊞ Y`, glued by `twGlue`; the
order `m` is that of `C`. -/
def twistConfig : Config X where
  G₀ := cokernel (tw₀ C c)
  G₁ := cokernel (tw₁ C c)
  Y₀ := twEnd (mat C.m c) C.Y₀
  Y₁ := twEnd (matInf C.m c) C.Y₁
  glue := twGlue C c
  m := C.m
  rel := by rw [← Category.assoc, twGlue_hom_twEnd, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]
  qc₀ := by
    have := C.qc₀
    have := Stacks.AlgebraicGeometry.RelativeMayerVietoris.isQuasicoherent_biprod C.G₀ C.G₀
      C.qc₀ C.qc₀
    infer_instance
  qc₁ := by
    have := C.qc₁
    have := Stacks.AlgebraicGeometry.RelativeMayerVietoris.isQuasicoherent_biprod C.G₁ C.G₁
      C.qc₁ C.qc₁
    infer_instance
  ft₀ := by
    have := C.ft₀
    exact Scheme.Modules.isFiniteType_cokernel _ (finiteType_biprod C.G₀ C.G₀)

end TwistConfig

/-! ### Sections of the twist over an affine line -/

section GammaTw

open FibreLine

attribute [local instance] specInst

theorem app_top_comp {Y : Scheme.{0}} {M N K : Y.Modules} (φ : M ⟶ N) (ψ : N ⟶ K)
    (x : Γ(M, ⊤)) : (φ ≫ ψ).app ⊤ x = ψ.app ⊤ (φ.app ⊤ x) := by
  rw [Scheme.Modules.Hom.comp_app]
  rfl

theorem app_top_add {Y : Scheme.{0}} {M N : Y.Modules} (φ ψ : M ⟶ N) (x : Γ(M, ⊤)) :
    (φ + ψ).app ⊤ x = φ.app ⊤ x + ψ.app ⊤ x := by
  rw [Scheme.Modules.Hom.add_app]
  rfl

theorem app_top_sub {Y : Scheme.{0}} {M N : Y.Modules} (φ ψ : M ⟶ N) (x : Γ(M, ⊤)) :
    (φ - ψ).app ⊤ x = φ.app ⊤ x - ψ.app ⊤ x := by
  rw [Scheme.Modules.Hom.sub_app]
  rfl

theorem app_top_id {Y : Scheme.{0}} (M : Y.Modules) (x : Γ(M, ⊤)) :
    Scheme.Modules.Hom.app (𝟙 M) ⊤ x = x := by
  rw [Scheme.Modules.Hom.id_app]
  rfl

theorem app_top_zero {Y : Scheme.{0}} (M N : Y.Modules) (x : Γ(M, ⊤)) :
    (0 : M ⟶ N).app ⊤ x = 0 := by
  rw [Scheme.Modules.Hom.zero_app]
  rfl

variable {P : Scheme.{0}} {A S : Type} [CommRing A] [CommRing S] [Linear A P.Modules]
  (F : P.Modules ⥤ (Spec (.of S)).Modules) [F.Additive]

/-- Pairs of sections, as sections of the image of `G ⊞ G`. -/
def pairSec (G : P.Modules) : (Fin 2 → Γ(F.obj G, ⊤)) →ₗ[S] Γ(F.obj (G ⊞ G), ⊤) :=
  (gammaMap (F.map biprod.inl)).comp (LinearMap.proj 0) +
    (gammaMap (F.map biprod.inr)).comp (LinearMap.proj 1)

omit [F.Additive] in
theorem pairSec_apply (G : P.Modules) (v : Fin 2 → Γ(F.obj G, ⊤)) :
    pairSec F G v = (F.map biprod.inl).app ⊤ (v 0) + (F.map biprod.inr).app ⊤ (v 1) := rfl

/-- The inverse of `pairSec`. -/
def pairUnsec (G : P.Modules) : Γ(F.obj (G ⊞ G), ⊤) →ₗ[S] (Fin 2 → Γ(F.obj G, ⊤)) :=
  LinearMap.pi (Fin.cons (gammaMap (F.map biprod.fst)) (fun _ => gammaMap (F.map biprod.snd)))

omit [F.Additive] in
theorem map_app_top_comp {M N K : P.Modules} (φ : M ⟶ N) (ψ : N ⟶ K)
    (x : Γ(F.obj M, ⊤)) : (F.map (φ ≫ ψ)).app ⊤ x = (F.map ψ).app ⊤ ((F.map φ).app ⊤ x) := by
  rw [F.map_comp, app_top_comp]

/-- `pairSec` is an isomorphism. -/
def pairSecEquiv (G : P.Modules) : (Fin 2 → Γ(F.obj G, ⊤)) ≃ₗ[S] Γ(F.obj (G ⊞ G), ⊤) :=
  LinearEquiv.ofLinearMap (pairSec F G) (pairUnsec F G)
    (by
      ext1 x
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq, pairSec_apply,
        pairUnsec, LinearMap.pi_apply, Fin.cons_zero, Fin.cons_one, gammaMap_apply]
      rw [← map_app_top_comp F, ← map_app_top_comp F, ← app_top_add, ← F.map_add, biprod.total,
        F.map_id, app_top_id])
    (by
      refine LinearMap.ext fun v => funext fun i => ?_
      fin_cases i <;>
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq, pairSec_apply,
        pairUnsec, LinearMap.pi_apply, Fin.cons_zero, Fin.cons_one, gammaMap_apply, map_add,
        Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
      rw [← map_app_top_comp F, ← map_app_top_comp F] <;>
      simp)

variable (χ : A →+* S)
  (hF : ∀ (a : A) {M N : P.Modules} (u : M ⟶ N) (y : Γ(F.obj M, ⊤)),
    (F.map (a • u)).app ⊤ y = χ a • (F.map u).app ⊤ y)

include hF in
theorem app_twMat_pairSec (N : Matrix (Fin 2) (Fin 2) A) {G : P.Modules} (Y : G ⟶ G)
    (v : Fin 2 → Γ(F.obj G, ⊤)) :
    (F.map (twMat N Y)).app ⊤ (pairSec F G v) =
      pairSec F G (twMap (N.map χ) (gammaMap (F.map Y)) v) := by
  have hc : ∀ (a : A) (w : Γ(F.obj G, ⊤)), (F.map (a • 𝟙 G - Y)).app ⊤ w =
      χ a • w - gammaMap (F.map Y) w := fun a w => by
    rw [F.map_sub, app_top_sub, hF, F.map_id, app_top_id, gammaMap_apply]
  have hs : ∀ (a : A) (w : Γ(F.obj G, ⊤)), (F.map (a • 𝟙 G)).app ⊤ w = χ a • w := fun a w => by
    rw [hF, F.map_id, app_top_id]
  rw [pairSec_apply, pairSec_apply, map_add, ← map_app_top_comp, ← map_app_top_comp, twMat,
    Biprod.inl_ofComponents, Biprod.inr_ofComponents, F.map_add, F.map_add, app_top_add,
    app_top_add, map_app_top_comp, map_app_top_comp, map_app_top_comp, map_app_top_comp, hc, hc,
    hs, hs, twMap_apply, twMap_apply]
  simp only [Fin.sum_univ_two, Matrix.map_apply, ← gammaMap_apply, map_add, map_sub, map_smul]
  abel

variable {N : Matrix (Fin 2) (Fin 2) A} {G : P.Modules} (Y : G ⟶ G)
  {N' : Matrix (Fin 2) (Fin 2) S} (hN : N.map χ = N') [(F.obj (G ⊞ G)).IsQuasicoherent]

/-- The cokernel of `N ⊗ 1 - 1 ⊗ Y` on sections, mapped to the sections of the cokernel. -/
def twSecMap : TwQuot N' (gammaMap (F.map Y)) →ₗ[S] Γ(cokernel (F.map (twMat N Y)), ⊤) :=
  Submodule.liftQ _ ((gammaMap (cokernel.π (F.map (twMat N Y)))).comp (pairSec F G)) (by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, ← hN, ← app_twMat_pairSec F χ hF, gammaMap_apply,
      ← app_top_comp, cokernel.condition, app_top_zero])

omit [(F.obj (G ⊞ G)).IsQuasicoherent] in
include hF in
theorem twSecMap_mk (v : Fin 2 → Γ(F.obj G, ⊤)) :
    twSecMap F χ hF Y hN (Submodule.Quotient.mk v) =
      (cokernel.π (F.map (twMat N Y))).app ⊤ (pairSec F G v) := rfl

theorem twSecMap_bijective : Function.Bijective (twSecMap F χ hF Y hN) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    induction x using Submodule.Quotient.induction_on with
    | H v =>
      rw [LinearMap.mem_ker, twSecMap_mk] at hx
      have hS : (ShortComplex.mk (F.map (twMat N Y)) (cokernel.π _)
          (cokernel.condition _)).Exact :=
        ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
      obtain ⟨t, ht⟩ := exists_app_top_eq_of_exact _ hS (pairSec F G v) hx
      obtain ⟨u, rfl⟩ := (pairSecEquiv F G).surjective t
      have hu : pairSec F G (twMap N' (gammaMap (F.map Y)) u) = pairSec F G v := by
        rw [← hN, ← app_twMat_pairSec F χ hF]
        exact ht
      rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
      exact ⟨u, (pairSecEquiv F G).injective hu⟩
  · intro z
    obtain ⟨w, rfl⟩ := surjective_app_top_of_epi (cokernel.π (F.map (twMat N Y))) z
    obtain ⟨v, rfl⟩ := (pairSecEquiv F G).surjective w
    exact ⟨Submodule.Quotient.mk v, rfl⟩

variable [PreservesColimit (parallelPair (twMat N Y) 0) F]

/-- **Sections of the twist**: the cokernel of `N ⊗ 1 - 1 ⊗ Y` on pairs of sections is the
module of sections of the image under `F` of the cokernel of `twMat N Y`. -/
def twSecEquiv : TwQuot N' (gammaMap (F.map Y)) ≃ₗ[S] Γ(F.obj (cokernel (twMat N Y)), ⊤) :=
  (LinearEquiv.ofBijective _ (twSecMap_bijective F χ hF Y hN)).trans
    (gammaEquiv (PreservesCokernel.iso F (twMat N Y)).symm)

theorem twSecEquiv_mk (v : Fin 2 → Γ(F.obj G, ⊤)) :
    twSecEquiv F χ hF Y hN (Submodule.Quotient.mk v) =
      (F.map (cokernel.π (twMat N Y))).app ⊤ (pairSec F G v) := by
  change (PreservesCokernel.iso F (twMat N Y)).inv.app ⊤
    ((cokernel.π (F.map (twMat N Y))).app ⊤ (pairSec F G v)) = _
  rw [← app_top_comp, π_preservesCokernel_iso_inv]

end GammaTw

section ResCompat

open FibreLine

variable {P : Scheme.{0}} {R R' : Type} [CommRing R] [CommRing R']
  (F₀ : P.Modules ⥤ (Spec (.of R)).Modules) [F₀.Additive]
  (h₀ h₁ : Spec (.of R') ⟶ Spec (.of R))

omit [F₀.Additive] in
theorem pairSec_unitTop {G K : P.Modules} (q : G ⊞ G ⟶ K) (v : Fin 2 → Γ(F₀.obj G, ⊤)) :
    ((F₀ ⋙ Scheme.Modules.pullback h₀).map q).app ⊤
        (pairSec (F₀ ⋙ Scheme.Modules.pullback h₀) G (fun i => unitTop h₀ _ (v i))) =
      unitTop h₀ _ ((F₀.map q).app ⊤ (pairSec F₀ G v)) := by
  rw [pairSec_apply, pairSec_apply]
  simp only [map_add]
  rw [unitTop_naturality, unitTop_naturality, unitTop_naturality, unitTop_naturality]
  rfl

omit [F₀.Additive] in
theorem pairSec_glue {G₀ G₁ K₀ K₁ : P.Modules} (q₀ : G₀ ⊞ G₀ ⟶ K₀) (q₁ : G₁ ⊞ G₁ ⟶ K₁)
    (Φ : (Scheme.Modules.pullback h₁).obj (F₀.obj G₁) ⟶
      (Scheme.Modules.pullback h₀).obj (F₀.obj G₀))
    (Ψ : (Scheme.Modules.pullback h₁).obj (F₀.obj K₁) ⟶
      (Scheme.Modules.pullback h₀).obj (F₀.obj K₀))
    (hl : Φ ≫ (Scheme.Modules.pullback h₀).map (F₀.map (biprod.inl ≫ q₀)) =
      (Scheme.Modules.pullback h₁).map (F₀.map (biprod.inl ≫ q₁)) ≫ Ψ)
    (hr : Φ ≫ (Scheme.Modules.pullback h₀).map (F₀.map (biprod.inr ≫ q₀)) =
      (Scheme.Modules.pullback h₁).map (F₀.map (biprod.inr ≫ q₁)) ≫ Ψ)
    (v : Fin 2 → Γ(F₀.obj G₁, ⊤)) :
    ((F₀ ⋙ Scheme.Modules.pullback h₀).map q₀).app ⊤
        (pairSec (F₀ ⋙ Scheme.Modules.pullback h₀) G₀ (fun i => Φ.app ⊤ (unitTop h₁ _ (v i)))) =
      Ψ.app ⊤ (unitTop h₁ _ ((F₀.map q₁).app ⊤ (pairSec F₀ G₁ v))) := by
  have L : ∀ (e : G₀ ⟶ G₀ ⊞ G₀) w, ((F₀ ⋙ Scheme.Modules.pullback h₀).map q₀).app ⊤
      (((F₀ ⋙ Scheme.Modules.pullback h₀).map e).app ⊤ w) =
        ((Scheme.Modules.pullback h₀).map (F₀.map (e ≫ q₀))).app ⊤ w := fun e w => by
    rw [← app_top_comp, ← Functor.map_comp]
    rfl
  have R : ∀ (e : G₁ ⟶ G₁ ⊞ G₁) w, unitTop h₁ _ ((F₀.map q₁).app ⊤ ((F₀.map e).app ⊤ w)) =
      ((Scheme.Modules.pullback h₁).map (F₀.map (e ≫ q₁))).app ⊤ (unitTop h₁ _ w) :=
    fun e w => by rw [← app_top_comp, ← F₀.map_comp, unitTop_naturality]
  have el : ∀ w, ((Scheme.Modules.pullback h₀).map (F₀.map (biprod.inl ≫ q₀))).app ⊤
      (Φ.app ⊤ w) = Ψ.app ⊤ (((Scheme.Modules.pullback h₁).map
        (F₀.map (biprod.inl ≫ q₁))).app ⊤ w) := fun w => by
    rw [← app_top_comp, hl, app_top_comp]
  have er : ∀ w, ((Scheme.Modules.pullback h₀).map (F₀.map (biprod.inr ≫ q₀))).app ⊤
      (Φ.app ⊤ w) = Ψ.app ⊤ (((Scheme.Modules.pullback h₁).map
        (F₀.map (biprod.inr ≫ q₁))).app ⊤ w) := fun w => by
    rw [← app_top_comp, hr, app_top_comp]
  rw [pairSec_apply, pairSec_apply]
  simp only [map_add]
  rw [L, L, R, R, el, er]

end ResCompat

/-! ### (M3) The twist on a line -/

section TwistLine

open PencilFamily PencilChart PencilEnd FibreLine LaurentPolynomial

attribute [local instance] specInst polyInst polyTower laurentInst laurentTower
attribute [local instance] AlgebraicGeometry.modulesLinear famLinear famGmLinear
attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryCoproducts

variable {X : Over (Spec (.of ℂ))}

/-- `Line.glue` is natural in maps of the two charts compatible with the gluings. -/
theorem line_glue_naturality {S : Type} [CommRing S] (L : Line X S) {C C' : Config X}
    (u₀ : C.G₀ ⟶ C'.G₀) (u₁ : C.G₁ ⟶ C'.G₁)
    (hu : C.glue.inv ≫ (Scheme.Modules.pullback (chart X (T 1))).map u₀ =
      (Scheme.Modules.pullback (chart X (T (-1)))).map u₁ ≫ C'.glue.inv) :
    (L.glue C).hom ≫ (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (chartZero S)))).map
        ((Scheme.Modules.pullback L.l).map u₀) =
      (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (chartInf S)))).map
          ((Scheme.Modules.pullback L.l).map u₁) ≫ (L.glue C').hom := by
  simp only [Line.glue, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  rw [squareIso_inv_naturality, ← Functor.map_comp_assoc, hu, Functor.map_comp_assoc,
    reassoc_of% (squareIso_hom_naturality L.inf u₁)]

theorem map_inl_mapBiprod_hom {Y Z : Scheme.{0}} (g : Y ⟶ Z) (M : Z.Modules) :
    (Scheme.Modules.pullback g).map (biprod.inl : M ⟶ M ⊞ M) ≫
      ((Scheme.Modules.pullback g).mapBiprod M M).hom = biprod.inl := by
  rw [← Iso.eq_comp_inv, Functor.mapBiprod_inv, biprod.inl_desc]

theorem map_inr_mapBiprod_hom {Y Z : Scheme.{0}} (g : Y ⟶ Z) (M : Z.Modules) :
    (Scheme.Modules.pullback g).map (biprod.inr : M ⟶ M ⊞ M) ≫
      ((Scheme.Modules.pullback g).mapBiprod M M).hom = biprod.inr := by
  rw [← Iso.eq_comp_inv, Functor.mapBiprod_inv, biprod.inr_desc]

variable (C : Config X) (c : Fin (dim C.m) → ℂ)

theorem glue_inv_inl_π :
    C.glue.inv ≫ (Scheme.Modules.pullback (chart X (T 1))).map
        (biprod.inl ≫ cokernel.π (tw₀ C c)) =
      (Scheme.Modules.pullback (chart X (T (-1)))).map (biprod.inl ≫ cokernel.π (tw₁ C c)) ≫
        (twGlue C c).inv := by
  rw [Iso.eq_comp_inv, Category.assoc, Functor.map_comp, Category.assoc, map_π_twGlue_hom,
    glue2, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom]
  simp only [Category.assoc]
  rw [reassoc_of% (map_inl_mapBiprod_hom _ _), biprod.mapIso_hom, biprod.inl_map_assoc,
    Functor.mapBiprod_inv, biprod.inl_desc_assoc, Iso.inv_hom_id_assoc, Functor.map_comp]

theorem glue_inv_inr_π :
    C.glue.inv ≫ (Scheme.Modules.pullback (chart X (T 1))).map
        (biprod.inr ≫ cokernel.π (tw₀ C c)) =
      (Scheme.Modules.pullback (chart X (T (-1)))).map (biprod.inr ≫ cokernel.π (tw₁ C c)) ≫
        (twGlue C c).inv := by
  rw [Iso.eq_comp_inv, Category.assoc, Functor.map_comp, Category.assoc, map_π_twGlue_hom,
    glue2, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom]
  simp only [Category.assoc]
  rw [reassoc_of% (map_inr_mapBiprod_hom _ _), biprod.mapIso_hom, biprod.inr_map_assoc,
    Functor.mapBiprod_inv, biprod.inr_desc_assoc, Iso.inv_hom_id_assoc, Functor.map_comp]

variable (z : unitOver ⟶ X)

theorem lineAtPt_l_famA : (lineAtPt z).l ≫ famA X =
    Spec.map (CommRingCat.ofHom (RingHom.id (Polynomial ℂ))) := by
  rw [CommRingCat.ofHom_id, Spec.map_id]
  exact lineAt_famA z.left (Over.w z)

theorem lineAtPt_smul (a : Polynomial ℂ) {M N : (fam X).Modules} (u : M ⟶ N)
    (y : Γ((Scheme.Modules.pullback (lineAtPt z).l).obj M, ⊤)) :
    ((Scheme.Modules.pullback (lineAtPt z).l).map (a • u)).app ⊤ y =
      RingHom.id _ a • ((Scheme.Modules.pullback (lineAtPt z).l).map u).app ⊤ y :=
  FibreMatrix.pullback_smul_app_top (famA X) (lineAtPt z).l (RingHom.id _) (lineAtPt_l_famA z) a
    u y

theorem lineAtPt_zero_smul (a : Polynomial ℂ) {M N : (fam X).Modules} (u : M ⟶ N)
    (y : Γ(((Scheme.Modules.pullback (lineAtPt z).l) ⋙
      Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (chartZero ℂ)))).obj M, ⊤)) :
    (((Scheme.Modules.pullback (lineAtPt z).l) ⋙
        Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (chartZero ℂ)))).map (a • u)).app ⊤ y =
      chartZero ℂ a • (((Scheme.Modules.pullback (lineAtPt z).l) ⋙
        Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (chartZero ℂ)))).map u).app ⊤ y := by
  let := Scheme.Modules.linearOverBase (𝟙 aff1)
  rw [Functor.comp_map, PencilEndFibre.pullback_map_smul (famA X) (𝟙 aff1) (lineAtPt z).l
    (RingHom.id _) (by rw [lineAtPt_l_famA, Category.id_comp]) a u]
  exact FibreMatrix.pullback_smul_app_top (𝟙 aff1) _ (chartZero ℂ) (Category.comp_id _) _ _ y

theorem mat_map_id (m : ℕ) (c : Fin (dim m) → ℂ) :
    (mat m c).map (RingHom.id (Polynomial ℂ)) = mat m c := by
  ext1 i j
  rfl

theorem matInf_map_id (m : ℕ) (c : Fin (dim m) → ℂ) :
    (matInf m c).map (RingHom.id (Polynomial ℂ)) = matInf m c := by
  ext1 i j
  rfl

instance qc_pullback_biprod {Y Z : Scheme.{0}} (g : Y ⟶ Z) (M : Z.Modules) [M.IsQuasicoherent] :
    ((Scheme.Modules.pullback g).obj (M ⊞ M)).IsQuasicoherent :=
  have := Stacks.AlgebraicGeometry.RelativeMayerVietoris.isQuasicoherent_biprod M M ‹_› ‹_›
  Stacks.AlgebraicGeometry.AffineBaseChange.isQuasicoherent_pullback g _

/-- **(M3) The twist on a line**: the restriction of `twistConfig C c` to the line through `z`
is the `c`-twisted restriction of `C`. -/
def twistLineEquiv :
    LineEquiv (((lineAtPt z).gluing C).specTwist ((lineAtPt z).specEnd C) c)
      ((lineAtPt z).gluing (twistConfig C c)) :=
  haveI := C.qc₀
  haveI := C.qc₁
  haveI : (((Scheme.Modules.pullback (lineAtPt z).l) ⋙
      Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (chartZero ℂ)))).obj
        (C.G₀ ⊞ C.G₀)).IsQuasicoherent :=
    haveI := Stacks.AlgebraicGeometry.RelativeMayerVietoris.isQuasicoherent_biprod C.G₀ C.G₀
      C.qc₀ C.qc₀
    haveI := Stacks.AlgebraicGeometry.AffineBaseChange.isQuasicoherent_pullback
      (lineAtPt z).l (C.G₀ ⊞ C.G₀)
    Stacks.AlgebraicGeometry.AffineBaseChange.isQuasicoherent_pullback _ _
  { e₀ := (twSecEquiv (Scheme.Modules.pullback (lineAtPt z).l) (RingHom.id _)
      (fun a _ _ u y => lineAtPt_smul z a u y) C.Y₀ (mat_map_id C.m c)).restrictScalars ℂ
    e₁ := (twSecEquiv (Scheme.Modules.pullback (lineAtPt z).l) (RingHom.id _)
      (fun a _ _ u y => lineAtPt_smul z a u y) C.Y₁ (matInf_map_id C.m c)).restrictScalars ℂ
    e₀₁ := twSecEquiv ((Scheme.Modules.pullback (lineAtPt z).l) ⋙
        Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (chartZero ℂ)))) (chartZero ℂ)
      (fun a _ _ u y => lineAtPt_zero_smul z a u y) C.Y₀ (mat_map_chartZero C.m c)
    h₀ := by
      intro x
      induction x using Submodule.Quotient.induction_on with
      | H v =>
        rw [LineGluing.specTwist_res₀_mk]
        erw [twSecEquiv_mk, LinearEquiv.restrictScalars_apply, twSecEquiv_mk]
        exact pairSec_unitTop (Scheme.Modules.pullback (lineAtPt z).l)
          (Spec.map (CommRingCat.ofHom (chartZero ℂ))) _ v
    h₁ := by
      intro x
      induction x using Submodule.Quotient.induction_on with
      | H v =>
        rw [LineGluing.specTwist_res₁_mk]
        refine (twSecEquiv_mk ((Scheme.Modules.pullback (lineAtPt z).l) ⋙
            Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (chartZero ℂ)))) (chartZero ℂ)
          (fun a _ _ u y => lineAtPt_zero_smul z a u y) C.Y₀ (mat_map_chartZero C.m c) _).trans ?_
        refine Eq.trans ?_ (congrArg ((lineAtPt z).gluing (twistConfig C c)).res₁
          (twSecEquiv_mk (Scheme.Modules.pullback (lineAtPt z).l) (RingHom.id _)
            (fun a _ _ u y => lineAtPt_smul z a u y) C.Y₁ (matInf_map_id C.m c) v).symm)
        have hv : piMap ((lineAtPt z).gluing C).res₁ v = fun i =>
            ((lineAtPt z).glue C).hom.app ⊤
              (unitTop (Spec.map (CommRingCat.ofHom (chartInf ℂ))) _ (v i)) :=
          funext fun i => Line.gluing_res₁_apply (lineAtPt z) C (v i)
        rw [hv]
        refine Eq.trans ?_ (Line.gluing_res₁_apply (lineAtPt z) (twistConfig C c) _).symm
        exact pairSec_glue (Scheme.Modules.pullback (lineAtPt z).l)
          (Spec.map (CommRingCat.ofHom (chartZero ℂ))) (Spec.map (CommRingCat.ofHom (chartInf ℂ)))
          (cokernel.π (tw₀ C c)) (cokernel.π (tw₁ C c)) ((lineAtPt z).glue C).hom
          ((lineAtPt z).glue (twistConfig C c)).hom
          (line_glue_naturality (lineAtPt z) (C' := twistConfig C c) _ _ (glue_inv_inl_π C c))
          (line_glue_naturality (lineAtPt z) (C' := twistConfig C c) _ _ (glue_inv_inr_π C c))
          v }

end TwistLine

/-! ### (M1) The reference configuration -/

section Reference

open PencilFamily PencilChart PencilEnd LaurentPolynomial

attribute [local instance] specInst polyInst polyTower laurentInst laurentTower
attribute [local instance] AlgebraicGeometry.modulesLinear famLinear famGmLinear

variable {X : Over (Spec (.of ℂ))}

theorem T_mul_T_neg' (k : ℤ) : (T k : LaurentPolynomial ℂ) * T (-k) = 1 := by
  rw [← T_add, add_neg_cancel, T_zero]

/-- **The twist by `𝒪(k)` folded into the gluing**: the gluing multiplied by `T^k`, the charts,
the endomorphisms and `m` unchanged. -/
def foldConfig (C : Config X) (k : ℤ) : Config X where
  G₀ := C.G₀
  G₁ := C.G₁
  Y₀ := C.Y₀
  Y₁ := C.Y₁
  glue := C.glue ≪≫ unitSmulIso (T k : LaurentPolynomial ℂ) (T (-k)) (T_mul_T_neg' k) _
  m := C.m
  rel := by
    simp only [Iso.trans_hom, Iso.trans_inv, unitSmulIso_hom, unitSmulIso_inv, Category.assoc,
      Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]
    rw [mul_comm, T_mul_T_neg', one_smul, C.rel]
  qc₀ := C.qc₀
  qc₁ := C.qc₁
  ft₀ := C.ft₀

theorem foldConfig_m (C : Config X) (k : ℤ) : (foldConfig C k).m = C.m := rfl

theorem foldConfig_Y₀ (C : Config X) (k : ℤ) : (foldConfig C k).Y₀ = C.Y₀ := rfl

theorem twistConfig_m (C : Config X) (c : Fin (dim C.m) → ℂ) : (twistConfig C c).m = C.m := rfl

/-- `Y₀² = f` passes to the twist. -/
theorem twistConfig_Y₀_sq (C : Config X) (c : Fin (dim C.m) → ℂ) (f : Polynomial ℂ)
    (h : C.Y₀ ≫ C.Y₀ = f • 𝟙 C.G₀) :
    (twistConfig C c).Y₀ ≫ (twistConfig C c).Y₀ = f • 𝟙 _ :=
  twEnd_sq _ _ f h

/-- `Y₀² = f` passes to the translate. -/
theorem translateConfig_Y₀_sq [GrpObj X] (a : unitOver ⟶ X) (C : Config X) (f : Polynomial ℂ)
    (h : C.Y₀ ≫ C.Y₀ = f • 𝟙 C.G₀) :
    (translateConfig a C).Y₀ ≫ (translateConfig a C).Y₀ = f • 𝟙 _ := by
  change (Scheme.Modules.pullback (transPost a).ψ).map C.Y₀ ≫
    (Scheme.Modules.pullback (transPost a).ψ).map C.Y₀ = _
  rw [← Functor.map_comp, h, PencilEndFibre.pullback_map_smul (famA X) (famA X) (transPost a).ψ
    (RingHom.id _) (by rw [CommRingCat.ofHom_id, Spec.map_id, Category.comp_id]; exact
      pullback.lift_snd _ _ _), CategoryTheory.Functor.map_id]
  rfl

/-- **(M1) The reference configuration** `C'^j = ((t_{a_j})^* P)^{-N_j} ⊗ 𝒪(-m)`, the `𝒪(-m)`
folded into the gluing (gluing multiplied by `T^m`, `m` kept). -/
def refConfig [GrpObj X] (P : Config X) (a : unitOver ⟶ X)
    (N : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) : Config X :=
  foldConfig (twistConfig (translateConfig a P) (coeffs P.m (-N))) P.m

theorem refConfig_m [GrpObj X] (P : Config X) (a : unitOver ⟶ X)
    (N : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) : (refConfig P a N).m = P.m := rfl

/-- **(M1)** `Y'² = f` for the reference, from `Y₀² = f` for `P`. -/
theorem refConfig_Y₀_sq [GrpObj X] (P : Config X) (a : unitOver ⟶ X)
    (N : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) (f : Polynomial ℂ)
    (h : P.Y₀ ≫ P.Y₀ = f • 𝟙 P.G₀) :
    (refConfig P a N).Y₀ ≫ (refConfig P a N).Y₀ = f • 𝟙 _ :=
  twistConfig_Y₀_sq _ _ f (translateConfig_Y₀_sq a P f h)

end Reference


/-! ### Assembly: `LocusRelation` -/


open SpecLocus PencilFamily PencilChart PencilEnd FibreLine LaurentPolynomial
open Module Stacks.Zeta FibreMatrix

attribute [local instance] specInst polyInst polyTower laurentInst laurentTower
attribute [local instance] AlgebraicGeometry.modulesLinear famLinear famGmLinear

section Assemble

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

theorem exists_opens_off_curve (t : Γ(L, ⊤))
    [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    [(pushedLineBundle L t D).IsQuasicoherent] (hQ : (pushedLineBundle L t D).IsFiniteType)
    (a : unitOver ⟶ X)
    (ha : KLVanish.pointOf X a ∉ (Stacks.RegularSectionSequence.zeroScheme X.left L t).support) :
    ∃ U : X.left.Opens, Set.range a.left.base ⊆ U ∧
      IsZero ((Scheme.Modules.pullback U.ι).obj (pushedLineBundle L t D)) := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hz : IsZero ((Scheme.Modules.pullback a.left).obj (pushedLineBundle L t D)) := by
    by_contra hz
    rw [not_isZero_pullback_iff_mem_range L t D a.left (Over.w a) (IsLocalRing.closedPoint ℂ),
      range_curveι] at hz
    exact ha hz
  exact exists_opens_isZero_pullback _ hQ a.left hz

/-- **`LocusRelation` from the reconstruction on the lines.** For a Lazarsfeld–Mukai pencil with
normal forms `(1, Y₀)`, `(1, Y₁)`, `Y₀² = f`, order `d` at infinity, and a reference
configuration `C'` of order `d`: if for every point `a` off the curve `C_t`, every open
neighbourhood `U` of `a` off `C_t` and every basis `b` of the fibre `E(a)`, the translate
`t_a^* (Config.ofPencil …)` is, on every line, the `N`-twist of `C'` for `N` the matrix of `Y₀`
on the line through `a` in the basis `b`, then `LocusRelation X L C' (-1) f t`, with
`Z = C_t`. One `C'` serves every `a` off `C_t`. -/
theorem locusRelation_of_lines (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    (h2 : h0 (curveOf X L t) D = 2)
    {r : ℕ} (j : trivialSheaf X.left r ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hq : q ≠ 0) (hφ : ∀ c : ℂ, φ ≠ c • q)
    (hdeg : divDeg D = n) (hg : IsSmoothCurveOfGenus X L t (n + 1))
    [(lmE _ s).IsQuasicoherent] [(pushedLineBundle L t (K - D)).IsQuasicoherent]
    (hQ : (pushedLineBundle L t (K - D)).IsFiniteType) (h : ∀ l : ℂ, Epi (φ - l • q))
    (h' : ∀ l : ℂ, Epi (q - l • φ))
    (b₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily φ q))))
    (f : Polynomial ℂ)
    (b₁ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamilyInfty φ q))))
    (f₁ : Polynomial ℂ) (d : ℕ) (h₀ : b₀ 0 = 1) (hf : b₀ 1 * b₀ 1 = f • (1 : End _))
    (h₁ : b₁ 0 = 1) (hf₁ : b₁ 1 * b₁ 1 = f₁ • (1 : End _))
    (hrel : (glueIso hQ φ q h h').hom ≫ (Scheme.Modules.pullback (chart X (T (-1)))).map
          (endLin (R := Polynomial ℂ) _ (b₁ 1)) ≫ (glueIso hQ φ q h h').inv =
        (T (-(d : ℤ)) : LaurentPolynomial ℂ) • (Scheme.Modules.pullback (chart X (T 1))).map
          (endLin (R := Polynomial ℂ) _ (b₀ 1)))
    [(kernel (pencilFamily φ q)).IsQuasicoherent] [(kernel (pencilFamilyInfty φ q)).IsQuasicoherent]
    (hft : (kernel (pencilFamily φ q)).IsFiniteType) (C' : Config X) (hm : C'.m = d)
    (H : ∀ (a : unitOver ⟶ X) (U : X.left.Opens) (hxU : Set.range a.left.base ⊆ U)
      (hU : IsZero ((Scheme.Modules.pullback U.ι).obj (pushedLineBundle L t (K - D))))
      (b : Module.Basis (Fin 2) ℂ (fibreAt a.left (lmE _ s))) (z : unitOver ⟶ X),
      Nonempty (LineEquiv
        ((lineAtPt z).gluing (translateConfig a (Config.ofPencil φ q hQ h h'
          (endLin (R := Polynomial ℂ) _ (b₀ 1)) (endLin (R := Polynomial ℂ) _ (b₁ 1)) d hrel
          hft)))
        (((lineAtPt z).gluing C').specTwist ((lineAtPt z).specEnd C')
          (coeffs C'.m (lineMatrix φ q a.left (Over.w a) U hxU hU hQ h h' b
            (endLin (R := Polynomial ℂ) _ (b₀ 1))))))) :
    Count.LocusRelation X L C' (-1) f t := by
  refine ⟨NotSquare.not_isSquare hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 j q w hS φ hq hφ
    hdeg hg b₀ f h₀ hf, _, (Stacks.RegularSectionSequence.zeroScheme X.left L t).support.isClosed,
    KInv.support_zeroScheme_ne_univ L t (ne_zero_of_curve X hdim L t), fun a ha => ?_⟩
  obtain ⟨U, hxU, hU⟩ := exists_opens_off_curve t (K - D) hQ a ha
  have hV := finrank_fibreAt_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 q φ hq hφ a.left
  have : Module.Finite ℂ (fibreAt a.left (lmE _ s)) := Module.finite_of_finrank_eq_succ hV
  let b : Module.Basis (Fin 2) ℂ (fibreAt a.left (lmE _ s)) := Module.finBasisOfFinrankEq ℂ _ hV
  obtain ⟨-, hsq, hdeg', htr, -⟩ := lineMatrix_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs h2
    j q w hS φ hq hφ hdeg hg hQ h h' b₀ f b₁ f₁ d h₀ hf h₁ hf₁ hrel a.left (Over.w a) U hxU hU b
  refine ⟨_, htr, hm ▸ hdeg', hsq, fun g hg' => ?_⟩
  have hN : ∀ i j, (lineMatrix φ q a.left (Over.w a) U hxU hU hQ h h' b
      (endLin (R := Polynomial ℂ) _ (b₀ 1)) i j).natDegree ≤ C'.m := hm ▸ hdeg'
  exact cLocus_conj_eq_translate_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 q φ hq hφ hQ h
    h' _ _ d hrel hft C' a _ hN (fun z => (H a U hxU hU b z).some) g hg'

/-- **`LocusRelation` from isomorphisms of configurations (M5-shaped).** As
`locusRelation_of_lines`, with the hypothesis on lines replaced by an isomorphism of
configurations `t_a^* (Config.ofPencil …) ≅ C'^N` for `N` the matrix of `Y₀` at `a` in the basis
`b`; the lines follow by (M4) `Config.Iso.lineEquiv` and (M3) `twistLineEquiv`. -/
theorem locusRelation_of_iso (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    (h2 : h0 (curveOf X L t) D = 2)
    {r : ℕ} (j : trivialSheaf X.left r ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hq : q ≠ 0) (hφ : ∀ c : ℂ, φ ≠ c • q)
    (hdeg : divDeg D = n) (hg : IsSmoothCurveOfGenus X L t (n + 1))
    [(lmE _ s).IsQuasicoherent] [(pushedLineBundle L t (K - D)).IsQuasicoherent]
    (hQ : (pushedLineBundle L t (K - D)).IsFiniteType) (h : ∀ l : ℂ, Epi (φ - l • q))
    (h' : ∀ l : ℂ, Epi (q - l • φ))
    (b₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily φ q))))
    (f : Polynomial ℂ)
    (b₁ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamilyInfty φ q))))
    (f₁ : Polynomial ℂ) (d : ℕ) (h₀ : b₀ 0 = 1) (hf : b₀ 1 * b₀ 1 = f • (1 : End _))
    (h₁ : b₁ 0 = 1) (hf₁ : b₁ 1 * b₁ 1 = f₁ • (1 : End _))
    (hrel : (glueIso hQ φ q h h').hom ≫ (Scheme.Modules.pullback (chart X (T (-1)))).map
          (endLin (R := Polynomial ℂ) _ (b₁ 1)) ≫ (glueIso hQ φ q h h').inv =
        (T (-(d : ℤ)) : LaurentPolynomial ℂ) • (Scheme.Modules.pullback (chart X (T 1))).map
          (endLin (R := Polynomial ℂ) _ (b₀ 1)))
    [(kernel (pencilFamily φ q)).IsQuasicoherent] [(kernel (pencilFamilyInfty φ q)).IsQuasicoherent]
    (hft : (kernel (pencilFamily φ q)).IsFiniteType) (C' : Config X) (hm : C'.m = d)
    (H : ∀ (a : unitOver ⟶ X) (U : X.left.Opens) (hxU : Set.range a.left.base ⊆ U)
      (hU : IsZero ((Scheme.Modules.pullback U.ι).obj (pushedLineBundle L t (K - D))))
      (b : Module.Basis (Fin 2) ℂ (fibreAt a.left (lmE _ s))),
      Nonempty (Config.Iso
        (translateConfig a (Config.ofPencil φ q hQ h h'
          (endLin (R := Polynomial ℂ) _ (b₀ 1)) (endLin (R := Polynomial ℂ) _ (b₁ 1)) d hrel
          hft))
        (twistConfig C' (coeffs C'.m (lineMatrix φ q a.left (Over.w a) U hxU hU hQ h h' b
            (endLin (R := Polynomial ℂ) _ (b₀ 1))))))) :
    Count.LocusRelation X L C' (-1) f t :=
  locusRelation_of_lines hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 j q w hS φ hq hφ hdeg hg hQ
    h h' b₀ f b₁ f₁ d h₀ hf h₁ hf₁ hrel hft C' hm fun a U hxU hU b z =>
      ⟨((H a U hxU hU b).some.lineEquiv (lineAtPt z)).trans (twistLineEquiv C' _ z).symm⟩


/-- **`LocusRelation` for the reference `C'^j = refConfig P₀ a₀ N₀`** (M1), from the (M5)
isomorphisms `t_a^* (Config.ofPencil …) ≅ (C'^j)^N`; `(C'^j).m = P₀.m` is `refConfig_m`. -/
theorem locusRelation_refConfig (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    (h2 : h0 (curveOf X L t) D = 2)
    {r : ℕ} (j : trivialSheaf X.left r ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hq : q ≠ 0) (hφ : ∀ c : ℂ, φ ≠ c • q)
    (hdeg : divDeg D = n) (hg : IsSmoothCurveOfGenus X L t (n + 1))
    [(lmE _ s).IsQuasicoherent] [(pushedLineBundle L t (K - D)).IsQuasicoherent]
    (hQ : (pushedLineBundle L t (K - D)).IsFiniteType) (h : ∀ l : ℂ, Epi (φ - l • q))
    (h' : ∀ l : ℂ, Epi (q - l • φ))
    (b₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily φ q))))
    (f : Polynomial ℂ)
    (b₁ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamilyInfty φ q))))
    (f₁ : Polynomial ℂ) (d : ℕ) (h₀ : b₀ 0 = 1) (hf : b₀ 1 * b₀ 1 = f • (1 : End _))
    (h₁ : b₁ 0 = 1) (hf₁ : b₁ 1 * b₁ 1 = f₁ • (1 : End _))
    (hrel : (glueIso hQ φ q h h').hom ≫ (Scheme.Modules.pullback (chart X (T (-1)))).map
          (endLin (R := Polynomial ℂ) _ (b₁ 1)) ≫ (glueIso hQ φ q h h').inv =
        (T (-(d : ℤ)) : LaurentPolynomial ℂ) • (Scheme.Modules.pullback (chart X (T 1))).map
          (endLin (R := Polynomial ℂ) _ (b₀ 1)))
    [(kernel (pencilFamily φ q)).IsQuasicoherent] [(kernel (pencilFamilyInfty φ q)).IsQuasicoherent]
    (hft : (kernel (pencilFamily φ q)).IsFiniteType) (P₀ : Config X) (a₀ : unitOver ⟶ X)
    (N₀ : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) (hm : P₀.m = d)
    (H : ∀ (a : unitOver ⟶ X) (U : X.left.Opens) (hxU : Set.range a.left.base ⊆ U)
      (hU : IsZero ((Scheme.Modules.pullback U.ι).obj (pushedLineBundle L t (K - D))))
      (b : Module.Basis (Fin 2) ℂ (fibreAt a.left (lmE _ s))),
      Nonempty (Config.Iso
        (translateConfig a (Config.ofPencil φ q hQ h h'
          (endLin (R := Polynomial ℂ) _ (b₀ 1)) (endLin (R := Polynomial ℂ) _ (b₁ 1)) d hrel
          hft))
        (twistConfig (refConfig P₀ a₀ N₀) (coeffs P₀.m
          (lineMatrix φ q a.left (Over.w a) U hxU hU hQ h h' b
            (endLin (R := Polynomial ℂ) _ (b₀ 1))))))) :
    Count.LocusRelation X L (refConfig P₀ a₀ N₀) (-1) f t :=
  locusRelation_of_iso hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 j q w hS φ hq hφ hdeg hg hQ
    h h' b₀ f b₁ f₁ d h₀ hf h₁ hf₁ hrel hft (refConfig P₀ a₀ N₀) hm H

end Assemble



end AbelianPetri.Spectral.Reconstruct
