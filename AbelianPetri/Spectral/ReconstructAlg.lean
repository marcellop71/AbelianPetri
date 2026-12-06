/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.ReconstructTwist

/-!
# Reconstruction, algebraic pieces: `Y² = f`, functoriality, isomorphisms from the charts

## Proved here

* **(1)** `ofPencil_Y₀_sq`, `ofPencil_Y₁_sq`: for `Config.ofPencil … (endLin _ y₀) (endLin _ y₁)`,
  `y₀ * y₀ = f • 1` gives `Y₀ ≫ Y₀ = f • 𝟙` and `y₁ * y₁ = f₁ • 1` gives `Y₁ ≫ Y₁ = f₁ • 𝟙`
  (`endLin_mul`, `endLin_one`). With `refConfig_Y₀_sq` this gives `Y'² = f` for the reference.
* **(2) Functoriality of `Config.Iso`.** `Config.Iso.symm`, `Config.Iso.trans`;
  `Config.Iso.pull` along a `PostMap` (hence `Config.Iso.translate` for `translateConfig a`),
  `Config.Iso.fold` (`foldConfig · k`), and `Config.Iso.twist e c c' hc₀ hc₁` :
  `Config.Iso (twistConfig C c) (twistConfig C' c')` when `mat C.m c = mat C'.m c'` and
  `matInf C.m c = matInf C'.m c'` (no condition on `m` otherwise): the charts are the induced
  isomorphisms of cokernels (`twIso₀`, `twIso₁`), the gluing square is `twGlue_naturality`
  (pull-back of a cokernel projection is an epimorphism, `glue2_naturality`).
* **(3)** `Config.Iso.ofCharts`: isomorphisms `e₀`, `e₁` of the two charts intertwining `Y`
  (the output shape of `existsUnique_pairIso_chart`), with `C.m = C'.m`, form a `Config.Iso`
  once the two morphisms of pairs `glue ≫ e₁` and `e₀ ≫ glue'` on the overlap (pairs
  `(pb₁ G₀, pb₁ Y₀)` and `(pb_{-1} G'₁, ovY C')`, `ovY C' = T^m · pb_{-1} Y'₁`, `ovY_eq`) induce
  the same map on the eigen-quotients along `{o} × S` for a quadratic cover `p` of `X × 𝔾_m` by
  `X × S` (`pair_hom_ext_of_pullback_origin`); `glue_e₁_comm`, `e₀_glue_comm` are the two
  commutations.

## Not proved here

* The twist of a twist: no statement `Config.Iso (twistConfig (twistConfig C c₁) c₂) …`. The
  identity that holds (referee, 2026-12-06) is on the double cover `Σ : y² = f`:
  `twist_N (π_* ℒ) = π_* (ℒ ⊗ P_N)`, `P_{-N} = ι^* P_N`, `P_N ⊗ ι^* P_N ≅ π^* 𝒪(m)`; it needs
  tensor products of sheaves on `X × Σ` and cyclicity, neither available on `Config`.
* A quadratic cover `p` of `X × 𝔾_m` and the overlap equality `h0` of `Config.Iso.ofCharts`
  for M5 (the normalisation half of step 6).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open Stacks.RegularSequence (globalSmulCenter)
open scoped CategoryTheory.MonObj

noncomputable section

namespace AbelianPetri.Spectral.Reconstruct

open SpecLocus PencilFamily PencilChart PencilEnd LaurentPolynomial FibreLine

attribute [local instance] specInst polyInst polyTower laurentInst laurentTower
attribute [local instance] AlgebraicGeometry.modulesLinear famLinear famGmLinear

/-! ### (1) `Y² = f` for the configuration of a pencil -/

section Pencil

variable {X : Over (Spec (.of ℂ))} [LocallyOfFiniteType X.hom] {E Q : X.left.Modules}
  [E.IsQuasicoherent] [Q.IsQuasicoherent] (φ q : E ⟶ Q) (hQ : Q.IsFiniteType)
  (h : ∀ l : ℂ, Epi (φ - l • q)) (h' : ∀ l : ℂ, Epi (q - l • φ))
  [(kernel (pencilFamily φ q)).IsQuasicoherent] [(kernel (pencilFamilyInfty φ q)).IsQuasicoherent]
  (hft : (kernel (pencilFamily φ q)).IsFiniteType)

/-- `Y₀² = f` for `Config.ofPencil` with `Y₀ = b₀ 1`, from `b₀ 1 * b₀ 1 = f • 1`. -/
theorem ofPencil_Y₀_sq (y₀ : End (kernel (pencilFamily φ q)))
    (Y₁ : kernel (pencilFamilyInfty φ q) ⟶ kernel (pencilFamilyInfty φ q)) (m : ℕ)
    (rel : (glueIso hQ φ q h h').hom ≫ (Scheme.Modules.pullback (chart X (T (-1)))).map Y₁ ≫
        (glueIso hQ φ q h h').inv =
      (T (-(m : ℤ)) : LaurentPolynomial ℂ) • (Scheme.Modules.pullback (chart X (T 1))).map
        (endLin (R := Polynomial ℂ) _ y₀))
    (f : Polynomial ℂ) (hf : y₀ * y₀ = f • (1 : End _)) :
    (Config.ofPencil φ q hQ h h' (endLin (R := Polynomial ℂ) _ y₀) Y₁ m rel hft).Y₀ ≫
      (Config.ofPencil φ q hQ h h' (endLin (R := Polynomial ℂ) _ y₀) Y₁ m rel hft).Y₀ =
      f • 𝟙 _ := by
  change endLin (R := Polynomial ℂ) _ y₀ ≫ endLin (R := Polynomial ℂ) _ y₀ = _
  rw [← endLin_mul, hf, map_smul, endLin_one]
  rfl

/-- `Y₁² = f₁` for `Config.ofPencil` with `Y₁ = b₁ 1`, from `b₁ 1 * b₁ 1 = f₁ • 1`. -/
theorem ofPencil_Y₁_sq (Y₀ : kernel (pencilFamily φ q) ⟶ kernel (pencilFamily φ q))
    (y₁ : End (kernel (pencilFamilyInfty φ q))) (m : ℕ)
    (rel : (glueIso hQ φ q h h').hom ≫ (Scheme.Modules.pullback (chart X (T (-1)))).map
        (endLin (R := Polynomial ℂ) _ y₁) ≫ (glueIso hQ φ q h h').inv =
      (T (-(m : ℤ)) : LaurentPolynomial ℂ) • (Scheme.Modules.pullback (chart X (T 1))).map Y₀)
    (f₁ : Polynomial ℂ) (hf₁ : y₁ * y₁ = f₁ • (1 : End _)) :
    (Config.ofPencil φ q hQ h h' Y₀ (endLin (R := Polynomial ℂ) _ y₁) m rel hft).Y₁ ≫
      (Config.ofPencil φ q hQ h h' Y₀ (endLin (R := Polynomial ℂ) _ y₁) m rel hft).Y₁ =
      f₁ • 𝟙 _ := by
  change endLin (R := Polynomial ℂ) _ y₁ ≫ endLin (R := Polynomial ℂ) _ y₁ = _
  rw [← endLin_mul, hf₁, map_smul, endLin_one]
  rfl

end Pencil

/-! ### (2) Functoriality of `translateConfig`, `foldConfig`, `twistConfig` -/

section Functorial

variable {X : Over (Spec (.of ℂ))}

/-- The pull-back of an isomorphism of configurations along a `PostMap`. -/
def Config.Iso.pull (P : PostMap X) {C C' : Config X} (e : Config.Iso C C') :
    Config.Iso (pullConfig P C) (pullConfig P C') where
  e₀ := (Scheme.Modules.pullback P.ψ).mapIso e.e₀
  e₁ := (Scheme.Modules.pullback P.ψ).mapIso e.e₁
  hY₀ := by
    change (Scheme.Modules.pullback P.ψ).map C.Y₀ ≫ _ = _ ≫ (Scheme.Modules.pullback P.ψ).map C'.Y₀
    rw [Functor.mapIso_hom, ← Functor.map_comp, e.hY₀, Functor.map_comp]
  hY₁ := by
    change (Scheme.Modules.pullback P.ψ).map C.Y₁ ≫ _ = _ ≫ (Scheme.Modules.pullback P.ψ).map C'.Y₁
    rw [Functor.mapIso_hom, ← Functor.map_comp, e.hY₁, Functor.map_comp]
  hglue := by
    simp only [pullConfig, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
    rw [squareIso_inv_naturality, ← Functor.map_comp_assoc, e.hglue, Functor.map_comp_assoc,
      reassoc_of% (squareIso_hom_naturality P.zero e.e₀.hom)]

/-- The translate of an isomorphism of configurations. -/
def Config.Iso.translate [GrpObj X] (a : unitOver ⟶ X) {C C' : Config X} (e : Config.Iso C C') :
    Config.Iso (translateConfig a C) (translateConfig a C') :=
  e.pull (transPost a)

/-- The fold of an isomorphism of configurations. -/
def Config.Iso.fold (k : ℤ) {C C' : Config X} (e : Config.Iso C C') :
    Config.Iso (foldConfig C k) (foldConfig C' k) where
  e₀ := e.e₀
  e₁ := e.e₁
  hY₀ := e.hY₀
  hY₁ := e.hY₁
  hglue := by
    change (C.glue.hom ≫ (T k • 𝟙 _)) ≫ (Scheme.Modules.pullback (chart X (T (-1)))).map e.e₁.hom
      = (Scheme.Modules.pullback (chart X (T 1))).map e.e₀.hom ≫ C'.glue.hom ≫ (T k • 𝟙 _)
    simp only [Linear.smul_comp, Linear.comp_smul, Category.comp_id]
    rw [e.hglue]

/-- An isomorphism of configurations is a symmetric relation. -/
def Config.Iso.symm {C C' : Config X} (e : Config.Iso C C') : Config.Iso C' C where
  e₀ := e.e₀.symm
  e₁ := e.e₁.symm
  hY₀ := by rw [Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, ← e.hY₀, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]
  hY₁ := by rw [Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, ← e.hY₁, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]
  hglue := by
    rw [Iso.symm_hom, Iso.symm_hom, ← Functor.mapIso_inv, ← Functor.mapIso_inv, Iso.eq_inv_comp,
      ← Category.assoc, Functor.mapIso_hom, ← e.hglue, Category.assoc, ← Functor.mapIso_hom,
      Iso.hom_inv_id, Category.comp_id]

/-- Isomorphisms of configurations compose. -/
def Config.Iso.trans {C C' C'' : Config X} (e : Config.Iso C C') (e' : Config.Iso C' C'') :
    Config.Iso C C'' where
  e₀ := e.e₀ ≪≫ e'.e₀
  e₁ := e.e₁ ≪≫ e'.e₁
  hY₀ := by rw [Iso.trans_hom, reassoc_of% e.hY₀, e'.hY₀, Category.assoc]
  hY₁ := by rw [Iso.trans_hom, reassoc_of% e.hY₁, e'.hY₁, Category.assoc]
  hglue := by
    rw [Iso.trans_hom, Iso.trans_hom, Functor.map_comp, Functor.map_comp, reassoc_of% e.hglue,
      e'.hglue, Category.assoc]

end Functorial

section TwistFunctorial

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryCoproducts

variable {X : Over (Spec (.of ℂ))}

theorem map_biprod_map_mapBiprod' {D D' : Type*} [Category D] [Preadditive D]
    [HasBinaryBiproducts D] [Category D'] [Preadditive D'] [HasBinaryBiproducts D'] (F : D ⥤ D')
    [F.PreservesZeroMorphisms] [PreservesBinaryBiproducts F] {M M' N N' : D} (f : M ⟶ M')
    (g : N ⟶ N') :
    F.map (biprod.map f g) ≫ (F.mapBiprod M' N').hom =
      (F.mapBiprod M N).hom ≫ biprod.map (F.map f) (F.map g) := by
  apply biprod.hom_ext
  · rw [Category.assoc, Functor.mapBiprod_hom, biprod.lift_fst, ← F.map_comp, biprod.map_fst,
      Category.assoc, biprod.map_fst, Functor.mapBiprod_hom, biprod.lift_fst_assoc, F.map_comp]
  · rw [Category.assoc, Functor.mapBiprod_hom, biprod.lift_snd, ← F.map_comp, biprod.map_snd,
      Category.assoc, biprod.map_snd, Functor.mapBiprod_hom, biprod.lift_snd_assoc, F.map_comp]

theorem mapBiprod_inv_map {D D' : Type*} [Category D] [Preadditive D] [HasBinaryBiproducts D]
    [Category D'] [Preadditive D'] [HasBinaryBiproducts D'] (F : D ⥤ D')
    [F.PreservesZeroMorphisms] [PreservesBinaryBiproducts F] {M M' N N' : D} (f : M ⟶ M')
    (g : N ⟶ N') :
    (F.mapBiprod M N).inv ≫ F.map (biprod.map f g) =
      biprod.map (F.map f) (F.map g) ≫ (F.mapBiprod M' N').inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← map_biprod_map_mapBiprod', Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- `glue2` is natural in isomorphisms of configurations. -/
theorem glue2_naturality {C C' : Config X} (e : Config.Iso C C') :
    (glue2 C).hom ≫ (Scheme.Modules.pullback (chart X (T (-1)))).map
        (biprod.map e.e₁.hom e.e₁.hom) =
      (Scheme.Modules.pullback (chart X (T 1))).map (biprod.map e.e₀.hom e.e₀.hom) ≫
        (glue2 C').hom := by
  simp only [glue2, Iso.trans_hom, Iso.symm_hom, biprod.mapIso_hom, Category.assoc]
  rw [mapBiprod_inv_map, biprod_map_comp_map_assoc, e.hglue,
    reassoc_of% (map_biprod_map_mapBiprod' (Scheme.Modules.pullback (chart X (T 1))) e.e₀.hom
      e.e₀.hom), biprod_map_comp_map_assoc]

@[reassoc]
theorem π_cokernel_mapIso_hom {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] {M N M' N' : 𝒞}
    (f : M ⟶ N) [HasCokernel f] (f' : M' ⟶ N') [HasCokernel f'] (p : M ≅ M') (q : N ≅ N')
    (w : f ≫ q.hom = p.hom ≫ f') :
    cokernel.π f ≫ (cokernel.mapIso f f' p q w).hom = q.hom ≫ cokernel.π f' := by
  rw [cokernel.mapIso_hom]
  erw [cokernel.π_desc]

instance epi_pullback_map_π {Y Z : Scheme.{0}} (g : Y ⟶ Z) {M N : Z.Modules} (u : M ⟶ N) :
    Epi ((Scheme.Modules.pullback g).map (cokernel.π u)) := by
  have := map_π_preservesCokernel_iso (Scheme.Modules.pullback g) u
  rw [← Iso.eq_comp_inv] at this
  rw [this]
  infer_instance

variable {C C' : Config X} (e : Config.Iso C C') (c : Fin (dim C.m) → ℂ)
  (c' : Fin (dim C'.m) → ℂ) (hc₀ : mat C.m c = mat C'.m c')
  (hc₁ : matInf C.m c = matInf C'.m c')

/-- The isomorphism of the charts `l` of the twists. -/
def twIso₀ : cokernel (tw₀ C c) ≅ cokernel (tw₀ C' c') :=
  cokernel.mapIso (tw₀ C c) (tw₀ C' c') (biprod.mapIso e.e₀ e.e₀) (biprod.mapIso e.e₀ e.e₀)
    (by rw [tw₀, tw₀, ← hc₀, biprod.mapIso_hom]; exact twMat_naturality _ _ e.hY₀)

/-- The isomorphism of the charts `l'` of the twists. -/
def twIso₁ : cokernel (tw₁ C c) ≅ cokernel (tw₁ C' c') :=
  cokernel.mapIso (tw₁ C c) (tw₁ C' c') (biprod.mapIso e.e₁ e.e₁) (biprod.mapIso e.e₁ e.e₁)
    (by rw [tw₁, tw₁, ← hc₁, biprod.mapIso_hom]; exact twMat_naturality _ _ e.hY₁)

@[reassoc]
theorem π_twIso₀ : cokernel.π (tw₀ C c) ≫ (twIso₀ e c c' hc₀).hom =
    biprod.map e.e₀.hom e.e₀.hom ≫ cokernel.π (tw₀ C' c') :=
  π_cokernel_mapIso_hom _ _ _ _ _

@[reassoc]
theorem π_twIso₁ : cokernel.π (tw₁ C c) ≫ (twIso₁ e c c' hc₁).hom =
    biprod.map e.e₁.hom e.e₁.hom ≫ cokernel.π (tw₁ C' c') :=
  π_cokernel_mapIso_hom _ _ _ _ _

theorem twGlue_naturality :
    (twGlue C c).hom ≫ (Scheme.Modules.pullback (chart X (T (-1)))).map
        (twIso₁ e c c' hc₁).hom =
      (Scheme.Modules.pullback (chart X (T 1))).map (twIso₀ e c c' hc₀).hom ≫
        (twGlue C' c').hom := by
  rw [← cancel_epi ((Scheme.Modules.pullback (chart X (T 1))).map (cokernel.π (tw₀ C c))),
    map_π_twGlue_hom_assoc, ← Functor.map_comp, ← Functor.map_comp_assoc, π_twIso₁, π_twIso₀,
    Functor.map_comp, Functor.map_comp_assoc, map_π_twGlue_hom, reassoc_of% (glue2_naturality e)]

/-- **The twist of an isomorphism of configurations**, for matrices that agree. -/
def Config.Iso.twist : Config.Iso (twistConfig C c) (twistConfig C' c') where
  e₀ := twIso₀ e c c' hc₀
  e₁ := twIso₁ e c c' hc₁
  hY₀ := by
    refine coequalizer.hom_ext ?_
    change cokernel.π (tw₀ C c) ≫ twEnd _ _ ≫ (twIso₀ e c c' hc₀).hom =
      cokernel.π (tw₀ C c) ≫ (twIso₀ e c c' hc₀).hom ≫ twEnd _ _
    rw [π_twEnd_assoc, π_twIso₀_assoc, π_twEnd]
    erw [π_twIso₀]
    rw [biprod_map_comp_map_assoc, biprod_map_comp_map_assoc, e.hY₀]
  hY₁ := by
    refine coequalizer.hom_ext ?_
    change cokernel.π (tw₁ C c) ≫ twEnd _ _ ≫ (twIso₁ e c c' hc₁).hom =
      cokernel.π (tw₁ C c) ≫ (twIso₁ e c c' hc₁).hom ≫ twEnd _ _
    rw [π_twEnd_assoc, π_twIso₁_assoc, π_twEnd]
    erw [π_twIso₁]
    rw [biprod_map_comp_map_assoc, biprod_map_comp_map_assoc, e.hY₁]
  hglue := twGlue_naturality e c c' hc₀ hc₁

end TwistFunctorial

/-! ### (3) An isomorphism of configurations from the charts, glued by rigidity -/

section Charts

open EigenQuotient

variable {X : Over (Spec (.of ℂ))}

/-- The endomorphism `Y₀` of the chart `l`, carried to the overlap through the gluing onto the
pull-back of the chart `l'`: there it is `T^m Y₁` (`ovY_eq`). -/
def ovY (C : Config X) :
    (Scheme.Modules.pullback (chart X (T (-1)))).obj C.G₁ ⟶
      (Scheme.Modules.pullback (chart X (T (-1)))).obj C.G₁ :=
  C.glue.inv ≫ (Scheme.Modules.pullback (chart X (T 1))).map C.Y₀ ≫ C.glue.hom

theorem map_Y₀_glue (C : Config X) :
    (Scheme.Modules.pullback (chart X (T 1))).map C.Y₀ ≫ C.glue.hom = C.glue.hom ≫ ovY C := by
  rw [ovY, Iso.hom_inv_id_assoc]

theorem ovY_eq (C : Config X) :
    ovY C = (T (C.m : ℤ) : LaurentPolynomial ℂ) •
      (Scheme.Modules.pullback (chart X (T (-1)))).map C.Y₁ := by
  have h : (Scheme.Modules.pullback (chart X (T 1))).map C.Y₀ =
      (T (C.m : ℤ) : LaurentPolynomial ℂ) • (C.glue.hom ≫
        (Scheme.Modules.pullback (chart X (T (-1)))).map C.Y₁ ≫ C.glue.inv) := by
    rw [C.rel, smul_smul, T_mul_T_neg, one_smul]
  rw [ovY, h, Linear.smul_comp, Linear.comp_smul, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]

variable {C C' : Config X} (hm : C.m = C'.m) (e₀ : C.G₀ ≅ C'.G₀) (e₁ : C.G₁ ≅ C'.G₁)
  (hY₀ : C.Y₀ ≫ e₀.hom = e₀.hom ≫ C'.Y₀) (hY₁ : C.Y₁ ≫ e₁.hom = e₁.hom ≫ C'.Y₁)

include hm hY₁ in
/-- `glue ≫ e₁` is a morphism of pairs on the overlap. -/
theorem glue_e₁_comm :
    (Scheme.Modules.pullback (chart X (T 1))).map C.Y₀ ≫
        (C.glue.hom ≫ (Scheme.Modules.pullback (chart X (T (-1)))).map e₁.hom) =
      (C.glue.hom ≫ (Scheme.Modules.pullback (chart X (T (-1)))).map e₁.hom) ≫ ovY C' := by
  rw [← Category.assoc, map_Y₀_glue, ovY_eq, ovY_eq, hm, Category.assoc, Category.assoc,
    Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, Linear.comp_smul, ← Functor.map_comp,
    ← Functor.map_comp, hY₁]

include hY₀ in
/-- `e₀ ≫ glue'` is a morphism of pairs on the overlap. -/
theorem e₀_glue_comm :
    (Scheme.Modules.pullback (chart X (T 1))).map C.Y₀ ≫
        ((Scheme.Modules.pullback (chart X (T 1))).map e₀.hom ≫ C'.glue.hom) =
      ((Scheme.Modules.pullback (chart X (T 1))).map e₀.hom ≫ C'.glue.hom) ≫ ovY C' := by
  rw [← Category.assoc, ← Functor.map_comp, hY₀, Functor.map_comp, Category.assoc,
    map_Y₀_glue, Category.assoc]

/-- **(3) Assembling chart isomorphisms.** Isomorphisms `e₀`, `e₁` of the two charts
intertwining `Y` (e.g. from `existsUnique_pairIso_chart`) form an isomorphism of configurations
as soon as the two morphisms of pairs `glue ≫ e₁` and `e₀ ≫ glue'` on the overlap induce the same
map on the eigen-quotients along `{o} × T`, for a quadratic cover `p` of `X × 𝔾_m` by `X × T`
(`pair_hom_ext_of_pullback_origin`). -/
def Config.Iso.ofCharts [IsProper X.hom] [IsIntegral X.left] {S : Over (Spec (.of ℂ))}
    (o : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (p : (X ⊗ S).left ⟶ famGm X) [IsAffineHom p]
    (y : Γ((X ⊗ S).left, ⊤)) (hq : IsQuadraticCover p y) (a : Γ(famGm X, ⊤))
    (hy : y * y = p.appTop.hom a)
    [((Scheme.Modules.pullback (chart X (T (-1)))).obj C'.G₁).IsQuasicoherent]
    (hY' : ovY C' ≫ ovY C' = (globalSmulCenter (famGm X) a).app _)
    [Stacks.Ample.IsInvertibleModule (X ⊗ S).left
      (eigenQuot p y ((Scheme.Modules.pullback (chart X (T 1))).obj C.G₀)
        ((Scheme.Modules.pullback (chart X (T 1))).map C.Y₀))]
    (k : eigenQuot p y ((Scheme.Modules.pullback (chart X (T 1))).obj C.G₀)
        ((Scheme.Modules.pullback (chart X (T 1))).map C.Y₀) ≅
      eigenQuot p y ((Scheme.Modules.pullback (chart X (T (-1)))).obj C'.G₁) (ovY C'))
    (h0 : (Scheme.Modules.pullback (lift (toUnit S ≫ o) (𝟙 S)).left).map
        (map p y _ (glue_e₁_comm hm e₁ hY₁)) =
      (Scheme.Modules.pullback (lift (toUnit S ≫ o) (𝟙 S)).left).map
        (map p y _ (e₀_glue_comm e₀ hY₀))) :
    Config.Iso C C' where
  e₀ := e₀
  e₁ := e₁
  hY₀ := hY₀
  hY₁ := hY₁
  hglue := pair_hom_ext_of_pullback_origin o p y hq a hy hY' k _ _ h0

end Charts

end AbelianPetri.Spectral.Reconstruct
