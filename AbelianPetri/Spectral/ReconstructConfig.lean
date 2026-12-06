/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.Reconstruct
import AbelianPetri.Spectral.SpecLocusGlobal
import AbelianPetri.KLGroup
import AbelianPetri.KLVanish

/-!
# H4: configurations moved along maps of `X × ℙ¹`, and isomorphic configurations (M4, M2)

The mechanical constructions of `Reconstruct.lean`'s list "Missing" that turn isomorphisms of
configurations and translations into the hypothesis `LinesIso` of
`Reconstruct.preimage_curve_eq_cLocus_lmE`.

## Proved here

* `LineEquiv.trans`, `LineEquiv.symm`.
* **(M4)** `Config.Iso C C'` (isomorphisms `e₀`, `e₁` of the two charts intertwining `Y₀`, `Y₁`
  and the gluings) and `Config.Iso.lineEquiv`: for every line `L` over any ring `S`,
  `LineEquiv (L.gluing C) (L.gluing C')` (global sections of the pulled-back isomorphisms;
  the gluing square is `line_glue_hom_naturality`).
* **(M2), general form.** A `PostMap` is a map `ψ` of `X × 𝔸¹` with a map `ψg` of `X × 𝔾_m` over
  it on both charts and over the coordinate of `𝔾_m`. `pullConfig P C` is the pull-back of `C`
  (same `m`; the relation `Y₁ = T^{-m} Y₀` is carried by `PencilEndFibre.pullback_map_smul`),
  `postLine P L` the image of a line, and `postLineEquiv`:
  `LineEquiv ((postLine P L).gluing C) (L.gluing (pullConfig P C))`. The coherence of the
  pull-back isomorphisms is `squareIso_post` (from `comp2_assoc`) and `line_post_glue`.
* **(M2), translation.** `transPost a` is `t_a × 𝟙` (`translate X a`, `t_a(z) = z * a`,
  `KL.comp_translate`); `lineAtPt_mul : lineAtPt (z * a) = postLine (transPost a) (lineAtPt z)`;
  `translateConfig a C := pullConfig (transPost a) C` and
  `translateLineEquiv a C z : LineEquiv ((lineAtPt (z * a)).gluing C)
  ((lineAtPt z).gluing (translateConfig a C))`. The addition of `ℂ`-points is the group law
  `z * a` of `GrpObj X`, as in `Count.LocusRelation` (`{y | pointOf X (y * a) ∈ …}`).

* **Constant change of basis.** `specTwistConj`: `g ⊗ 1` maps the relations of the cokernel of
  `N ⊗ 1 - 1 ⊗ Y` onto those of `g N g⁻¹`, on each chart; hence `cLocus_conj`:
  `cLocus C (coeffs C.m (g N g⁻¹)) d = cLocus C (coeffs C.m N) d` for every constant `g` with
  `IsUnit g.det` (entries of `N` of degree `≤ C.m`).
* `range_curveι : Set.range (curveι L t).base = (zeroScheme X.left L t).support`.
* `linesIso_mul`: a `LineEquiv` between the restriction of `translateConfig a C` and the
  `N`-twisted restriction of `C'` on every line gives `LinesIso C C' (· * a) N`.
* **`cLocus_conj_eq_translate_lmE`** (H4 in the form of `Count.LocusRelation`, at one point
  `a`): under the pencil hypotheses of `preimage_curve_eq_cLocus_lmE`, given `C'`, a matrix `N`
  with entries of degree `≤ C'.m` and, for every `z`, a `LineEquiv` between
  `(lineAtPt z).gluing (translateConfig a (Config.ofPencil …))` and the `coeffs C'.m N`-twisted
  restriction of `C'`, then for every constant invertible `g`
  `cLocus C' (coeffs C'.m (g N g⁻¹)) (-1) =
  {y | pointOf X (y * a) ∈ (zeroScheme X.left L t).support}`.
  What remains of `LocusRelation C'^j (-1) f_j t` is that line-wise hypothesis (from M1, M3, M5
  below), `N² = f_j`, `trace N = 0`, `¬ IsSquare f_j` and the closed set `Z`.

## Not proved here

* **(M3)** The `N`-twist of a configuration as a configuration, `C'^N` (cokernels of
  `N ⊗ 1 - 1 ⊗ Y'` on `G'_i ⊕ G'_i`, the entries of `N` acting through `famLinear`, glued by
  `C'.glue` since pull-back preserves cokernels), and
  `LineEquiv ((lineAtPt z).gluing C'^N) (((lineAtPt z).gluing C').specTwist _ N)` (pull-back
  is right exact, `Γ` is exact on affines for quasi-coherent sheaves).
* **(M1)** The reference `C'^j := (translateConfig a_j (ofPencil^j))^{-N_j}` (needs M3), with
  the twist by `𝒪(-m)` folded into its gluing (multiply `glue` by `T^m`, keep `m`), so that the
  locus is at the twist `-1` for every type (the cokernel form alone gives `-1 - m`, which
  depends on `m`); `C'^j.m = m`, `Y'² = f_j`, cyclicity.
* **(M5)** `Config.Iso (translateConfig a (ofPencil …)) (C'^j)^N` from the chart theorem
  `Reconstruct.existsUnique_pairIso_chart` (steps 4–5, proved), G3's fibrewise classes as a
  hypothesis, step 3 (the evaluation at the origin) and the normalisation half of step 6.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj

noncomputable section

namespace AbelianPetri.Spectral.Reconstruct

open SpecLocus PencilFamily PencilChart PencilEnd FibreLine LaurentPolynomial

attribute [local instance] specInst polyInst polyTower laurentInst laurentTower

/-! ### Composition of isomorphisms of chart data -/

section Trans

open Polynomial

variable {k : Type*} [CommRing k]
variable {M₀ M₁ M₀₁ : Type*} [AddCommGroup M₀] [Module k[X] M₀]
  [AddCommGroup M₁] [Module k[X] M₁] [AddCommGroup M₀₁] [Module k[T;T⁻¹] M₀₁]
  [Module k M₀] [Module k M₁]
variable {N₀ N₁ N₀₁ : Type*} [AddCommGroup N₀] [Module k[X] N₀]
  [AddCommGroup N₁] [Module k[X] N₁] [AddCommGroup N₀₁] [Module k[T;T⁻¹] N₀₁]
  [Module k N₀] [Module k N₁]
variable {P₀ P₁ P₀₁ : Type*} [AddCommGroup P₀] [Module k[X] P₀]
  [AddCommGroup P₁] [Module k[X] P₁] [AddCommGroup P₀₁] [Module k[T;T⁻¹] P₀₁]
  [Module k P₀] [Module k P₁]
  {G : LineGluing k M₀ M₁ M₀₁} {G' : LineGluing k N₀ N₁ N₀₁} {G'' : LineGluing k P₀ P₁ P₀₁}

/-- Composition. -/
def LineEquiv.trans (e : LineEquiv G G') (e' : LineEquiv G' G'') : LineEquiv G G'' where
  e₀ := e.e₀.trans e'.e₀
  e₁ := e.e₁.trans e'.e₁
  e₀₁ := e.e₀₁.trans e'.e₀₁
  h₀ a := by rw [LinearEquiv.trans_apply, e.h₀, e'.h₀]; rfl
  h₁ b := by rw [LinearEquiv.trans_apply, e.h₁, e'.h₁]; rfl

/-- Inverse. -/
def LineEquiv.symm (e : LineEquiv G G') : LineEquiv G' G where
  e₀ := e.e₀.symm
  e₁ := e.e₁.symm
  e₀₁ := e.e₀₁.symm
  h₀ a := by
    rw [LinearEquiv.symm_apply_eq, e.h₀, LinearEquiv.apply_symm_apply]
  h₁ b := by
    rw [LinearEquiv.symm_apply_eq, e.h₁, LinearEquiv.apply_symm_apply]

end Trans

/-! ### (M4) An isomorphism of configurations restricts to every line -/

variable {X : Over (Spec (.of ℂ))}

/-- **An isomorphism of reference configurations**: isomorphisms on both charts intertwining the
endomorphisms and the gluings. -/
structure Config.Iso (C C' : Config X) where
  /-- On the chart `l`. -/
  e₀ : C.G₀ ≅ C'.G₀
  /-- On the chart `l'`. -/
  e₁ : C.G₁ ≅ C'.G₁
  hY₀ : C.Y₀ ≫ e₀.hom = e₀.hom ≫ C'.Y₀
  hY₁ : C.Y₁ ≫ e₁.hom = e₁.hom ≫ C'.Y₁
  hglue : C.glue.hom ≫ (Scheme.Modules.pullback (chart X (T (-1)))).map e₁.hom =
    (Scheme.Modules.pullback (chart X (T 1))).map e₀.hom ≫ C'.glue.hom

section LineIso

variable {S : Type} [CommRing S] (L : Line X S) {C C' : Config X} (e : Config.Iso C C')

theorem Config.Iso.glue_inv : C.glue.inv ≫ (Scheme.Modules.pullback (chart X (T 1))).map e.e₀.hom =
    (Scheme.Modules.pullback (chart X (T (-1)))).map e.e₁.hom ≫ C'.glue.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, e.hglue, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- The square of `Line.glue` with the isomorphism. -/
theorem line_glue_hom_naturality :
    (L.glue C).hom ≫ (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (chartZero S)))).map
        ((Scheme.Modules.pullback L.l).map e.e₀.hom) =
      (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (chartInf S)))).map
          ((Scheme.Modules.pullback L.l).map e.e₁.hom) ≫ (L.glue C').hom := by
  simp only [Line.glue, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  rw [squareIso_inv_naturality, ← Functor.map_comp_assoc, e.glue_inv, Functor.map_comp_assoc,
    reassoc_of% (squareIso_hom_naturality L.inf e.e₁.hom)]

/-- **(M4)** The isomorphism of the restrictions to a line. -/
def Config.Iso.lineEquiv : LineEquiv (L.gluing C) (L.gluing C') where
  e₀ := (gammaEquiv ((Scheme.Modules.pullback L.l).mapIso e.e₀)).restrictScalars S
  e₁ := (gammaEquiv ((Scheme.Modules.pullback L.l).mapIso e.e₁)).restrictScalars S
  e₀₁ := gammaEquiv ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (chartZero S)))).mapIso
    ((Scheme.Modules.pullback L.l).mapIso e.e₀))
  h₀ a := (unitTop_naturality _ _ a).symm
  h₁ b := by
    rw [Line.gluing_res₁_apply, Line.gluing_res₁_apply]
    refine (ConcreteCategory.congr_hom (congrArg (fun k => Scheme.Modules.Hom.app k ⊤)
      (line_glue_hom_naturality L e)) _).trans ?_
    exact congrArg ((L.glue C').hom.app ⊤) (unitTop_naturality _ _ b).symm

end LineIso

/-! ### (M2) Pull-back of a configuration along a map of `X × ℙ¹` -/

section Pull

/-- **Post-composition of a commutative square** (`j ≫ c = g ≫ l`) with a square
`ψg ≫ c₂ = c ≫ ψ`: the coherence of the `squareIso`s. -/
theorem squareIso_post {W A B Y A₂ Y₂ : Scheme.{0}} {j : W ⟶ A} {c : A ⟶ Y} {g : W ⟶ B}
    {l : B ⟶ Y} {ψ : Y ⟶ Y₂} {ψg : A ⟶ A₂} {c₂ : A₂ ⟶ Y₂} (h : j ≫ c = g ≫ l)
    (a : ψg ≫ c₂ = c ≫ ψ) (h' : (j ≫ ψg) ≫ c₂ = g ≫ (l ≫ ψ)) (G : Y₂.Modules) :
    (squareIso h' G).hom ≫ (comp2 j ψg rfl ((Scheme.Modules.pullback c₂).obj G)).inv ≫
        (Scheme.Modules.pullback j).map (squareIso a G).inv =
      (Scheme.Modules.pullback g).map (comp2 l ψ rfl G).inv ≫
        (squareIso h ((Scheme.Modules.pullback ψ).obj G)).hom := by
  have hk : (j ≫ c) ≫ ψ = (j ≫ ψg) ≫ c₂ := by rw [Category.assoc, ← a, Category.assoc]
  have t1 := comp2_assoc (t := (j ≫ ψg) ≫ c₂) j ψg c₂ rfl rfl rfl (Category.assoc j ψg c₂).symm G
  have t2 := comp2_assoc (t := (j ≫ ψg) ≫ c₂) j c ψ rfl a.symm
    hk (Category.assoc j ψg c₂).symm G
  have t3 := comp2_assoc (t := (j ≫ ψg) ≫ c₂) g l ψ h.symm rfl
    hk h'.symm G
  have e1 : (comp2 (j ≫ ψg) c₂ rfl G).inv ≫
      (comp2 j ψg rfl ((Scheme.Modules.pullback c₂).obj G)).inv ≫
        (Scheme.Modules.pullback j).map (comp2 ψg c₂ rfl G).hom =
      (comp2 j (ψg ≫ c₂) (Category.assoc j ψg c₂).symm G).inv := by
    rw [← cancel_mono (comp2 j (ψg ≫ c₂) (Category.assoc j ψg c₂).symm G).hom]
    simp only [Category.assoc, t1, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
  have e2 : (comp2 j (ψg ≫ c₂) (Category.assoc j ψg c₂).symm G).inv ≫
      (Scheme.Modules.pullback j).map (comp2 c ψ a.symm G).inv ≫
        (comp2 j c rfl ((Scheme.Modules.pullback ψ).obj G)).hom =
      (comp2 (j ≫ c) ψ hk G).inv := by
    rw [← cancel_mono (comp2 (j ≫ c) ψ hk G).hom]
    simp only [Category.assoc, ← t2, Iso.inv_hom_id]
    rw [← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Iso.inv_hom_id]
  have e3 : (comp2 g (l ≫ ψ) h'.symm G).hom ≫
      (comp2 (j ≫ c) ψ hk G).inv =
      (Scheme.Modules.pullback g).map (comp2 l ψ rfl G).inv ≫
        (comp2 g l h.symm ((Scheme.Modules.pullback ψ).obj G)).hom := by
    rw [Iso.comp_inv_eq]
    simp only [Category.assoc, ← t3]
    rw [← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
  rw [squareIso_eq h', squareIso_eq a, squareIso_eq h]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Functor.map_comp,
    Category.assoc]
  rw [reassoc_of% e1, ← cancel_mono (comp2 j c rfl ((Scheme.Modules.pullback ψ).obj G)).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [e2, e3]


attribute [local instance] AlgebraicGeometry.modulesLinear famLinear famGmLinear

/-- A map of `X × 𝔸¹` with a map of `X × 𝔾_m` over it on both charts and over the coordinate of
`𝔾_m`: the data along which a configuration is pulled back (for instance `t_a × 𝟙`). -/
structure PostMap (X : Over (Spec (.of ℂ))) where
  /-- The map of `X × 𝔸¹`. -/
  ψ : fam X ⟶ fam X
  /-- The map of `X × 𝔾_m`. -/
  ψg : famGm X ⟶ famGm X
  zero : ψg ≫ chart X (T 1) = chart X (T 1) ≫ ψ
  inf : ψg ≫ chart X (T (-1)) = chart X (T (-1)) ≫ ψ
  gmA : ψg ≫ famGmA X = famGmA X

variable (P : PostMap X)

theorem PostMap.gmA' : P.ψg ≫ famGmA X =
    famGmA X ≫ Spec.map (CommRingCat.ofHom (RingHom.id (LaurentPolynomial ℂ))) := by
  rw [CommRingCat.ofHom_id, Spec.map_id, Category.comp_id, P.gmA]

/-- **The pull-back of a configuration** along a `PostMap`. -/
def pullConfig (C : Config X) : Config X where
  G₀ := (Scheme.Modules.pullback P.ψ).obj C.G₀
  G₁ := (Scheme.Modules.pullback P.ψ).obj C.G₁
  Y₀ := (Scheme.Modules.pullback P.ψ).map C.Y₀
  Y₁ := (Scheme.Modules.pullback P.ψ).map C.Y₁
  glue := squareIso P.zero C.G₀ ≪≫ (Scheme.Modules.pullback P.ψg).mapIso C.glue ≪≫
    (squareIso P.inf C.G₁).symm
  m := C.m
  rel := by
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Functor.mapIso_hom,
      Functor.mapIso_inv, Category.assoc]
    rw [reassoc_of% (squareIso_inv_naturality P.inf C.Y₁), Iso.inv_hom_id_assoc,
      ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc C.glue.hom, C.rel,
      PencilEndFibre.pullback_map_smul (famGmA X) (famGmA X) P.ψg _ P.gmA',
      Linear.smul_comp, Linear.comp_smul, RingHom.id_apply,
      ← reassoc_of% (squareIso_hom_naturality P.zero C.Y₀), Iso.hom_inv_id, Category.comp_id]
  qc₀ := have := C.qc₀; Stacks.AlgebraicGeometry.AffineBaseChange.isQuasicoherent_pullback _ _
  qc₁ := have := C.qc₁; Stacks.AlgebraicGeometry.AffineBaseChange.isQuasicoherent_pullback _ _
  ft₀ := Stacks.Modules.isFiniteType_pullback _ C.G₀ C.ft₀


section PostLine

variable {S : Type} [CommRing S] (L : Line X S)

/-- **The image of a line** under a `PostMap`. -/
def postLine : Line X S where
  l := L.l ≫ P.ψ
  lg := L.lg ≫ P.ψg
  zero := by rw [Category.assoc, P.zero, ← Category.assoc, L.zero, Category.assoc]
  inf := by rw [Category.assoc, P.inf, ← Category.assoc, L.inf, Category.assoc]
  gmA := by
    obtain ⟨χ, hχ, hT⟩ := L.gmA
    exact ⟨χ, by rw [Category.assoc, P.gmA, hχ], hT⟩

theorem line_post_glue (C : Config X) :
    ((postLine P L).glue C).hom ≫
        (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (chartZero S)))).map
          (comp2 L.l P.ψ rfl C.G₀).inv =
      (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (chartInf S)))).map
          (comp2 L.l P.ψ rfl C.G₁).inv ≫ (L.glue (pullConfig P C)).hom := by
  have hz' : (L.lg ≫ P.ψg) ≫ chart X (T 1) =
      Spec.map (CommRingCat.ofHom (chartZero S)) ≫ (L.l ≫ P.ψ) := (postLine P L).zero
  have hi' : (L.lg ≫ P.ψg) ≫ chart X (T (-1)) =
      Spec.map (CommRingCat.ofHom (chartInf S)) ≫ (L.l ≫ P.ψ) := (postLine P L).inf
  have pz := squareIso_post L.zero P.zero hz' C.G₀
  have pi := squareIso_post L.inf P.inf hi' C.G₁
  have nat := comp2_naturality L.lg P.ψg rfl C.glue.inv
  have pz' : (comp2 L.lg P.ψg rfl ((Scheme.Modules.pullback (chart X (T 1))).obj C.G₀)).inv ≫
      (Scheme.Modules.pullback L.lg).map (squareIso P.zero C.G₀).inv ≫
        (squareIso L.zero ((Scheme.Modules.pullback P.ψ).obj C.G₀)).inv =
      (squareIso hz' C.G₀).inv ≫
        (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (chartZero S)))).map
          (comp2 L.l P.ψ rfl C.G₀).inv := by
    rw [← cancel_epi (squareIso hz' C.G₀).hom, reassoc_of% pz, Iso.hom_inv_id_assoc,
      Iso.hom_inv_id, Category.comp_id]
  have nat' : (comp2 L.lg P.ψg rfl ((Scheme.Modules.pullback (chart X (T (-1)))).obj C.G₁)).inv ≫
      (Scheme.Modules.pullback L.lg).map ((Scheme.Modules.pullback P.ψg).map C.glue.inv) =
      (Scheme.Modules.pullback (L.lg ≫ P.ψg)).map C.glue.inv ≫
        (comp2 L.lg P.ψg rfl ((Scheme.Modules.pullback (chart X (T 1))).obj C.G₀)).inv := by
    rw [Iso.inv_comp_eq, ← reassoc_of% nat, Iso.hom_inv_id, Category.comp_id]
  simp only [Line.glue, pullConfig, postLine, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv,
    Functor.mapIso_hom, Functor.mapIso_inv, Functor.map_comp, Category.assoc]
  rw [← reassoc_of% pi, ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.id_comp, reassoc_of% nat', pz']

/-- **(M2), general form.** The restriction of `C` to the image of a line is the restriction of
the pull-back of `C` to the line. -/
def postLineEquiv (C : Config X) :
    LineEquiv ((postLine P L).gluing C) (L.gluing (pullConfig P C)) where
  e₀ := (gammaEquiv (comp2 L.l P.ψ rfl C.G₀).symm).restrictScalars S
  e₁ := (gammaEquiv (comp2 L.l P.ψ rfl C.G₁).symm).restrictScalars S
  e₀₁ := gammaEquiv
    ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (chartZero S)))).mapIso
      (comp2 L.l P.ψ rfl C.G₀).symm)
  h₀ a := (unitTop_naturality _ _ a).symm
  h₁ b := by
    rw [Line.gluing_res₁_apply, Line.gluing_res₁_apply]
    refine (ConcreteCategory.congr_hom (congrArg (fun k => Scheme.Modules.Hom.app k ⊤)
      (line_post_glue P L C)) _).trans ?_
    exact congrArg ((L.glue (pullConfig P C)).hom.app ⊤) (unitTop_naturality _ _ b).symm

end PostLine

end Pull

/-! ### (M2) Translation by a `ℂ`-point -/

section Translate

variable [GrpObj X] (a : unitOver ⟶ X)

theorem translate_hom : (translate X a).left ≫ X.hom = X.hom := Over.w _

/-- `t_a × 𝟙` on `X × 𝔸¹` and on `X × 𝔾_m`. -/
def transPost : PostMap X where
  ψ := pullback.lift (famX X ≫ (translate X a).left) (famA X)
    (by rw [Category.assoc, translate_hom, pullback.condition])
  ψg := pullback.lift (famGmX X ≫ (translate X a).left) (famGmA X)
    (by rw [Category.assoc, translate_hom, pullback.condition])
  zero := by
    apply pullback.hom_ext
    · simp only [Category.assoc, chart_famX, pullback.lift_fst, chart_famX_assoc]
    · simp only [Category.assoc, chart_famA, pullback.lift_snd, pullback.lift_snd_assoc]
  inf := by
    apply pullback.hom_ext
    · simp only [Category.assoc, chart_famX, pullback.lift_fst, chart_famX_assoc]
    · simp only [Category.assoc, chart_famA, pullback.lift_snd, pullback.lift_snd_assoc]
  gmA := pullback.lift_snd _ _ _

open scoped CategoryTheory.MonObj in
/-- **The line through `z · a` is the image under `t_a × 𝟙` of the line through `z`.** -/
theorem lineAtPt_mul (z : unitOver ⟶ X) :
    lineAtPt (z * a) = postLine (transPost a) (lineAtPt z) := by
  have hz : z.left ≫ (translate X a).left = (z * a).left := by
    rw [← Over.comp_left, KL.comp_translate]
  apply SpecLocus.Line.ext'
  · apply pullback.hom_ext
    · simp only [lineAtPt, lineThrough, postLine, transPost, Category.assoc, pullback.lift_fst,
        lineAt_famX_assoc, lineAt_famX, hz]
    · simp only [lineAtPt, lineThrough, postLine, transPost, Category.assoc, pullback.lift_snd,
        lineAt_famA]
  · apply pullback.hom_ext
    · simp only [lineAtPt, lineThrough, postLine, transPost, Category.assoc, pullback.lift_fst,
        lineGmAt_famGmX_assoc, lineGmAt_famGmX, hz]
    · simp only [lineAtPt, lineThrough, postLine, transPost, Category.assoc, pullback.lift_snd,
        lineGmAt_famGmA]

/-- **(M2)** The translate `t_a^* C` of a configuration. -/
abbrev translateConfig (C : Config X) : Config X := pullConfig (transPost a) C

/-- **(M2)** The restriction of `C` to the line through `z · a` is the restriction of `t_a^* C`
to the line through `z`. -/
def translateLineEquiv (C : Config X) (z : unitOver ⟶ X) :
    LineEquiv ((lineAtPt (z * a)).gluing C) ((lineAtPt z).gluing (translateConfig a C)) :=
  (lineAtPt_mul a z) ▸ postLineEquiv (transPost a) (lineAtPt z) C

end Translate

/-! ### Conjugating the matrix by a constant invertible matrix -/

section MatAct

variable {B : Type*} [CommRing B] {P : Type*} [AddCommGroup P] [Module B P]

/-- A `2 × 2` matrix of scalars acting on pairs. -/
def matAct (g : Matrix (Fin 2) (Fin 2) B) : (Fin 2 → P) →ₗ[B] (Fin 2 → P) :=
  LinearMap.pi fun i => ∑ j, g i j • LinearMap.proj j

theorem matAct_apply (g : Matrix (Fin 2) (Fin 2) B) (v : Fin 2 → P) (i : Fin 2) :
    matAct g v i = ∑ j, g i j • v j := by
  simp [matAct]

theorem matAct_mul (g h : Matrix (Fin 2) (Fin 2) B) (v : Fin 2 → P) :
    matAct g (matAct h v) = matAct (g * h) v := by
  funext i
  simp only [matAct_apply, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

theorem matAct_one (v : Fin 2 → P) : matAct (1 : Matrix (Fin 2) (Fin 2) B) v = v := by
  funext i
  simp [matAct_apply, Matrix.one_apply]

/-- `matAct g` intertwines `N ⊗ 1 - 1 ⊗ y` and `N' ⊗ 1 - 1 ⊗ y` when `N' g = g N`. -/
theorem twMap_matAct (N N' g : Matrix (Fin 2) (Fin 2) B) (y : P →ₗ[B] P) (h : N' * g = g * N)
    (v : Fin 2 → P) : twMap N' y (matAct g v) = matAct g (twMap N y v) := by
  funext i
  simp only [twMap_apply, matAct_apply, map_sum, map_smul, Finset.smul_sum, smul_sub,
    Finset.sum_sub_distrib, smul_smul]
  congr 1
  have h' := congrFun (congrFun h i)
  simp only [Matrix.mul_apply] at h'
  calc ∑ x, ∑ i_1, (N' i x * g x i_1) • v i_1 = ∑ i_1, (∑ x, N' i x * g x i_1) • v i_1 := by
        rw [Finset.sum_comm]; simp only [Finset.sum_smul]
    _ = ∑ i_1, (∑ x, g i x * N x i_1) • v i_1 := by simp only [h']
    _ = ∑ x, ∑ i_1, (g i x * N x i_1) • v i_1 := by
        rw [Finset.sum_comm]; simp only [Finset.sum_smul]

/-- The isomorphism of cokernels. -/
def twQuotConj (N N' g h : Matrix (Fin 2) (Fin 2) B) (y : P →ₗ[B] P) (hN : N' * g = g * N)
    (hgh : g * h = 1) (hhg : h * g = 1) : TwQuot N y ≃ₗ[B] TwQuot N' y :=
  Submodule.Quotient.equiv _ _
    { matAct g with
      invFun := matAct h
      left_inv := fun v => by
        change matAct h (matAct g v) = v
        rw [matAct_mul, hhg, matAct_one]
      right_inv := fun v => by
        change matAct g (matAct h v) = v
        rw [matAct_mul, hgh, matAct_one] } (by
    change Submodule.map (matAct g) (LinearMap.range (twMap N y)) = _
    rw [← LinearMap.range_comp]
    have : matAct g ∘ₗ twMap N y = twMap N' y ∘ₗ matAct g :=
      LinearMap.ext fun v => (twMap_matAct N N' g y hN v).symm
    rw [this, LinearMap.range_comp, LinearMap.range_eq_top.2 fun v =>
      ⟨matAct h v, by rw [matAct_mul, hgh, matAct_one]⟩, Submodule.map_top])

theorem twQuotConj_mk (N N' g h : Matrix (Fin 2) (Fin 2) B) (y : P →ₗ[B] P)
    (hN : N' * g = g * N) (hgh : g * h = 1) (hhg : h * g = 1) (v : Fin 2 → P) :
    twQuotConj N N' g h y hN hgh hhg (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (matAct g v) := rfl

variable {B' : Type*} [CommRing B'] {P' : Type*} [AddCommGroup P'] [Module B' P'] {σ : B →+* B'}

theorem piMap_matAct (f : P →ₛₗ[σ] P') (g : Matrix (Fin 2) (Fin 2) B) (v : Fin 2 → P) :
    piMap f (matAct g v) = matAct (g.map σ) (piMap f v) := by
  funext i
  simp [matAct_apply, map_smulₛₗ]

end MatAct

section ConjLocus

open Polynomial

variable {m : ℕ} (g h : Matrix (Fin 2) (Fin 2) ℂ) (N : Matrix (Fin 2) (Fin 2) ℂ[X])

theorem natDegree_conjC_le (hN : ∀ i j, (N i j).natDegree ≤ m) (i j : Fin 2) :
    ((g.map Polynomial.C * N * h.map Polynomial.C) i j).natDegree ≤ m := by
  simp only [Matrix.mul_apply, Matrix.map_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun b _ => ?_
  refine (Polynomial.natDegree_mul_C_le _ _).trans ?_
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun a _ => ?_
  exact (Polynomial.natDegree_C_mul_le _ _).trans (hN a b)

theorem reflect_conj (a b : ℂ) (p : ℂ[X]) :
    Polynomial.reflect m (Polynomial.C a * p * Polynomial.C b) =
      Polynomial.C a * Polynomial.reflect m p * Polynomial.C b := by
  rw [mul_assoc, mul_comm p, ← mul_assoc, ← Polynomial.C_mul, Polynomial.reflect_C_mul,
    Polynomial.C_mul]
  ring

theorem map_reflect_conj :
    (g.map Polynomial.C * N * h.map Polynomial.C).map (Polynomial.reflect m) =
      g.map Polynomial.C * N.map (Polynomial.reflect m) * h.map Polynomial.C := by
  ext1 i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two, add_mul, Polynomial.reflect_add,
    reflect_conj]

variable (hN : ∀ i j, (N i j).natDegree ≤ m) (hgh : g * h = 1) (hhg : h * g = 1)

include hN hhg in
theorem mat_conj_comm : mat m (coeffs m (g.map Polynomial.C * N * h.map Polynomial.C)) *
    g.map Polynomial.C = g.map Polynomial.C * mat m (coeffs m N) := by
  rw [mat_coeffs m _ (natDegree_conjC_le g h N hN), mat_coeffs m _ hN, Matrix.mul_assoc,
    ← Matrix.map_mul, hhg, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]

include hN hhg in
theorem matInf_conj_comm : matInf m (coeffs m (g.map Polynomial.C * N * h.map Polynomial.C)) *
    g.map Polynomial.C = g.map Polynomial.C * matInf m (coeffs m N) := by
  rw [matInf_eq_reflect, matInf_eq_reflect, mat_coeffs m _ (natDegree_conjC_le g h N hN),
    mat_coeffs m _ hN, map_reflect_conj, Matrix.mul_assoc, ← Matrix.map_mul, hhg,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]

theorem matGm_eq_map (c : Fin (dim m) → ℂ) : matGm m c = (mat m c).map (chartZero ℂ) := by
  ext1 i j
  rw [Matrix.map_apply, chartZero_mat, one_mul]

include hN hhg in
theorem matGm_conj_comm : matGm m (coeffs m (g.map Polynomial.C * N * h.map Polynomial.C)) *
    g.map LaurentPolynomial.C = g.map LaurentPolynomial.C * matGm m (coeffs m N) := by
  have hC : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      (M.map Polynomial.C).map (chartZero ℂ) = M.map LaurentPolynomial.C := fun M => by
    ext1 i j
    simp [chartZero_apply]
  rw [matGm_eq_map, matGm_eq_map, ← hC, ← Matrix.map_mul, ← Matrix.map_mul,
    mat_conj_comm g h N hN hhg]

end ConjLocus

section ConjEquiv

open Polynomial

variable {m : ℕ} {P₀ P₁ P₀₁ : Type*} [AddCommGroup P₀] [Module ℂ[X] P₀] [Module ℂ P₀]
  [IsScalarTower ℂ ℂ[X] P₀] [AddCommGroup P₁] [Module ℂ[X] P₁] [Module ℂ P₁]
  [IsScalarTower ℂ ℂ[X] P₁] [AddCommGroup P₀₁] [Module ℂ[T;T⁻¹] P₀₁]
  {G : LineGluing ℂ P₀ P₁ P₀₁} (E : G.SpecEnd m)
  (g h : Matrix (Fin 2) (Fin 2) ℂ) (N : Matrix (Fin 2) (Fin 2) ℂ[X])
  (hN : ∀ i j, (N i j).natDegree ≤ m) (hgh : g * h = 1) (hhg : h * g = 1)

theorem map_mul_eq_one {B : Type*} [CommRing B] (φ : ℂ →+* B) {g h : Matrix (Fin 2) (Fin 2) ℂ}
    (hgh : g * h = 1) : g.map φ * h.map φ = 1 := by
  rw [← Matrix.map_mul, hgh, Matrix.map_one _ (map_zero _) (map_one _)]

theorem map_C_chartZero : (g.map Polynomial.C).map (chartZero ℂ) = g.map LaurentPolynomial.C := by
  ext1 i j
  simp [chartZero_apply]

theorem map_C_chartInf : (g.map Polynomial.C).map (chartInf ℂ) = g.map LaurentPolynomial.C := by
  ext1 i j
  simp only [Matrix.map_apply, Polynomial.C_eq_algebraMap, chartInf_algebraMap,
    LaurentPolynomial.C_eq_algebraMap]

/-- **Conjugating the matrix by a constant invertible `g`**: `g ⊗ 1` maps the relations of one
cokernel onto those of the other, on each chart. -/
def specTwistConj :
    LineEquiv (G.specTwist E (coeffs m N))
      (G.specTwist E (coeffs m (g.map Polynomial.C * N * h.map Polynomial.C))) where
  e₀ := (twQuotConj _ _ _ _ E.y₀ (mat_conj_comm g h N hN hhg) (map_mul_eq_one _ hgh)
    (map_mul_eq_one _ hhg)).restrictScalars ℂ
  e₁ := (twQuotConj _ _ _ _ E.y₁ (matInf_conj_comm g h N hN hhg) (map_mul_eq_one _ hgh)
    (map_mul_eq_one _ hhg)).restrictScalars ℂ
  e₀₁ := twQuotConj _ _ _ _ E.y₀₁ (matGm_conj_comm g h N hN hhg) (map_mul_eq_one _ hgh)
    (map_mul_eq_one _ hhg)
  h₀ x := by
    induction x using Submodule.Quotient.induction_on with
    | H v =>
      rw [LinearEquiv.restrictScalars_apply, twQuotConj_mk, LineGluing.specTwist_res₀_mk,
        LineGluing.specTwist_res₀_mk, twQuotConj_mk, piMap_matAct, map_C_chartZero]
  h₁ x := by
    induction x using Submodule.Quotient.induction_on with
    | H v =>
      rw [LinearEquiv.restrictScalars_apply, twQuotConj_mk, LineGluing.specTwist_res₁_mk,
        LineGluing.specTwist_res₁_mk, twQuotConj_mk, piMap_matAct, map_C_chartInf]

end ConjEquiv

/-- **The locus does not see a constant change of basis**:
`C(g N g⁻¹) = C(N)` for every constant invertible `g`. -/
theorem cLocus_conj (C : Config X) (N : Matrix (Fin 2) (Fin 2) (Polynomial ℂ))
    (hN : ∀ i j, (N i j).natDegree ≤ C.m) (g : Matrix (Fin 2) (Fin 2) ℂ) (hg : IsUnit g.det)
    (d : ℤ) :
    cLocus C (coeffs C.m (g.map Polynomial.C * N * g⁻¹.map Polynomial.C)) d =
      cLocus C (coeffs C.m N) d := by
  ext a
  exact ((specTwistConj _ g g⁻¹ N hN (Matrix.mul_nonsing_inv g hg)
    (Matrix.nonsing_inv_mul g hg)).twist d).nontrivial_H1_iff.symm

/-- `C_t = Z(t)` as sets: the range of the closed immersion is the support. -/
theorem range_curveι [GrpObj X] (L : X.left.Modules) (t : Γ(L, ⊤)) :
    Set.range (curveι L t).base =
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).support :=
  AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι _

/-! ### The relation in the form of `Count.LocusRelation` -/

/-- **(M2) assembled**: a `LineEquiv` with the translate on every line gives `LinesIso` for
`τ = (· * a)`. -/
def linesIso_mul [GrpObj X] (a : unitOver ⟶ X) (C C' : Config X) (N : Fin (dim C'.m) → ℂ)
    (h : ∀ z : unitOver ⟶ X, LineEquiv ((lineAtPt z).gluing (translateConfig a C))
      (((lineAtPt z).gluing C').specTwist ((lineAtPt z).specEnd C') N)) :
    LinesIso C C' (· * a) N :=
  fun z => (translateLineEquiv a C z).trans (h z)

section Pencil

open Module Stacks.Zeta

attribute [local instance] AlgebraicGeometry.modulesLinear famLinear famGmLinear

variable [GrpObj X] [IsAbelianVariety ℂ X] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- **H4 in the form of `Count.LocusRelation`, at one point `a`.** For the Lazarsfeld–Mukai
pencil (hypotheses of `preimage_curve_eq_cLocus_lmE`), a reference configuration `C'` and a
matrix `N` (entries of degree `≤ C'.m`) such that, on every line, the translate
`t_a^* (Config.ofPencil …)` is the `N`-twist of `C'`, the locus of every constant conjugate of
`N` is the translate `{y | y · a ∈ Z(t)}`. -/
theorem cLocus_conj_eq_translate_lmE (hdim : topologicalKrullDim X.left = 2)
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
    (q φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hq : q ≠ 0) (hφ : ∀ c : ℂ, φ ≠ c • q)
    [(lmE _ s).IsQuasicoherent] [(pushedLineBundle L t (K - D)).IsQuasicoherent]
    (hQ : (pushedLineBundle L t (K - D)).IsFiniteType) (h : ∀ l : ℂ, Epi (φ - l • q))
    (h' : ∀ l : ℂ, Epi (q - l • φ)) (Y₀ : kernel (pencilFamily φ q) ⟶ kernel (pencilFamily φ q))
    (Y₁ : kernel (pencilFamilyInfty φ q) ⟶ kernel (pencilFamilyInfty φ q)) (m : ℕ)
    (rel : (glueIso hQ φ q h h').hom ≫ (Scheme.Modules.pullback (chart X (T (-1)))).map Y₁ ≫
        (glueIso hQ φ q h h').inv =
      (T (-(m : ℤ)) : LaurentPolynomial ℂ) • (Scheme.Modules.pullback (chart X (T 1))).map Y₀)
    [(kernel (pencilFamily φ q)).IsQuasicoherent] [(kernel (pencilFamilyInfty φ q)).IsQuasicoherent]
    (hft : (kernel (pencilFamily φ q)).IsFiniteType) (C' : Config X) (a : unitOver ⟶ X)
    (N : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) (hN : ∀ i j, (N i j).natDegree ≤ C'.m)
    (e : ∀ z : unitOver ⟶ X, LineEquiv
      ((lineAtPt z).gluing (translateConfig a (Config.ofPencil φ q hQ h h' Y₀ Y₁ m rel hft)))
      (((lineAtPt z).gluing C').specTwist ((lineAtPt z).specEnd C') (coeffs C'.m N)))
    (g : Matrix (Fin 2) (Fin 2) ℂ) (hg : IsUnit g.det) :
    cLocus C' (coeffs C'.m (g.map Polynomial.C * N * g⁻¹.map Polynomial.C)) (-1) =
      {y | KLVanish.pointOf X (y * a) ∈
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).support} := by
  rw [cLocus_conj C' N hN g hg, ← preimage_curve_eq_cLocus_lmE hdim hamp n hn hh0 hNS t D K hKc
    s hD hs h2 q φ hq hφ hQ h h' Y₀ Y₁ m rel hft C' (· * a) (coeffs C'.m N)
    (linesIso_mul a _ C' _ e), range_curveι]
  rfl

end Pencil

end AbelianPetri.Spectral.Reconstruct
