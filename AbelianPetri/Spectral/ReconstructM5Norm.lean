/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.ReconstructM5Translate
import AbelianPetri.Spectral.ReconstructM5LineMatrix
import AbelianPetri.Spectral.ReconstructM5TwistInv

/-!
# M5, (4) + (5): the normalisation reduced to `{0} × Σ`

A first form of (4) + (5), which asked for every M5 pair for the data `Config.Normalisation` of
`nonempty_configIso_of_charts` with no fibre hypothesis, was **not** satisfiable and has been
removed: the field `k` of `Config.Normalisation` is an isomorphism of the eigen-quotients over a
quadratic cover `X × S` of `X × 𝔾_m`; `(1, y)` a basis with `y² = f` makes `X × S` the overlap of
`X × Σ`, so `k` restricts to isomorphisms of the fibres `ℒ_σ ≅ ℛ_σ` at every point of the
overlap. For the pair of the wrong sign (`c₀ ↦ negBasis c₀`, which that form quantified over,
`normalForms_negBasis`) these fibres are `ℒ_σ` and `ℒ_{ισ}`, not isomorphic at a general `σ`
(referee 2026-12-06, §2): no `k` exists. With the fibre hypotheses of `HM5Pair` the data exist
(referee §4.2). Moreover `k`, `inv`, `S`, `p`, `y`, `o` and `hcompat` need not be
supplied: they are constructed here from the fibre hypotheses and from chart isomorphisms
`ν₀`, `ν₁` along the zero sections that are the two charts of ONE isomorphism on `{0} × Σ`.

## Proved here

* Naturality of the eigen-quotient isomorphisms in morphisms of pairs: `baseChangeIso`,
  `compIso'`, `scaleIso'` (versions of `compIso`, `scaleIso` without `eqToHom` transport).
* For abstract charts over an overlap (`Generic`): `gIso₀`, `gIso₁` (the eigen-quotient over the
  overlap as the pull-back of the chart eigen-quotients), `zIso₀`, `zIso₁` (the same along the
  zero section), `zeroGlue` (the gluing along the zero section), and
  `map_glue_comp_eq_of_zeroGlue`: if `ν₀`, `ν₁` commute with the two `zeroGlue`, any two chart
  morphisms normalised by `ν₀`, `ν₁` satisfy the overlap equality `h0` of `Config.Iso.ofCharts`
  along the zero section.
* The overlap `X × Spec B₀₁ ⟶ X × 𝔾_m` is an affine quadratic cover (`isQuadraticCover_toFamGm`)
  with `y² = f` (`overlap_chartY_mul_self`), `ovY_sq`, `pullback_ovY`, `ovY_comm`.
* `configZeroGlue`, `Config.ZeroNormalisation` (the weakest form of (4) + (5)), and
  `nonempty_normalisation_of_zero`: `Config.ZeroNormalisation C C' f` plus `Y₀² = f`,
  invertibility on the chart `l` and isomorphic fibres there give `Config.Normalisation C C' f
  (f.reflect (2 m))`, with `S = Spec B₀₁`, `o = 0`, `k` from the chart isomorphism of
  `existsUnique_pairIso_chart`.
* `nonempty_configIso_translate_twist_zero`, `M5ZeroAt` (the normalisation on `{0} × Σ` for every
  M5 pair WITH the fibre hypotheses of `HM5Pair`), `m5At_of_inputs_zero`,
  `m5At_of_twistInvertible_zero`, `splitThinPoint_of_twistInvertible_zero`, and with (2b)
  discharged (`ReconstructM5TwistInv.twistInvertible`): `m5At_of_m5Zero`,
  `splitThinPoint_of_m5Zero`, `petri_pencils_degree_gMinusOne_of_m5Zero` — Petri for pencils in
  degree `g - 1` from `M5ZeroAt` alone.

## Not proved here

* `M5ZeroAt X L n x` itself: for a sign-matched M5 pair, chart isomorphisms `ν₀`, `ν₁` of the
  restrictions of the eigen-quotients to `{0} × Spec B_i` commuting with `configZeroGlue`. The
  mathematics (referee §4.2): both restrictions are `P_{N_a}` on `Σ` — for `t_a^* P'` by the line
  matrix at `a`; for the reference by the line matrix at `a₀` followed by
  `β(v, w) = det(N₀ v, w) + y det(v, w)`, `P_{N₀} ⊗ P_{-N₀} ⊗ π^* 𝒪(-m) ≅ 𝒪_Σ`. Missing: the
  identification of `chartQuot` along the zero section with the module `(ℂ[l]², N)` over `B_i`
  (N9′.3), compatibly with `configZeroGlue`, and the twist calculus on `Σ`.
* The unsatisfiability of the removed first form is argued above, not formalised (it needs a
  pencil).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open Stacks.RegularSequence (globalSmulCenter pullback_map_globalSmulCenter)
open scoped CategoryTheory.MonObj

noncomputable section

namespace AbelianPetri.Spectral.Reconstruct

open SpecLocus PencilFamily PencilChart PencilEnd LaurentPolynomial EigenQuotient
open PencilEndRestrict ProductSigma DoubleCover NormaliseOverlap

attribute [local instance] specInst polyInst polyTower laurentInst laurentTower
attribute [local instance] AlgebraicGeometry.modulesLinear famLinear famGmLinear

section Naturality

variable {V W : Scheme.{0}} (p : V ⟶ W) (y : Γ(V, ⊤))
  {G G' : W.Modules} {Y : G ⟶ G} {Y' : G' ⟶ G'} (h : G ⟶ G') (hh : Y ≫ h = h ≫ Y')

theorem baseChangeIso_hom_naturality {P : Scheme.{0}} (j : P ⟶ V) :
    (Scheme.Modules.pullback j).map (map p y h hh) ≫ (baseChangeIso p y j G' Y').hom =
      (baseChangeIso p y j G Y).hom ≫ map (j ≫ p) (j.appTop.hom y) h hh := by
  rw [← cancel_epi ((Scheme.Modules.pullback j).map (proj p y Y)), ← Functor.map_comp_assoc,
    proj_map, Functor.map_comp_assoc, pullback_map_proj_baseChangeIso_hom,
    pullback_map_proj_baseChangeIso_hom_assoc, proj_map]
  exact ((Scheme.Modules.pullbackComp j p).hom.naturality_assoc h _)

/-- `compIso` along a morphism equal to the composite, without transport. -/
def compIso' {W' : Scheme.{0}} (k : V ⟶ W') (p' : W' ⟶ W) {q : V ⟶ W} (hq : k ≫ p' = q)
    (G : W.Modules) (Y : G ⟶ G) :
    eigenQuot q y G Y ≅
      eigenQuot k y ((Scheme.Modules.pullback p').obj G) ((Scheme.Modules.pullback p').map Y) :=
  cokernel.mapIso _ _
    ((Scheme.Modules.pullbackCongr hq.symm ≪≫ (Scheme.Modules.pullbackComp k p').symm).app G)
    ((Scheme.Modules.pullbackCongr hq.symm ≪≫ (Scheme.Modules.pullbackComp k p').symm).app G) (by
      rw [eigenMap, eigenMap, Preadditive.sub_comp, Preadditive.comp_sub]
      congr 1
      · exact ((Scheme.Modules.pullbackCongr hq.symm ≪≫
          (Scheme.Modules.pullbackComp k p').symm).hom.naturality Y)
      · exact globalSmul_comm _ _)

@[reassoc]
theorem proj_compIso'_hom {W' : Scheme.{0}} (k : V ⟶ W') (p' : W' ⟶ W) {q : V ⟶ W}
    (hq : k ≫ p' = q) (G : W.Modules) (Y : G ⟶ G) :
    proj q y Y ≫ (compIso' y k p' hq G Y).hom =
      (Scheme.Modules.pullbackCongr hq.symm ≪≫ (Scheme.Modules.pullbackComp k p').symm).hom.app G
        ≫ proj k y ((Scheme.Modules.pullback p').map Y) :=
  cokernel.π_desc _ _ _

theorem compIso'_hom_naturality {W' : Scheme.{0}} (k : V ⟶ W') (p' : W' ⟶ W) {q : V ⟶ W}
    (hq : k ≫ p' = q) :
    map q y h hh ≫ (compIso' y k p' hq G' Y').hom =
      (compIso' y k p' hq G Y).hom ≫ map k y ((Scheme.Modules.pullback p').map h)
        (by rw [← Functor.map_comp, hh, Functor.map_comp]) := by
  rw [← cancel_epi (proj q y Y), proj_map_assoc, proj_compIso'_hom, proj_compIso'_hom_assoc,
    proj_map]
  exact ((Scheme.Modules.pullbackCongr hq.symm ≪≫
    (Scheme.Modules.pullbackComp k p').symm).hom.naturality_assoc h _)

/-- `scaleIso` for a function equal to `u * y`, without transport. -/
def scaleIso' (u u' : Γ(V, ⊤)) (hu : u * u' = 1) {y₀ : Γ(V, ⊤)} (hy : y₀ = u * y)
    {G : W.Modules} (Y Y' : G ⟶ G)
    (h : (Scheme.Modules.pullback p).map Y' =
      (Scheme.Modules.pullback p).map Y ≫ (globalSmulCenter V u).app _) :
    eigenQuot p y₀ G Y' ≅ eigenQuot p y G Y :=
  cokernel.mapIso _ _ (smulIso u u' hu _) (Iso.refl _) (by
    subst hy
    change _ ≫ 𝟙 _ = (globalSmulCenter V u).app _ ≫ _
    rw [Category.comp_id, eigenMap, eigenMap, h, Preadditive.comp_sub,
      ← PencilChart.globalSmulCenter_mul_app y u, globalSmul_comm u ((globalSmulCenter V y).app _),
      globalSmul_comm u ((Scheme.Modules.pullback p).map Y)])

@[reassoc]
theorem proj_scaleIso'_hom (u u' : Γ(V, ⊤)) (hu : u * u' = 1) {y₀ : Γ(V, ⊤)}
    (hy : y₀ = u * y) {G : W.Modules} (Y Y' : G ⟶ G)
    (h : (Scheme.Modules.pullback p).map Y' =
      (Scheme.Modules.pullback p).map Y ≫ (globalSmulCenter V u).app _) :
    proj p y₀ Y' ≫ (scaleIso' p y u u' hu hy Y Y' h).hom = proj p y Y := by
  refine (cokernel.π_desc _ _ _).trans ?_
  exact Category.id_comp _

theorem scaleIso'_hom_naturality (u u' : Γ(V, ⊤)) (hu : u * u' = 1) {y₀ : Γ(V, ⊤)}
    (hy : y₀ = u * y) {Z : G ⟶ G} {Z' : G' ⟶ G'}
    (hz : (Scheme.Modules.pullback p).map Z =
      (Scheme.Modules.pullback p).map Y ≫ (globalSmulCenter V u).app _)
    (hz' : (Scheme.Modules.pullback p).map Z' =
      (Scheme.Modules.pullback p).map Y' ≫ (globalSmulCenter V u).app _)
    (hZ : Z ≫ h = h ≫ Z') :
    map p y₀ h hZ ≫ (scaleIso' p y u u' hu hy Y' Z' hz').hom =
      (scaleIso' p y u u' hu hy Y Z hz).hom ≫ map p y h hh := by
  rw [← cancel_epi (proj p y₀ Z), proj_map_assoc, proj_scaleIso'_hom,
    proj_scaleIso'_hom_assoc, proj_map]

end Naturality

section Origin

variable (X : Over (Spec (.of ℂ)))

theorem lift_origin_left_comp_baseMap {T S : Over (Spec (.of ℂ))} (g : T ⟶ S)
    (o : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    (lift (toUnit T ≫ o) (𝟙 T)).left ≫ baseMap X.hom g.left S.hom (Over.w g) =
      g.left ≫ (lift (toUnit S ≫ o) (𝟙 S)).left := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, baseMap_fst, Category.assoc]
    change (lift (toUnit T ≫ o) (𝟙 T)).left ≫ (fst X T).left =
      g.left ≫ ((lift (toUnit S ≫ o) (𝟙 S)).left ≫ (fst X S).left)
    rw [← Over.comp_left, lift_fst, ← Over.comp_left, lift_fst, ← Over.comp_left,
      ← Category.assoc, toUnit_unique (g ≫ toUnit S) (toUnit T)]
  · rw [Category.assoc, baseMap_snd, Category.assoc]
    change ((lift (toUnit T ≫ o) (𝟙 T)).left ≫ (snd X T).left) ≫ g.left =
      g.left ≫ ((lift (toUnit S ≫ o) (𝟙 S)).left ≫ (snd X S).left)
    rw [← Over.comp_left, lift_snd, ← Over.comp_left, ← Over.comp_left, lift_snd,
      Category.id_comp, Over.id_left, Category.comp_id]

end Origin


theorem inv_naturality_of_hom {𝒞 : Type*} [Category 𝒞] {A B A' B' : 𝒞} (a : A ≅ B) (a' : A' ≅ B')
    (u : A ⟶ A') (v : B ⟶ B') (w : u ≫ a'.hom = a.hom ≫ v) : v ≫ a'.inv = a.inv ≫ u := by
  rw [Iso.eq_inv_comp, ← Category.assoc, ← w, Category.assoc, Iso.hom_inv_id, Category.comp_id]

section Overlap

variable {X : Over (Spec (.of ℂ))} [GrpObj X] (f : Polynomial ℂ)

/-- The zero section `{0} × Spec B₀₁ ⟶ X × Spec B₀₁`. -/
abbrev zeroOv : (overlapBase f).left ⟶ (X ⊗ overlapBase f).left :=
  (lift (toUnit (overlapBase f) ≫ η[X]) (𝟙 (overlapBase f))).left

theorem zeroOv_overlapTo₀ :
    zeroOv (X := X) f ≫ overlapTo₀ X (f := f) = (ov₀ f).left ≫ zeroSec (X := X) f :=
  lift_origin_left_comp_baseMap X (ov₀ f) η[X]

theorem zeroOv_overlapTo₁ (m : ℕ) (hf : f.natDegree ≤ 2 * m) :
    zeroOv (X := X) f ≫ overlapTo₁ X m hf =
      (ov₁ m hf).left ≫ zeroSec (X := X) (f.reflect (2 * m)) :=
  lift_origin_left_comp_baseMap X (ov₁ m hf) η[X]


section Generic

/-! The comparison on the overlap, for abstract charts: `p : V ⟶ M` the quadratic cover of the
overlap, `c₀, c₁ : M ⟶ W` the two inclusions of the overlap, `q_i : V_i ⟶ W` the charts,
`o_i : V ⟶ V_i`, and the zero sections `z`, `s_i` with `a_i : S ⟶ S_i`. -/

variable {W M V V₀ V₁ S S₀ S₁ : Scheme.{0}} {c₀ c₁ : M ⟶ W} {p : V ⟶ M} {q₀ : V₀ ⟶ W}
  {q₁ : V₁ ⟶ W} (y₀ : Γ(V₀, ⊤)) (y₁ : Γ(V₁, ⊤)) {o₀ : V ⟶ V₀} {o₁ : V ⟶ V₁}
  (h₀ : p ≫ c₀ = o₀ ≫ q₀) (h₁ : p ≫ c₁ = o₁ ≫ q₁) {z : S ⟶ V} {s₀ : S₀ ⟶ V₀} {s₁ : S₁ ⟶ V₁}
  {a₀ : S ⟶ S₀} {a₁ : S ⟶ S₁} (hz₀ : z ≫ o₀ = a₀ ≫ s₀) (hz₁ : z ≫ o₁ = a₁ ≫ s₁)
  {u u' : Γ(V, ⊤)} (hu : u * u' = 1) (hy : o₀.appTop.hom y₀ = u * o₁.appTop.hom y₁)

/-- Chart `0` over the overlap. -/
def gIso₀ (G : W.Modules) (Y : G ⟶ G) :
    eigenQuot p (o₀.appTop.hom y₀) ((Scheme.Modules.pullback c₀).obj G)
        ((Scheme.Modules.pullback c₀).map Y) ≅
      (Scheme.Modules.pullback o₀).obj (eigenQuot q₀ y₀ G Y) :=
  (compIso' _ p c₀ h₀ G Y).symm ≪≫ (baseChangeIso q₀ y₀ o₀ G Y).symm

theorem gIso₀_hom_naturality {G G' : W.Modules} {Y : G ⟶ G} {Y' : G' ⟶ G'} (h : G ⟶ G')
    (hh : Y ≫ h = h ≫ Y') :
    map p (o₀.appTop.hom y₀) ((Scheme.Modules.pullback c₀).map h)
        (by rw [← Functor.map_comp, hh, Functor.map_comp]) ≫ (gIso₀ y₀ h₀ G' Y').hom =
      (gIso₀ y₀ h₀ G Y).hom ≫ (Scheme.Modules.pullback o₀).map (map q₀ y₀ h hh) := by
  simp only [gIso₀, Iso.trans_hom, Iso.symm_hom]
  rw [reassoc_of% (inv_naturality_of_hom _ _ _ _ (compIso'_hom_naturality _ h hh p c₀ h₀)),
    inv_naturality_of_hom _ _ _ _ (baseChangeIso_hom_naturality q₀ y₀ h hh o₀), Category.assoc]

/-- Chart `∞` over the overlap, for an endomorphism `Y'` of `c₁^* G` with `p^* Y' = u p^* Y`. -/
def gIso₁ (G : W.Modules) (Y : G ⟶ G) (Y' : (Scheme.Modules.pullback c₁).obj G ⟶
      (Scheme.Modules.pullback c₁).obj G)
    (hY' : (Scheme.Modules.pullback p).map Y' = (Scheme.Modules.pullback p).map
      ((Scheme.Modules.pullback c₁).map Y) ≫ (globalSmulCenter V u).app _) :
    eigenQuot p (o₀.appTop.hom y₀) ((Scheme.Modules.pullback c₁).obj G) Y' ≅
      (Scheme.Modules.pullback o₁).obj (eigenQuot q₁ y₁ G Y) :=
  scaleIso' p (o₁.appTop.hom y₁) u u' hu hy _ Y' hY' ≪≫
    (compIso' _ p c₁ h₁ G Y).symm ≪≫ (baseChangeIso q₁ y₁ o₁ G Y).symm

theorem gIso₁_hom_naturality {G G' : W.Modules} {Y : G ⟶ G} {Y' : G' ⟶ G'} (h : G ⟶ G')
    (hh : Y ≫ h = h ≫ Y')
    {Z : (Scheme.Modules.pullback c₁).obj G ⟶ (Scheme.Modules.pullback c₁).obj G}
    {Z' : (Scheme.Modules.pullback c₁).obj G' ⟶ (Scheme.Modules.pullback c₁).obj G'}
    (hZ : (Scheme.Modules.pullback p).map Z = (Scheme.Modules.pullback p).map
      ((Scheme.Modules.pullback c₁).map Y) ≫ (globalSmulCenter V u).app _)
    (hZ' : (Scheme.Modules.pullback p).map Z' = (Scheme.Modules.pullback p).map
      ((Scheme.Modules.pullback c₁).map Y') ≫ (globalSmulCenter V u).app _)
    (hc : Z ≫ (Scheme.Modules.pullback c₁).map h = (Scheme.Modules.pullback c₁).map h ≫ Z') :
    map p (o₀.appTop.hom y₀) ((Scheme.Modules.pullback c₁).map h) hc ≫
        (gIso₁ y₀ y₁ h₁ hu hy G' Y' Z' hZ').hom =
      (gIso₁ y₀ y₁ h₁ hu hy G Y Z hZ).hom ≫ (Scheme.Modules.pullback o₁).map (map q₁ y₁ h hh) := by
  simp only [gIso₁, Iso.trans_hom, Iso.symm_hom]
  rw [reassoc_of% (scaleIso'_hom_naturality p _ _ (by rw [← Functor.map_comp, hh,
      Functor.map_comp]) u u' hu hy hZ hZ' hc),
    reassoc_of% (inv_naturality_of_hom _ _ _ _ (compIso'_hom_naturality _ h hh p c₁ h₁)),
    inv_naturality_of_hom _ _ _ _ (baseChangeIso_hom_naturality q₁ y₁ h hh o₁)]
  simp only [Category.assoc]

/-- Chart `0` along the zero section of the overlap. -/
def zIso₀ (G : W.Modules) (Y : G ⟶ G) :
    (Scheme.Modules.pullback z).obj (eigenQuot p (o₀.appTop.hom y₀)
        ((Scheme.Modules.pullback c₀).obj G) ((Scheme.Modules.pullback c₀).map Y)) ≅
      (Scheme.Modules.pullback a₀).obj ((Scheme.Modules.pullback s₀).obj (eigenQuot q₀ y₀ G Y)) :=
  (Scheme.Modules.pullback z).mapIso (gIso₀ y₀ h₀ G Y) ≪≫
    (Scheme.Modules.pullbackComp z o₀).app _ ≪≫ (Scheme.Modules.pullbackCongr hz₀).app _ ≪≫
    ((Scheme.Modules.pullbackComp a₀ s₀).app _).symm

theorem zIso₀_hom_naturality {G G' : W.Modules} {Y : G ⟶ G} {Y' : G' ⟶ G'} (h : G ⟶ G')
    (hh : Y ≫ h = h ≫ Y') :
    (Scheme.Modules.pullback z).map (map p (o₀.appTop.hom y₀) ((Scheme.Modules.pullback c₀).map h)
        (by rw [← Functor.map_comp, hh, Functor.map_comp])) ≫ (zIso₀ y₀ h₀ hz₀ G' Y').hom =
      (zIso₀ y₀ h₀ hz₀ G Y).hom ≫
        (Scheme.Modules.pullback a₀).map ((Scheme.Modules.pullback s₀).map (map q₀ y₀ h hh)) := by
  simp only [zIso₀, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_hom, Iso.app_inv]
  rw [← Functor.map_comp_assoc, gIso₀_hom_naturality y₀ h₀ h hh, Functor.map_comp_assoc]
  have e1 := (Scheme.Modules.pullbackComp z o₀).hom.naturality (map q₀ y₀ h hh)
  have e2 := (Scheme.Modules.pullbackCongr hz₀).hom.naturality (map q₀ y₀ h hh)
  have e3 := (Scheme.Modules.pullbackComp a₀ s₀).inv.naturality (map q₀ y₀ h hh)
  simp only [Functor.comp_map] at e1 e3
  simp only [Category.assoc]
  rw [reassoc_of% e1, reassoc_of% e2, e3]

/-- Chart `∞` along the zero section of the overlap. -/
def zIso₁ (G : W.Modules) (Y : G ⟶ G) (Y' : (Scheme.Modules.pullback c₁).obj G ⟶
      (Scheme.Modules.pullback c₁).obj G)
    (hY' : (Scheme.Modules.pullback p).map Y' = (Scheme.Modules.pullback p).map
      ((Scheme.Modules.pullback c₁).map Y) ≫ (globalSmulCenter V u).app _) :
    (Scheme.Modules.pullback z).obj (eigenQuot p (o₀.appTop.hom y₀)
        ((Scheme.Modules.pullback c₁).obj G) Y') ≅
      (Scheme.Modules.pullback a₁).obj ((Scheme.Modules.pullback s₁).obj (eigenQuot q₁ y₁ G Y)) :=
  (Scheme.Modules.pullback z).mapIso (gIso₁ y₀ y₁ h₁ hu hy G Y Y' hY') ≪≫
    (Scheme.Modules.pullbackComp z o₁).app _ ≪≫ (Scheme.Modules.pullbackCongr hz₁).app _ ≪≫
    ((Scheme.Modules.pullbackComp a₁ s₁).app _).symm

theorem zIso₁_hom_naturality {G G' : W.Modules} {Y : G ⟶ G} {Y' : G' ⟶ G'} (h : G ⟶ G')
    (hh : Y ≫ h = h ≫ Y')
    {Z : (Scheme.Modules.pullback c₁).obj G ⟶ (Scheme.Modules.pullback c₁).obj G}
    {Z' : (Scheme.Modules.pullback c₁).obj G' ⟶ (Scheme.Modules.pullback c₁).obj G'}
    (hZ : (Scheme.Modules.pullback p).map Z = (Scheme.Modules.pullback p).map
      ((Scheme.Modules.pullback c₁).map Y) ≫ (globalSmulCenter V u).app _)
    (hZ' : (Scheme.Modules.pullback p).map Z' = (Scheme.Modules.pullback p).map
      ((Scheme.Modules.pullback c₁).map Y') ≫ (globalSmulCenter V u).app _)
    (hc : Z ≫ (Scheme.Modules.pullback c₁).map h = (Scheme.Modules.pullback c₁).map h ≫ Z') :
    (Scheme.Modules.pullback z).map (map p (o₀.appTop.hom y₀) ((Scheme.Modules.pullback c₁).map h)
        hc) ≫ (zIso₁ y₀ y₁ h₁ hz₁ hu hy G' Y' Z' hZ').hom =
      (zIso₁ y₀ y₁ h₁ hz₁ hu hy G Y Z hZ).hom ≫
        (Scheme.Modules.pullback a₁).map ((Scheme.Modules.pullback s₁).map (map q₁ y₁ h hh)) := by
  simp only [zIso₁, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_hom, Iso.app_inv]
  rw [← Functor.map_comp_assoc, gIso₁_hom_naturality y₀ y₁ h₁ hu hy h hh hZ hZ' hc,
    Functor.map_comp_assoc]
  have e1 := (Scheme.Modules.pullbackComp z o₁).hom.naturality (map q₁ y₁ h hh)
  have e2 := (Scheme.Modules.pullbackCongr hz₁).hom.naturality (map q₁ y₁ h hh)
  have e3 := (Scheme.Modules.pullbackComp a₁ s₁).inv.naturality (map q₁ y₁ h hh)
  simp only [Functor.comp_map] at e1 e3
  simp only [Category.assoc]
  rw [reassoc_of% e1, reassoc_of% e2, e3]

/-- **The gluing along the zero section of the overlap**: for `(G₀, Y₀)`, `(G₁, Y₁)` glued by
`glue` over `M` (with `glue^{-1} p^* Y₀ glue = Y'`, `p^* Y' = u p^* Y₁`), the isomorphism of the
restrictions of the two eigen-quotients to `S`, through `S_0` and `S_1`. -/
def zeroGlue {G₀ G₁ : W.Modules} (Y₀ : G₀ ⟶ G₀) (Y₁ : G₁ ⟶ G₁)
    (glue : (Scheme.Modules.pullback c₀).obj G₀ ≅ (Scheme.Modules.pullback c₁).obj G₁)
    (Y' : (Scheme.Modules.pullback c₁).obj G₁ ⟶ (Scheme.Modules.pullback c₁).obj G₁)
    (hg : (Scheme.Modules.pullback c₀).map Y₀ ≫ glue.hom = glue.hom ≫ Y')
    (hY' : (Scheme.Modules.pullback p).map Y' = (Scheme.Modules.pullback p).map
      ((Scheme.Modules.pullback c₁).map Y₁) ≫ (globalSmulCenter V u).app _) :
    (Scheme.Modules.pullback a₀).obj ((Scheme.Modules.pullback s₀).obj (eigenQuot q₀ y₀ G₀ Y₀)) ≅
      (Scheme.Modules.pullback a₁).obj ((Scheme.Modules.pullback s₁).obj (eigenQuot q₁ y₁ G₁ Y₁)) :=
  (zIso₀ y₀ h₀ hz₀ G₀ Y₀).symm ≪≫
    (Scheme.Modules.pullback z).mapIso (mapIso p (o₀.appTop.hom y₀) glue hg) ≪≫
    zIso₁ y₀ y₁ h₁ hz₁ hu hy G₁ Y₁ Y' hY'

theorem map_glue_zIso₁ {G₀ G₁ : W.Modules} (Y₀ : G₀ ⟶ G₀) (Y₁ : G₁ ⟶ G₁)
    (glue : (Scheme.Modules.pullback c₀).obj G₀ ≅ (Scheme.Modules.pullback c₁).obj G₁)
    (Y' : (Scheme.Modules.pullback c₁).obj G₁ ⟶ (Scheme.Modules.pullback c₁).obj G₁)
    (hg : (Scheme.Modules.pullback c₀).map Y₀ ≫ glue.hom = glue.hom ≫ Y')
    (hY' : (Scheme.Modules.pullback p).map Y' = (Scheme.Modules.pullback p).map
      ((Scheme.Modules.pullback c₁).map Y₁) ≫ (globalSmulCenter V u).app _) :
    (Scheme.Modules.pullback z).map (map p (o₀.appTop.hom y₀) glue.hom hg) ≫
        (zIso₁ y₀ y₁ h₁ hz₁ hu hy G₁ Y₁ Y' hY').hom =
      (zIso₀ y₀ h₀ hz₀ G₀ Y₀).hom ≫
        (zeroGlue y₀ y₁ h₀ h₁ hz₀ hz₁ hu hy Y₀ Y₁ glue Y' hg hY').hom := by
  simp only [zeroGlue, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.hom_inv_id_assoc]
  rfl

/-- **The compatibility of normalised chart maps on the overlap, from the zero section.** Two
pairs glued over `M`, morphisms `e₀`, `e₁` of the charts whose restrictions to the zero sections
are `ν₀`, `ν₁`: if `ν₀`, `ν₁` commute with the two `zeroGlue`, the two morphisms
`glue ≫ e₁` and `e₀ ≫ glue'` agree along `z`. -/
theorem map_glue_comp_eq_of_zeroGlue {G₀ G₁ G₀' G₁' : W.Modules} {Y₀ : G₀ ⟶ G₀}
    {Y₁ : G₁ ⟶ G₁} {Y₀' : G₀' ⟶ G₀'} {Y₁' : G₁' ⟶ G₁'}
    (glue : (Scheme.Modules.pullback c₀).obj G₀ ≅ (Scheme.Modules.pullback c₁).obj G₁)
    (glue' : (Scheme.Modules.pullback c₀).obj G₀' ≅ (Scheme.Modules.pullback c₁).obj G₁')
    {Z : (Scheme.Modules.pullback c₁).obj G₁ ⟶ (Scheme.Modules.pullback c₁).obj G₁}
    {Z' : (Scheme.Modules.pullback c₁).obj G₁' ⟶ (Scheme.Modules.pullback c₁).obj G₁'}
    (hg : (Scheme.Modules.pullback c₀).map Y₀ ≫ glue.hom = glue.hom ≫ Z)
    (hg' : (Scheme.Modules.pullback c₀).map Y₀' ≫ glue'.hom = glue'.hom ≫ Z')
    (hZ : (Scheme.Modules.pullback p).map Z = (Scheme.Modules.pullback p).map
      ((Scheme.Modules.pullback c₁).map Y₁) ≫ (globalSmulCenter V u).app _)
    (hZ' : (Scheme.Modules.pullback p).map Z' = (Scheme.Modules.pullback p).map
      ((Scheme.Modules.pullback c₁).map Y₁') ≫ (globalSmulCenter V u).app _)
    (e₀ : G₀ ⟶ G₀') (he₀ : Y₀ ≫ e₀ = e₀ ≫ Y₀') (e₁ : G₁ ⟶ G₁') (he₁ : Y₁ ≫ e₁ = e₁ ≫ Y₁')
    (hZe : Z ≫ (Scheme.Modules.pullback c₁).map e₁ = (Scheme.Modules.pullback c₁).map e₁ ≫ Z')
    (ν₀ : (Scheme.Modules.pullback s₀).obj (eigenQuot q₀ y₀ G₀ Y₀) ⟶
      (Scheme.Modules.pullback s₀).obj (eigenQuot q₀ y₀ G₀' Y₀'))
    (ν₁ : (Scheme.Modules.pullback s₁).obj (eigenQuot q₁ y₁ G₁ Y₁) ⟶
      (Scheme.Modules.pullback s₁).obj (eigenQuot q₁ y₁ G₁' Y₁'))
    (hν₀ : (Scheme.Modules.pullback s₀).map (map q₀ y₀ e₀ he₀) = ν₀)
    (hν₁ : (Scheme.Modules.pullback s₁).map (map q₁ y₁ e₁ he₁) = ν₁)
    (hcomp : (zeroGlue y₀ y₁ h₀ h₁ hz₀ hz₁ hu hy Y₀ Y₁ glue Z hg hZ).hom ≫
        (Scheme.Modules.pullback a₁).map ν₁ =
      (Scheme.Modules.pullback a₀).map ν₀ ≫
        (zeroGlue y₀ y₁ h₀ h₁ hz₀ hz₁ hu hy Y₀' Y₁' glue' Z' hg' hZ').hom)
    (H₁ : (Scheme.Modules.pullback c₀).map Y₀ ≫
        (glue.hom ≫ (Scheme.Modules.pullback c₁).map e₁) =
      (glue.hom ≫ (Scheme.Modules.pullback c₁).map e₁) ≫ Z')
    (H₂ : (Scheme.Modules.pullback c₀).map Y₀ ≫
        ((Scheme.Modules.pullback c₀).map e₀ ≫ glue'.hom) =
      ((Scheme.Modules.pullback c₀).map e₀ ≫ glue'.hom) ≫ Z') :
    (Scheme.Modules.pullback z).map (map p (o₀.appTop.hom y₀) _ H₁) =
      (Scheme.Modules.pullback z).map (map p (o₀.appTop.hom y₀) _ H₂) := by
  rw [← map_comp p _ glue.hom hg _ hZe,
    ← map_comp p _ ((Scheme.Modules.pullback c₀).map e₀)
      (by rw [← Functor.map_comp, he₀, Functor.map_comp]) glue'.hom hg',
    Functor.map_comp, Functor.map_comp,
    ← cancel_mono (zIso₁ y₀ y₁ h₁ hz₁ hu hy G₁' Y₁' Z' hZ').hom, Category.assoc,
    zIso₁_hom_naturality y₀ y₁ h₁ hz₁ hu hy e₁ he₁ hZ hZ' hZe,
    reassoc_of% (map_glue_zIso₁ y₀ y₁ h₀ h₁ hz₀ hz₁ hu hy Y₀ Y₁ glue Z hg hZ), hν₁, hcomp,
    Category.assoc, map_glue_zIso₁ y₀ y₁ h₀ h₁ hz₀ hz₁ hu hy Y₀' Y₁' glue' Z' hg' hZ',
    ← Category.assoc, ← Category.assoc, ← hν₀, ← zIso₀_hom_naturality y₀ h₀ hz₀ e₀ he₀]

end Generic

end Overlap


/-! ### The configuration case -/

section Config

variable {X : Over (Spec (.of ℂ))}

/-- The function `y` on `X × Spec B₀₁` is the coordinate `ω` of `B₀₁`. -/
theorem overlapTo₀_chartY (f : Polynomial ℂ) :
    (overlapTo₀ X (f := f)).appTop.hom (chartY X f) =
      (pullback.snd X.hom (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Overlap f))))).appTop.hom
        ((Scheme.ΓSpecIso (.of (Overlap f))).inv.hom QuadraticAlgebra.omega) := by
  have e : toOverlap₀ f (QuadraticAlgebra.omega : Chart₀ f) = QuadraticAlgebra.omega := by
    ext <;> simp [toOverlap₀]
  have h0 := comp_specMap_appTop (toOverlap₀ f)
    (pullback.snd X.hom (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Overlap f)))))
    (QuadraticAlgebra.omega : Chart₀ f)
  rw [e] at h0
  refine Eq.trans ?_ h0
  exact congrArg (fun k : prodOverlap X f ⟶ Spec (.of (Chart₀ f)) => k.appTop.hom
    ((Scheme.ΓSpecIso (.of (Chart₀ f))).inv.hom QuadraticAlgebra.omega))
    (baseMap_snd X.hom (overlapChart₀ f) _ overlapChart₀_algebraMap)

theorem isQuadraticCover_toFamGm (f : Polynomial ℂ) :
    IsQuadraticCover (toFamGm X (f := f)) ((overlapTo₀ X (f := f)).appTop.hom (chartY X f)) := by
  rw [overlapTo₀_chartY]
  exact isQuadraticCover_of_isPullback (Polynomial.toLaurent f)
    (isPullback_baseMap X.hom (overlapMap f) gmStr overlapMap_gmStr)

instance (f : Polynomial ℂ) : IsAffineHom (toFamGm X (f := f)) :=
  baseMap_of _ _ _ _ @IsAffineHom inferInstance

theorem overlap_chartY_mul_self (f : Polynomial ℂ) :
    (overlapTo₀ X (f := f)).appTop.hom (chartY X f) *
        (overlapTo₀ X (f := f)).appTop.hom (chartY X f) =
      (toFamGm X (f := f)).appTop.hom ((chart X (T 1)).appTop.hom (polyFn X f)) := by
  rw [← map_mul, chartY_mul_self]
  have := congrArg (fun k => k.appTop.hom (polyFn X f)) (overlapTo₀_toFam₀ X (f := f))
  simpa only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] using this

theorem gmUnit_mul_neg (f : Polynomial ℂ) (m : ℕ) :
    (toFamGm X (f := f)).appTop.hom (gmUnit X m) *
      (toFamGm X (f := f)).appTop.hom (gmUnit X (-(m : ℤ))) = 1 := by
  rw [← map_mul, gmUnit_mul, add_neg_cancel, gmUnit_zero, map_one]

theorem overlap_chartY_eq (f : Polynomial ℂ) (m : ℕ) (hf : f.natDegree ≤ 2 * m) :
    (overlapTo₀ X (f := f)).appTop.hom (chartY X f) =
      (toFamGm X (f := f)).appTop.hom (gmUnit X m) *
        (overlapTo₁ X m hf).appTop.hom (chartY X (f.reflect (2 * m))) := by
  rw [overlapTo₁_chartY X m hf, ← mul_assoc, gmUnit_mul_neg, one_mul]

/-- `p^* (ovY C) = u · p^* Y₁` on the overlap, `u = T^m`. -/
theorem pullback_ovY (f : Polynomial ℂ) (C : Config X) (m : ℕ) (hC : C.m = m) :
    (Scheme.Modules.pullback (toFamGm X (f := f))).map (ovY C) =
      (Scheme.Modules.pullback (toFamGm X (f := f))).map
          ((Scheme.Modules.pullback (chart X (T (-1)))).map C.Y₁) ≫
        (globalSmulCenter _ ((toFamGm X (f := f)).appTop.hom (gmUnit X m))).app _ := by
  rw [ovY_eq, hC, EigenQuotient.T_smul_eq, Functor.map_comp, pullback_map_globalSmulCenter]

theorem ovY_comm {C C' : Config X} (hm : C.m = C'.m) (e₁ : C.G₁ ⟶ C'.G₁)
    (h₁ : C.Y₁ ≫ e₁ = e₁ ≫ C'.Y₁) :
    ovY C ≫ (Scheme.Modules.pullback (chart X (T (-1)))).map e₁ =
      (Scheme.Modules.pullback (chart X (T (-1)))).map e₁ ≫ ovY C' := by
  rw [ovY_eq, ovY_eq, hm, Linear.smul_comp, Linear.comp_smul, ← Functor.map_comp,
    ← Functor.map_comp, h₁]

theorem ovY_sq (C : Config X) (f : Polynomial ℂ)
    (hY : C.Y₀ ≫ C.Y₀ = (globalSmulCenter (fam X) (polyFn X f)).app C.G₀) :
    ovY C ≫ ovY C =
      (globalSmulCenter (famGm X) ((chart X (T 1)).appTop.hom (polyFn X f))).app _ := by
  simp only [ovY, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Functor.map_comp_assoc, hY, pullback_map_globalSmulCenter]
  have := globalSmul_comm ((chart X (T 1)).appTop.hom (polyFn X f)) C.glue.inv
  erw [← reassoc_of% this, Iso.inv_hom_id, Category.comp_id]

variable [GrpObj X]

/-- **The gluing of a configuration along the zero section of the overlap** `{0} × Spec B₀₁`:
the restrictions to `Spec B₀₁` of the eigen-quotients of both charts along their zero sections
(through `ov₀`, `ov₁`) are identified by the gluing of the configuration. A global isomorphism on
`{0} × Σ` is a pair of chart isomorphisms commuting with these. -/
def configZeroGlue (C : Config X) (m : ℕ) (hC : C.m = m) (f : Polynomial ℂ)
    (hf : f.natDegree ≤ 2 * m) :
    (Scheme.Modules.pullback (ov₀ f).left).obj
        ((Scheme.Modules.pullback (zeroSec (X := X) f)).obj (chartQuot X f C.G₀ C.Y₀)) ≅
      (Scheme.Modules.pullback (ov₁ m hf).left).obj
        ((Scheme.Modules.pullback (zeroSec (X := X) (f.reflect (2 * m)))).obj
          (chartQuot X (f.reflect (2 * m)) C.G₁ C.Y₁)) :=
  zeroGlue (chartY X f) (chartY X (f.reflect (2 * m))) (overlapTo₀_toFam₀ X).symm
    (overlapTo₁_toFam₁ X m hf).symm (zeroOv_overlapTo₀ f) (zeroOv_overlapTo₁ f m hf)
    (gmUnit_mul_neg f m) (overlap_chartY_eq f m hf) C.Y₀ C.Y₁ C.glue (ovY C) (map_Y₀_glue C)
    (pullback_ovY f C m hC)

/-- **The normalisation, on `{0} × Σ`** (the weakest form of (4) + (5)): chart isomorphisms
`ν₀`, `ν₁` along the zero sections that commute with the two `configZeroGlue`, i.e. the two
charts of one isomorphism of the restrictions of the eigen-quotients to `{0} × Σ`. -/
structure Config.ZeroNormalisation (C C' : Config X) (f : Polynomial ℂ) where
  /-- The orders agree. -/
  hm : C.m = C'.m
  /-- The degree bound of the overlap. -/
  hf : f.natDegree ≤ 2 * C.m
  /-- The chart `l`. -/
  ν₀ : (Scheme.Modules.pullback (zeroSec (X := X) f)).obj (chartQuot X f C.G₀ C.Y₀) ≅
    (Scheme.Modules.pullback (zeroSec (X := X) f)).obj (chartQuot X f C'.G₀ C'.Y₀)
  /-- The chart `l'`. -/
  ν₁ : (Scheme.Modules.pullback (zeroSec (X := X) (f.reflect (2 * C.m)))).obj
      (chartQuot X (f.reflect (2 * C.m)) C.G₁ C.Y₁) ≅
    (Scheme.Modules.pullback (zeroSec (X := X) (f.reflect (2 * C.m)))).obj
      (chartQuot X (f.reflect (2 * C.m)) C'.G₁ C'.Y₁)
  /-- `ν₀`, `ν₁` are the charts of one isomorphism on `{0} × Σ`. -/
  compat : (configZeroGlue C C.m rfl f hf).hom ≫
      (Scheme.Modules.pullback (ov₁ C.m hf).left).map ν₁.hom =
    (Scheme.Modules.pullback (ov₀ f).left).map ν₀.hom ≫ (configZeroGlue C' C.m hm.symm f hf).hom

/-- **(4) + (5) from the normalisation on `{0} × Σ`.** For two configurations with `Y₀² = f`
whose eigen-quotients on the chart `l` are invertible and isomorphic on every `X × {τ}`, a
`Config.ZeroNormalisation` gives the data `Config.Normalisation` (with `f₁ = f.reflect (2 m)`):
the overlap `X × Spec B₀₁ ⟶ X × 𝔾_m` as the quadratic cover, the origin of `X`, and `hcompat` from
`map_glue_comp_eq_of_zeroGlue`. -/
theorem nonempty_normalisation_of_zero [IsAbelianVariety ℂ X] {C C' : Config X}
    {f : Polynomial ℂ} (hf0 : f ≠ 0)
    (hY : C.Y₀ ≫ C.Y₀ = (globalSmulCenter (fam X) (polyFn X f)).app C.G₀)
    (hY' : C'.Y₀ ≫ C'.Y₀ = (globalSmulCenter (fam X) (polyFn X f)).app C'.G₀)
    (hN₀ : Stacks.SheafOfModules.IsInvertible (X ⊗ chartBase f).left.presheaf
      (X ⊗ chartBase f).left.ringCatIsSheaf (chartQuot X f C.G₀ C.Y₀))
    (hN₀' : Stacks.SheafOfModules.IsInvertible (X ⊗ chartBase f).left.presheaf
      (X ⊗ chartBase f).left.ringCatIsSheaf (chartQuot X f C'.G₀ C'.Y₀))
    (hfib₀ : ∀ τ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ chartBase f,
      Nonempty ((Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj
          (chartQuot X f C.G₀ C.Y₀) ≅
        (Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj
          (chartQuot X f C'.G₀ C'.Y₀)))
    (ν : Config.ZeroNormalisation C C' f) :
    Nonempty (Config.Normalisation C C' f (f.reflect (2 * C.m))) := by
  have := C.qc₀
  have := C'.qc₀
  have := C'.qc₁
  obtain ⟨e₀, h₀, -, -⟩ :=
    existsUnique_pairIso_chart f hf0 C.Y₀ C'.Y₀ hY hY' hN₀ hN₀' hfib₀ ν.ν₀
  have : Stacks.Ample.IsInvertibleModule (prodChart₀ X f) (chartQuot X f C.G₀ C.Y₀) :=
    Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _ hN₀
  have : Stacks.Ample.IsInvertibleModule (prodOverlap X f)
      ((Scheme.Modules.pullback (overlapTo₀ X (f := f))).obj (chartQuot X f C.G₀ C.Y₀)) :=
    Stacks.InvertiblePullback.isInvertibleModule_schemeModulesPullback _ _
  exact ⟨{
    hm := ν.hm
    ν₀ := ν.ν₀
    ν₁ := ν.ν₁
    S := overlapBase f
    o := η[X]
    p := toFamGm X (f := f)
    isAffineHom := inferInstance
    y := (overlapTo₀ X (f := f)).appTop.hom (chartY X f)
    hq := isQuadraticCover_toFamGm f
    a := (chart X (T 1)).appTop.hom (polyFn X f)
    hy := overlap_chartY_mul_self f
    qc := Stacks.AlgebraicGeometry.AffineBaseChange.isQuasicoherent_pullback _ _
    hYo := ovY_sq C' f hY'
    inv := Stacks.AlgebraicGeometry.ProjAmpleTwist.isInvertibleModule_of_iso
      (gIso₀ (chartY X f) (overlapTo₀_toFam₀ X).symm C.G₀ C.Y₀).symm
    k := mapIso (toFamGm X (f := f)) ((overlapTo₀ X (f := f)).appTop.hom (chartY X f))
      ((Scheme.Modules.pullback (chart X (T 1))).mapIso e₀ ≪≫ C'.glue) (e₀_glue_comm e₀ h₀)
    hcompat := fun e₀' h₀' e₁ h₁ hν₀ hν₁ =>
      map_glue_comp_eq_of_zeroGlue (chartY X f) (chartY X (f.reflect (2 * C.m)))
        (overlapTo₀_toFam₀ X).symm (overlapTo₁_toFam₁ X C.m ν.hf).symm (zeroOv_overlapTo₀ f)
        (zeroOv_overlapTo₁ f C.m ν.hf) (gmUnit_mul_neg f C.m) (overlap_chartY_eq f C.m ν.hf)
        C.glue C'.glue (map_Y₀_glue C) (map_Y₀_glue C') (pullback_ovY f C C.m rfl)
        (pullback_ovY f C' C.m ν.hm.symm) e₀'.hom h₀' e₁.hom h₁ (ovY_comm ν.hm e₁.hom h₁)
        ν.ν₀.hom ν.ν₁.hom hν₀ hν₁ ν.compat _ _ }⟩

end Config

/-! ### M5 from the normalisation on `{0} × Σ` -/

section Reduction

open Stacks.AlgebraicGeometry.ReflexiveModules KLVanish DegDiv ExceptionalCurveContraction
open FibreMatrix

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]

/-- **M5 at the level of configurations, from `Config.ZeroNormalisation`**. `P'` (the pencil)
and `P` (the reference) have the same order, `Y₀² = f`, `Y₁² = f₁ = f.reflect (2 m)`, invertible
eigen-quotients with fibres in `Pic⁰`, isomorphic on every `X × {τ}`; `N_a`, `N₀` are line
matrices. Then `t_a^* P' ≅ (refConfig P a₀ N₀)^{N_a}` as soon as the normalisation on `{0} × Σ`
exists: the full data (4) + (5) are built by `nonempty_normalisation_of_zero`. -/
theorem nonempty_configIso_translate_twist_zero (hTI : TranslateInvertible X)
    (hTwI : TwistInvertible X) (hTF : TranslateFibre X) (hPZ : PicZeroTranslate X)
    (hTwF : TwistFibre X) (hLM : LineMatrixRankOne)
    (P' P : Config X) (f f₁ : Polynomial ℂ) (hf : f ≠ 0)
    (hf₁ : f₁ = f.reflect (2 * P.m))
    (hP'₀ : P'.Y₀ ≫ P'.Y₀ = f • 𝟙 _) (hP'₁ : P'.Y₁ ≫ P'.Y₁ = f₁ • 𝟙 _)
    (hP₀ : P.Y₀ ≫ P.Y₀ = f • 𝟙 _) (hP₁ : P.Y₁ ≫ P.Y₁ = f₁ • 𝟙 _)
    (hP'inv : Config.ChartsInvertible P' f f₁) (hPinv : Config.ChartsInvertible P f f₁)
    (hP'pic : Config.FibresPicZero P' f f₁) (hPpic : Config.FibresPicZero P f f₁)
    (hfib : Config.FibresIso P' P f f₁) (a a₀ : unitOver ⟶ X)
    (Na N₀ : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) (hNa : IsLineMatrix f P.m Na)
    (hN₀ : IsLineMatrix f P.m N₀)
    (ν : Config.ZeroNormalisation (translateConfig a P')
      (twistConfig (refConfig P a₀ N₀) (coeffs P.m Na)) f) :
    Nonempty (Config.Iso (translateConfig a P')
      (twistConfig (refConfig P a₀ N₀) (coeffs P.m Na))) := by
  have hf₁0 : f₁ ≠ 0 := by
    rw [hf₁, Ne, Polynomial.reflect_eq_zero_iff]
    exact hf
  obtain ⟨hra₀, hra₁⟩ := hLM f P.m Na hNa
  obtain ⟨hr0₀, hr0₁⟩ := hLM f P.m (-N₀) (isLineMatrix_neg hN₀)
  rw [← hf₁] at hra₁ hr0₁
  have hT₀ := translateConfig_Y₀_sq a₀ P f hP₀
  have hT₁ := translateConfig_Y₁_sq a₀ P f₁ hP₁
  have hR₀ := refConfig_Y₀_sq P a₀ N₀ f hP₀
  have hR₁ := refConfig_Y₁_sq P a₀ N₀ f₁ hP₁
  have hTP := hTI P a₀ f f₁ hPinv
  have hRinv : Config.ChartsInvertible (refConfig P a₀ N₀) f f₁ :=
    hTwI (translateConfig a₀ P) (coeffs P.m (-N₀)) f f₁ hf hf₁0
      (by rw [hT₀, smul_id_eq_globalSmulCenter]) (by rw [hT₁, smul_id_eq_globalSmulCenter])
      hr0₀ hr0₁ hTP
  have hfibR : Config.FibresIso (refConfig P a₀ N₀) (translateConfig a₀ P) f f₁ :=
    hTwF (translateConfig a₀ P) (coeffs P.m (-N₀)) f f₁ hr0₀ hr0₁
  have hfibC' : Config.FibresIso (twistConfig (refConfig P a₀ N₀) (coeffs P.m Na))
      (refConfig P a₀ N₀) f f₁ :=
    hTwF (refConfig P a₀ N₀) (coeffs P.m Na) f f₁ hra₀ hra₁
  have hY : (translateConfig a P').Y₀ ≫ (translateConfig a P').Y₀ =
      (globalSmulCenter (fam X) (polyFn X f)).app _ := by
    rw [translateConfig_Y₀_sq a P' f hP'₀, smul_id_eq_globalSmulCenter]
  have hY' : (twistConfig (refConfig P a₀ N₀) (coeffs P.m Na)).Y₀ ≫
      (twistConfig (refConfig P a₀ N₀) (coeffs P.m Na)).Y₀ =
      (globalSmulCenter (fam X) (polyFn X f)).app _ := by
    rw [twistConfig_Y₀_sq (refConfig P a₀ N₀) (coeffs P.m Na) f hR₀, smul_id_eq_globalSmulCenter]
  have hinv := hTI P' a f f₁ hP'inv
  have hinv' := hTwI (refConfig P a₀ N₀) (coeffs P.m Na) f f₁ hf hf₁0
    (by rw [hR₀, smul_id_eq_globalSmulCenter]) (by rw [hR₁, smul_id_eq_globalSmulCenter])
    hra₀ hra₁ hRinv
  have hfibCC : Config.FibresIso (translateConfig a P')
      (twistConfig (refConfig P a₀ N₀) (coeffs P.m Na)) f f₁ :=
    ((fibresIso_translate hTF hPZ P' f f₁ hP'pic a).trans hfib).trans
      (((fibresIso_translate hTF hPZ P f f₁ hPpic a₀).symm.trans hfibR.symm).trans hfibC'.symm)
  obtain ⟨N⟩ := nonempty_normalisation_of_zero hf hY hY' hinv.1 hinv'.1 hfibCC.1 ν
  rw [show (translateConfig a P').m = P.m from ν.hm, ← hf₁] at N
  refine N.nonempty_iso hf hf₁0 hY hY' ?_ ?_ hinv hinv' hfibCC
  · rw [translateConfig_Y₁_sq a P' f₁ hP'₁, smul_id_eq_globalSmulCenter]
  · rw [twistConfig_Y₁_sq (refConfig P a₀ N₀) (coeffs P.m Na) f₁ hR₁, smul_id_eq_globalSmulCenter]

end Reduction

section Target

open PencilIncidenceFibres SpectralLine EigenFibreClass Normalise NormaliseOverlapLM Stacks.Zeta
open FibreLine FibreMatrix

open Stacks.AlgebraicGeometry.ReflexiveModules KLVanish DegDiv ExceptionalCurveContraction
open SpectralTypesAssembly

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L] {n : ℕ}

variable (X L n) in
/-- **(4) + (5) at `x`, on `{0} × Σ`**: the normalisation `Config.ZeroNormalisation` for every
M5 pair of `SpectralTypesAssembly.M5At X L n x` whose eigen-quotients are isomorphic on every
`X × {τ}` (exactly the quantifiers of `M5At` and `HM5Pair`, fibre hypotheses included). -/
def M5ZeroAt (x : X.left) : Prop :=
  ∀ (i : ℕ × Polynomial ℂ) (P₀ : PencilAt X L n x),
    IsNormalisedOfType L (refZ X L n x) n i P₀.hQ P₀.φ P₀.q →
  ∀ (P : PencilAt X L n x), IsNormalisedOfType L (refZ X L n x) n i P.hQ P.φ P.q →
  ∀ (f f₁ : Polynomial ℂ)
    (b₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily P₀.φ P₀.q))))
    (b₁ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamilyInfty P₀.φ P₀.q)))),
    Count.NormalForms P₀.hQ P₀.φ P₀.q P₀.hepi P₀.hepi' b₀ f b₁ f₁ i.1 → monicOf f = i.2 →
  ∀ [(kernel (pencilFamily P₀.φ P₀.q)).IsQuasicoherent]
    [(kernel (pencilFamilyInfty P₀.φ P₀.q)).IsQuasicoherent]
    (hft : (kernel (pencilFamily P₀.φ P₀.q)).IsFiniteType)
    [(kernel (pencilFamily P.φ P.q)).IsQuasicoherent]
    [(kernel (pencilFamilyInfty P.φ P.q)).IsQuasicoherent]
    (hft' : (kernel (pencilFamily P.φ P.q)).IsFiniteType)
    (x₀ : Spec (.of ℂ) ⟶ X.left) (hx₀ : x₀ ≫ X.hom = 𝟙 _) (U₀ : X.left.Opens)
    (hxU₀ : Set.range x₀.base ⊆ U₀)
    (hU₀ : ∀ D' : ClosedPoint
        (Stacks.RegularSectionSequence.zeroScheme X.left L P₀.t).subscheme →₀ ℤ,
      IsZero ((Scheme.Modules.pullback U₀.ι).obj (pushedLineBundle L P₀.t D')))
    (β : Module.Basis (Fin 2) ℂ (fibreAt x₀ (lmE _ P₀.s)))
    (c₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily P₀.φ P₀.q))))
    (c₁ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamilyInfty P₀.φ P₀.q))))
    (hc : Count.NormalForms P₀.hQ P₀.φ P₀.q P₀.hepi P₀.hepi' c₀ f c₁ f₁ i.1)
    (b₀' : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily P.φ P.q))))
    (b₁' : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamilyInfty P.φ P.q))))
    (hb : Count.NormalForms P.hQ P.φ P.q P.hepi P.hepi' b₀' f b₁' f₁ i.1),
    (∀ τ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ chartBase f,
      Nonempty ((Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj
        (chartQuot X f (kernel (pencilFamily P.φ P.q))
          (endLin (R := Polynomial ℂ) _ (b₀' 1))) ≅
      (Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj
        (chartQuot X f (kernel (pencilFamily P₀.φ P₀.q))
          (endLin (R := Polynomial ℂ) _ (c₀ 1))))) →
    (∀ τ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ chartBase f₁,
      Nonempty ((Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj
        (chartQuot X f₁ (kernel (pencilFamilyInfty P.φ P.q))
          (endLin (R := Polynomial ℂ) _ (b₁' 1))) ≅
      (Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj
        (chartQuot X f₁ (kernel (pencilFamilyInfty P₀.φ P₀.q))
          (endLin (R := Polynomial ℂ) _ (c₁ 1))))) →
    ∀ (a : unitOver ⟶ X) (U : X.left.Opens) (hxU : Set.range a.left.base ⊆ U)
    (hU : IsZero ((Scheme.Modules.pullback U.ι).obj (pushedLineBundle L P.t (P.K - P.D))))
    (b : Module.Basis (Fin 2) ℂ (fibreAt a.left (lmE _ P.s))),
    Nonempty (Config.ZeroNormalisation
      (translateConfig a (Config.ofPencil P.φ P.q P.hQ P.hepi P.hepi'
        (endLin (R := Polynomial ℂ) _ (b₀' 1)) (endLin (R := Polynomial ℂ) _ (b₁' 1)) i.1
        hb.2.2.2.2.2.2.2 hft'))
      (twistConfig (refConfig (Config.ofPencil P₀.φ P₀.q P₀.hQ P₀.hepi P₀.hepi'
          (endLin (R := Polynomial ℂ) _ (c₀ 1)) (endLin (R := Polynomial ℂ) _ (c₁ 1)) i.1
          hc.2.2.2.2.2.2.2 hft) (Over.homMk x₀ hx₀)
          (lineMatrix P₀.φ P₀.q x₀ hx₀ U₀ hxU₀ (hU₀ _) P₀.hQ P₀.hepi P₀.hepi' β
            (endLin (R := Polynomial ℂ) _ (c₀ 1))))
        (coeffs i.1 (lineMatrix P.φ P.q a.left (Over.w a) U hxU hU P.hQ P.hepi P.hepi' b
          (endLin (R := Polynomial ℂ) _ (b₀' 1))))) f)

/-- **M5 at `x` from the inputs (2)–(3) and the normalisation on `{0} × Σ`**:
`SpectralTypesAssembly.M5At X L n x`, the one hypothesis of `splitThinPoint_of_m5At` /
`petri_pencils_degree_gMinusOne_of_m5At`, from the statements (2a), (2b), (3a)–(3d) of
`ReconstructM5Plan` and `M5ZeroAt X L n x`. -/
theorem m5At_of_inputs_zero (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
      c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
        (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
        Faltings.picZero ℂ X)
    (hTI : TranslateInvertible X) (hTwI : TwistInvertible X) (hTF : TranslateFibre X)
    (hPZ : PicZeroTranslate X) (hTwF : TwistFibre X) (hLM : LineMatrixRankOne) (x : X.left)
    (hNorm : M5ZeroAt X L n x) : M5At X L n x := by
  intro i P₀ hT₀ P hT f f₁ b₀ b₁ hNF hmon _ _ hft _ _ hft' x₀ hx₀ U₀ hxU₀ hU₀ β
    c₀ c₁ hc b₀' b₁' hb hfib₀ hfib₁ a U hxU hU b
  obtain ⟨hc₀, hcf, hc₁, hcf₁, hf0, hfd, hrefl, hcrel⟩ := hc
  obtain ⟨hb₀, hbf, hb₁, hbf₁, -, -, -, hbrel⟩ := hb
  have I := chartQuot_lmE hdim hamp n hn hh0 hNS P₀.t P₀.D P₀.K P₀.hKc P₀.s P₀.hD P₀.hs P₀.h2
    P₀.q P₀.φ P₀.hq P₀.hφ P₀.hQ P₀.hepi P₀.hepi' c₀ f c₁ f₁ i.1 hc₀ hcf hc₁ hcf₁ hfd hcrel
  have I' := chartQuot_lmE hdim hamp n hn hh0 hNS P.t P.D P.K P.hKc P.s P.hD P.hs P.h2
    P.q P.φ P.hq P.hφ P.hQ P.hepi P.hepi' b₀' f b₁' f₁ i.1 hb₀ hbf hb₁ hbf₁ hfd hbrel
  have hNa := lineMatrix_lmE hdim hamp n hn hh0 hNS P.t P.D P.K P.hKc P.s P.hD P.hs P.h2 P.j
    P.q P.w P.hS P.φ P.hq P.hφ P.hdeg P.hg P.hQ P.hepi P.hepi' b₀' f b₁' f₁ i.1 hb₀ hbf hb₁ hbf₁
    hbrel a.left (Over.w a) U hxU hU b
  have hN₀ := lineMatrix_lmE hdim hamp n hn hh0 hNS P₀.t P₀.D P₀.K P₀.hKc P₀.s P₀.hD P₀.hs P₀.h2
    P₀.j P₀.q P₀.w P₀.hS P₀.φ P₀.hq P₀.hφ P₀.hdeg P₀.hg P₀.hQ P₀.hepi P₀.hepi' c₀ f c₁ f₁ i.1
    hc₀ hcf hc₁ hcf₁ hcrel x₀ hx₀ U₀ hxU₀ (hU₀ _) β
  refine nonempty_configIso_translate_twist_zero hTI hTwI hTF hPZ hTwF hLM
    (Config.ofPencil P.φ P.q P.hQ P.hepi P.hepi' (endLin (R := Polynomial ℂ) _ (b₀' 1))
      (endLin (R := Polynomial ℂ) _ (b₁' 1)) i.1 hbrel hft')
    (Config.ofPencil P₀.φ P₀.q P₀.hQ P₀.hepi P₀.hepi' (endLin (R := Polynomial ℂ) _ (c₀ 1))
      (endLin (R := Polynomial ℂ) _ (c₁ 1)) i.1 hcrel hft) f f₁ hf0 hrefl
    (ofPencil_Y₀_sq P.φ P.q P.hQ P.hepi P.hepi' hft' (b₀' 1) _ i.1 _ f hbf)
    (ofPencil_Y₁_sq P.φ P.q P.hQ P.hepi P.hepi' hft' _ (b₁' 1) i.1 _ f₁ hbf₁)
    (ofPencil_Y₀_sq P₀.φ P₀.q P₀.hQ P₀.hepi P₀.hepi' hft (c₀ 1) _ i.1 _ f hcf)
    (ofPencil_Y₁_sq P₀.φ P₀.q P₀.hQ P₀.hepi P₀.hepi' hft _ (c₁ 1) i.1 _ f₁ hcf₁)
    ⟨I'.1, I'.2.1⟩ ⟨I.1, I.2.1⟩ ⟨fun τ => ?_, fun τ => ?_⟩ ⟨fun τ => ?_, fun τ => ?_⟩
    ⟨hfib₀, hfib₁⟩ a (Over.homMk x₀ hx₀) _ _ hNa hN₀
    (hNorm i P₀ hT₀ P hT f f₁ b₀ b₁ hNF hmon hft hft' x₀ hx₀ U₀ hxU₀ hU₀ β c₀ c₁
      ⟨hc₀, hcf, hc₁, hcf₁, hf0, hfd, hrefl, hcrel⟩ b₀' b₁'
      ⟨hb₀, hbf, hb₁, hbf₁, hf0, hfd, hrefl, hbrel⟩ hfib₀ hfib₁ a U hxU hU b).some
  · obtain ⟨Q, hQ, -, hp, -, -, e⟩ := exists_picZero_fibre_chartQuot hdim hamp n hn hh0 hNS P.t
      P.D P.K P.hKc P.s P.hD P.hs P.h2 P.q P.φ P.hq P.hφ P.hQ P.hepi b₀' f hb₀ hbf τ
    exact ⟨Q, hQ, hp, e⟩
  · obtain ⟨Q, hQ, -, hp, -, -, e⟩ := exists_picZero_fibre_chartQuot_infty hdim hamp n hn hh0 hNS
      P.t P.D P.K P.hKc P.s P.hD P.hs P.h2 P.q P.φ P.hq P.hφ P.hQ P.hepi' b₁' f₁ hb₁ hbf₁ τ
    exact ⟨Q, hQ, hp, e⟩
  · obtain ⟨Q, hQ, -, hp, -, -, e⟩ := exists_picZero_fibre_chartQuot hdim hamp n hn hh0 hNS P₀.t
      P₀.D P₀.K P₀.hKc P₀.s P₀.hD P₀.hs P₀.h2 P₀.q P₀.φ P₀.hq P₀.hφ P₀.hQ P₀.hepi c₀ f hc₀ hcf τ
    exact ⟨Q, hQ, hp, e⟩
  · obtain ⟨Q, hQ, -, hp, -, -, e⟩ := exists_picZero_fibre_chartQuot_infty hdim hamp n hn hh0 hNS
      P₀.t P₀.D P₀.K P₀.hKc P₀.s P₀.hD P₀.hs P₀.h2 P₀.q P₀.φ P₀.hq P₀.hφ P₀.hQ P₀.hepi' c₁ f₁
      hc₁ hcf₁ τ
    exact ⟨Q, hQ, hp, e⟩

end Target

section Inputs

open Stacks.AlgebraicGeometry.ReflexiveModules KLVanish DegDiv ExceptionalCurveContraction
open SpectralTypesAssembly DegreeGMinusOne IncidenceRational Rigidity

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L] {n : ℕ}
  (hdim : topologicalKrullDim X.left = 2) (hamp : Scheme.Modules.IsAmple X.left L)
  (hn : 2 ≤ n) (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
  (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
    c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
      (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
      Faltings.picZero ℂ X)

include hdim hamp hn hh0 hNS

/-- **M5 at `x`, up to (2b) and the normalisation on `{0} × Σ`.** -/
theorem m5At_of_twistInvertible_zero (hTwI : TwistInvertible X) (x : X.left)
    (hNorm : M5ZeroAt X L n x) : M5At X L n x :=
  m5At_of_inputs_zero hdim hamp hn hh0 hNS (translateInvertible X) hTwI (translateFibre X)
    (picZeroTranslate X) (twistFibre X) lineMatrixRankOne x hNorm

/-- **`SplitThinPoint`, up to (2b) and the normalisation on `{0} × Σ`** at every non-rational
point. -/
theorem splitThinPoint_of_twistInvertible_zero (hTwI : TwistInvertible X)
    (hNorm : ∀ x : X.left, IsNonRationalPoint X x → M5ZeroAt X L n x) :
    SplitThinPoint X L n :=
  splitThinPoint_of_m5At hdim hamp hn hh0 hNS fun x hx =>
    m5At_of_twistInvertible_zero hdim hamp hn hh0 hNS hTwI x (hNorm x hx)

/-- **M5 at `x` from the normalisation on `{0} × Σ` alone.** -/
theorem m5At_of_m5Zero (x : X.left) (hNorm : M5ZeroAt X L n x) : M5At X L n x :=
  m5At_of_twistInvertible_zero hdim hamp hn hh0 hNS (twistInvertible X) x hNorm

/-- **`SplitThinPoint` from the normalisation on `{0} × Σ`** at every non-rational point. -/
theorem splitThinPoint_of_m5Zero
    (hNorm : ∀ x : X.left, IsNonRationalPoint X x → M5ZeroAt X L n x) :
    SplitThinPoint X L n :=
  splitThinPoint_of_twistInvertible_zero hdim hamp hn hh0 hNS (twistInvertible X) hNorm

/-- **Petri for pencils in degree `g - 1` from the normalisation on `{0} × Σ`** at every
non-rational point. -/
theorem petri_pencils_degree_gMinusOne_of_m5Zero
    (hNorm : ∀ x : X.left, IsNonRationalPoint X x → M5ZeroAt X L n x) :
    Generically X L n (fun t =>
      IsSmoothCurveOfGenus X L t (n + 1) ∧ ∀ d : ℕ, PetriCondition' (curveOf X L t) 1 d) :=
  petri_pencils_degree_gMinusOne_of_m5At hdim hamp hn hh0 hNS fun x hx =>
    m5At_of_m5Zero hdim hamp hn hh0 hNS x (hNorm x hx)

end Inputs

end AbelianPetri.Spectral.Reconstruct
