/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.ReconstructM5ZeroPlan

/-!
# `M5ZeroAt`, input `PtPull`

The input `PtPull` of `ReconstructM5ZeroPlan.m5ZeroAt_of_inputs`: for `g : X ⟶ X` over `ℂ`,
the eigen-quotients of the pulled-back configuration `(g × 𝟙)^* C` along the slice `{x} × Σ`
are those of `C` along `{x ≫ g} × Σ`, compatibly with the gluings `ptGlue`.

## Proved here

* Coherence of pull-backs of modules, through `comp2`: `comp2_comp2_congr`, `squareIso_stack`,
  and `coh_chart` (the base change along `Ψ` of one chart square seen along a section `z`,
  against the same square seen along `z'`).
* The eigen-quotients on their projections: `proj_gIso₀_hom`, `proj_gIso₁_hom`,
  `proj_zIso₀_hom`, `proj_zIso₁_hom`, `proj_zeroGlue_hom`; `transIso` (the eigen-quotient of a
  pulled-back pair is the pull-back of the eigen-quotient) and `secIso` (the same along a
  section).
* `zeroGlue_baseChange`: for abstract schemes, `zeroGlue` commutes with base change along
  `Ψ` (with `ΨM`, `Ψ₀`, `Ψ₁` over it, fixing `y₀`, `y₁`, moving the sections `z, s_i` to
  `z', s_i'`).
* `gChart` (`g × 𝟙` on `X × B`) and its compatibilities, and `ptPull : PtPull X`.

## Not proved here

* The other inputs of the plan (`PullFold`, `PullComp` are in `ReconstructM5ZeroPull`,
  `PullTwist` in `ReconstructM5ZeroTwist`; `PencilConst`, `MatTwist` are not proved here).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open Stacks.RegularSequence (globalSmulCenter)
open scoped CategoryTheory.MonObj

noncomputable section

namespace AbelianPetri.Spectral.Reconstruct

open FibreLine SpecLocus EigenQuotient

section Coh

/-- The middle composite of two `comp2` only matters up to equality. -/
theorem comp2_comp2_congr {A B C D : Scheme.{0}} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D)
    {k k' : A ⟶ C} {t : A ⟶ D} (hk : k = k') (e₁ : f ≫ g = k) (e₂ : k ≫ h = t)
    (e₁' : f ≫ g = k') (e₂' : k' ≫ h = t) (M : D.Modules) :
    (comp2 f g e₁ ((Scheme.Modules.pullback h).obj M)).hom ≫ (comp2 k h e₂ M).hom =
      (comp2 f g e₁' ((Scheme.Modules.pullback h).obj M)).hom ≫ (comp2 k' h e₂' M).hom := by
  subst hk
  rfl

theorem squareIso_hom_eq {W A B Y : Scheme.{0}} {j : W ⟶ A} {c : A ⟶ Y} {g : W ⟶ B}
    {l : B ⟶ Y} (h : j ≫ c = g ≫ l) (K : Y.Modules) :
    (squareIso h K).hom = (comp2 g l h.symm K).hom ≫ (comp2 j c rfl K).inv := by
  rw [squareIso_eq]
  rfl

theorem map_map_inv_hom_id_assoc {𝒜 ℬ 𝒞 : Type*} [Category 𝒜] [Category ℬ] [Category 𝒞]
    (F : 𝒜 ⥤ ℬ) (G : ℬ ⥤ 𝒞) {A B : 𝒜} (e : A ≅ B) {Z : 𝒞} (k : G.obj (F.obj B) ⟶ Z) :
    G.map (F.map e.inv) ≫ G.map (F.map e.hom) ≫ k = k := by
  rw [← Functor.map_comp_assoc, ← Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp]

/-- **Two stacked squares**, read through `comp2`. -/
theorem squareIso_stack {S S' V V' M W : Scheme.{0}} (z : S ⟶ V) (p : V ⟶ M) (c : M ⟶ W)
    (o : V ⟶ V') (q : V' ⟶ W) (a : S ⟶ S') (s : S' ⟶ V') (h : p ≫ c = o ≫ q)
    (hz : z ≫ o = a ≫ s) {t : S ⟶ W} (ht : a ≫ s ≫ q = t) (ht' : (z ≫ p) ≫ c = t)
    (K : W.Modules) :
    (Scheme.Modules.pullback z).map (squareIso h.symm K).hom ≫
        (squareIso hz.symm ((Scheme.Modules.pullback q).obj K)).hom ≫
          (Scheme.Modules.pullback a).map (comp2 s q rfl K).hom ≫ (comp2 a (s ≫ q) ht K).hom =
      (comp2 z p rfl ((Scheme.Modules.pullback c).obj K)).hom ≫ (comp2 (z ≫ p) c ht' K).hom := by
  have e1 := comp2_assoc a s q rfl rfl (by rw [Category.assoc, ht]) ht K
  have e2 := comp2_assoc z o q hz rfl (by rw [Category.assoc, ht])
    (by rw [← Category.assoc, hz, Category.assoc, ht]) K
  have e3 := comp2_assoc z p c rfl h ht' (by rw [← h, ← Category.assoc, ht']) K
  rw [squareIso_hom_eq, squareIso_hom_eq, e1, Functor.map_comp, Category.assoc,
    Category.assoc, Iso.inv_hom_id_assoc, ← e2, Iso.inv_hom_id_map_assoc]
  exact e3

/-- **The coherence on one chart**: base change along `Ψ` of the square `p ≫ c = o ≫ q` seen
along `z`, against the same square seen along `z'`. -/
theorem coh_chart {S S' V V' M W : Scheme.{0}} (z z' : S ⟶ V) (p : V ⟶ M) (c : M ⟶ W)
    (o : V ⟶ V') (q : V' ⟶ W) (a : S ⟶ S') (s s' : S' ⟶ V') (Ψ : W ⟶ W) (ΨM : M ⟶ M)
    (Ψ' : V' ⟶ V') (h : p ≫ c = o ≫ q) (hz : z ≫ o = a ≫ s) (hz' : z' ≫ o = a ≫ s')
    (ec : ΨM ≫ c = c ≫ Ψ) (eQ : Ψ' ≫ q = q ≫ Ψ) (es : s ≫ Ψ' = s')
    (eT : z ≫ p ≫ ΨM = z' ≫ p) (G : W.Modules) :
    (Scheme.Modules.pullback z).map (squareIso h.symm ((Scheme.Modules.pullback Ψ).obj G)).hom ≫
        (squareIso hz.symm ((Scheme.Modules.pullback q).obj
          ((Scheme.Modules.pullback Ψ).obj G))).hom ≫
          (Scheme.Modules.pullback a).map ((Scheme.Modules.pullback s).map (squareIso eQ G).hom ≫
            (comp2 s Ψ' es ((Scheme.Modules.pullback q).obj G)).hom) =
      (Scheme.Modules.pullback z).map ((Scheme.Modules.pullback p).map (squareIso ec G).hom) ≫
        (Scheme.Modules.pullback z).map (comp2 p ΨM rfl ((Scheme.Modules.pullback c).obj G)).hom ≫
          (comp2 z (p ≫ ΨM) eT ((Scheme.Modules.pullback c).obj G)).hom ≫
            (comp2 z' p rfl ((Scheme.Modules.pullback c).obj G)).inv ≫
              (Scheme.Modules.pullback z').map (squareIso h.symm G).hom ≫
                (squareIso hz'.symm ((Scheme.Modules.pullback q).obj G)).hom := by
  subst es
  have hT : (z ≫ p) ≫ c = a ≫ (s ≫ q) := by
    rw [Category.assoc, h, ← Category.assoc, hz, Category.assoc]
  have hT' : (z' ≫ p) ≫ c = a ≫ ((s ≫ Ψ') ≫ q) := by
    rw [Category.assoc, h, ← Category.assoc, hz', Category.assoc]
  have E1 : (s ≫ q) ≫ Ψ = (s ≫ Ψ') ≫ q := by simp only [Category.assoc, eQ]
  have E2 : (a ≫ (s ≫ q)) ≫ Ψ = a ≫ ((s ≫ Ψ') ≫ q) := by simp only [Category.assoc, eQ]
  have E3 : z ≫ ((p ≫ ΨM) ≫ c) = a ≫ ((s ≫ Ψ') ≫ q) := by
    rw [← hT', ← eT]; simp only [Category.assoc]
  have E4 : (p ≫ c) ≫ Ψ = (p ≫ ΨM) ≫ c := by simp only [Category.assoc, ec]
  have E5 : (z ≫ (p ≫ c)) ≫ Ψ = a ≫ ((s ≫ Ψ') ≫ q) := by
    rw [← hT', ← eT]; simp only [Category.assoc, ec]
  have l1 : (Scheme.Modules.pullback s).map (squareIso eQ G).hom ≫
      (comp2 s Ψ' rfl ((Scheme.Modules.pullback q).obj G)).hom ≫ (comp2 (s ≫ Ψ') q rfl G).hom =
      (comp2 s q rfl ((Scheme.Modules.pullback Ψ).obj G)).hom ≫ (comp2 (s ≫ q) Ψ E1 G).hom := by
    have a1 := comp2_assoc s Ψ' q rfl rfl rfl (Category.assoc s Ψ' q).symm G
    have a2 := comp2_assoc s q Ψ rfl eQ.symm E1 (Category.assoc s Ψ' q).symm G
    rw [← a1, squareIso_hom_eq, Functor.map_comp_assoc, Iso.inv_hom_id_map_assoc]
    exact a2
  have l2 := comp2_assoc a (s ≫ q) Ψ rfl E1 E2 rfl G
  have st := squareIso_stack z p c o q a s h hz rfl hT ((Scheme.Modules.pullback Ψ).obj G)
  have st' := squareIso_stack z' p c o q a (s ≫ Ψ') h hz' rfl hT' G
  have r1 := comp2_assoc z (p ≫ ΨM) c eT rfl hT' E3 G
  have r2 := comp2_assoc p ΨM c rfl rfl rfl (Category.assoc p ΨM c).symm G
  have r3 := comp2_assoc p c Ψ rfl ec.symm E4 (Category.assoc p ΨM c).symm G
  have r4 := comp2_assoc z (p ≫ c) Ψ rfl E4 E5 E3 G
  have r5 := comp2_assoc z p c rfl rfl (Category.assoc z p c) rfl
    ((Scheme.Modules.pullback Ψ).obj G)
  rw [← cancel_mono ((Scheme.Modules.pullback a).map (comp2 (s ≫ Ψ') q rfl G).hom ≫
    (comp2 a ((s ≫ Ψ') ≫ q) rfl G).hom)]
  have l1a : (Scheme.Modules.pullback a).map ((Scheme.Modules.pullback s).map
        (squareIso eQ G).hom) ≫
      (Scheme.Modules.pullback a).map (comp2 s Ψ' rfl ((Scheme.Modules.pullback q).obj G)).hom ≫
        (Scheme.Modules.pullback a).map (comp2 (s ≫ Ψ') q rfl G).hom =
      (Scheme.Modules.pullback a).map (comp2 s q rfl ((Scheme.Modules.pullback Ψ).obj G)).hom ≫
        (Scheme.Modules.pullback a).map (comp2 (s ≫ q) Ψ E1 G).hom := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, l1]
  have r2z := congrArg (Scheme.Modules.pullback z).map r2
  have r3z := congrArg (Scheme.Modules.pullback z).map r3
  simp only [Functor.map_comp] at r2z r3z
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% l1a, l2, reassoc_of% st, st', Iso.inv_hom_id_assoc, ← r1,
    ← reassoc_of% r2z, squareIso_hom_eq, Functor.map_comp, Functor.map_comp_assoc,
    map_map_inv_hom_id_assoc, reassoc_of% r3z, r4, reassoc_of% r5,
    comp2_comp2_congr (z ≫ p) c Ψ (by rw [← hT, Category.assoc]) hT E2 (Category.assoc z p c) E5 G]

end Coh

section EigenProj

variable {V W : Scheme.{0}} (y : Γ(V, ⊤))

@[reassoc]
theorem proj_compIso'_inv {W' : Scheme.{0}} (k : V ⟶ W') (p' : W' ⟶ W) {q : V ⟶ W}
    (hq : k ≫ p' = q) (G : W.Modules) (Y : G ⟶ G) :
    proj k y ((Scheme.Modules.pullback p').map Y) ≫ (compIso' y k p' hq G Y).inv =
      (Scheme.Modules.pullbackCongr hq.symm ≪≫
        (Scheme.Modules.pullbackComp k p').symm).inv.app G ≫ proj q y Y := by
  rw [Iso.comp_inv_eq, Category.assoc, proj_compIso'_hom, Iso.inv_hom_id_app_assoc]

@[reassoc]
theorem proj_baseChangeIso_inv_app (p : V ⟶ W) {P : Scheme.{0}} (j : P ⟶ V) (G : W.Modules)
    (Y : G ⟶ G) :
    proj (j ≫ p) (j.appTop.hom y) Y ≫ (baseChangeIso p y j G Y).inv =
      (Scheme.Modules.pullbackComp j p).inv.app G ≫
        (Scheme.Modules.pullback j).map (proj p y Y) := by
  rw [Iso.comp_inv_eq, Category.assoc, pullback_map_proj_baseChangeIso_hom,
    Iso.inv_hom_id_app_assoc]

@[reassoc]
theorem proj_compIso_inv_app {W' : Scheme.{0}} (k : V ⟶ W') (p' : W' ⟶ W) (G : W.Modules)
    (Y : G ⟶ G) :
    proj k y ((Scheme.Modules.pullback p').map Y) ≫ (compIso y k p' G Y).inv =
      (Scheme.Modules.pullbackComp k p').hom.app G ≫ proj (k ≫ p') y Y := by
  rw [Iso.comp_inv_eq, Category.assoc, proj_compIso_hom, Iso.hom_inv_id_app_assoc]

@[reassoc]
theorem proj_congrIso_hom_app {p p' : V ⟶ W} (h : p = p') {y' : Γ(V, ⊤)} (hy : y = y')
    (G : W.Modules) (Y : G ⟶ G) :
    proj p y Y ≫ (congrIso h hy G Y).hom =
      (Scheme.Modules.pullbackCongr h).hom.app G ≫ proj p' y' Y := by
  subst h hy
  simp [congrIso, Scheme.Modules.pullbackCongr]

/-- **The eigen-quotient of a pulled-back pair**, for `Ψ' ≫ q = q ≫ Ψ` fixing `y`. -/
def transIso (q : V ⟶ W) (Ψ : W ⟶ W) (Ψ' : V ⟶ V) (e : Ψ' ≫ q = q ≫ Ψ)
    (ey : Ψ'.appTop.hom y = y) (G : W.Modules) (Y : G ⟶ G) :
    eigenQuot q y ((Scheme.Modules.pullback Ψ).obj G) ((Scheme.Modules.pullback Ψ).map Y) ≅
      (Scheme.Modules.pullback Ψ').obj (eigenQuot q y G Y) :=
  (compIso y q Ψ G Y).symm ≪≫ congrIso e.symm ey.symm G Y ≪≫ (baseChangeIso q y Ψ' G Y).symm

@[reassoc]
theorem proj_transIso_hom (q : V ⟶ W) (Ψ : W ⟶ W) (Ψ' : V ⟶ V) (e : Ψ' ≫ q = q ≫ Ψ)
    (ey : Ψ'.appTop.hom y = y) (G : W.Modules) (Y : G ⟶ G) :
    proj q y ((Scheme.Modules.pullback Ψ).map Y) ≫ (transIso y q Ψ Ψ' e ey G Y).hom =
      (squareIso e G).hom ≫ (Scheme.Modules.pullback Ψ').map (proj q y Y) := by
  rw [transIso, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom,
    proj_compIso_inv_app_assoc, proj_congrIso_hom_app_assoc, proj_baseChangeIso_inv_app]
  rfl

end EigenProj

section GenericProj

variable {W M V V₀ V₁ S S₀ S₁ : Scheme.{0}} {c₀ c₁ : M ⟶ W} {p : V ⟶ M} {q₀ : V₀ ⟶ W}
  {q₁ : V₁ ⟶ W} (y₀ : Γ(V₀, ⊤)) (y₁ : Γ(V₁, ⊤)) {o₀ : V ⟶ V₀} {o₁ : V ⟶ V₁}
  (h₀ : p ≫ c₀ = o₀ ≫ q₀) (h₁ : p ≫ c₁ = o₁ ≫ q₁) {z : S ⟶ V} {s₀ : S₀ ⟶ V₀} {s₁ : S₁ ⟶ V₁}
  {a₀ : S ⟶ S₀} {a₁ : S ⟶ S₁} (hz₀ : z ≫ o₀ = a₀ ≫ s₀) (hz₁ : z ≫ o₁ = a₁ ≫ s₁)
  {u u' : Γ(V, ⊤)} (hu : u * u' = 1) (hy : o₀.appTop.hom y₀ = u * o₁.appTop.hom y₁)

@[reassoc]
theorem proj_gIso₀_hom (G : W.Modules) (Y : G ⟶ G) :
    proj p (o₀.appTop.hom y₀) ((Scheme.Modules.pullback c₀).map Y) ≫ (gIso₀ y₀ h₀ G Y).hom =
      (squareIso h₀.symm G).hom ≫ (Scheme.Modules.pullback o₀).map (proj q₀ y₀ Y) := by
  rw [gIso₀, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, proj_compIso'_inv_assoc,
    proj_baseChangeIso_inv_app]
  rfl

@[reassoc]
theorem proj_gIso₁_hom (G : W.Modules) (Y : G ⟶ G) (Y' : (Scheme.Modules.pullback c₁).obj G ⟶
      (Scheme.Modules.pullback c₁).obj G)
    (hY' : (Scheme.Modules.pullback p).map Y' = (Scheme.Modules.pullback p).map
      ((Scheme.Modules.pullback c₁).map Y) ≫ (globalSmulCenter V u).app _) :
    proj p (o₀.appTop.hom y₀) Y' ≫ (gIso₁ y₀ y₁ h₁ hu hy G Y Y' hY').hom =
      (squareIso h₁.symm G).hom ≫ (Scheme.Modules.pullback o₁).map (proj q₁ y₁ Y) := by
  rw [gIso₁, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, proj_scaleIso'_hom_assoc,
    proj_compIso'_inv_assoc, proj_baseChangeIso_inv_app]
  rfl

@[reassoc]
theorem proj_zIso₀_hom (G : W.Modules) (Y : G ⟶ G) :
    (Scheme.Modules.pullback z).map (proj p (o₀.appTop.hom y₀)
        ((Scheme.Modules.pullback c₀).map Y)) ≫ (zIso₀ y₀ h₀ hz₀ G Y).hom =
      (Scheme.Modules.pullback z).map (squareIso h₀.symm G).hom ≫
        (squareIso hz₀.symm ((Scheme.Modules.pullback q₀).obj G)).hom ≫
          (Scheme.Modules.pullback a₀).map ((Scheme.Modules.pullback s₀).map (proj q₀ y₀ Y)) := by
  rw [zIso₀, Iso.trans_hom, Functor.mapIso_hom, ← Functor.map_comp_assoc, proj_gIso₀_hom,
    Functor.map_comp_assoc]
  exact congrArg _ (squareIso_hom_naturality hz₀.symm (proj q₀ y₀ Y))

@[reassoc]
theorem proj_zIso₁_hom (G : W.Modules) (Y : G ⟶ G) (Y' : (Scheme.Modules.pullback c₁).obj G ⟶
      (Scheme.Modules.pullback c₁).obj G)
    (hY' : (Scheme.Modules.pullback p).map Y' = (Scheme.Modules.pullback p).map
      ((Scheme.Modules.pullback c₁).map Y) ≫ (globalSmulCenter V u).app _) :
    (Scheme.Modules.pullback z).map (proj p (o₀.appTop.hom y₀) Y') ≫
        (zIso₁ y₀ y₁ h₁ hz₁ hu hy G Y Y' hY').hom =
      (Scheme.Modules.pullback z).map (squareIso h₁.symm G).hom ≫
        (squareIso hz₁.symm ((Scheme.Modules.pullback q₁).obj G)).hom ≫
          (Scheme.Modules.pullback a₁).map ((Scheme.Modules.pullback s₁).map (proj q₁ y₁ Y)) := by
  rw [zIso₁, Iso.trans_hom, Functor.mapIso_hom, ← Functor.map_comp_assoc, proj_gIso₁_hom,
    Functor.map_comp_assoc]
  exact congrArg _ (squareIso_hom_naturality hz₁.symm (proj q₁ y₁ Y))

/-- **`zeroGlue` on the projections.** -/
@[reassoc]
theorem proj_zeroGlue_hom {G₀ G₁ : W.Modules} (Y₀ : G₀ ⟶ G₀) (Y₁ : G₁ ⟶ G₁)
    (glue : (Scheme.Modules.pullback c₀).obj G₀ ≅ (Scheme.Modules.pullback c₁).obj G₁)
    (Y' : (Scheme.Modules.pullback c₁).obj G₁ ⟶ (Scheme.Modules.pullback c₁).obj G₁)
    (hg : (Scheme.Modules.pullback c₀).map Y₀ ≫ glue.hom = glue.hom ≫ Y')
    (hY' : (Scheme.Modules.pullback p).map Y' = (Scheme.Modules.pullback p).map
      ((Scheme.Modules.pullback c₁).map Y₁) ≫ (globalSmulCenter V u).app _) :
    (Scheme.Modules.pullback a₀).map ((Scheme.Modules.pullback s₀).map (proj q₀ y₀ Y₀)) ≫
        (zeroGlue y₀ y₁ h₀ h₁ hz₀ hz₁ hu hy Y₀ Y₁ glue Y' hg hY').hom =
      (squareIso hz₀.symm ((Scheme.Modules.pullback q₀).obj G₀)).inv ≫
        (Scheme.Modules.pullback z).map (squareIso h₀.symm G₀).inv ≫
          (Scheme.Modules.pullback z).map ((Scheme.Modules.pullback p).map glue.hom) ≫
            (Scheme.Modules.pullback z).map (squareIso h₁.symm G₁).hom ≫
              (squareIso hz₁.symm ((Scheme.Modules.pullback q₁).obj G₁)).hom ≫
                (Scheme.Modules.pullback a₁).map ((Scheme.Modules.pullback s₁).map
                  (proj q₁ y₁ Y₁)) := by
  have e0 : (Scheme.Modules.pullback a₀).map ((Scheme.Modules.pullback s₀).map
        (proj q₀ y₀ Y₀)) ≫ (zIso₀ y₀ h₀ hz₀ G₀ Y₀).inv =
      (squareIso hz₀.symm ((Scheme.Modules.pullback q₀).obj G₀)).inv ≫
        (Scheme.Modules.pullback z).map (squareIso h₀.symm G₀).inv ≫
          (Scheme.Modules.pullback z).map (proj p (o₀.appTop.hom y₀)
            ((Scheme.Modules.pullback c₀).map Y₀)) := by
    rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, proj_zIso₀_hom,
      Iso.inv_hom_id_map_assoc, Iso.inv_hom_id_assoc]
  rw [zeroGlue, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, mapIso,
    reassoc_of% e0, ← Functor.map_comp_assoc (Scheme.Modules.pullback z) (proj _ _ _), proj_map,
    Functor.map_comp_assoc, proj_zIso₁_hom]

end GenericProj


section Assemble

/-- The two-chart assembly of `coh_chart`, in any category. -/
theorem assemble_glue {𝒞 : Type*} [Category 𝒞] {P₀ P₁ Q₀ Q₁ P₀' P₁' Q₀' Q₁' U₀ U₁ : 𝒞}
    (Φ₀ : P₀ ≅ Q₀) (Φ₁ : P₁ ≅ Q₁) (Φ₀' : P₀' ≅ Q₀') (Φ₁' : P₁' ≅ Q₁') (R₀ : Q₀ ⟶ Q₀')
    (R₁ : Q₁ ⟶ Q₁') (T₀ : P₀ ⟶ U₀) (T₁ : P₁ ⟶ U₁) (κ₀ : U₀ ⟶ P₀') (κ₁ : U₁ ⟶ P₁')
    (gψ : P₀ ⟶ P₁) (g : U₀ ⟶ U₁) (g' : P₀' ⟶ P₁')
    (C₀ : Φ₀.hom ≫ R₀ = T₀ ≫ κ₀ ≫ Φ₀'.hom) (C₁ : Φ₁.hom ≫ R₁ = T₁ ≫ κ₁ ≫ Φ₁'.hom)
    (hg : gψ ≫ T₁ = T₀ ≫ g) (hN : g ≫ κ₁ = κ₀ ≫ g') :
    Φ₀.inv ≫ gψ ≫ Φ₁.hom ≫ R₁ = R₀ ≫ Φ₀'.inv ≫ g' ≫ Φ₁'.hom := by
  have C₀' : T₀ ≫ κ₀ = Φ₀.hom ≫ R₀ ≫ Φ₀'.inv := by
    rw [reassoc_of% C₀, Iso.hom_inv_id, Category.comp_id]
  rw [C₁, reassoc_of% hg, reassoc_of% hN, reassoc_of% C₀', Iso.inv_hom_id_assoc]

end Assemble

section Kappa

variable {S V M : Scheme.{0}} (z z' : S ⟶ V) (p : V ⟶ M) (ΨM : M ⟶ M)
  (eT : z ≫ p ≫ ΨM = z' ≫ p)

/-- `z^* p^* ΨM^* ≅ z'^* p^*` for `z ≫ p ≫ ΨM = z' ≫ p`. -/
def kappaIso (K : M.Modules) :
    (Scheme.Modules.pullback z).obj ((Scheme.Modules.pullback p).obj
        ((Scheme.Modules.pullback ΨM).obj K)) ≅
      (Scheme.Modules.pullback z').obj ((Scheme.Modules.pullback p).obj K) :=
  (Scheme.Modules.pullback z).mapIso (comp2 p ΨM rfl K) ≪≫ comp2 z (p ≫ ΨM) eT K ≪≫
    (comp2 z' p rfl K).symm

theorem kappa_naturality {K K' : M.Modules} (φ : K ⟶ K') :
    (Scheme.Modules.pullback z).map ((Scheme.Modules.pullback p).map
        ((Scheme.Modules.pullback ΨM).map φ)) ≫ (kappaIso z z' p ΨM eT K').hom =
      (kappaIso z z' p ΨM eT K).hom ≫ (Scheme.Modules.pullback z').map
        ((Scheme.Modules.pullback p).map φ) := by
  have n1 := comp2_naturality p ΨM rfl φ
  have n2 := comp2_naturality z (p ≫ ΨM) eT φ
  have n3 := comp2_naturality z' p rfl φ
  have n3' : (Scheme.Modules.pullback (z' ≫ p)).map φ ≫ (comp2 z' p rfl K').inv =
      (comp2 z' p rfl K).inv ≫ (Scheme.Modules.pullback z').map
        ((Scheme.Modules.pullback p).map φ) := by
    rw [Iso.eq_inv_comp, ← reassoc_of% n3, Iso.hom_inv_id, Category.comp_id]
  simp only [kappaIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [← Functor.map_comp_assoc, n1, Functor.map_comp_assoc, reassoc_of% n2, n3']
  simp only [Category.assoc]

end Kappa

section Sec

variable {V W S' : Scheme.{0}} (y : Γ(V, ⊤)) (q : V ⟶ W) (Ψ : W ⟶ W) (Ψ' : V ⟶ V)
  (e : Ψ' ≫ q = q ≫ Ψ) (ey : Ψ'.appTop.hom y = y) {s s' : S' ⟶ V} (es : s ≫ Ψ' = s')

/-- The eigen-quotient of the pulled-back pair along `s`, against that of the pair along
`s' = s ≫ Ψ'`. -/
def secIso (G : W.Modules) (Y : G ⟶ G) :
    (Scheme.Modules.pullback s).obj
        (eigenQuot q y ((Scheme.Modules.pullback Ψ).obj G) ((Scheme.Modules.pullback Ψ).map Y)) ≅
      (Scheme.Modules.pullback s').obj (eigenQuot q y G Y) :=
  (Scheme.Modules.pullback s).mapIso (transIso y q Ψ Ψ' e ey G Y) ≪≫ comp2 s Ψ' es _

@[reassoc]
theorem proj_secIso_hom (G : W.Modules) (Y : G ⟶ G) :
    (Scheme.Modules.pullback s).map (proj q y ((Scheme.Modules.pullback Ψ).map Y)) ≫
        (secIso y q Ψ Ψ' e ey es G Y).hom =
      (Scheme.Modules.pullback s).map (squareIso e G).hom ≫
        (comp2 s Ψ' es ((Scheme.Modules.pullback q).obj G)).hom ≫
          (Scheme.Modules.pullback s').map (proj q y Y) := by
  rw [secIso, Iso.trans_hom, Functor.mapIso_hom, ← Functor.map_comp_assoc, proj_transIso_hom,
    Functor.map_comp_assoc, comp2_naturality]

end Sec

section GenericBase

variable {W M V V₀ V₁ S S₀ S₁ : Scheme.{0}} {c₀ c₁ : M ⟶ W} {p : V ⟶ M} {q₀ : V₀ ⟶ W}
  {q₁ : V₁ ⟶ W} (y₀ : Γ(V₀, ⊤)) (y₁ : Γ(V₁, ⊤)) {o₀ : V ⟶ V₀} {o₁ : V ⟶ V₁}
  (h₀ : p ≫ c₀ = o₀ ≫ q₀) (h₁ : p ≫ c₁ = o₁ ≫ q₁) {z z' : S ⟶ V} {s₀ s₀' : S₀ ⟶ V₀}
  {s₁ s₁' : S₁ ⟶ V₁} {a₀ : S ⟶ S₀} {a₁ : S ⟶ S₁} (hz₀ : z ≫ o₀ = a₀ ≫ s₀)
  (hz₁ : z ≫ o₁ = a₁ ≫ s₁) (hz₀' : z' ≫ o₀ = a₀ ≫ s₀') (hz₁' : z' ≫ o₁ = a₁ ≫ s₁')
  {u u' : Γ(V, ⊤)} (hu : u * u' = 1) (hy : o₀.appTop.hom y₀ = u * o₁.appTop.hom y₁)
  {Ψ : W ⟶ W} {ΨM : M ⟶ M} {Ψ₀ : V₀ ⟶ V₀} {Ψ₁ : V₁ ⟶ V₁}
  (ec₀ : ΨM ≫ c₀ = c₀ ≫ Ψ) (ec₁ : ΨM ≫ c₁ = c₁ ≫ Ψ) (eq₀ : Ψ₀ ≫ q₀ = q₀ ≫ Ψ)
  (eq₁ : Ψ₁ ≫ q₁ = q₁ ≫ Ψ) (ey₀ : Ψ₀.appTop.hom y₀ = y₀) (ey₁ : Ψ₁.appTop.hom y₁ = y₁)
  (es₀ : s₀ ≫ Ψ₀ = s₀') (es₁ : s₁ ≫ Ψ₁ = s₁') (eT : z ≫ p ≫ ΨM = z' ≫ p)

include ec₀ ec₁ eT in
/-- **`zeroGlue` commutes with base change**: the gluing along `z` of the pair pulled back along
`Ψ` (glued by the pulled-back gluing) is the gluing along `z'` of the pair, through the chart
isomorphisms `secIso`. -/
theorem zeroGlue_baseChange {G₀ G₁ : W.Modules} (Y₀ : G₀ ⟶ G₀) (Y₁ : G₁ ⟶ G₁)
    (glue : (Scheme.Modules.pullback c₀).obj G₀ ≅ (Scheme.Modules.pullback c₁).obj G₁)
    (Y' : (Scheme.Modules.pullback c₁).obj G₁ ⟶ (Scheme.Modules.pullback c₁).obj G₁)
    (hg : (Scheme.Modules.pullback c₀).map Y₀ ≫ glue.hom = glue.hom ≫ Y')
    (hY' : (Scheme.Modules.pullback p).map Y' = (Scheme.Modules.pullback p).map
      ((Scheme.Modules.pullback c₁).map Y₁) ≫ (globalSmulCenter V u).app _)
    (glueψ : (Scheme.Modules.pullback c₀).obj ((Scheme.Modules.pullback Ψ).obj G₀) ≅
      (Scheme.Modules.pullback c₁).obj ((Scheme.Modules.pullback Ψ).obj G₁))
    (Yψ : (Scheme.Modules.pullback c₁).obj ((Scheme.Modules.pullback Ψ).obj G₁) ⟶
      (Scheme.Modules.pullback c₁).obj ((Scheme.Modules.pullback Ψ).obj G₁))
    (hgψ : (Scheme.Modules.pullback c₀).map ((Scheme.Modules.pullback Ψ).map Y₀) ≫ glueψ.hom =
      glueψ.hom ≫ Yψ)
    (hYψ : (Scheme.Modules.pullback p).map Yψ = (Scheme.Modules.pullback p).map
      ((Scheme.Modules.pullback c₁).map ((Scheme.Modules.pullback Ψ).map Y₁)) ≫
        (globalSmulCenter V u).app _)
    (hglue : glueψ.hom = (squareIso ec₀ G₀).hom ≫ (Scheme.Modules.pullback ΨM).map glue.hom ≫
      (squareIso ec₁ G₁).inv) :
    (zeroGlue y₀ y₁ h₀ h₁ hz₀ hz₁ hu hy ((Scheme.Modules.pullback Ψ).map Y₀)
        ((Scheme.Modules.pullback Ψ).map Y₁) glueψ Yψ hgψ hYψ).hom ≫
        (Scheme.Modules.pullback a₁).map (secIso y₁ q₁ Ψ Ψ₁ eq₁ ey₁ es₁ G₁ Y₁).hom =
      (Scheme.Modules.pullback a₀).map (secIso y₀ q₀ Ψ Ψ₀ eq₀ ey₀ es₀ G₀ Y₀).hom ≫
        (zeroGlue y₀ y₁ h₀ h₁ hz₀' hz₁' hu hy Y₀ Y₁ glue Y' hg hY').hom := by
  have C₀ := coh_chart z z' p c₀ o₀ q₀ a₀ s₀ s₀' Ψ ΨM Ψ₀ h₀ hz₀ hz₀' ec₀ eq₀ es₀ eT G₀
  have C₁ := coh_chart z z' p c₁ o₁ q₁ a₁ s₁ s₁' Ψ ΨM Ψ₁ h₁ hz₁ hz₁' ec₁ eq₁ es₁ eT G₁
  have hN := kappa_naturality z z' p ΨM eT glue.hom
  have hG : (Scheme.Modules.pullback z).map ((Scheme.Modules.pullback p).map glueψ.hom) ≫
      (Scheme.Modules.pullback z).map ((Scheme.Modules.pullback p).map (squareIso ec₁ G₁).hom) =
      (Scheme.Modules.pullback z).map ((Scheme.Modules.pullback p).map (squareIso ec₀ G₀).hom) ≫
        (Scheme.Modules.pullback z).map ((Scheme.Modules.pullback p).map
          ((Scheme.Modules.pullback ΨM).map glue.hom)) := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, hglue,
      Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have A := assemble_glue
    ((Scheme.Modules.pullback z).mapIso (squareIso h₀.symm ((Scheme.Modules.pullback Ψ).obj G₀)) ≪≫
      squareIso hz₀.symm ((Scheme.Modules.pullback q₀).obj ((Scheme.Modules.pullback Ψ).obj G₀)))
    ((Scheme.Modules.pullback z).mapIso (squareIso h₁.symm ((Scheme.Modules.pullback Ψ).obj G₁)) ≪≫
      squareIso hz₁.symm ((Scheme.Modules.pullback q₁).obj ((Scheme.Modules.pullback Ψ).obj G₁)))
    ((Scheme.Modules.pullback z').mapIso (squareIso h₀.symm G₀) ≪≫
      squareIso hz₀'.symm ((Scheme.Modules.pullback q₀).obj G₀))
    ((Scheme.Modules.pullback z').mapIso (squareIso h₁.symm G₁) ≪≫
      squareIso hz₁'.symm ((Scheme.Modules.pullback q₁).obj G₁))
    _ _ _ _ (kappaIso z z' p ΨM eT ((Scheme.Modules.pullback c₀).obj G₀)).hom
    (kappaIso z z' p ΨM eT ((Scheme.Modules.pullback c₁).obj G₁)).hom _ _ _
    (by simpa only [Iso.trans_hom, Functor.mapIso_hom, kappaIso, Iso.symm_hom, Category.assoc]
      using C₀)
    (by simpa only [Iso.trans_hom, Functor.mapIso_hom, kappaIso, Iso.symm_hom, Category.assoc]
      using C₁) hG hN
  rw [← cancel_epi ((Scheme.Modules.pullback a₀).map ((Scheme.Modules.pullback s₀).map
      (proj q₀ y₀ ((Scheme.Modules.pullback Ψ).map Y₀)))), proj_zeroGlue_hom_assoc,
    ← Functor.map_comp_assoc (Scheme.Modules.pullback a₀), proj_secIso_hom,
    ← Functor.map_comp (Scheme.Modules.pullback a₁), proj_secIso_hom]
  simp only [Functor.map_comp, Category.assoc]
  rw [proj_zeroGlue_hom]
  simpa only [Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv,
    Functor.map_comp, Category.assoc] using A =≫ (Scheme.Modules.pullback a₁).map
      ((Scheme.Modules.pullback s₁').map (proj q₁ y₁ Y₁))

end GenericBase

section Concrete

open SpecLocus PencilFamily PencilChart PencilEnd LaurentPolynomial PencilEndRestrict ProductSigma
open DoubleCover NormaliseOverlap

attribute [local instance] specInst polyInst polyTower laurentInst laurentTower
attribute [local instance] AlgebraicGeometry.modulesLinear famLinear famGmLinear

variable {X : Over (Spec (.of ℂ))}

/-- `g × 𝟙` on `X × B`, for `g : X ⟶ X` over `ℂ`. -/
def gChart {B : Scheme.{0}} (b : B ⟶ Spec (.of ℂ)) (g : X ⟶ X) :
    pullback X.hom b ⟶ pullback X.hom b :=
  pullback.lift (pullback.fst _ _ ≫ g.left) (pullback.snd _ _)
    (by rw [Category.assoc, Over.w g, pullback.condition])

theorem gChart_toFam₀ (g : X ⟶ X) (f : Polynomial ℂ) :
    gChart _ g ≫ toFam₀ X (f := f) = toFam₀ X (f := f) ≫ (gPost g).ψ := by
  apply pullback.hom_ext
  · simp only [gPost, gChart, toFam₀, Category.assoc, pullback.lift_fst, baseMap_fst,
      baseMap_fst_assoc]
  · simp only [gPost, gChart, toFam₀, Category.assoc, pullback.lift_snd, baseMap_snd,
      pullback.lift_snd_assoc]

theorem gChart_toFam₁ (g : X ⟶ X) (f : Polynomial ℂ) (m : ℕ) :
    gChart _ g ≫ toFam₁ X m (f := f) = toFam₁ X m (f := f) ≫ (gPost g).ψ := by
  apply pullback.hom_ext
  · simp only [gPost, gChart, toFam₁, Category.assoc, pullback.lift_fst, baseMap_fst,
      baseMap_fst_assoc]
  · simp only [gPost, gChart, toFam₁, Category.assoc, pullback.lift_snd, baseMap_snd,
      pullback.lift_snd_assoc]

theorem gChart_toFamGm (g : X ⟶ X) (f : Polynomial ℂ) :
    gChart _ g ≫ toFamGm X (f := f) = toFamGm X (f := f) ≫ (gPost g).ψg := by
  apply pullback.hom_ext
  · simp only [gPost, gChart, toFamGm, Category.assoc, pullback.lift_fst, baseMap_fst,
      baseMap_fst_assoc]
  · simp only [gPost, gChart, toFamGm, Category.assoc, pullback.lift_snd, baseMap_snd,
      pullback.lift_snd_assoc]

theorem gChart_chartY (g : X ⟶ X) (f : Polynomial ℂ) :
    (gChart _ g).appTop.hom (chartY X f) = chartY X f := by
  rw [chartY, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, gChart, pullback.lift_snd]

/-- The slice `{x} × T` followed by `g × 𝟙` is the slice `{x ≫ g} × T`. -/
theorem slice_gChart (T : Over (Spec (.of ℂ))) (x : unitOver ⟶ X) (g : X ⟶ X) :
    (lift (toUnit T ≫ x) (𝟙 T)).left ≫ gChart T.hom g =
      (lift (toUnit T ≫ x ≫ g) (𝟙 T)).left := by
  apply pullback.hom_ext
  · rw [Category.assoc, gChart, pullback.lift_fst]
    change ((lift (toUnit T ≫ x) (𝟙 T)).left ≫ (fst X T).left) ≫ g.left =
      (lift (toUnit T ≫ x ≫ g) (𝟙 T)).left ≫ (fst X T).left
    rw [← Over.comp_left, lift_fst, ← Over.comp_left, ← Over.comp_left, lift_fst,
      Category.assoc]
  · rw [Category.assoc, gChart, pullback.lift_snd]
    change (lift (toUnit T ≫ x) (𝟙 T)).left ≫ (snd X T).left =
      (lift (toUnit T ≫ x ≫ g) (𝟙 T)).left ≫ (snd X T).left
    rw [← Over.comp_left, lift_snd, ← Over.comp_left, lift_snd]

theorem ptOv_toFamGm_ψg (f : Polynomial ℂ) (x : unitOver ⟶ X) (g : X ⟶ X) :
    ptOv f x ≫ toFamGm X (f := f) ≫ (gPost g).ψg = ptOv f (x ≫ g) ≫ toFamGm X (f := f) := by
  rw [← gChart_toFamGm, ← Category.assoc]
  exact congrArg (· ≫ toFamGm X (f := f)) (slice_gChart (overlapBase f) x g)

/-- **(Z1) `PtPull`**: the eigen-quotients of `(g × 𝟙)^* C` along `{x} × Σ` are those of `C`
along `{g x} × Σ`, compatibly with the gluings. -/
theorem ptPull : PtPull X := by
  intro g x C f m hC hf
  exact ⟨{
    hC := hC
    hC' := hC
    hf := hf
    ν₀ := secIso (chartY X f) (toFam₀ X (f := f)) (gPost g).ψ (gChart _ g)
      (gChart_toFam₀ g f) (gChart_chartY g f) (slice_gChart (chartBase f) x g) C.G₀ C.Y₀
    ν₁ := secIso (chartY X (f.reflect (2 * m))) (toFam₀ X (f := f.reflect (2 * m))) (gPost g).ψ
      (gChart _ g) (gChart_toFam₀ g (f.reflect (2 * m))) (gChart_chartY g (f.reflect (2 * m)))
      (slice_gChart (chartBase (f.reflect (2 * m))) x g) C.G₁ C.Y₁
    compat := zeroGlue_baseChange (chartY X f) (chartY X (f.reflect (2 * m)))
      (overlapTo₀_toFam₀ X).symm (overlapTo₁_toFam₁ X m hf).symm (ptOv_overlapTo₀ f x)
      (ptOv_overlapTo₁ f m hf x) (ptOv_overlapTo₀ f (x ≫ g)) (ptOv_overlapTo₁ f m hf (x ≫ g))
      (gmUnit_mul_neg f m) (overlap_chartY_eq f m hf) (gPost g).zero (gPost g).inf
      (gChart_toFam₀ g f) (gChart_toFam₀ g (f.reflect (2 * m))) (gChart_chartY g f)
      (gChart_chartY g (f.reflect (2 * m))) (slice_gChart (chartBase f) x g)
      (slice_gChart (chartBase (f.reflect (2 * m))) x g) (ptOv_toFamGm_ψg f x g)
      C.Y₀ C.Y₁ C.glue (ovY C) (map_Y₀_glue C) (pullback_ovY f C m hC)
      (pullConfig (gPost g) C).glue (ovY (pullConfig (gPost g) C)) (map_Y₀_glue _)
      (pullback_ovY f (pullConfig (gPost g) C) m hC) rfl }⟩

end Concrete

end AbelianPetri.Spectral.Reconstruct
