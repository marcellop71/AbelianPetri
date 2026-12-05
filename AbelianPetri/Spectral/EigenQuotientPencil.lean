/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.EigenQuotientChart
import AbelianPetri.Spectral.SpectralLine
import AbelianPetri.Spectral.PicAffineLine
import AbelianPetri.Spectral.FibreLine

/-!
# The eigen-quotient of the Lazarsfeld–Mukai pencil; slices and the comparison on the overlap

Plan J v3, N9′, instantiated at `G₀ = kernel (pencilFamily φ q)`, `Y₀ = endLin _ (b₀ 1)` and
`G₁ = kernel (pencilFamilyInfty φ q)`, `Y₁ = endLin _ (b₁ 1)`, and referee correction 5.

## Proved

* The conversions: `endLin_comp_self` (`b * b = f • 1` gives `Y ≫ Y = polyFn X f`),
  `T_smul_eq` (the scalar `T^j` is `gmUnit X j`), `isCoherent_pullback_toFam₀`; cyclicity is
  `SpectralLine.isCyclicAt_lmE` / `isCyclicAt_lmE_infty`.
* `pushIsoEndLin`, `overlapIsoEndLin`: N9′.5 and the overlap comparison for normal forms.
* `fibreEnd`, `pencilFibreIso`: the fibre of the eigen-quotient over a `ℂ`-point `t = (l, y₀)`
  of the chart is the cokernel of `Y(l) - y₀` on `K_l = kernel (φ - l • q)`.
* `chartQuot_lmE`: for the pencil, both eigen-quotients are invertible (seesaw form), their
  push-forwards are the kernel families, they are isomorphic over the overlap, every fibre over
  a `ℂ`-point of the chart at `0` is invertible and is the cokernel above.
* `slice`, `lift_left_eq_slice`, `sliceIso`, `slicePushIso` (N9′.3): the restriction to
  `{x} × Spec B`, for a `ℂ`-point `x` (the seesaw's normalisation section when `x` is the origin),
  is the eigen-quotient for `Spec B ⟶ 𝔸¹` of `(G, Y)` restricted to the line `{x} × 𝔸¹`; its
  push-forward to `𝔸¹` is `G` on the line, with `y` acting as `Y` (`toPush_smul`).
* `pullback_map_proj_overlapIso_hom`: `overlapIso` is the map induced on the cokernels by the
  pull-back of the gluing `e.inv`; no scalar enters.

## Not proved

* The class of the fibre in `Pic⁰(X)`: `SpectralLine.exists_picZero_of_endo` gives a sub line
  bundle of `K_l`, the kernel of an endomorphism, not the class of this cokernel.
* N9′.3 with a tilde: `slicePushIso` gives the module as a quasi-coherent sheaf on `𝔸¹` with
  the action of `y`, not as `tilde M` on `Spec B`.
* That `chartOverlapIso`, pulled back along the slice over `Spec (Overlap f)`, equals the
  `overlapIso` of the slices for the restriction of `e` (only the description on projections
  is proved), and the rigidity statement of H4 step 6: an automorphism of an invertible module
  on `(X ⊗ T).left`, `T` affine, that is the identity along the origin section is the identity.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AbelianPetri.PencilFamily Stacks.RegularSequence

namespace AbelianPetri.Spectral.EigenQuotient

open PencilEndRestrict PencilEndFibre PencilEnd PencilChart SpectralLine ProductSigma DoubleCover
open LaurentPolynomial MonoidalCategory CartesianMonoidalCategory

section Conversions

attribute [local instance] AlgebraicGeometry.modulesLinear famLinear famGmLinear

variable {X : Over (Spec (.of ℂ))}

/-- **`hY`.** A normal form `b * b = f • 1` says `Y ≫ Y` is multiplication by `polyFn X f`. -/
theorem endLin_comp_self {F : (fam X).Modules} (b : End F) (f : Polynomial ℂ)
    (hf : b * b = f • (1 : End F)) :
    endLin (R := Polynomial ℂ) F b ≫ endLin (R := Polynomial ℂ) F b =
      (globalSmulCenter (fam X) (polyFn X f)).app F := by
  rw [← endLin_mul, hf, map_smul, endLin_one]
  exact (smul_eq_comp_globalSmulCenter (famA X) f (𝟙 _)).trans (Category.id_comp _)

/-- **`he`.** The scalar `T^j` of `famGmLinear` is multiplication by `gmUnit X j`. -/
theorem T_smul_eq {M N : (famGm X).Modules} (u : M ⟶ N) (j : ℤ) :
    (T j : LaurentPolynomial ℂ) • u = u ≫ (globalSmulCenter (famGm X) (gmUnit X j)).app N :=
  smul_eq_comp_globalSmulCenter (famGmA X) (T j) u

/-- **`hG`.** The pull-back to a chart of a finite locally free module is coherent. -/
theorem isCoherent_pullback_toFam₀ [LocallyOfFiniteType X.hom] (f : Polynomial ℂ)
    {F : (fam X).Modules} {r : ℕ}
    (hF : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} F r) :
    ((Scheme.Modules.pullback (toFam₀ X (f := f))).obj F).IsCoherent := by
  have : IsLocallyNoetherian (fam X) :=
    LocallyOfFiniteType.isLocallyNoetherian (famX X ≫ X.hom)
  have hFl : SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} F :=
    SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree _ _ (hM := hF)
  have hFc : F.IsCoherent :=
    @Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFiniteLocallyFree _ _ _ hFl
  exact isCoherent_pullback _ F

/-- N9′.5 for a normal form. -/
noncomputable def pushIsoEndLin {F : (fam X).Modules} [F.IsQuasicoherent] (b : End F)
    (f : Polynomial ℂ) (hf : b * b = f • (1 : End F)) :
    F ≅ (Scheme.Modules.pushforward (toFam₀ X (f := f))).obj
      (chartQuot X f F (endLin (R := Polynomial ℂ) F b)) :=
  chartPushIso X f _ (endLin_comp_self b f hf)

/-- The comparison on the overlap for two normal forms related by `Y₁ = T^{-d} Y₀`. -/
noncomputable def overlapIsoEndLin {F₀ F₁ : (fam X).Modules} (b₀ : End F₀) (b₁ : End F₁)
    (f : Polynomial ℂ) (d : ℕ) (hfd : f.natDegree ≤ 2 * d)
    (e : (Scheme.Modules.pullback (chart X (T 1))).obj F₀ ≅
      (Scheme.Modules.pullback (chart X (T (-1)))).obj F₁)
    (hrel : e.hom ≫ (Scheme.Modules.pullback (chart X (T (-1)))).map
          (endLin (R := Polynomial ℂ) _ b₁) ≫ e.inv =
        (T (-(d : ℤ)) : LaurentPolynomial ℂ) • (Scheme.Modules.pullback (chart X (T 1))).map
          (endLin (R := Polynomial ℂ) _ b₀)) :
    (Scheme.Modules.pullback (overlapTo₁ X d hfd)).obj
        (chartQuot X (f.reflect (2 * d)) F₁ (endLin (R := Polynomial ℂ) _ b₁)) ≅
      (Scheme.Modules.pullback (overlapTo₀ X (f := f))).obj
        (chartQuot X f F₀ (endLin (R := Polynomial ℂ) _ b₀)) :=
  chartOverlapIso X d hfd _ _ e (hrel.trans (T_smul_eq _ _))

end Conversions

section Fibre

attribute [local instance] AlgebraicGeometry.modulesLinear famLinear famGmLinear

variable {X : Over (Spec (.of ℂ))} [LocallyOfFiniteType X.hom] {E Q : X.left.Modules}
  [E.IsQuasicoherent]
  [Q.IsQuasicoherent]

omit [LocallyOfFiniteType X.hom] in
/-- A scalar `c : ℂ` is multiplication by the constant function `c`. -/
theorem const_smul_eq (c : ℂ) {M N : X.left.Modules} (u : M ⟶ N) :
    c • u = u ≫ (globalSmulCenter X.left
      (X.hom.appTop.hom ((Scheme.ΓSpecIso (.of ℂ)).inv.hom c))).app N := by
  have h := smul_eq_comp_globalSmulCenter X.hom c u
  rw [KernelsPicZero.linearOverBase_eq_modulesLinear X] at h
  exact h

/-- The endomorphism `Y(l)` of `K_l = ker(φ - l q)` induced by an endomorphism `Y` of the
kernel family, through `PencilFamily.kerFibreIso`. -/
noncomputable def fibreEnd (hQ : Q.IsFiniteType) (φ q : E ⟶ Q) (h : ∀ l : ℂ, Epi (φ - l • q))
    (Y : kernel (pencilFamily φ q) ⟶ kernel (pencilFamily φ q)) (l : ℂ) :
    kernel (φ - l • q) ⟶ kernel (φ - l • q) :=
  (kerFibreIso hQ φ q h l).inv ≫ (Scheme.Modules.pullback (fibreSection X l)).map Y ≫
    (kerFibreIso hQ φ q h l).hom

/-- **N9′.2 for the pencil.** The fibre of the eigen-quotient over `t = (l, y₀)` is the cokernel
of `Y(l) - y₀` on `K_l = ker(φ - l q)`. -/
noncomputable def pencilFibreIso (hQ : Q.IsFiniteType) (φ q : E ⟶ Q)
    (h : ∀ l : ℂ, Epi (φ - l • q)) {f : Polynomial ℂ}
    (Y : kernel (pencilFamily φ q) ⟶ kernel (pencilFamily φ q))
    (t : 𝟙_ (Over (Spec (.of ℂ))) ⟶ chartBase f) :
    (Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ t)).left).obj
        (chartQuot X f (kernel (pencilFamily φ q)) Y) ≅
      cokernel (fibreEnd hQ φ q h Y (ptL t) - ptY t • 𝟙 (kernel (φ - ptL t • q))) :=
  chartFibreIso X t _ Y ≪≫
    cokernel.mapIso _ _ (kerFibreIso hQ φ q h (ptL t)) (kerFibreIso hQ φ q h (ptL t)) (by
      rw [eigenMap, fibreEnd, Preadditive.sub_comp, Preadditive.comp_sub, Iso.hom_inv_id_assoc,
        Linear.comp_smul, Category.comp_id]
      congr 1)

end Fibre

section Slice

open FibreLine

variable {X : Over (Spec (.of ℂ))} (f : Polynomial ℂ) (x : Spec (.of ℂ) ⟶ X.left)
  (hx : x ≫ X.hom = 𝟙 _)

/-- The slice `{x} × Spec B ⟶ X × Spec B` through a `ℂ`-point `x` of `X`. -/
noncomputable def slice : Spec (.of (Chart₀ f)) ⟶ prodChart₀ X f :=
  pullback.lift (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Chart₀ f))) ≫ x) (𝟙 _) (by
    rw [Category.assoc, hx, Category.comp_id, Category.id_comp])

/-- The section of the seesaw's normalisation is the slice. -/
theorem lift_left_eq_slice (o : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    (lift (toUnit (chartBase f) ≫ o) (𝟙 (chartBase f))).left = slice f o.left (Over.w o) := by
  refine pullback.hom_ext ((?_ : _ = _).trans (pullback.lift_fst _ _ _).symm)
    ((?_ : _ = _).trans (pullback.lift_snd _ _ _).symm)
  · change (lift (toUnit (chartBase f) ≫ o) (𝟙 (chartBase f))).left ≫
      (fst X (chartBase f)).left = _
    rw [← Over.comp_left, lift_fst, Over.comp_left, KLBaseChange.toUnit_left]
    rfl
  · change (lift (toUnit (chartBase f) ≫ o) (𝟙 (chartBase f))).left ≫
      (snd X (chartBase f)).left = _
    rw [← Over.comp_left, lift_snd, Over.id_left]
    rfl

theorem slice_toFam₀ : slice f x hx ≫ toFam₀ X (f := f) = chartMap₀ f ≫ lineAt x hx := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, toFam₀, baseMap_fst, slice, pullback.lift_fst, Category.assoc]
    refine Eq.trans ?_ (congrArg (chartMap₀ f ≫ ·) (lineAt_famX x hx).symm)
    rw [← Category.assoc, chartMap₀_aff1Str]
  · rw [Category.assoc, toFam₀, baseMap_snd, slice, pullback.lift_snd_assoc, Category.assoc]
    exact (congrArg (chartMap₀ f ≫ ·) (lineAt_famA x hx)).symm

/-- The function `y` on `Spec B`. -/
noncomputable def baseY : Γ(Spec (.of (Chart₀ f)), ⊤) :=
  (Scheme.ΓSpecIso (.of (Chart₀ f))).inv.hom QuadraticAlgebra.omega

theorem slice_chartY : (slice f x hx).appTop.hom (chartY X f) = baseY f := by
  have h := congrArg (fun k : Spec (.of (Chart₀ f)) ⟶ Spec (.of (Chart₀ f)) =>
    k.appTop.hom (baseY f))
    (pullback.lift_snd (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Chart₀ f))) ≫ x) (𝟙 _)
      (by rw [Category.assoc, hx, Category.comp_id, Category.id_comp]))
  exact h

theorem isQuadraticCover_chartMap₀ : IsQuadraticCover (chartMap₀ f) (baseY f) := by
  have h : IsPullback (chartMap₀ f) (𝟙 (Spec (.of (Chart₀ f)))) (𝟙 (Spec (.of (Polynomial ℂ))))
      (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial ℂ) (Chart₀ f)))) :=
    IsPullback.of_vert_isIso ⟨by rw [Category.id_comp, Category.comp_id]⟩
  have h3 : (Scheme.Hom.appTop (𝟙 (Spec (.of (Chart₀ f))))).hom
      ((Scheme.ΓSpecIso (.of (Chart₀ f))).inv.hom QuadraticAlgebra.omega) = baseY f := by
    simp [baseY]
  have h4 := isQuadraticCover_of_isPullback f h
  rw [h3] at h4
  exact h4

/-- **N9′.3.** The restriction of the eigen-quotient to the slice `{x} × Spec B` is the
eigen-quotient, for the double cover `Spec B ⟶ 𝔸¹`, of the restriction of `(G, Y)` to the line
`{x} × 𝔸¹`. -/
noncomputable def sliceIso (G : (fam X).Modules) (Y : G ⟶ G) :
    (Scheme.Modules.pullback (slice f x hx)).obj (chartQuot X f G Y) ≅
      eigenQuot (chartMap₀ f) (baseY f) ((Scheme.Modules.pullback (lineAt x hx)).obj G)
        ((Scheme.Modules.pullback (lineAt x hx)).map Y) :=
  baseChangeIso _ _ _ G Y ≪≫ congrIso (slice_toFam₀ f x hx) (slice_chartY f x hx) G Y ≪≫
    compIso _ _ _ G Y

theorem baseY_mul_self : baseY f * baseY f =
    (chartMap₀ f).appTop.hom ((Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv.hom f) := by
  have h1 : (QuadraticAlgebra.omega : Chart₀ f) * QuadraticAlgebra.omega =
      algebraMap (Polynomial ℂ) (Chart₀ f) f := by
    rw [QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero]
  have h2 := congrArg (fun k => k.hom f)
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap (Polynomial ℂ) (Chart₀ f))))
  rw [baseY, ← map_mul, h1]
  exact h2

theorem lineAt_polyFn : (lineAt x hx).appTop.hom (polyFn X f) =
    (Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv.hom f :=
  congrArg (fun k : aff1 ⟶ aff1 => k.appTop.hom
    ((Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv.hom f)) (lineAt_famA x hx)

/-- **N9′.3, the module.** The push-forward to `𝔸¹` of the restriction to the slice is the
restriction of `G` to the line `{x} × 𝔸¹`; by `toPush_smul`, `y` acts on it as `Y`. This is the
`B`-module "`G` along the line, with `ω` acting as `Y`". -/
noncomputable def slicePushIso {G : (fam X).Modules} [G.IsQuasicoherent] (Y : G ⟶ G)
    (hY : Y ≫ Y = (globalSmulCenter (fam X) (polyFn X f)).app G) :
    (Scheme.Modules.pullback (lineAt x hx)).obj G ≅
      (Scheme.Modules.pushforward (chartMap₀ f)).obj
        (eigenQuot (chartMap₀ f) (baseY f) ((Scheme.Modules.pullback (lineAt x hx)).obj G)
          ((Scheme.Modules.pullback (lineAt x hx)).map Y)) :=
  pushIso _ _ (isQuadraticCover_chartMap₀ f) _ (baseY_mul_self f) _ (by
    rw [← Functor.map_comp, hY, pullback_map_globalSmulCenter, lineAt_polyFn])

end Slice

section OverlapProj

variable {V W : Scheme.{0}}

@[reassoc]
theorem proj_congrIso_hom {p p' : V ⟶ W} (h : p = p') {y y' : Γ(V, ⊤)} (hy : y = y')
    (G : W.Modules) (Y : G ⟶ G) :
    proj p y Y ≫ (congrIso h hy G Y).hom = eqToHom (by rw [h]) ≫ proj p' y' Y := by
  subst h
  subst hy
  simp [congrIso]

@[reassoc]
theorem proj_congrIso_inv {p p' : V ⟶ W} (h : p = p') {y y' : Γ(V, ⊤)} (hy : y = y')
    (G : W.Modules) (Y : G ⟶ G) :
    proj p' y' Y ≫ (congrIso h hy G Y).inv = eqToHom (by rw [h]) ≫ proj p y Y := by
  subst h
  subst hy
  simp [congrIso]

@[reassoc]
theorem proj_compIso_inv {W' : Scheme.{0}} (y : Γ(V, ⊤)) (k : V ⟶ W') (p' : W' ⟶ W)
    (G : W.Modules) (Y : G ⟶ G) :
    proj k y ((Scheme.Modules.pullback p').map Y) ≫ (compIso y k p' G Y).inv =
      (Scheme.Modules.pullbackComp k p').hom.app G ≫ proj (k ≫ p') y Y := by
  rw [Iso.comp_inv_eq, Category.assoc, proj_compIso_hom, Iso.hom_inv_id_app_assoc]

@[reassoc]
theorem proj_baseChangeIso_inv (p : V ⟶ W) (y : Γ(V, ⊤)) {P : Scheme.{0}} (j : P ⟶ V)
    (G : W.Modules) (Y : G ⟶ G) :
    proj (j ≫ p) (j.appTop.hom y) Y ≫ (baseChangeIso p y j G Y).inv =
      (Scheme.Modules.pullbackComp j p).inv.app G ≫
        (Scheme.Modules.pullback j).map (proj p y Y) := by
  rw [Iso.comp_inv_eq, Category.assoc, pullback_map_proj_baseChangeIso_hom,
    Iso.inv_hom_id_app_assoc]

@[reassoc]
theorem proj_mapIso_hom (p : V ⟶ W) (y : Γ(V, ⊤)) {G G' : W.Modules} {Y : G ⟶ G}
    {Y' : G' ⟶ G'} (e : G ≅ G') (he : Y ≫ e.hom = e.hom ≫ Y') :
    proj p y Y ≫ (mapIso p y e he).hom = (Scheme.Modules.pullback p).map e.hom ≫ proj p y Y' :=
  proj_map p y e.hom he

variable {V₀ V₁ O M : Scheme.{0}} (p₀ : V₀ ⟶ W) (y₀ : Γ(V₀, ⊤)) (p₁ : V₁ ⟶ W) (y₁ : Γ(V₁, ⊤))
  (o₀ : O ⟶ V₀) (o₁ : O ⟶ V₁) (τ : O ⟶ M) (c₀ c₁ : M ⟶ W)

/-- **`overlapIso` is induced by the gluing `e`** (referee correction 5, the comparison). On the
projections from the pull-backs of `G₁`, `G₀` it is the pull-back of `e.inv` along `τ`, between
the canonical identifications `o_i^* p_i^* = τ^* c_i^*`: no scalar enters. -/
theorem pullback_map_proj_overlapIso_hom (h₀ : o₀ ≫ p₀ = τ ≫ c₀) (h₁ : o₁ ≫ p₁ = τ ≫ c₁)
    (u u' : Γ(M, ⊤)) (hu : u * u' = 1)
    (hy : o₁.appTop.hom y₁ = τ.appTop.hom u * o₀.appTop.hom y₀)
    {G₀ G₁ : W.Modules} (Y₀ : G₀ ⟶ G₀) (Y₁ : G₁ ⟶ G₁)
    (e : (Scheme.Modules.pullback c₀).obj G₀ ≅ (Scheme.Modules.pullback c₁).obj G₁)
    (he : e.hom ≫ (Scheme.Modules.pullback c₁).map Y₁ ≫ e.inv =
      (Scheme.Modules.pullback c₀).map Y₀ ≫ (globalSmulCenter M u).app _) :
    (Scheme.Modules.pullback o₁).map (proj p₁ y₁ Y₁) ≫
        (overlapIso p₀ y₀ p₁ y₁ o₀ o₁ τ c₀ c₁ h₀ h₁ u u' hu hy Y₀ Y₁ e he).hom =
      (Scheme.Modules.pullbackComp o₁ p₁).hom.app G₁ ≫ eqToHom (by rw [h₁]) ≫
        (Scheme.Modules.pullbackComp τ c₁).inv.app G₁ ≫
        (Scheme.Modules.pullback τ).map e.inv ≫
        (Scheme.Modules.pullbackComp τ c₀).hom.app G₀ ≫ eqToHom (by rw [h₀]) ≫
        (Scheme.Modules.pullbackComp o₀ p₀).inv.app G₀ ≫
        (Scheme.Modules.pullback o₀).map (proj p₀ y₀ Y₀) := by
  unfold overlapIso
  simp only [Iso.trans_hom, Iso.symm_hom]
  rw [pullback_map_proj_baseChangeIso_hom_assoc, proj_congrIso_hom_assoc,
    proj_compIso_hom_assoc, proj_mapIso_hom_assoc, proj_scaleIso_hom_assoc,
    proj_compIso_inv_assoc, proj_congrIso_inv_assoc,
    proj_baseChangeIso_inv]
  rfl

end OverlapProj

section LM

open Stacks.Zeta KLVanish DegDiv ExceptionalCurveContraction
open scoped CategoryTheory.MonObj

attribute [local instance] AlgebraicGeometry.modulesLinear famLinear famGmLinear

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

/-- **N9′ for the Lazarsfeld–Mukai pencil.** For normal forms `(1, Y₀)`, `(1, Y₁)` as in
`PencilEnd.exists_normalForms_lmE`: the eigen-quotients on the two charts are invertible (in the
form of the seesaw), their push-forwards are the kernel families, they agree on the overlap, and
over a `ℂ`-point `t = (l, y₀)` of the chart at `0` the fibre is invertible and is the cokernel of
`Y₀(l) - y₀` on `K_l = ker(φ - l q)`. -/
theorem chartQuot_lmE (hdim : topologicalKrullDim X.left = 2)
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
    (h' : ∀ l : ℂ, Epi (q - l • φ))
    (b₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily φ q))))
    (f : Polynomial ℂ)
    (b₁ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamilyInfty φ q))))
    (f₁ : Polynomial ℂ) (d : ℕ) (h₀ : b₀ 0 = 1) (hf : b₀ 1 * b₀ 1 = f • (1 : End _))
    (h₁ : b₁ 0 = 1) (hf₁ : b₁ 1 * b₁ 1 = f₁ • (1 : End _)) (hfd : f.natDegree ≤ 2 * d)
    (hrel : (glueIso hQ φ q h h').hom ≫ (Scheme.Modules.pullback (chart X (T (-1)))).map
          (endLin (R := Polynomial ℂ) _ (b₁ 1)) ≫ (glueIso hQ φ q h h').inv =
        (T (-(d : ℤ)) : LaurentPolynomial ℂ) • (Scheme.Modules.pullback (chart X (T 1))).map
          (endLin (R := Polynomial ℂ) _ (b₀ 1))) :
    Stacks.SheafOfModules.IsInvertible (X ⊗ chartBase f).left.presheaf
        (X ⊗ chartBase f).left.ringCatIsSheaf
        (chartQuot X f (kernel (pencilFamily φ q)) (endLin (R := Polynomial ℂ) _ (b₀ 1))) ∧
      Stacks.SheafOfModules.IsInvertible (X ⊗ chartBase f₁).left.presheaf
        (X ⊗ chartBase f₁).left.ringCatIsSheaf
        (chartQuot X f₁ (kernel (pencilFamilyInfty φ q))
          (endLin (R := Polynomial ℂ) _ (b₁ 1))) ∧
      Nonempty (kernel (pencilFamily φ q) ≅
        (Scheme.Modules.pushforward (toFam₀ X (f := f))).obj
          (chartQuot X f (kernel (pencilFamily φ q)) (endLin (R := Polynomial ℂ) _ (b₀ 1)))) ∧
      Nonempty (kernel (pencilFamilyInfty φ q) ≅
        (Scheme.Modules.pushforward (toFam₀ X (f := f₁))).obj
          (chartQuot X f₁ (kernel (pencilFamilyInfty φ q))
            (endLin (R := Polynomial ℂ) _ (b₁ 1)))) ∧
      Nonempty ((Scheme.Modules.pullback (overlapTo₁ X d hfd)).obj
          (chartQuot X (f.reflect (2 * d)) (kernel (pencilFamilyInfty φ q))
            (endLin (R := Polynomial ℂ) _ (b₁ 1))) ≅
        (Scheme.Modules.pullback (overlapTo₀ X (f := f))).obj
          (chartQuot X f (kernel (pencilFamily φ q)) (endLin (R := Polynomial ℂ) _ (b₀ 1)))) ∧
      ∀ τ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ chartBase f,
        Stacks.SheafOfModules.IsInvertible X.left.presheaf X.left.ringCatIsSheaf
          ((Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj
            (chartQuot X f (kernel (pencilFamily φ q))
              (endLin (R := Polynomial ℂ) _ (b₀ 1)))) ∧
        Nonempty ((Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj
            (chartQuot X f (kernel (pencilFamily φ q)) (endLin (R := Polynomial ℂ) _ (b₀ 1))) ≅
          cokernel (fibreEnd hQ φ q h (endLin (R := Polynomial ℂ) _ (b₀ 1)) (ptL τ) -
            ptY τ • 𝟙 (kernel (φ - ptL τ • q)))) := by
  have hpc := pencilChart_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs q φ hq hφ
  have hi₀ := isInvertible_chartQuot X f (endLin (R := Polynomial ℂ) _ (b₀ 1))
    (isCoherent_pullback_toFam₀ f hpc.1)
    (isCyclicAt_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 q φ hq hφ b₀ f h₀ hf)
  refine ⟨hi₀, isInvertible_chartQuot X f₁ (endLin (R := Polynomial ℂ) _ (b₁ 1))
      (isCoherent_pullback_toFam₀ f₁ hpc.2.1)
      (isCyclicAt_lmE_infty hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 q φ hq hφ b₁ f₁ h₁ hf₁),
    ⟨pushIsoEndLin (b₀ 1) f hf⟩, ⟨pushIsoEndLin (b₁ 1) f₁ hf₁⟩,
    ⟨overlapIsoEndLin (b₀ 1) (b₁ 1) f d hfd (glueIso hQ φ q h h') hrel⟩, fun τ => ⟨?_,
      ⟨pencilFibreIso hQ φ q h _ τ⟩⟩⟩
  have : Stacks.SheafOfModules.IsInvertible (prodChart₀ X f).presheaf
    (structureSheafRing (prodChart₀ X f).toRingedSpace).property
    (chartQuot X f (kernel (pencilFamily φ q)) (endLin (R := Polynomial ℂ) _ (b₀ 1))) := hi₀
  exact Stacks.Modules.isInvertible_pullback _ _

end LM

end AbelianPetri.Spectral.EigenQuotient
