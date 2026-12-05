/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.FibreMatrix
import StacksFrontier.AlgebraicGeometry.Descent.QuasiCoherent.PullbackSections

/-!
# The matrix on a line through a point off the curve: the Lazarsfeld–Mukai bundle, and `K_l`

Complements to `FibreMatrix.lean` (H2).

## Proved

* `isFiniteLocallyFreeOfRank_lmE`: `E_{C,A}` is finite locally free of rank two when
  `h⁰(A) = 2` (rank additivity on `0 → ker φ → E → Q → 0`, `rk ker φ = h⁰(A)`, `rk Q = 0`);
  `finrank_fibreAt_lmE`: its fibre at a `ℂ`-point is a plane.
* `IsLineMatrix f d N`: `¬ IsSquare f`, `N * N = f`, entries of degree `≤ d`, trace zero,
  `1 ≤ d`, `N(l) ≠ 0` for every `l`, coefficient of degree `d` not zero.
* `exists_basis_lineMatrix_lmE`: `FibreMatrix.lineMatrix_lmE` without a basis argument.
* `exists_normalForms_lineMatrix_lmE`: under the hypotheses of
  `PencilEnd.exists_normalForms_lmE` and for `x` off the curve, normal forms `b₀ f b₁ f₁ d` with
  all the conclusions of that theorem **and** a basis `b` of `E(x)` with
  `IsLineMatrix f d (lineMatrix … b Y₀)`: the same `f` and `d`.
* `exists_matrix_lmE`: the bare existential `∃ f d N, f ≠ 0 ∧ deg f ≤ 2 d ∧ IsLineMatrix f d N`.
* The last link of the dictionary. `kerPoint φ q x hx U hxU hU hQ h l : E(x) → Γ(x^* K_l)`,
  `K_l = ker(φ - l q)` (`pointMap` followed by `kerFibreIso`), is a linear bijection
  (`kerPoint_bijective`) and a section of the fibre at `x` of the inclusion `K_l → E`
  (`ι_kerPoint`: the image of `kerPoint v` in `E(x)` is `v`). With
  `fibreEnd φ q hQ h Y l : K_l ⟶ K_l` the endomorphism induced by `Y` through `kerFibreIso`,
  `lineMatrix_toLin_eq_smul_iff_kerPoint`: `N(l) v = y v` iff `kerPoint v` is an eigenvector of
  `x^* (fibreEnd Y l)` with eigenvalue `y`.
* The coherence behind `ι_kerPoint`: `comp2_id_left`, `comp2_id_right` (unit laws of
  `pullbackComp`), `unitTop_id`, `point_coherence`, `link_aux`.

## Not proved

* The form "`ψ(x₀) ∈ ℂ v`" of T5 (iii) for a map `ψ : P_a → K_l` with image in the eigenline:
  it follows from `ι_kerPoint` and `lineMatrix_toLin_eq_smul_iff_kerPoint` once the eigenline
  subsheaf `ker(Y(l) - y)` of `K_l` and its fibre at `x` are in place; not stated here.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace AbelianPetri.Spectral.FibreMatrix

open LaurentPolynomial PencilEndAlgebra PencilFamily PencilChart PencilEndFibre FibreLine
open PencilEnd PencilEndRestrict Module SpectralLine NotSquare

section Coherence

variable {P A W Y : Scheme.{0}}

theorem comp2_id_left (x : P ⟶ Y) (M : Y.Modules) :
    (comp2 (𝟙 P) x (Category.id_comp x) M).hom =
      (Scheme.Modules.pullbackId P).hom.app ((Scheme.Modules.pullback x).obj M) := by
  have hh := congrArg (fun α => α.app M) (Scheme.Modules.pseudofunctor_right_unitality x)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app]
    at hh
  simp only [comp2, Iso.trans_hom, Iso.app_hom, Scheme.Modules.pullbackCongr, eqToIso.hom]
  rw [← hh]
  simp

theorem comp2_id_right (x : P ⟶ Y) (M : Y.Modules) :
    (comp2 x (𝟙 Y) (Category.comp_id x) M).hom =
      (Scheme.Modules.pullback x).map ((Scheme.Modules.pullbackId Y).hom.app M) := by
  have hh := congrArg (fun α => α.app M) (Scheme.Modules.pseudofunctor_left_unitality x)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app]
    at hh
  simp only [comp2, Iso.trans_hom, Iso.app_hom, Scheme.Modules.pullbackCongr, eqToIso.hom]
  rw [← hh]
  simp

theorem unitTop_id (F : Y.Modules) (s : Γ(F, ⊤)) :
    ((Scheme.Modules.pullbackId Y).hom.app F).app ⊤ (unitTop (𝟙 Y) F s) = s :=
  congrArg (fun (t : F ⟶ (Scheme.Modules.pushforward (𝟙 Y)).obj F) => t.app ⊤ s)
    (pullbackId_unit F)

theorem abs_aux {C : Type*} [Category C] {O1 O2 O3 O4 O5 O6 O7 : C} (pβ : O1 ⟶ O2)
    (pαi : O2 ⟶ O3) (γ : O3 ⟶ O4) (δi : O4 ⟶ O5) (xε : O5 ⟶ O6) (xι : O6 ⟶ O7) (A1 : O2 ⟶ O7)
    (A2 : O4 ≅ O7) (Ri : O7 ⟶ O6) (k1 : pαi ≫ γ = A1 ≫ A2.inv) (k3 : δi ≫ xε = A2.hom ≫ Ri)
    (k4 : Ri ≫ xι = 𝟙 _) : pβ ≫ pαi ≫ γ ≫ δi ≫ xε ≫ xι = pβ ≫ A1 := by
  rw [← Category.assoc pαi, k1, Category.assoc, ← Category.assoc δi, k3]
  simp [k4]

/-- **Coherence at a point of a line.** -/
theorem point_coherence (x : P ⟶ Y) (a : A ⟶ P) (pt : P ⟶ A) (lam : A ⟶ W) (π : W ⟶ Y)
    (σ : Y ⟶ W) (e1 : lam ≫ π = a ≫ x) (e2 : σ ≫ π = 𝟙 Y) (e3 : x ≫ σ = pt ≫ lam)
    (e4 : pt ≫ a = 𝟙 P) (M : Y.Modules) :
    (Scheme.Modules.pullback pt).map (comp2 a x rfl M).hom ≫
        (Scheme.Modules.pullback pt).map (comp2 lam π e1 M).inv ≫
        (comp2 pt lam e3.symm ((Scheme.Modules.pullback π).obj M)).hom ≫
        (comp2 x σ rfl ((Scheme.Modules.pullback π).obj M)).inv ≫
        (Scheme.Modules.pullback x).map (comp2 σ π e2 M).hom ≫
        (Scheme.Modules.pullback x).map ((Scheme.Modules.pullbackId Y).hom.app M) =
      (comp2 pt a e4 ((Scheme.Modules.pullback x).obj M)).hom ≫
        (Scheme.Modules.pullbackId P).hom.app ((Scheme.Modules.pullback x).obj M) := by
  have ewt : pt ≫ a ≫ x = x := by rw [← Category.assoc, e4, Category.id_comp]
  have eut : (x ≫ σ) ≫ π = x := by rw [Category.assoc, e2, Category.comp_id]
  have h1 := comp2_assoc pt lam π e3.symm e1 eut ewt M
  have h2 := comp2_assoc pt a x e4 rfl (Category.id_comp x) ewt M
  have h3 := comp2_assoc x σ π rfl e2 eut (Category.comp_id x) M
  have k1 : (Scheme.Modules.pullback pt).map (comp2 lam π e1 M).inv ≫
      (comp2 pt lam e3.symm ((Scheme.Modules.pullback π).obj M)).hom =
      (comp2 pt (a ≫ x) ewt M).hom ≫ (comp2 (x ≫ σ) π eut M).inv := by
    rw [← Functor.mapIso_inv, Iso.inv_comp_eq, Functor.mapIso_hom, ← Category.assoc, h1,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have k3 : (comp2 x σ rfl ((Scheme.Modules.pullback π).obj M)).inv ≫
      (Scheme.Modules.pullback x).map (comp2 σ π e2 M).hom =
      (comp2 (x ≫ σ) π eut M).hom ≫ (comp2 x (𝟙 Y) (Category.comp_id x) M).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← h3, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have k4 : (comp2 x (𝟙 Y) (Category.comp_id x) M).inv ≫
      (Scheme.Modules.pullback x).map ((Scheme.Modules.pullbackId Y).hom.app M) = 𝟙 _ := by
    rw [← comp2_id_right, Iso.inv_hom_id]
  rw [abs_aux _ _ _ _ _ _ _ (comp2 (x ≫ σ) π eut M) _ k1 k3 k4, h2, comp2_id_left]

theorem point_coherence_apply (x : P ⟶ Y) (a : A ⟶ P) (pt : P ⟶ A) (lam : A ⟶ W) (π : W ⟶ Y)
    (σ : Y ⟶ W) (e1 : lam ≫ π = a ≫ x) (e2 : σ ≫ π = 𝟙 Y) (e3 : x ≫ σ = pt ≫ lam)
    (e4 : pt ≫ a = 𝟙 P) (M : Y.Modules) (v : Γ((Scheme.Modules.pullback x).obj M, ⊤)) :
    ((Scheme.Modules.pullback pt).map (comp2 a x rfl M).hom ≫
        (Scheme.Modules.pullback pt).map (comp2 lam π e1 M).inv ≫
        (comp2 pt lam e3.symm ((Scheme.Modules.pullback π).obj M)).hom ≫
        (comp2 x σ rfl ((Scheme.Modules.pullback π).obj M)).inv ≫
        (Scheme.Modules.pullback x).map (comp2 σ π e2 M).hom ≫
        (Scheme.Modules.pullback x).map ((Scheme.Modules.pullbackId Y).hom.app M)).app ⊤
      (unitTop pt _ (unitTop a _ v)) = v := by
  rw [point_coherence x a pt lam π σ e1 e2 e3 e4 M]
  have h1 := unitTop_comp2 pt a e4 ((Scheme.Modules.pullback x).obj M) v
  have h2 : (comp2 pt a e4 ((Scheme.Modules.pullback x).obj M)).hom.app ⊤
      ((comp2 pt a e4 ((Scheme.Modules.pullback x).obj M)).inv.app ⊤
        (unitTop (𝟙 P) ((Scheme.Modules.pullback x).obj M) v)) =
      unitTop (𝟙 P) ((Scheme.Modules.pullback x).obj M) v :=
    ConcreteCategory.congr_hom (congrArg (fun k => Scheme.Modules.Hom.app k ⊤)
      (comp2 pt a e4 ((Scheme.Modules.pullback x).obj M)).inv_hom_id) _
  rw [h1] at h2
  exact (congrArg (((Scheme.Modules.pullbackId P).hom.app
    ((Scheme.Modules.pullback x).obj M)).app ⊤) h2).trans (unitTop_id _ v)

/-- The link, abstractly: a sheaf `F` on `W` with a map to `π^*M`, trivialised along the line
by `u`, and its restriction `κ` to the section `σ`, compatible with the inclusions in `M`. -/
theorem link_aux (x : P ⟶ Y) (a : A ⟶ P) (pt : P ⟶ A) (lam : A ⟶ W) (π : W ⟶ Y)
    (σ : Y ⟶ W) (e1 : lam ≫ π = a ≫ x) (e2 : σ ≫ π = 𝟙 Y) (e3 : x ≫ σ = pt ≫ lam)
    (e4 : pt ≫ a = 𝟙 P) (M : Y.Modules) {F : W.Modules}
    (ιF : F ⟶ (Scheme.Modules.pullback π).obj M) {Kl : Y.Modules} (ιl : Kl ⟶ M)
    (κ : (Scheme.Modules.pullback σ).obj F ⟶ Kl)
    (hκ : κ ≫ ιl = (Scheme.Modules.pullback σ).map ιF ≫ (comp2 σ π e2 M).hom ≫
      (Scheme.Modules.pullbackId Y).hom.app M)
    (u : (Scheme.Modules.pullback lam).obj F ⟶
      (Scheme.Modules.pullback a).obj ((Scheme.Modules.pullback x).obj M)) [IsIso u]
    (hu : u = (Scheme.Modules.pullback lam).map ιF ≫ (comp2 lam π e1 M).hom ≫
      (comp2 a x rfl M).inv) (v : Γ((Scheme.Modules.pullback x).obj M, ⊤)) :
    ((Scheme.Modules.pullback x).map ιl).app ⊤ (((Scheme.Modules.pullback x).map κ).app ⊤
      ((squareIso e3 F).hom.app ⊤ (unitTop pt _ ((inv u).app ⊤ (unitTop a _ v))))) = v := by
  have s1 : (Scheme.Modules.pullback x).map κ ≫ (Scheme.Modules.pullback x).map ιl =
      (Scheme.Modules.pullback x).map ((Scheme.Modules.pullback σ).map ιF) ≫
        (Scheme.Modules.pullback x).map (comp2 σ π e2 M).hom ≫
        (Scheme.Modules.pullback x).map ((Scheme.Modules.pullbackId Y).hom.app M) := by
    rw [← Functor.map_comp, hκ, Functor.map_comp, Functor.map_comp]
  have s2 := squareIso_hom_naturality e3 ιF
  have s3 : (Scheme.Modules.pullback pt).map (inv u) ≫
      (Scheme.Modules.pullback pt).map ((Scheme.Modules.pullback lam).map ιF) =
      (Scheme.Modules.pullback pt).map (comp2 a x rfl M).hom ≫
        (Scheme.Modules.pullback pt).map (comp2 lam π e1 M).inv := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    rw [IsIso.inv_comp_eq, hu]
    simp
  have s4 : (squareIso e3 ((Scheme.Modules.pullback π).obj M)).hom =
      (comp2 pt lam e3.symm ((Scheme.Modules.pullback π).obj M)).hom ≫
        (comp2 x σ rfl ((Scheme.Modules.pullback π).obj M)).inv := by
    rw [squareIso_eq]
    rfl
  have m : (Scheme.Modules.pullback pt).map (inv u) ≫ (squareIso e3 F).hom ≫
      (Scheme.Modules.pullback x).map κ ≫ (Scheme.Modules.pullback x).map ιl =
      (Scheme.Modules.pullback pt).map (comp2 a x rfl M).hom ≫
        (Scheme.Modules.pullback pt).map (comp2 lam π e1 M).inv ≫
        (comp2 pt lam e3.symm ((Scheme.Modules.pullback π).obj M)).hom ≫
        (comp2 x σ rfl ((Scheme.Modules.pullback π).obj M)).inv ≫
        (Scheme.Modules.pullback x).map (comp2 σ π e2 M).hom ≫
        (Scheme.Modules.pullback x).map ((Scheme.Modules.pullbackId Y).hom.app M) := by
    rw [s1, ← Category.assoc (squareIso e3 F).hom, ← s2, Category.assoc,
      ← Category.assoc ((Scheme.Modules.pullback pt).map (inv u)), s3, s4]
    simp only [Category.assoc]
  rw [unitTop_naturality pt (inv u)]
  exact (ConcreteCategory.congr_hom (congrArg (fun k => Scheme.Modules.Hom.app k ⊤) m) _).trans
    (point_coherence_apply x a pt lam π σ e1 e2 e3 e4 M v)

end Coherence

section Link

open Scheme.Modules

attribute [local instance] AlgebraicGeometry.modulesLinear

variable {X : Over (Spec (.of ℂ))} [LocallyOfFiniteType X.hom] {E Q : X.left.Modules}
  [E.IsQuasicoherent] [Q.IsQuasicoherent] (φ q : E ⟶ Q) (x : Spec (.of ℂ) ⟶ X.left)
  (hx : x ≫ X.hom = 𝟙 _) (U : X.left.Opens) (hxU : Set.range x.base ⊆ U)
  (hU : IsZero ((Scheme.Modules.pullback U.ι).obj Q)) (hQ : Q.IsFiniteType)
  (h : ∀ l : ℂ, Epi (φ - l • q))

omit [LocallyOfFiniteType X.hom] [E.IsQuasicoherent] [Q.IsQuasicoherent] in
theorem linePullbackIso_hom (M : X.left.Modules) :
    (linePullbackIso x hx M).hom = (comp2 (lineAt x hx) (famX X) (lineAt_famX x hx) M).hom ≫
      (comp2 aff1Str x rfl M).inv := by
  simp [linePullbackIso, comp2, Scheme.Modules.pullbackCongr]

omit [LocallyOfFiniteType X.hom] [E.IsQuasicoherent] [Q.IsQuasicoherent] in
theorem fibrePullbackIso_hom_app (l : ℂ) (M : X.left.Modules) :
    (fibrePullbackIso X l).hom.app M =
      (comp2 (fibreSection X l) (famX X) (fibreSection_famX l) M).hom ≫
        (Scheme.Modules.pullbackId X.left).hom.app M := by
  simp [fibrePullbackIso, fibreIdIso, comp2]

/-- **The point of `K_l(x)` attached to `v ∈ E(x)`**, `K_l = ker(φ - l q)`, for `x` off the
curve: `pointMap` followed by `kerFibreIso`. -/
noncomputable def kerPoint (l : ℂ) :
    letI := specModule ℂ ((Scheme.Modules.pullback x).obj (kernel (φ - l • q))) ⊤
    fibreAt x E →ₗ[ℂ] Γ((Scheme.Modules.pullback x).obj (kernel (φ - l • q)), ⊤) :=
  haveI := isIso_lineTrivZero φ q x hx U hxU hU
  letI := specModule ℂ ((Scheme.Modules.pullback x).obj (kernel (φ - l • q))) ⊤
  letI := specModule ℂ ((Scheme.Modules.pullback x).obj
    ((Scheme.Modules.pullback (fibreSection X l)).obj (kernel (pencilFamily φ q)))) ⊤
  (gammaEquiv ((Scheme.Modules.pullback x).mapIso (kerFibreIso hQ φ q h l))).toLinearMap ∘ₗ
    pointMap x hx (lineTrivZero φ q x hx) l

theorem kerPoint_bijective (l : ℂ) :
    Function.Bijective (kerPoint φ q x hx U hxU hU hQ h l) := by
  have := isIso_lineTrivZero φ q x hx U hxU hU
  let := specModule ℂ ((Scheme.Modules.pullback x).obj (kernel (φ - l • q))) ⊤
  let := specModule ℂ ((Scheme.Modules.pullback x).obj
    ((Scheme.Modules.pullback (fibreSection X l)).obj (kernel (pencilFamily φ q)))) ⊤
  exact (gammaEquiv ((Scheme.Modules.pullback x).mapIso (kerFibreIso hQ φ q h l))).bijective.comp
    (pointMap_bijective x hx (lineTrivZero φ q x hx) l)

/-- **The link with `K_l`**: the image in `E(x)` of the point of `K_l(x)` attached to `v` is
`v`. -/
theorem ι_kerPoint (l : ℂ) (v : fibreAt x E) :
    ((Scheme.Modules.pullback x).map (kernel.ι (φ - l • q))).app ⊤
      (kerPoint φ q x hx U hxU hU hQ h l v) = v := by
  have := isIso_lineTrivZero φ q x hx U hxU hU
  have hκ : (kerFibreIso hQ φ q h l).hom ≫ kernel.ι (φ - l • q) =
      (Scheme.Modules.pullback (fibreSection X l)).map (kernel.ι (pencilFamily φ q)) ≫
        (comp2 (fibreSection X l) (famX X) (fibreSection_famX l) E).hom ≫
        (Scheme.Modules.pullbackId X.left).hom.app E := by
    rw [kerFibreIso_hom_ι, fibrePullbackIso_hom_app]
  have hu : lineTrivZero φ q x hx =
      (Scheme.Modules.pullback (lineAt x hx)).map (kernel.ι (pencilFamily φ q)) ≫
        (comp2 (lineAt x hx) (famX X) (lineAt_famX x hx) E).hom ≫
        (comp2 aff1Str x rfl E).inv := by
    rw [lineTrivZero, linePullbackIso_hom]
  have key := link_aux x aff1Str (aff1Pt l) (lineAt x hx) (famX X) (fibreSection X l)
    (lineAt_famX x hx) (fibreSection_famX l) (comp_fibreSection x hx l) (aff1Pt_aff1Str l) E
    (kernel.ι (pencilFamily φ q)) (kernel.ι (φ - l • q)) (kerFibreIso hQ φ q h l).hom hκ
    (lineTrivZero φ q x hx) hu v
  refine Eq.trans ?_ key
  exact congrArg (fun z => ((Scheme.Modules.pullback x).map (kernel.ι (φ - l • q))).app ⊤
    (((Scheme.Modules.pullback x).map (kerFibreIso hQ φ q h l).hom).app ⊤
      ((squareIso (comp_fibreSection x hx l) (kernel (pencilFamily φ q))).hom.app ⊤
        (unitTop (aff1Pt l) _ z)))) (chartEquiv_one_tmul _ (lineTrivZero φ q x hx) v)

/-- The endomorphism of `K_l = ker(φ - l q)` induced by an endomorphism of the family of
kernels, through `kerFibreIso`. -/
noncomputable def fibreEnd (Y : kernel (pencilFamily φ q) ⟶ kernel (pencilFamily φ q)) (l : ℂ) :
    kernel (φ - l • q) ⟶ kernel (φ - l • q) :=
  (kerFibreIso hQ φ q h l).inv ≫ (Scheme.Modules.pullback (fibreSection X l)).map Y ≫
    (kerFibreIso hQ φ q h l).hom

/-- **The dictionary, in `K_l(x)`**: `N(l) v = y v` exactly when the point of `K_l(x)` over `v`
is an eigenvector of `Y(l)` at `x`, with eigenvalue `y`. -/
theorem lineMatrix_toLin_eq_smul_iff_kerPoint (h' : ∀ l : ℂ, Epi (q - l • φ))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℂ (fibreAt x E))
    (Y : kernel (pencilFamily φ q) ⟶ kernel (pencilFamily φ q)) (l y : ℂ) (v : fibreAt x E) :
    letI := specModule ℂ ((Scheme.Modules.pullback x).obj (kernel (φ - l • q))) ⊤
    Matrix.toLin b b ((lineMatrix φ q x hx U hxU hU hQ h h' b Y).map (Polynomial.eval l)) v =
        y • v ↔
      ((Scheme.Modules.pullback x).map (fibreEnd φ q hQ h Y l)).app ⊤
          (kerPoint φ q x hx U hxU hU hQ h l v) =
        y • kerPoint φ q x hx U hxU hU hQ h l v := by
  have := isIso_lineTrivZero φ q x hx U hxU hU
  let := specModule ℂ ((Scheme.Modules.pullback x).obj (kernel (φ - l • q))) ⊤
  let := specModule ℂ ((Scheme.Modules.pullback x).obj
    ((Scheme.Modules.pullback (fibreSection X l)).obj (kernel (pencilFamily φ q)))) ⊤
  have hm : (Scheme.Modules.pullback x).map (kerFibreIso hQ φ q h l).hom ≫
      (Scheme.Modules.pullback x).map (fibreEnd φ q hQ h Y l) =
      (Scheme.Modules.pullback x).map ((Scheme.Modules.pullback (fibreSection X l)).map Y) ≫
        (Scheme.Modules.pullback x).map (kerFibreIso hQ φ q h l).hom := by
    rw [← Functor.map_comp, ← Functor.map_comp, fibreEnd, Iso.hom_inv_id_assoc]
  have he : ((Scheme.Modules.pullback x).map (fibreEnd φ q hQ h Y l)).app ⊤
      (kerPoint φ q x hx U hxU hU hQ h l v) =
      gammaEquiv ((Scheme.Modules.pullback x).mapIso (kerFibreIso hQ φ q h l))
        (((Scheme.Modules.pullback x).map
          ((Scheme.Modules.pullback (fibreSection X l)).map Y)).app ⊤
          (pointMap x hx (lineTrivZero φ q x hx) l v)) :=
    ConcreteCategory.congr_hom (congrArg (fun k => Scheme.Modules.Hom.app k ⊤) hm)
      (pointMap x hx (lineTrivZero φ q x hx) l v)
  have hs : y • kerPoint φ q x hx U hxU hU hQ h l v =
      gammaEquiv ((Scheme.Modules.pullback x).mapIso (kerFibreIso hQ φ q h l))
        (y • pointMap x hx (lineTrivZero φ q x hx) l v) :=
    (LinearEquiv.map_smul
      (gammaEquiv ((Scheme.Modules.pullback x).mapIso (kerFibreIso hQ φ q h l))) y
      (pointMap x hx (lineTrivZero φ q x hx) l v)).symm
  rw [he, hs, (LinearEquiv.injective _).eq_iff]
  exact lineMatrix_toLin_eq_smul_iff φ q x hx U hxU hU hQ h h' b Y l y v

end Link

section LM

open MonoidalCategory Stacks.Zeta KLVanish DegDiv ExceptionalCurveContraction
open scoped CategoryTheory.MonObj

attribute [local instance] AlgebraicGeometry.modulesLinear famLinear famGmLinear

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

/-- **`E_{C,A}` is finite locally free of rank two** when `h⁰(A) = 2`. -/
theorem isFiniteLocallyFreeOfRank_lmE (hdim : topologicalKrullDim X.left = 2)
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
    (q φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hq : q ≠ 0) (hφ : ∀ c : ℂ, φ ≠ c • q) :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} (lmE _ s) 2 := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsIntegral X.left := inferInstance
  obtain ⟨-, -, -, hepi, hrk⟩ := hypotheses_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs q φ hq hφ
  have hE := KernelsEigen.isCoherent_lmE hdim hamp n hn hh0 hNS t D s hD hs
  have hQ : (pushedLineBundle L t (K - D)).IsCoherent := pushedCoherent X L t (K - D)
  have hK : (kernel (φ - (0 : ℂ) • q)).IsCoherent :=
    @SheafOfModules.kernel_isCoherent _ _ _ _ _ hE hQ _
  have hS' : (ShortComplex.mk (kernel.ι (φ - (0 : ℂ) • q)) _ (kernel.condition _)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel _) inferInstance (hepi 0)
  have h3 := rankAdditive X _ hS' hK hE hQ
  have h5 : rk X (lmE _ s) = 2 + rk X (pushedLineBundle L t (K - D)) :=
    h3.trans (congrArg (· + rk X (pushedLineBundle L t (K - D))) ((hrk 0).trans h2))
  have hQ0 : rk X (pushedLineBundle L t (K - D)) = 0 := pushedRankZero_of L hdim t (K - D)
  have hdual := isFiniteLocallyFree_lmDual_of_isLMData hdim L t D s hs
  have hdc : (lmDual _ s).IsCoherent :=
    @Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFiniteLocallyFree X.left _ _ hdual
  have hEf := isFiniteLocallyFree_lmE X hdim s hdc
  exact KernelsDet.isFiniteLocallyFreeOfRank_of_rk_eq _ hEf
    (by rw [h5, hQ0])

/-- The properties of the matrix of the spectral endomorphism on a line `{x} × 𝔸¹`: the
hypotheses of the matrix leaf lemma, with `¬ IsSquare f`. -/
def IsLineMatrix (f : Polynomial ℂ) (d : ℕ) (N : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) : Prop :=
  ¬ IsSquare f ∧ N * N = Matrix.scalar (Fin 2) f ∧ (∀ i j, (N i j).natDegree ≤ d) ∧
    N.trace = 0 ∧ 1 ≤ d ∧ (∀ l : ℂ, N.map (Polynomial.eval l) ≠ 0) ∧
    N.map (fun r => r.coeff d) ≠ 0

/-- **The fibre of `E_{C,A}` at a point is a plane.** -/
theorem finrank_fibreAt_lmE (hdim : topologicalKrullDim X.left = 2)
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
    [(lmE _ s).IsQuasicoherent]
    (x : Spec (.of ℂ) ⟶ X.left) :
    finrank ℂ (fibreAt x (lmE _ s)) = 2 :=
  finrank_fibreAt x (lmE _ s) 2
    (isFiniteLocallyFreeOfRank_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 q φ hq hφ)

/-- **H2 for the Lazarsfeld–Mukai bundle, without a basis argument.** -/
theorem exists_basis_lineMatrix_lmE (hdim : topologicalKrullDim X.left = 2)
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
    {m : ℕ} (j : trivialSheaf X.left m ⟶ lmE _ s)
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
    (x : Spec (.of ℂ) ⟶ X.left) (hx : x ≫ X.hom = 𝟙 _) (U : X.left.Opens)
    (hxU : Set.range x.base ⊆ U)
    (hU : IsZero ((Scheme.Modules.pullback U.ι).obj (pushedLineBundle L t (K - D)))) :
    ∃ b : Basis (Fin 2) ℂ (fibreAt x (lmE _ s)),
      IsLineMatrix f d
        (lineMatrix φ q x hx U hxU hU hQ h h' b (endLin (R := Polynomial ℂ) _ (b₀ 1))) := by
  have hV := finrank_fibreAt_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 q φ hq hφ x
  have : Module.Finite ℂ (fibreAt x (lmE _ s)) := Module.finite_of_finrank_eq_succ hV
  exact ⟨Module.finBasisOfFinrankEq ℂ _ hV,
    lineMatrix_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 j q w hS φ hq hφ hdeg hg hQ h
      h' b₀ f b₁ f₁ d h₀ hf h₁ hf₁ hrel x hx U hxU hU _⟩

/-- **H2, packaged with the normal forms**: the same `f` and `d` serve the normal forms
`(1, Y₀)`, `(1, Y₁)` of `PencilEnd.exists_normalForms_lmE` and the matrix of `Y₀` on the line
through a point off the curve. -/
theorem exists_normalForms_lineMatrix_lmE (hdim : topologicalKrullDim X.left = 2)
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
    {m : ℕ} (j : trivialSheaf X.left m ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hq : q ≠ 0) (hφ : ∀ c : ℂ, φ ≠ c • q)
    (hdeg : divDeg D = n) (hg : IsSmoothCurveOfGenus X L t (n + 1))
    [(lmE _ s).IsQuasicoherent] [(pushedLineBundle L t (K - D)).IsQuasicoherent]
    (hQ : (pushedLineBundle L t (K - D)).IsFiniteType) (h : ∀ l : ℂ, Epi (φ - l • q))
    (h' : ∀ l : ℂ, Epi (q - l • φ))
    (x : Spec (.of ℂ) ⟶ X.left) (hx : x ≫ X.hom = 𝟙 _) (U : X.left.Opens)
    (hxU : Set.range x.base ⊆ U)
    (hU : IsZero ((Scheme.Modules.pullback U.ι).obj (pushedLineBundle L t (K - D)))) :
    ∃ (b₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily φ q))))
      (f : Polynomial ℂ)
      (b₁ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamilyInfty φ q))))
      (f₁ : Polynomial ℂ) (d : ℕ),
      (b₀ 0 = 1 ∧ b₀ 1 * b₀ 1 = f • (1 : End _) ∧ b₁ 0 = 1 ∧ b₁ 1 * b₁ 1 = f₁ • (1 : End _) ∧
      f ≠ 0 ∧ f.natDegree ≤ 2 * d ∧ f₁ = f.reflect (2 * d) ∧
      (glueIso hQ φ q h h').hom ≫ (Scheme.Modules.pullback (chart X (T (-1)))).map
          (endLin (R := Polynomial ℂ) _ (b₁ 1)) ≫ (glueIso hQ φ q h h').inv =
        (T (-(d : ℤ)) : LaurentPolynomial ℂ) • (Scheme.Modules.pullback (chart X (T 1))).map
          (endLin (R := Polynomial ℂ) _ (b₀ 1))) ∧
      ∃ b : Basis (Fin 2) ℂ (fibreAt x (lmE _ s)),
        IsLineMatrix f d
          (lineMatrix φ q x hx U hxU hU hQ h h' b (endLin (R := Polynomial ℂ) _ (b₀ 1))) := by
  obtain ⟨b₀, f, b₁, f₁, d, h₀, hf, h₁, hf₁, hf0, hdf, hf₁', hrel⟩ :=
    exists_normalForms_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 j q w hS φ hq hφ hdeg hg
      hQ h h'
  exact ⟨b₀, f, b₁, f₁, d, ⟨h₀, hf, h₁, hf₁, hf0, hdf, hf₁', hrel⟩,
    exists_basis_lineMatrix_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 j q w hS φ hq hφ
      hdeg hg hQ h h' b₀ f b₁ f₁ d h₀ hf h₁ hf₁ hrel x hx U hxU hU⟩

/-- **H2, the bare matrix**: for a point off the curve there are `f ≠ 0` of degree `≤ 2 d`, not
a square, and a matrix over `ℂ[l]` with the hypotheses of the matrix leaf lemma. -/
theorem exists_matrix_lmE (hdim : topologicalKrullDim X.left = 2)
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
    {m : ℕ} (j : trivialSheaf X.left m ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hq : q ≠ 0) (hφ : ∀ c : ℂ, φ ≠ c • q)
    (hdeg : divDeg D = n) (hg : IsSmoothCurveOfGenus X L t (n + 1))
    [(lmE _ s).IsQuasicoherent] [(pushedLineBundle L t (K - D)).IsQuasicoherent]
    (hQ : (pushedLineBundle L t (K - D)).IsFiniteType) (h : ∀ l : ℂ, Epi (φ - l • q))
    (h' : ∀ l : ℂ, Epi (q - l • φ))
    (x : Spec (.of ℂ) ⟶ X.left) (hx : x ≫ X.hom = 𝟙 _) (U : X.left.Opens)
    (hxU : Set.range x.base ⊆ U)
    (hU : IsZero ((Scheme.Modules.pullback U.ι).obj (pushedLineBundle L t (K - D)))) :
    ∃ (f : Polynomial ℂ) (d : ℕ) (N : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)),
      f ≠ 0 ∧ f.natDegree ≤ 2 * d ∧ IsLineMatrix f d N := by
  obtain ⟨b₀, f, b₁, f₁, d, ⟨-, -, -, -, hf0, hdf, -, -⟩, b, hN⟩ :=
    exists_normalForms_lineMatrix_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 j q w hS φ hq
      hφ hdeg hg hQ h h' x hx U hxU hU
  exact ⟨f, d, _, hf0, hdf, hN⟩

end LM

end AbelianPetri.Spectral.FibreMatrix
