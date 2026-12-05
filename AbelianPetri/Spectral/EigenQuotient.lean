/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.NotSquare
import AbelianPetri.Spectral.SpectralLineLocal
import StacksFrontier.AlgebraicGeometry.Flatness.BlowingUp.GrothendieckExistenceLevelIso
import StacksFrontier.AlgebraicGeometry.PullbackSections.Affine
import StacksFrontier.AlgebraicGeometry.Duality.AffinePushforwardQcohExact

/-!
# The eigen-quotient of an endomorphism with a square root of its square

Abstract part of plan J v3, N9′ (the replacement of the spectral sheaf): no curve is built.

For `p : V ⟶ W`, a global function `y` on `V`, a module `G` on `W` and `Y : G ⟶ G`,
`eigenQuot p y G Y` is the cokernel of `p^* Y - y` on `p^* G` (N9′.1). It is functorial in
`(G, Y)` (`map`, `mapIso`), commutes with every base change `j : P ⟶ V`
(`baseChangeIso`, with `pullback_map_proj_baseChangeIso_hom`), with a factorisation of `p`
(`compIso`) and with a rescaling of `(Y, y)` by a unit (`scaleIso`).

## Proved

* `stalkHom_pullback_map`: `Scheme.Modules.pullbackStalkEquiv` is natural in the module.
* `isCyclicAt_pullback`: `SpectralLine.IsCyclicAt` passes to any pullback.
* `isInvertibleModule_eigenQuot` (N9′.4): if `y² = p^♯ a` and `Y` is cyclic for `a` at every
  point, `eigenQuot` is invertible (`V` locally Noetherian, `p^* G` coherent).
* `isIso_splitMap`: for a quadratic cover (`IsQuadraticCover p y`: `(1, y)` is a basis of the
  functions over every affine open) and `G` quasi-coherent, `G ⊕ G ≅ p_* p^* G`.
* `isIso_toPush`, `pushIso` (N9′.5): for a quadratic cover with `y² = p^♯ a` and EVERY
  quasi-coherent `G` with `Y² = a`, the canonical map `G ⟶ p_* (eigenQuot)` is an isomorphism;
  no cyclicity. `toPush_smul`: it carries `Y` to multiplication by `y`; `toPush_map`: it is
  natural in `(G, Y)`.

## Not proved here

The instantiation to the charts `X × Spec B_i` of `ProductSigma` is in `EigenQuotientChart`.
Nothing here says that `eigenQuot` is flat over the base, nor identifies its restriction to a
slice `{x} × Spec B` with the tilde of a module (N9′.3).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.RegularSequence

namespace AbelianPetri.Spectral.EigenQuotient

section Def

variable {V W : Scheme.{0}} (p : V ⟶ W) (y : Γ(V, ⊤))

/-- `p^* Y - y` on `p^* G`. -/
noncomputable def eigenMap {G : W.Modules} (Y : G ⟶ G) :
    (Scheme.Modules.pullback p).obj G ⟶ (Scheme.Modules.pullback p).obj G :=
  (Scheme.Modules.pullback p).map Y - (globalSmulCenter V y).app _

/-- The eigen-quotient. -/
noncomputable abbrev eigenQuot (G : W.Modules) (Y : G ⟶ G) : V.Modules :=
  cokernel (eigenMap p y Y)

/-- The projection. -/
noncomputable abbrev proj {G : W.Modules} (Y : G ⟶ G) :
    (Scheme.Modules.pullback p).obj G ⟶ eigenQuot p y G Y :=
  cokernel.π _

@[reassoc]
theorem eigenMap_proj {G : W.Modules} (Y : G ⟶ G) : eigenMap p y Y ≫ proj p y Y = 0 :=
  cokernel.condition _

theorem globalSmul_comm {M N : V.Modules} (u : M ⟶ N) :
    (globalSmulCenter V y).app M ≫ u = u ≫ (globalSmulCenter V y).app N :=
  ((globalSmulCenter V y).naturality u).symm

@[reassoc]
theorem pullback_map_proj {G : W.Modules} (Y : G ⟶ G) :
    (Scheme.Modules.pullback p).map Y ≫ proj p y Y =
      (globalSmulCenter V y).app _ ≫ proj p y Y := by
  have h := eigenMap_proj p y Y
  rw [eigenMap, Preadditive.sub_comp, sub_eq_zero] at h
  exact h

/-- On the eigen-quotient the function `y` acts as `Y`. -/
theorem proj_globalSmul {G : W.Modules} (Y : G ⟶ G) :
    proj p y Y ≫ (globalSmulCenter V y).app (eigenQuot p y G Y) =
      (Scheme.Modules.pullback p).map Y ≫ proj p y Y := by
  rw [pullback_map_proj, globalSmul_comm]

theorem eigenMap_naturality {G G' : W.Modules} (Y : G ⟶ G) (Y' : G' ⟶ G') (h : G ⟶ G')
    (hh : Y ≫ h = h ≫ Y') :
    eigenMap p y Y ≫ (Scheme.Modules.pullback p).map h =
      (Scheme.Modules.pullback p).map h ≫ eigenMap p y Y' := by
  rw [eigenMap, eigenMap, Preadditive.sub_comp, Preadditive.comp_sub, ← Functor.map_comp,
    ← Functor.map_comp, hh, globalSmul_comm]

/-- Functoriality in `(G, Y)`. -/
noncomputable def map {G G' : W.Modules} {Y : G ⟶ G} {Y' : G' ⟶ G'} (h : G ⟶ G')
    (hh : Y ≫ h = h ≫ Y') : eigenQuot p y G Y ⟶ eigenQuot p y G' Y' :=
  cokernel.map _ _ _ _ (eigenMap_naturality p y Y Y' h hh)

@[reassoc]
theorem proj_map {G G' : W.Modules} {Y : G ⟶ G} {Y' : G' ⟶ G'} (h : G ⟶ G')
    (hh : Y ≫ h = h ≫ Y') :
    proj p y Y ≫ map p y h hh = (Scheme.Modules.pullback p).map h ≫ proj p y Y' :=
  cokernel.π_desc _ _ _

theorem map_id {G : W.Modules} (Y : G ⟶ G) :
    map p y (𝟙 G) (by rw [Category.comp_id, Category.id_comp]) = 𝟙 (eigenQuot p y G Y) := by
  rw [← cancel_epi (proj p y Y), proj_map, CategoryTheory.Functor.map_id, Category.id_comp,
    Category.comp_id]

theorem map_comp {G G' G'' : W.Modules} {Y : G ⟶ G} {Y' : G' ⟶ G'} {Y'' : G'' ⟶ G''}
    (h : G ⟶ G') (hh : Y ≫ h = h ≫ Y') (k : G' ⟶ G'') (hk : Y' ≫ k = k ≫ Y'') :
    map p y h hh ≫ map p y k hk =
      map p y (h ≫ k) (by rw [reassoc_of% hh, hk, Category.assoc]) := by
  rw [← cancel_epi (proj p y Y), proj_map_assoc, proj_map, proj_map, Functor.map_comp,
    Category.assoc]

/-- An isomorphism of pairs induces an isomorphism of eigen-quotients. -/
noncomputable def mapIso {G G' : W.Modules} {Y : G ⟶ G} {Y' : G' ⟶ G'} (e : G ≅ G')
    (he : Y ≫ e.hom = e.hom ≫ Y') : eigenQuot p y G Y ≅ eigenQuot p y G' Y' where
  hom := map p y e.hom he
  inv := map p y e.inv (by rw [Iso.comp_inv_eq, Category.assoc, he, e.inv_hom_id_assoc])
  hom_inv_id := by
    rw [map_comp, ← map_id]
    congr 1
    exact e.hom_inv_id
  inv_hom_id := by
    rw [map_comp, ← map_id]
    congr 1
    exact e.inv_hom_id

/-- Base change. -/
noncomputable def baseChangeIso {P : Scheme.{0}} (j : P ⟶ V) (G : W.Modules) (Y : G ⟶ G) :
    (Scheme.Modules.pullback j).obj (eigenQuot p y G Y) ≅
      eigenQuot (j ≫ p) (j.appTop.hom y) G Y :=
  PreservesCokernel.iso (Scheme.Modules.pullback j) (eigenMap p y Y) ≪≫
    cokernel.mapIso _ _ ((Scheme.Modules.pullbackComp j p).app G)
      ((Scheme.Modules.pullbackComp j p).app G) (by
        rw [eigenMap, eigenMap, Functor.map_sub, Preadditive.sub_comp, Preadditive.comp_sub,
          pullback_map_globalSmulCenter]
        congr 1
        · exact (Scheme.Modules.pullbackComp j p).hom.naturality Y
        · exact globalSmul_comm _ _)

@[reassoc]
theorem pullback_map_proj_baseChangeIso_hom {P : Scheme.{0}} (j : P ⟶ V) (G : W.Modules)
    (Y : G ⟶ G) :
    (Scheme.Modules.pullback j).map (proj p y Y) ≫ (baseChangeIso p y j G Y).hom =
      (Scheme.Modules.pullbackComp j p).hom.app G ≫ proj (j ≫ p) (j.appTop.hom y) Y := by
  have h1 : (Scheme.Modules.pullback j).map (proj p y Y) ≫
      (PreservesCokernel.iso (Scheme.Modules.pullback j) (eigenMap p y Y)).hom =
        cokernel.π _ := by
    rw [← Iso.eq_comp_inv, PreservesCokernel.iso_inv, π_comp_cokernelComparison]
  rw [baseChangeIso, Iso.trans_hom, reassoc_of% h1]
  exact cokernel.π_desc _ _ _

/-- The eigen-quotient along a composite `k ≫ p'` is the eigen-quotient along `k` of the
pulled-back pair. -/
noncomputable def compIso {W' : Scheme.{0}} (k : V ⟶ W') (p' : W' ⟶ W) (G : W.Modules)
    (Y : G ⟶ G) :
    eigenQuot (k ≫ p') y G Y ≅
      eigenQuot k y ((Scheme.Modules.pullback p').obj G) ((Scheme.Modules.pullback p').map Y) :=
  cokernel.mapIso _ _ ((Scheme.Modules.pullbackComp k p').app G).symm
    ((Scheme.Modules.pullbackComp k p').app G).symm (by
      rw [eigenMap, eigenMap, Preadditive.sub_comp, Preadditive.comp_sub]
      congr 1
      · exact ((Scheme.Modules.pullbackComp k p').inv.naturality Y)
      · exact globalSmul_comm _ _)

@[reassoc]
theorem proj_compIso_hom {W' : Scheme.{0}} (k : V ⟶ W') (p' : W' ⟶ W) (G : W.Modules)
    (Y : G ⟶ G) :
    proj (k ≫ p') y Y ≫ (compIso y k p' G Y).hom =
      (Scheme.Modules.pullbackComp k p').inv.app G ≫
        proj k y ((Scheme.Modules.pullback p').map Y) :=
  cokernel.π_desc _ _ _

/-- The eigen-quotient depends on `p` only up to equality. -/
noncomputable def congrIso {p p' : V ⟶ W} (h : p = p') {y y' : Γ(V, ⊤)} (hy : y = y')
    (G : W.Modules) (Y : G ⟶ G) : eigenQuot p y G Y ≅ eigenQuot p' y' G Y :=
  eqToIso (by rw [h, hy])

/-- Multiplication by a unit, as an isomorphism. -/
noncomputable def smulIso (u u' : Γ(V, ⊤)) (hu : u * u' = 1) (M : V.Modules) : M ≅ M where
  hom := (globalSmulCenter V u).app M
  inv := (globalSmulCenter V u').app M
  hom_inv_id := by
    rw [PencilChart.globalSmulCenter_mul_app, mul_comm, hu, PencilChart.globalSmulCenter_one_app]
  inv_hom_id := by
    rw [PencilChart.globalSmulCenter_mul_app, hu, PencilChart.globalSmulCenter_one_app]

/-- Rescaling: if `p^* Y' = u · p^* Y` for a unit `u`, the eigen-quotient of `(Y', u y)` is that
of `(Y, y)`. -/
noncomputable def scaleIso (u u' : Γ(V, ⊤)) (hu : u * u' = 1) {G : W.Modules} (Y Y' : G ⟶ G)
    (h : (Scheme.Modules.pullback p).map Y' =
      (Scheme.Modules.pullback p).map Y ≫ (globalSmulCenter V u).app _) :
    eigenQuot p (u * y) G Y' ≅ eigenQuot p y G Y :=
  cokernel.mapIso _ _ (smulIso u u' hu _) (Iso.refl _) (by
    change _ ≫ 𝟙 _ = (globalSmulCenter V u).app _ ≫ _
    rw [Category.comp_id, eigenMap, eigenMap, h, Preadditive.comp_sub,
      ← PencilChart.globalSmulCenter_mul_app y u, globalSmul_comm u ((globalSmulCenter V y).app _),
      globalSmul_comm u ((Scheme.Modules.pullback p).map Y)])

@[reassoc]
theorem proj_scaleIso_hom (u u' : Γ(V, ⊤)) (hu : u * u' = 1) {G : W.Modules} (Y Y' : G ⟶ G)
    (h : (Scheme.Modules.pullback p).map Y' =
      (Scheme.Modules.pullback p).map Y ≫ (globalSmulCenter V u).app _) :
    proj p (u * y) Y' ≫ (scaleIso p y u u' hu Y Y' h).hom = proj p y Y := by
  refine (cokernel.π_desc _ _ _).trans ?_
  exact Category.id_comp _

end Def

/-! ### Cyclicity passes to a pullback; invertibility -/

section Algebra

open scoped TensorProduct

/-- A basis `(v, Y v)` with `Y² = a` stays one after any base change. -/
theorem exists_cyclic_baseChange {A B N : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup N] [Module A N] (Φ : (A × A) ≃ₗ[A] N) (Y : N →ₗ[A] N) (a : A)
    (hΦ : ∀ x : A × A, Y (Φ x) = Φ (a * x.2, x.1)) :
    ∃ Ψ : (B × B) ≃ₗ[B] B ⊗[A] N, ∀ x : B × B,
      Y.baseChange B (Ψ x) = Ψ (algebraMap A B a * x.2, x.1) := by
  let ψ : B ⊗[A] (A × A) ≃ₗ[B] B × B :=
    (TensorProduct.prodRight A B B A A).trans
      ((TensorProduct.AlgebraTensorModule.rid A B B).prodCongr
        (TensorProduct.AlgebraTensorModule.rid A B B))
  have hψ : ∀ x : B × B, ψ.symm x =
      x.1 ⊗ₜ[A] ((1 : A), (0 : A)) + x.2 ⊗ₜ[A] ((0 : A), (1 : A)) := fun x => by
    rw [LinearEquiv.symm_apply_eq, map_add]
    simp [ψ]
  let c : B ⊗[A] (A × A) ≃ₗ[B] B ⊗[A] N :=
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B) Φ
  have hc : ∀ (b : B) (x : A × A), c (b ⊗ₜ[A] x) = b ⊗ₜ[A] Φ x := fun b x => rfl
  refine ⟨ψ.symm.trans c, fun x => ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hψ, hψ, map_add, map_add, map_add, hc,
    hc, hc, hc, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, hΦ, hΦ]
  simp only [mul_zero, mul_one]
  have e : ((a, (0 : A)) : A × A) = a • ((1 : A), (0 : A)) := by simp
  rw [e, map_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, add_comm,
    mul_comm]

end Algebra

section Cyclic

open Stacks.AlgebraicGeometry.ReflexiveModules Stacks.SheafOfModules.SheafHomStalk
open SpectralLine
open scoped TensorProduct

/-- **Stacks 0098 is natural in the module**: under `Scheme.Modules.pullbackStalkEquiv` the stalk
of `j^* u` is the base change of the stalk of `u`. -/
theorem stalkHom_pullback_map {P W : Scheme.{0}} (j : P ⟶ W) {F G : W.Modules} (u : F ⟶ G)
    (x : P) :
    letI : Algebra (ringStalk W.sheaf (j x)) (ringStalk P.sheaf x) := (j.stalkMap x).hom.toAlgebra
    ∀ w : (ringStalk P.sheaf x) ⊗[ringStalk W.sheaf (j x)] (modStalk F (j x)),
      stalkHom ((Scheme.Modules.pullback j).map u) x
          ((Scheme.Modules.pullbackStalkEquiv j F x).symm w) =
        (Scheme.Modules.pullbackStalkEquiv j G x).symm
          ((stalkHom u (j x)).baseChange (ringStalk P.sheaf x) w) := by
  let : Algebra (ringStalk W.sheaf (j x)) (ringStalk P.sheaf x) := (j.stalkMap x).hom.toAlgebra
  let eF : modStalk ((Scheme.Modules.pullback j).obj F) x ≃ₗ[ringStalk P.sheaf x]
      (ringStalk P.sheaf x) ⊗[ringStalk W.sheaf (j x)] (modStalk F (j x)) :=
    Scheme.Modules.pullbackStalkEquiv j F x
  let eG : modStalk ((Scheme.Modules.pullback j).obj G) x ≃ₗ[ringStalk P.sheaf x]
      (ringStalk P.sheaf x) ⊗[ringStalk W.sheaf (j x)] (modStalk G (j x)) :=
    Scheme.Modules.pullbackStalkEquiv j G x
  let L : (ringStalk P.sheaf x) ⊗[ringStalk W.sheaf (j x)] (modStalk F (j x))
      →ₗ[ringStalk P.sheaf x] modStalk ((Scheme.Modules.pullback j).obj G) x :=
    stalkHom ((Scheme.Modules.pullback j).map u) x ∘ₗ eF.symm.toLinearMap
  let L' : (ringStalk P.sheaf x) ⊗[ringStalk W.sheaf (j x)] (modStalk F (j x))
      →ₗ[ringStalk P.sheaf x] modStalk ((Scheme.Modules.pullback j).obj G) x :=
    eG.symm.toLinearMap ∘ₗ (stalkHom u (j x)).baseChange (ringStalk P.sheaf x)
  intro w
  change L w = L' w
  induction w using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | tmul r m0 =>
    have e1 : r ⊗ₜ[ringStalk W.sheaf (j x)] m0 =
        r • ((1 : ringStalk P.sheaf x) ⊗ₜ[ringStalk W.sheaf (j x)] m0) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [e1, map_smul, map_smul]
    congr 1
    obtain ⟨V, hz, t, rfl⟩ := exists_germ_eq F m0
    have e2 : eF.symm ((1 : ringStalk P.sheaf x) ⊗ₜ[ringStalk W.sheaf (j x)]
        germAt F V (j x) hz t) = _ :=
      Scheme.Modules.pullbackStalkEquiv_symm_one_tmul j F x V hz t
    have e3 : eG.symm ((1 : ringStalk P.sheaf x) ⊗ₜ[ringStalk W.sheaf (j x)]
        germAt G V (j x) hz (Scheme.Modules.Hom.app u V t)) = _ :=
      Scheme.Modules.pullbackStalkEquiv_symm_one_tmul j G x V hz
        (Scheme.Modules.Hom.app u V t)
    have n := (Scheme.Modules.pullbackPushforwardAdjunction j).unit.naturality u
    simp only [Functor.id_map, Functor.comp_map] at n
    have hs := congrArg (fun r : F ⟶ (Scheme.Modules.pushforward j).obj
      ((Scheme.Modules.pullback j).obj G) => r.val.app (op V) t) n
    refine (congrArg (stalkHom ((Scheme.Modules.pullback j).map u) x) e2).trans ?_
    refine (stalkHom_germAt ((Scheme.Modules.pullback j).map u) x (j ⁻¹ᵁ V) hz _).trans ?_
    refine (congrArg (germAt ((Scheme.Modules.pullback j).obj G) (j ⁻¹ᵁ V) x hz)
      hs.symm).trans ?_
    refine e3.symm.trans ?_
    exact congrArg (fun y => eG.symm ((1 : ringStalk P.sheaf x) ⊗ₜ[ringStalk W.sheaf (j x)] y))
      (stalkHom_germAt u (j x) V hz t).symm

/-- **Cyclicity passes to a pullback.** If `Y` is cyclic for `a` at `j x`, then `j^* Y` is cyclic
for `j^♯ a` at `x`. No hypothesis on `j` or on the module. -/
theorem isCyclicAt_pullback {P W : Scheme.{0}} (j : P ⟶ W) {F : W.Modules} (Y : F ⟶ F)
    (a : Γ(W, ⊤)) (x : P) (h : IsCyclicAt Y a (j x)) :
    IsCyclicAt ((Scheme.Modules.pullback j).map Y) (j.appTop.hom a) x := by
  let : Algebra (ringStalk W.sheaf (j x)) (ringStalk P.sheaf x) := (j.stalkMap x).hom.toAlgebra
  obtain ⟨Φ, hΦ⟩ := h
  obtain ⟨Ψ, hΨ⟩ := exists_cyclic_baseChange (B := ringStalk P.sheaf x) Φ (stalkHom Y (j x)) _ hΦ
  let eF : modStalk ((Scheme.Modules.pullback j).obj F) x ≃ₗ[ringStalk P.sheaf x]
      (ringStalk P.sheaf x) ⊗[ringStalk W.sheaf (j x)] (modStalk F (j x)) :=
    Scheme.Modules.pullbackStalkEquiv j F x
  refine ⟨Ψ.trans eF.symm, fun v => ?_⟩
  have h1 := stalkHom_pullback_map j Y x (Ψ v)
  have h2 : (TopCat.Presheaf.germ P.sheaf.obj ⊤ x trivial).hom (j.appTop.hom a) =
      algebraMap (ringStalk W.sheaf (j x)) (ringStalk P.sheaf x)
        ((TopCat.Presheaf.germ W.sheaf.obj ⊤ (j x) trivial).hom a) :=
    (j.germ_stalkMap_apply ⊤ x trivial a).symm
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, h2, ← hΨ]
  exact h1

variable {V W : Scheme.{0}} (p : V ⟶ W) (y : Γ(V, ⊤))

/-- **N9′.4, stalks.** At a point `w` of `V` such that `Y` is cyclic for `a` at `p w`, where
`y² = p^♯ a`, the stalk of the eigen-quotient is free of rank one. -/
theorem nonempty_stalk_eigenQuot {G : W.Modules} (Y : G ⟶ G) (a : Γ(W, ⊤))
    (hy : y * y = p.appTop.hom a) (w : V) (hc : IsCyclicAt Y a (p w)) :
    Nonempty (modStalk (eigenQuot p y G Y) w ≃ₗ[ringStalk V.sheaf w] ringStalk V.sheaf w) :=
  NotSquare.nonempty_stalk_cokernel ((Scheme.Modules.pullback p).map Y) (eigenMap p y Y) y
    (sub_add_cancel _ _) w (hy ▸ isCyclicAt_pullback p Y a w hc)

/-- **N9′.4.** If `y² = p^♯ a` and `Y` is cyclic for `a` at every point, the eigen-quotient is an
invertible module. -/
theorem isInvertibleModule_eigenQuot [IsLocallyNoetherian V] {G : W.Modules} (Y : G ⟶ G)
    (a : Γ(W, ⊤)) (hy : y * y = p.appTop.hom a)
    (hG : ((Scheme.Modules.pullback p).obj G).IsCoherent)
    (hc : ∀ w : V, IsCyclicAt Y a (p w)) :
    Stacks.Ample.IsInvertibleModule V (eigenQuot p y G Y) :=
  NotSquare.isInvertibleModule_cokernel hG ((Scheme.Modules.pullback p).map Y) (eigenMap p y Y) y
    (sub_add_cancel _ _) (fun w => hy ▸ isCyclicAt_pullback p Y a w (hc w))

end Cyclic

/-! ### The push-forward of the eigen-quotient -/

section PushAlgebra

open scoped TensorProduct

variable {R N M : Type*} [CommRing R] [AddCommGroup N] [Module R N] [AddCommGroup M] [Module R M]

/-- If `n₁`, `n₂` span `N`, every element of `N ⊗ M` is `n₁ ⊗ a + n₂ ⊗ b`. -/
theorem exists_tmul_add_tmul (n₁ n₂ : N) (h : ∀ t : N, ∃ rs : R × R, t = rs.1 • n₁ + rs.2 • n₂)
    (w : N ⊗[R] M) : ∃ a b : M, w = n₁ ⊗ₜ[R] a + n₂ ⊗ₜ[R] b := by
  induction w using TensorProduct.inductionOn with
  | tmul t m =>
    obtain ⟨rs, rfl⟩ := h t
    exact ⟨rs.1 • m, rs.2 • m, by
      rw [TensorProduct.add_tmul, TensorProduct.smul_tmul, TensorProduct.smul_tmul]⟩
  | add x x' hx hx' =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨a', b', rfl⟩ := hx'
    exact ⟨a + a', b + b', by rw [TensorProduct.tmul_add, TensorProduct.tmul_add]; abel⟩

/-- If `(n₁, n₂)` is a basis of `N`, then `n₁ ⊗ a + n₂ ⊗ b = 0` only for `a = b = 0`. -/
theorem eq_zero_of_tmul_add_tmul (n₁ n₂ : N)
    (h : ∀ t : N, ∃! rs : R × R, t = rs.1 • n₁ + rs.2 • n₂) (a b : M)
    (hab : n₁ ⊗ₜ[R] a + n₂ ⊗ₜ[R] b = 0) : a = 0 ∧ b = 0 := by
  let L : R × R →ₗ[R] N :=
    (LinearMap.fst R R R).smulRight n₁ + (LinearMap.snd R R R).smulRight n₂
  have hL : ∀ rs : R × R, L rs = rs.1 • n₁ + rs.2 • n₂ := fun rs => rfl
  have hbij : Function.Bijective L := by
    refine ⟨fun rs rs' hrs => ?_, fun t => ?_⟩
    · obtain ⟨r0, -, hu⟩ := h (L rs)
      exact (hu rs (hL rs)).trans (hu rs' (hrs.trans (hL rs'))).symm
    · obtain ⟨rs, hrs, -⟩ := h t
      exact ⟨rs, (hL rs).trans hrs.symm⟩
  let e : (R × R) ≃ₗ[R] N := LinearEquiv.ofBijective L hbij
  have he1 : e.symm n₁ = (1, 0) := by
    rw [LinearEquiv.symm_apply_eq]
    change n₁ = (1 : R) • n₁ + (0 : R) • n₂
    rw [one_smul, zero_smul, add_zero]
  have he2 : e.symm n₂ = (0, 1) := by
    rw [LinearEquiv.symm_apply_eq]
    change n₂ = (0 : R) • n₁ + (1 : R) • n₂
    rw [one_smul, zero_smul, zero_add]
  let T : N ⊗[R] M →ₗ[R] M × M := TensorProduct.lift
    (LinearMap.mk₂ R (fun (t : N) (m : M) => ((e.symm t).1 • m, (e.symm t).2 • m))
      (fun t t' m => by simp [add_smul]) (fun c t m => by simp [mul_smul])
      (fun t m m' => by simp) (fun c t m => by simp [smul_comm c]))
  have hT := congrArg T hab
  rw [map_add, map_zero] at hT
  change ((e.symm n₁).1 • a, (e.symm n₁).2 • a) + ((e.symm n₂).1 • b, (e.symm n₂).2 • b) = 0
    at hT
  rw [he1, he2] at hT
  simpa using hT

/-- A cokernel computed in a splitting. If `(i₁, i₂) : G ⊕ G ≅ H` and `D` acts in this splitting
by `(a, b) ↦ (Y a - φ b, Y b - a)` with `Y² = φ`, then `(a, b) ↦ a + Y b` is a cokernel of `D`. -/
theorem exists_isColimit_of_split {C : Type*} [Category C] [Preadditive C] {G H : C}
    [HasBinaryBiproduct G G] (i₁ i₂ : G ⟶ H) [IsIso (biprod.desc i₁ i₂)] (D : H ⟶ H)
    (Y φ : G ⟶ G) (h₁ : i₁ ≫ D = Y ≫ i₁ - i₂) (h₂ : i₂ ≫ D = Y ≫ i₂ - φ ≫ i₁)
    (hY : Y ≫ Y = φ) :
    ∃ (ρ : H ⟶ G) (hρ : D ≫ ρ = 0), i₁ ≫ ρ = 𝟙 G ∧ i₂ ≫ ρ = Y ∧
      Nonempty (IsColimit (CokernelCofork.ofπ ρ hρ)) := by
  have hi₁ : biprod.inl ≫ biprod.desc i₁ i₂ = i₁ := biprod.inl_desc _ _
  have hi₂ : biprod.inr ≫ biprod.desc i₁ i₂ = i₂ := biprod.inr_desc _ _
  let ρ : H ⟶ G := inv (biprod.desc i₁ i₂) ≫ biprod.desc (𝟙 G) Y
  have r₁ : i₁ ≫ ρ = 𝟙 G := by
    rw [← hi₁, Category.assoc, IsIso.hom_inv_id_assoc, biprod.inl_desc]
  have r₂ : i₂ ≫ ρ = Y := by
    rw [← hi₂, Category.assoc, IsIso.hom_inv_id_assoc, biprod.inr_desc]
  have hext : ∀ {Z : C} (u v : H ⟶ Z), i₁ ≫ u = i₁ ≫ v → i₂ ≫ u = i₂ ≫ v → u = v := by
    intro Z u v hu hv
    rw [← cancel_epi (biprod.desc i₁ i₂)]
    refine biprod.hom_ext' _ _ ?_ ?_
    · rw [biprod.inl_desc_assoc, biprod.inl_desc_assoc, hu]
    · rw [biprod.inr_desc_assoc, biprod.inr_desc_assoc, hv]
  have hρ : D ≫ ρ = 0 := by
    refine hext _ _ ?_ ?_
    · rw [reassoc_of% h₁, Preadditive.sub_comp, Category.assoc, r₁, r₂, Category.comp_id,
        sub_self, comp_zero]
    · rw [reassoc_of% h₂, Preadditive.sub_comp, Category.assoc, Category.assoc, r₁, r₂,
        Category.comp_id, hY, sub_self, comp_zero]
  refine ⟨ρ, hρ, r₁, r₂, ⟨CokernelCofork.IsColimit.ofπ ρ hρ (fun {Z} t _ => i₁ ≫ t)
    (fun {Z} t ht => ?_) (fun {Z} t ht m hm => ?_)⟩⟩
  · refine hext _ _ ?_ ?_
    · rw [reassoc_of% r₁]
    · rw [reassoc_of% r₂]
      have h3 : (Y ≫ i₁ - i₂) ≫ t = 0 := by rw [← h₁, Category.assoc, ht, comp_zero]
      rw [Preadditive.sub_comp, sub_eq_zero, Category.assoc] at h3
      exact h3
  · rw [← hm, reassoc_of% r₁]

open scoped ChangeOfRings in
/-- The two previous statements for an extension of scalars along `φ`, when `(1, y)` is a basis
of the target of `φ` over its source. -/
theorem extendScalars_of_basis {A B : CommRingCat.{0}} (φ : A ⟶ B) (M : ModuleCat.{0} A) (y : B)
    (h : ∀ t : B, ∃! rs : A × A, t = φ.hom rs.1 + φ.hom rs.2 * y) :
    (∀ w : (ModuleCat.extendScalars φ.hom).obj M, ∃ a b : M,
      w = (1 : B) ⊗ₜ[A, φ.hom] a + y ⊗ₜ[A, φ.hom] b) ∧
    ∀ a b : M, ((1 : B) ⊗ₜ[A, φ.hom] a + y ⊗ₜ[A, φ.hom] b :
      (ModuleCat.extendScalars φ.hom).obj M) = 0 → a = 0 ∧ b = 0 := by
  let n₁ : (ModuleCat.restrictScalars φ.hom).obj (ModuleCat.of B B) := (1 : B)
  let n₂ : (ModuleCat.restrictScalars φ.hom).obj (ModuleCat.of B B) := y
  have h' : ∀ t : (ModuleCat.restrictScalars φ.hom).obj (ModuleCat.of B B),
      ∃! rs : A × A, t = rs.1 • n₁ + rs.2 • n₂ := fun t => by
    obtain ⟨rs, h1, h2⟩ := h t
    refine ⟨rs, h1.trans ?_, fun rs' hr => h2 rs' (hr.trans ?_)⟩
    · change _ = φ.hom rs.1 * 1 + φ.hom rs.2 * y
      rw [mul_one]
    · change φ.hom rs'.1 * 1 + φ.hom rs'.2 * y = _
      rw [mul_one]
  exact ⟨fun w => exists_tmul_add_tmul (R := A)
      (N := (ModuleCat.restrictScalars φ.hom).obj (ModuleCat.of B B)) (M := M) n₁ n₂
      (fun t => (h' t).exists) w,
    fun a b hab => eq_zero_of_tmul_add_tmul (R := A)
      (N := (ModuleCat.restrictScalars φ.hom).obj (ModuleCat.of B B)) (M := M) n₁ n₂ h' a b
      hab⟩

open scoped ChangeOfRings in
/-- The same, transported along an isomorphism out of the extension of scalars that is
normalised on pure tensors by a map `σ`. -/
theorem of_basis_of_iso {A B : CommRingCat.{0}} (φ : A ⟶ B) (M : ModuleCat.{0} A)
    (N : ModuleCat.{0} B) (y : B)
    (h : ∀ t : B, ∃! rs : A × A, t = φ.hom rs.1 + φ.hom rs.2 * y)
    (ι : (ModuleCat.extendScalars φ.hom).obj M ≅ N) (σ : M → N)
    (hι : ∀ (t : B) (a : M), ι.hom (t ⊗ₜ[A, φ.hom] a) = t • σ a) :
    (∀ s : N, ∃ a b : M, s = σ a + y • σ b) ∧
      ∀ a b : M, σ a + y • σ b = 0 → a = 0 ∧ b = 0 := by
  obtain ⟨hex, hun⟩ := extendScalars_of_basis φ M y h
  have key : ∀ a b : M, ι.hom (((1 : B) ⊗ₜ[A, φ.hom] a + y ⊗ₜ[A, φ.hom] b :
      (ModuleCat.extendScalars φ.hom).obj M)) = σ a + y • σ b := fun a b => by
    have h1 := hι 1 a
    rw [one_smul] at h1
    exact (ι.hom.hom.map_add _ _).trans (congrArg₂ (· + ·) h1 (hι y b))
  refine ⟨fun s => ?_, fun a b hab => ?_⟩
  · obtain ⟨a, b, hw⟩ := hex (ι.inv s)
    refine ⟨a, b, Eq.trans ?_ (key a b)⟩
    rw [← hw]
    exact (ι.inv_hom_id_apply s).symm
  · exact hun a b ((ConcreteCategory.bijective_of_isIso ι.hom).1
      (((key a b).trans hab).trans ι.hom.hom.map_zero.symm))

end PushAlgebra

section Push

open scoped TensorProduct ChangeOfRings

variable {V W : Scheme.{0}} (p : V ⟶ W) (y : Γ(V, ⊤))

/-- `(1, y)` is a basis of the functions on `p⁻¹ U` over the functions on `U`, for every affine
open `U`: the morphism `p` is the double cover `𝒪[y]`. -/
def IsQuadraticCover : Prop :=
  ∀ U : W.Opens, IsAffineOpen U → ∀ t : Γ(V, p ⁻¹ᵁ U), ∃! rs : Γ(W, U) × Γ(W, U),
    t = (p.appLE U (p ⁻¹ᵁ U) le_rfl).hom rs.1 +
      (p.appLE U (p ⁻¹ᵁ U) le_rfl).hom rs.2 * V.presheaf.map (p ⁻¹ᵁ U).leTop.op y

/-- The canonical map `G ⟶ p_* (eigenQuot)`: the unit followed by the projection. -/
noncomputable def toPush {G : W.Modules} (Y : G ⟶ G) :
    G ⟶ (Scheme.Modules.pushforward p).obj (eigenQuot p y G Y) :=
  (Scheme.Modules.pullbackPushforwardAdjunction p).unit.app G ≫
    (Scheme.Modules.pushforward p).map (proj p y Y)

/-- Sections of `p^* G` over `p⁻¹ U`, `U` affine: they are the `η a + y · η b`, uniquely. -/
theorem sections_pullback [IsAffineHom p] (hq : IsQuadraticCover p y) (G : W.Modules)
    [G.IsQuasicoherent] {U : W.Opens} (hU : IsAffineOpen U) :
    (∀ s : Γ((Scheme.Modules.pullback p).obj G, p ⁻¹ᵁ U), ∃ a b : Γ(G, U),
      s = Scheme.Modules.pullbackSection p G U (p ⁻¹ᵁ U) le_rfl a +
        V.presheaf.map (p ⁻¹ᵁ U).leTop.op y •
          Scheme.Modules.pullbackSection p G U (p ⁻¹ᵁ U) le_rfl b) ∧
    ∀ a b : Γ(G, U), Scheme.Modules.pullbackSection p G U (p ⁻¹ᵁ U) le_rfl a +
        V.presheaf.map (p ⁻¹ᵁ U).leTop.op y •
          Scheme.Modules.pullbackSection p G U (p ⁻¹ᵁ U) le_rfl b = 0 → a = 0 ∧ b = 0 := by
  refine of_basis_of_iso (p.appLE U (p ⁻¹ᵁ U) le_rfl) (ModuleCat.of Γ(W, U) Γ(G, U))
    (ModuleCat.of Γ(V, p ⁻¹ᵁ U) Γ((Scheme.Modules.pullback p).obj G, p ⁻¹ᵁ U))
    (V.presheaf.map (p ⁻¹ᵁ U).leTop.op y) (hq U hU)
    (affinePullbackSectionsBaseChangeIso p G hU (hU.preimage p) le_rfl)
    (Scheme.Modules.pullbackSection p G U (p ⁻¹ᵁ U) le_rfl) (fun t a => ?_)
  have h1 := affinePullbackSectionsBaseChangeIso_tmul p G hU (hU.preimage p) le_rfl t a
  have h2 := affinePullbackSectionsBaseChangeIso_one_tmul p G hU (hU.preimage p) le_rfl a
  rw [h2] at h1
  exact h1

/-- `(a, b) ↦ η a + y · η b`, from `G ⊕ G` to `p_* p^* G`. -/
noncomputable def splitMap (G : W.Modules) :
    G ⊞ G ⟶ (Scheme.Modules.pushforward p).obj ((Scheme.Modules.pullback p).obj G) :=
  biprod.desc ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app G)
    ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app G ≫
      (Scheme.Modules.pushforward p).map ((globalSmulCenter V y).app _))

theorem pullbackSection_self (G : W.Modules) (U : W.Opens) (a : Γ(G, U)) :
    Scheme.Modules.pullbackSection p G U (p ⁻¹ᵁ U) le_rfl a =
      ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app G).val.app (op U) a := by
  unfold Scheme.Modules.pullbackSection
  rw [show (homOfLE (le_refl (p ⁻¹ᵁ U))).op = 𝟙 _ from Subsingleton.elim _ _,
    PresheafOfModules.map_id]
  rfl

theorem splitMap_inl_app (G : W.Modules) (U : W.Opens) (a : Γ(G, U)) :
    (splitMap p y G).val.app (op U) ((biprod.inl : G ⟶ G ⊞ G).val.app (op U) a) =
      Scheme.Modules.pullbackSection p G U (p ⁻¹ᵁ U) le_rfl a := by
  rw [pullbackSection_self]
  exact congrArg (fun k : G ⟶ _ => k.val.app (op U) a) (biprod.inl_desc _ _)

theorem splitMap_inr_app (G : W.Modules) (U : W.Opens) (b : Γ(G, U)) :
    (splitMap p y G).val.app (op U) ((biprod.inr : G ⟶ G ⊞ G).val.app (op U) b) =
      V.presheaf.map (p ⁻¹ᵁ U).leTop.op y •
        Scheme.Modules.pullbackSection p G U (p ⁻¹ᵁ U) le_rfl b := by
  rw [pullbackSection_self]
  exact congrArg (fun k : G ⟶ _ => k.val.app (op U) b) (biprod.inr_desc _ _)

/-- **`p_* p^* G = G ⊕ y G`** for a quadratic cover. -/
theorem isIso_splitMap [IsAffineHom p] (hq : IsQuadraticCover p y) (G : W.Modules)
    [G.IsQuasicoherent] : IsIso (splitMap p y G) := by
  have : ((Scheme.Modules.pushforward p).obj
      ((Scheme.Modules.pullback p).obj G)).IsQuasicoherent :=
    Stacks.Modules.isQuasicoherent_pushforward_of_isAffineHom p _ inferInstance
  refine GrothendieckExistence.isIso_of_bijective_app_preimage (𝟙 W) (splitMap p y G) ⊤
    (fun _ _ => trivial) (fun U hU _ => ?_)
  have e : (𝟙 W) ⁻¹ᵁ (U.ι ''ᵁ ⊤) = U := by simp
  rw [e]
  obtain ⟨hex, hun⟩ := sections_pullback p y hq G hU
  have htot : ∀ s : Γ(G ⊞ G, U), s =
      (biprod.inl : G ⟶ G ⊞ G).val.app (op U) ((biprod.fst : G ⊞ G ⟶ G).val.app (op U) s) +
        (biprod.inr : G ⟶ G ⊞ G).val.app (op U) ((biprod.snd : G ⊞ G ⟶ G).val.app (op U) s) :=
    fun s => (congrArg (fun k : G ⊞ G ⟶ G ⊞ G => k.val.app (op U) s) biprod.total).symm
  constructor
  · refine (injective_iff_map_eq_zero ((splitMap p y G).val.app (op U)).hom).2 (fun s hs => ?_)
    have h0 := htot s
    rw [h0, map_add] at hs
    erw [splitMap_inl_app, splitMap_inr_app] at hs
    obtain ⟨ha, hb⟩ := hun _ _ hs
    rw [h0, ha, hb]
    erw [map_zero, map_zero]
    exact add_zero _
  · intro t
    obtain ⟨a, b, rfl⟩ := hex t
    refine ⟨(biprod.inl : G ⟶ G ⊞ G).val.app (op U) a +
      (biprod.inr : G ⟶ G ⊞ G).val.app (op U) b, ?_⟩
    rw [map_add]
    erw [splitMap_inl_app, splitMap_inr_app]
    rfl

/-- **N9′.5.** For a quadratic cover `p` with `y² = p^♯ a`, and EVERY pair `(G, Y)` with
`Y² = a`, the canonical map `G ⟶ p_* (eigenQuot)` is an isomorphism. No cyclicity. -/
theorem isIso_toPush [IsAffineHom p] (hq : IsQuadraticCover p y) (a : Γ(W, ⊤))
    (hy : y * y = p.appTop.hom a) {G : W.Modules} [G.IsQuasicoherent] (Y : G ⟶ G)
    (hY : Y ≫ Y = (globalSmulCenter W a).app G) : IsIso (toPush p y Y) := by
  have := isIso_splitMap p y hq G
  let η : G ⟶ (Scheme.Modules.pushforward p).obj ((Scheme.Modules.pullback p).obj G) :=
    (Scheme.Modules.pullbackPushforwardAdjunction p).unit.app G
  let my := (Scheme.Modules.pushforward p).map
    ((globalSmulCenter V y).app ((Scheme.Modules.pullback p).obj G))
  let D := (Scheme.Modules.pushforward p).map (eigenMap p y Y)
  have hη : η ≫ (Scheme.Modules.pushforward p).map ((Scheme.Modules.pullback p).map Y) =
      Y ≫ η := ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.naturality Y).symm
  have hD : D = (Scheme.Modules.pushforward p).map ((Scheme.Modules.pullback p).map Y) - my :=
    Functor.map_sub _
  have hmm : my ≫ my = (globalSmulCenter W a).app _ := by
    rw [← Functor.map_comp, PencilChart.globalSmulCenter_mul_app, hy]
    exact pushforward_map_globalSmulCenter p a _
  have hmc : my ≫ (Scheme.Modules.pushforward p).map ((Scheme.Modules.pullback p).map Y) =
      (Scheme.Modules.pushforward p).map ((Scheme.Modules.pullback p).map Y) ≫ my := by
    rw [← Functor.map_comp, ← Functor.map_comp, globalSmul_comm]
  have h₁ : η ≫ D = Y ≫ η - η ≫ my := by rw [hD, Preadditive.comp_sub, hη]
  have h₂ : (η ≫ my) ≫ D = Y ≫ (η ≫ my) - (globalSmulCenter W a).app G ≫ η := by
    rw [hD, Preadditive.comp_sub, Category.assoc, Category.assoc, hmc, reassoc_of% hη, hmm,
      globalSmul_comm]
  have : IsIso (biprod.desc η (η ≫ my)) := ‹IsIso (splitMap p y G)›
  obtain ⟨ρ, hρ, r₁, -, ⟨hcol⟩⟩ := exists_isColimit_of_split η (η ≫ my) D Y
    ((globalSmulCenter W a).app G) h₁ h₂ hY
  have hpres : PreservesColimit (parallelPair (eigenMap p y Y) 0)
      (Scheme.Modules.pushforward p) :=
    Stacks.AlgebraicGeometry.AffineQcohExactness.preservesColimit_parallelPair_zero p _
  let c₂ : cokernel D ≅ G := (cokernelIsCokernel D).coconePointUniqueUpToIso hcol
  have hc₂ : cokernel.π D ≫ c₂.hom = ρ :=
    (cokernelIsCokernel D).comp_coconePointUniqueUpToIso_hom hcol WalkingParallelPair.one
  let c : (Scheme.Modules.pushforward p).obj (eigenQuot p y G Y) ≅ G :=
    PreservesCokernel.iso (Scheme.Modules.pushforward p) (eigenMap p y Y) ≪≫ c₂
  have hc : toPush p y Y ≫ c.hom = 𝟙 G := by
    have h3 : (Scheme.Modules.pushforward p).map (proj p y Y) ≫ c.hom = ρ := by
      have h4 : (Scheme.Modules.pushforward p).map (proj p y Y) ≫
          (PreservesCokernel.iso (Scheme.Modules.pushforward p) (eigenMap p y Y)).hom =
            cokernel.π D := by
        rw [← Iso.eq_comp_inv, PreservesCokernel.iso_inv, π_comp_cokernelComparison]
      rw [Iso.trans_hom, reassoc_of% h4]
      exact hc₂
    rw [toPush, Category.assoc, h3, r₁]
  have : toPush p y Y = c.inv := by rw [← Category.comp_id (toPush p y Y), ← c.hom_inv_id,
    reassoc_of% hc]
  rw [this]
  infer_instance

/-- **N9′.5, the isomorphism** `G ≅ p_* (eigenQuot)`. -/
noncomputable def pushIso [IsAffineHom p] (hq : IsQuadraticCover p y) (a : Γ(W, ⊤))
    (hy : y * y = p.appTop.hom a) {G : W.Modules} [G.IsQuasicoherent] (Y : G ⟶ G)
    (hY : Y ≫ Y = (globalSmulCenter W a).app G) :
    G ≅ (Scheme.Modules.pushforward p).obj (eigenQuot p y G Y) :=
  @asIso _ _ _ _ (toPush p y Y) (isIso_toPush p y hq a hy Y hY)

@[simp]
theorem pushIso_hom [IsAffineHom p] (hq : IsQuadraticCover p y) (a : Γ(W, ⊤))
    (hy : y * y = p.appTop.hom a) {G : W.Modules} [G.IsQuasicoherent] (Y : G ⟶ G)
    (hY : Y ≫ Y = (globalSmulCenter W a).app G) :
    (pushIso p y hq a hy Y hY).hom = toPush p y Y := rfl

/-- **N9′.5, compatibility**: under `G ⟶ p_* (eigenQuot)`, the endomorphism `Y` is
multiplication by `y`. No hypothesis. -/
theorem toPush_smul {G : W.Modules} (Y : G ⟶ G) :
    toPush p y Y ≫ (Scheme.Modules.pushforward p).map
        ((globalSmulCenter V y).app (eigenQuot p y G Y)) = Y ≫ toPush p y Y := by
  unfold toPush
  rw [Category.assoc, ← Functor.map_comp, proj_globalSmul, Functor.map_comp]
  exact ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.naturality_assoc Y _).symm

/-- `G ⟶ p_* (eigenQuot)` is natural in the pair `(G, Y)`. -/
theorem toPush_map {G G' : W.Modules} (Y : G ⟶ G) (Y' : G' ⟶ G') (h : G ⟶ G')
    (hh : Y ≫ h = h ≫ Y') :
    toPush p y Y ≫ (Scheme.Modules.pushforward p).map (map p y h hh) =
      h ≫ toPush p y Y' := by
  unfold toPush
  rw [Category.assoc, ← Functor.map_comp, proj_map, Functor.map_comp]
  exact ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.naturality_assoc h _).symm

end Push

end AbelianPetri.Spectral.EigenQuotient
