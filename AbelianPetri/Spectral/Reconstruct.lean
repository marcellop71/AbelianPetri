/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.SpecLocusLine
import AbelianPetri.Spectral.EigenQuotientChart
import AbelianPetri.Spectral.OriginRigidity
import AbelianPetri.Spectral.FibreLineOnCurvePencil

/-!
# H4, the reconstruction `C - a = C_j(N)`: the statement for the cokernel form, and steps 4–7

Plan J v3, H4, adapted to the definition of `C_j(N)` actually in the repository
(`SpecLocusLine.cLocus`: the cokernel of `N ⊗ 1 - 1 ⊗ Y` on `𝒪² ⊗ G`, `H¹` on the lines).

## The mathematics, and which statement holds

Notation. On `X × ℙ¹` a configuration `(G, Y)` with `Y² = f` (`deg f = 2m`, `Y` with a pole of
order `m` at `∞`) that is cyclic at every point is `(1 × π)_* ℒ` for an invertible `ℒ` on
`X × Σ`, `π : Σ → ℙ¹` the double cover `y² = f`: on the charts, `ℒ` is the eigen-quotient
`chartQuot` and `G ≅ p_* ℒ` is `EigenQuotient.pushIso`. A matrix `N` of polynomials of degree
`≤ m` with `N² = f`, cyclic (`IsLineMatrix`), is `(𝒪², N) = π_* P_N`, `P_N` invertible on `Σ`.
Since `(A ⊗_R B) / (y ⊗ 1 - 1 ⊗ y) = A ⊗_{R[y]} B`, the cokernel of `N ⊗ 1 - 1 ⊗ Y` on
`𝒪² ⊗ G` is `(1 × π)_* (pr^* P_N ⊗ ℒ)`; on the line `{z} × ℙ¹` it is `π_*(P_N ⊗ ℒ_z)`.

Let `(K, Y)` be the normalised pencil of type `j` (curve `C`, `a ∉ C` with matrix `N`, so
`ℒ_a ≅ P_N`) and `(K^j, Y^j)` the reference pencil of type `j` (`a_j ∉ C^j` with matrix `N_j`).
The seesaw of the plan (steps 1–6) gives `t_a^* ℒ ≅ t_{a_j}^* ℒ^j ⊗ pr^*(P_{N_j}^∨ ⊗ P_N)` (the
fibres over `σ ∈ Σ` agree by G3; on `{0} × Σ` both are `P_N`). Hence, with the **reference
configuration**

  `C'^j := (G', Y') = (1 × π)_* (t_{a_j}^* ℒ^j ⊗ pr^* P_{N_j}^∨)` (referee 5.1's `(G′^j, y′)`),

the restriction of the pencil configuration to the line through `z + a` is isomorphic to the
`N`-twisted restriction of `C'^j` to the line through `z`, and, by the criterion
`x ∈ C ⟺ H¹(F|_{x × ℙ¹}(-1)) ≠ 0` (`FibreLine.mem_range_iff_nontrivial_H1_lmE`),

  **`{z | z + a ∈ C} = cLocus C'^j N (-1)`**, i.e. `C - a = C_j(N)`, `C_j(N) := cLocus C'^j N (-1)`.

* *The plan's `Comm` variant agrees for cyclic `N`.* Its sheaf is the cokernel of
  `Y^j ⊗ 1 - 1 ⊗ y` on `t_{a_j}^* K^j ⊗ Comm(N_j, N)`; for `N_j`, `N` cyclic with the same `f`,
  `Comm(N_j, N) = Hom_B(P_{N_j}, P_N) = P_{N_j}^∨ ⊗ P_N`, so it is
  `(1 × π)_*(t_{a_j}^* ℒ^j ⊗ P_{N_j}^∨ ⊗ P_N)`, the `N`-twist of `C'^j`: the two loci agree for
  every cyclic `N` with `N² = f_j`. For other `N` they need not (referee 5.1: `Comm` is a kernel).
* *With `Config.ofPencil` of the reference pencil itself as `G` the statement is not the right
  one.* Its `N`-twist on the line through `z` is `π_*(P_N ⊗ ℒ^j_z)`, of degree `m`
  (`deg ℒ^j_z = deg P_N = m`, `deg π_* M = deg M - m`), while the pencil's restriction to a line
  has degree `0`: the Euler characteristics after `⊗ 𝒪(-1)` are `m` and `0`, so no isomorphism
  on the lines exists. The twist by `P_{N_j}^∨` is needed. It can be written as a cokernel of the
  same kind: `P_{N_j}^∨ ≅ P_{-N_j} ⊗ π^* 𝒪(-m)` (`P ⊗ ι^* P = π^* Nm P`, `Nm P_{N_j} = 𝒪(m)`,
  `ι^* P_{N_j} = P_{-N_j}`), so `C'^j` is the `(-N_j)`-twist of `t_{a_j}^* Config.ofPencil^j`,
  twisted by `𝒪(-m)`: `C - a = cLocus (t_{a_j}^*(ofPencil^j)^{-N_j}) N (-1 - m)` (argument, not
  formalised).

## The reduction (plan steps, in this file's terms)

1. On `X × Spec B_i` (`B_0 = ℂ[l][y]/(y² - f)`; the chart at `∞` is the same with
   `f.reflect (2m)`, `EigenQuotient.prodChart₁_eq`): `N₁ = chartQuot` of `t_a^* (K, Y)`,
   `N₂ = chartQuot` of `(G'^N, Y')`, the `N`-twist of `C'^j` as a sheaf. Invertible by
   `isInvertible_chartQuot` (cyclicity: `isCyclicAt_pullback`, `isCyclicAt_lmE`). NOT DONE: the
   sheaves `t_a^* K`, `G'^N` and `C'^j` are not constructed (see "Missing").
2. `N₁ ≅ N₂` on every `X × {t}`: G3 (`Spectral/Normalise*`, another agent), with
   `chartFibreIso` / `EigenFibreClass`. Hypothesis `hfib` below.
3. On `{0} × Spec B_i` both restrictions are `(ℂ[l]², N)` as a `B_i`-module
   (`EigenQuotient.sliceIso`, `slicePushIso`); the evaluation isomorphism `ν_i`. NOT DONE.
4. + 5. **Proved** (`existsUnique_pairIso_chart`): given 1–3 on a chart, there is exactly one
   morphism of pairs `G ⟶ G'` inducing `ν` along `{0} × Spec B`, and it is an isomorphism. This
   is the normalised seesaw (`existsUnique_iso_normalised`: `SeesawReduced.seesaw_nonempty_iso`
   and `OriginRigidity`) followed by N9′.5 in both directions (`pairIso`, `pairIso_comm`,
   `map_pairIso`, `hom_ext_of_map_eq`).
6. The two chart isomorphisms `h₀`, `h₁` are compatible with the gluings over `X × 𝔾_m`.
   **Proved, the rigidity half** (`pair_hom_ext_of_pullback_origin`): two morphisms of pairs on
   a quadratic cover by `X × T` whose eigen-quotient maps agree along `{0} × T` are equal; so it
   suffices that `glue ≫ h₁` and `h₀ ≫ glue'` induce the same map along `{0} × Spec B₀₁`.
   NOT DONE: that last equality, i.e. that the evaluation normalisations `ν₀`, `ν₁` of step 3
   correspond under `chartOverlapIso` (referee correction 5; true because H2 gives the matrix
   compatibly with `glueIso`).
7. **Proved** (`preimage_eq_cLocus`, `preimage_curve_eq_cLocus_lmE`): if for every `ℂ`-point
   `z` the restriction of the pencil configuration to the line through `τ z` is isomorphic
   (`LineEquiv`) to the `N`-twisted restriction of a reference configuration `C'` to the line
   through `z` (`LinesIso`), then `{z | τ z ∈ C} = cLocus C' N (-1)`; the criterion is
   `mem_range_iff_nontrivial_H1_lmE`, with no hypothesis beyond those of the pencil.

## Proved here

* `pairIso`, `pairIso_comm`, `map_pairIso`, `hom_ext_of_map_eq` (step 5, any quadratic cover).
* `existsUnique_iso_normalised` (step 4 on `X × T`, `X` abelian, `T` reduced, l.f.t.).
* `existsUnique_pairIso_chart` (steps 4 + 5 on the chart `X × Spec B`, `f ≠ 0`).
* `pair_hom_ext_of_pullback_origin` (step 6, rigidity half).
* `LineEquiv`, `LineEquiv.twist`, `LineEquiv.H1Equiv`, `LineEquiv.nontrivial_H1_iff`, `LinesIso`,
  `preimage_eq_cLocus`, `preimage_curve_eq_cLocus_lmE` (step 7).

## Missing (precise statements)

* (M1) The reference configuration `C'^j : Config X` (`G'_i = (toFam_i)_*(t_{a_j}^* chartQuot^j ⊗
  pr^* P_{N_j}^∨)`, or the `(-N_j)`-cokernel form above), with `Y'² = f_j`, cyclic.
* (M2) Translation: for `a : unitOver ⟶ X`, a configuration `t_a^* C` (pull-backs along
  `t_a × 𝟙` of `fam X` and `famGm X`) with
  `LineEquiv ((lineThrough z).gluing (t_a^* C)) ((lineThrough (z + a)).gluing C)` for every `z`.
* (M3) The `N`-twist of a configuration as a configuration, `C'^N : Config X` (cokernels of
  `N ⊗ 1 - 1 ⊗ Y'` on `G'_i ⊕ G'_i`, glued by `C'.glue`, with `Y'`), and
  `LineEquiv ((lineThrough z).gluing C'^N) (((lineThrough z).gluing C').specTwist _ N)`
  (pull-back is right exact; `Γ` is exact on affines for quasi-coherent sheaves).
* (M4) An isomorphism of configurations (`e_i : G_i ≅ G'_i` intertwining `Y_i` and `glue`)
  restricts to a `LineEquiv` on every line.
* (M5) Steps 1–3 and the normalisation half of 6 for `C = t_a^*(ofPencil)`, `C' = C'^{j,N}`; with
  (M2)–(M4) they give `LinesIso (ofPencil …) C'^j (· + a) N`, the hypothesis `e` of
  `preimage_curve_eq_cLocus_lmE`, hence `C - a = C_j(N)`.
* The sign `ε` (G3) and the fibrewise classes are taken from `Normalise*` as the hypothesis
  `hfib` of `existsUnique_pairIso_chart`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open Stacks.RegularSequence (globalSmulCenter)
open scoped CategoryTheory.MonObj

noncomputable section

namespace AbelianPetri.Spectral.Reconstruct

open EigenQuotient

/-! ### Step 5: from an isomorphism of eigen-quotients to an isomorphism of pairs -/

section Push

variable {V W : Scheme.{0}} (p : V ⟶ W) (y : Γ(V, ⊤)) [IsAffineHom p]
  (hq : IsQuadraticCover p y) (a : Γ(W, ⊤)) (hy : y * y = p.appTop.hom a)
  {G G' : W.Modules} [G.IsQuasicoherent] [G'.IsQuasicoherent] {Y : G ⟶ G} {Y' : G' ⟶ G'}
  (hY : Y ≫ Y = (globalSmulCenter W a).app G) (hY' : Y' ≫ Y' = (globalSmulCenter W a).app G')

/-- **H4 step 5.** An isomorphism of eigen-quotients gives an isomorphism of the pairs:
`G ≅ p_* (eigenQuot G Y) ≅ p_* (eigenQuot G' Y') ≅ G'` (N9′.5 twice). -/
def pairIso (e : eigenQuot p y G Y ≅ eigenQuot p y G' Y') : G ≅ G' :=
  pushIso p y hq a hy Y hY ≪≫ (Scheme.Modules.pushforward p).mapIso e ≪≫
    (pushIso p y hq a hy Y' hY').symm

/-- The isomorphism of `pairIso` intertwines `Y` and `Y'`. -/
theorem pairIso_comm (e : eigenQuot p y G Y ≅ eigenQuot p y G' Y') :
    Y ≫ (pairIso p y hq a hy hY hY' e).hom = (pairIso p y hq a hy hY hY' e).hom ≫ Y' := by
  have hP := toPush_smul p y Y
  have hP' := toPush_smul p y Y'
  rw [← pushIso_hom p y hq a hy Y hY] at hP
  rw [← pushIso_hom p y hq a hy Y' hY'] at hP'
  have h3 : (pushIso p y hq a hy Y' hY').inv ≫ Y' =
      (Scheme.Modules.pushforward p).map ((globalSmulCenter V y).app (eigenQuot p y G' Y')) ≫
        (pushIso p y hq a hy Y' hY').inv := by
    rw [Iso.eq_comp_inv, Category.assoc, ← hP', Iso.inv_hom_id_assoc]
  have h2 : (Scheme.Modules.pushforward p).map ((globalSmulCenter V y).app (eigenQuot p y G Y)) ≫
      (Scheme.Modules.pushforward p).map e.hom = (Scheme.Modules.pushforward p).map e.hom ≫
        (Scheme.Modules.pushforward p).map ((globalSmulCenter V y).app (eigenQuot p y G' Y')) := by
    rw [← Functor.map_comp, ← Functor.map_comp, globalSmul_comm]
  simp only [pairIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  rw [← reassoc_of% hP, reassoc_of% h2, h3]

/-- `pairIso e` induces `e` on the eigen-quotients. -/
theorem map_pairIso (e : eigenQuot p y G Y ≅ eigenQuot p y G' Y') :
    map p y (pairIso p y hq a hy hY hY' e).hom (pairIso_comm p y hq a hy hY hY' e) = e.hom := by
  have key : ∀ u : eigenQuot p y G Y ⟶ eigenQuot p y G' Y',
      ((Scheme.Modules.pullbackPushforwardAdjunction p).homEquiv _ _) (proj p y Y ≫ u) =
        toPush p y Y ≫ (Scheme.Modules.pushforward p).map u := fun u => by
    rw [Adjunction.homEquiv_unit, Functor.map_comp, toPush, Category.assoc]
  rw [← cancel_epi (proj p y Y)]
  apply ((Scheme.Modules.pullbackPushforwardAdjunction p).homEquiv _ _).injective
  rw [key, key, toPush_map, ← pushIso_hom p y hq a hy Y' hY', ← pushIso_hom p y hq a hy Y hY]
  simp only [pairIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

omit [G.IsQuasicoherent] in
include hq hy hY' in
/-- A morphism of pairs is determined by the morphism it induces on the eigen-quotients. -/
theorem hom_ext_of_map_eq {h h' : G ⟶ G'} (hh : Y ≫ h = h ≫ Y') (hh' : Y ≫ h' = h' ≫ Y')
    (he : map p y h hh = map p y h' hh') : h = h' := by
  have := isIso_toPush p y hq a hy Y' hY'
  rw [← cancel_mono (toPush p y Y'), ← toPush_map p y Y Y' h hh, ← toPush_map p y Y Y' h' hh', he]

end Push

/-! ### Step 4: the seesaw, normalised along the origin -/

section Seesaw

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] {T : Over (Spec (.of ℂ))}
  [IsReduced T.left] [LocallyOfFiniteType T.hom]

/-- **H4 step 4.** Two invertible modules on `X × T` (`X` an abelian variety, `T` reduced and
locally of finite type) isomorphic on every `X × {t}`: every isomorphism of their restrictions
to `{0} × T` is the restriction of exactly one isomorphism. -/
theorem existsUnique_iso_normalised (N₁ N₂ : (X ⊗ T).left.Modules)
    (hN₁ : Stacks.SheafOfModules.IsInvertible (X ⊗ T).left.presheaf
      (X ⊗ T).left.ringCatIsSheaf N₁)
    (hN₂ : Stacks.SheafOfModules.IsInvertible (X ⊗ T).left.presheaf
      (X ⊗ T).left.ringCatIsSheaf N₂)
    (hfib : ∀ t : 𝟙_ (Over (Spec (.of ℂ))) ⟶ T,
      Nonempty ((Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ t)).left).obj N₁ ≅
        (Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ t)).left).obj N₂))
    (ν : (Scheme.Modules.pullback (lift (toUnit T ≫ η[X]) (𝟙 T)).left).obj N₁ ≅
      (Scheme.Modules.pullback (lift (toUnit T ≫ η[X]) (𝟙 T)).left).obj N₂) :
    ∃! k : N₁ ≅ N₂, (Scheme.Modules.pullback (lift (toUnit T ≫ η[X]) (𝟙 T)).left).map k.hom =
      ν.hom := by
  have : Stacks.Ample.IsInvertibleModule (X ⊗ T).left N₁ :=
    Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _ hN₁
  obtain ⟨k⟩ := SeesawReduced.seesaw_nonempty_iso X T N₁ N₂ hN₁ hN₂ hfib ⟨ν⟩
  obtain ⟨k', hk'⟩ := OriginRigidity.exists_iso_pullback_zero_eq k ν
  exact ⟨k', hk', fun k'' hk'' => OriginRigidity.iso_ext_of_pullback_zero _ _ (hk''.trans hk'.symm)⟩

end Seesaw


/-! ### Steps 4 and 5 on a chart `X × Spec B` -/

section Chart

open ProductSigma DoubleCover PencilFamily PencilEndRestrict

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] (f : Polynomial ℂ)

/-- The section `t ↦ (0, t)` of `X × Spec B ⟶ Spec B`, along which the seesaw is normalised. -/
abbrev zeroSec : (chartBase f).left ⟶ (X ⊗ chartBase f).left :=
  (lift (toUnit (chartBase f) ≫ η[X]) (𝟙 (chartBase f))).left

/-- **H4 steps 4 and 5 on the chart `X × Spec B`, `B = ℂ[l][y] / (y² - f)`.** Two quasi-coherent
pairs `(G, Y)`, `(G', Y')` on `X × 𝔸¹` with `Y² = Y'² = f`, whose eigen-quotients are invertible
and isomorphic on every `X × {t}`, `t` a `ℂ`-point of `Spec B`: for every isomorphism `ν` of the
eigen-quotients along `{0} × Spec B` there is exactly one morphism of pairs `G ⟶ G'` inducing
`ν` there, and it is an isomorphism. -/
theorem existsUnique_pairIso_chart (hf : f ≠ 0) {G G' : (fam X).Modules} [G.IsQuasicoherent]
    [G'.IsQuasicoherent] (Y : G ⟶ G) (Y' : G' ⟶ G')
    (hY : Y ≫ Y = (globalSmulCenter (fam X) (polyFn X f)).app G)
    (hY' : Y' ≫ Y' = (globalSmulCenter (fam X) (polyFn X f)).app G')
    (hN : Stacks.SheafOfModules.IsInvertible (X ⊗ chartBase f).left.presheaf
      (X ⊗ chartBase f).left.ringCatIsSheaf (chartQuot X f G Y))
    (hN' : Stacks.SheafOfModules.IsInvertible (X ⊗ chartBase f).left.presheaf
      (X ⊗ chartBase f).left.ringCatIsSheaf (chartQuot X f G' Y'))
    (hfib : ∀ t : 𝟙_ (Over (Spec (.of ℂ))) ⟶ chartBase f,
      Nonempty ((Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ t)).left).obj
          (chartQuot X f G Y) ≅
        (Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ t)).left).obj (chartQuot X f G' Y')))
    (ν : (Scheme.Modules.pullback (zeroSec f)).obj (chartQuot X f G Y) ≅
      (Scheme.Modules.pullback (zeroSec f)).obj (chartQuot X f G' Y')) :
    ∃ h : G ≅ G', ∃ hh : Y ≫ h.hom = h.hom ≫ Y',
      (Scheme.Modules.pullback (zeroSec f)).map (map (toFam₀ X) (chartY X f) h.hom hh) =
        ν.hom ∧
      ∀ (h' : G ⟶ G') (hh' : Y ≫ h' = h' ≫ Y'),
        (Scheme.Modules.pullback (zeroSec f)).map (map (toFam₀ X) (chartY X f) h' hh') =
          ν.hom → h' = h.hom := by
  have := isReduced_chartBase f hf
  obtain ⟨k, hk, -⟩ := existsUnique_iso_normalised (T := chartBase f) _ _ hN hN' hfib ν
  have hq := isQuadraticCover_toFam₀ X f
  have hy := chartY_mul_self X f
  refine ⟨pairIso _ _ hq _ hy hY hY' k, pairIso_comm _ _ hq _ hy hY hY' k, ?_, ?_⟩
  · rw [map_pairIso]
    exact hk
  · intro h' hh' he
    refine hom_ext_of_map_eq _ _ hq _ hy hY' hh' (pairIso_comm _ _ hq _ hy hY hY' k) ?_
    have : Stacks.Ample.IsInvertibleModule (X ⊗ chartBase f).left (chartQuot X f G Y) :=
      Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _ hN
    have : IsIntegral X.left := inferInstance
    rw [map_pairIso]
    exact OriginRigidity.hom_ext_of_pullback_origin (X := X) (T := chartBase f) η[X] k
      (map (toFam₀ X) (chartY X f) h' hh') k.hom (he.trans hk.symm)

end Chart


/-! ### Step 6: rigidity of morphisms of pairs along the origin -/

section Rigid

variable {X T : Over (Spec (.of ℂ))} [IsProper X.hom] [IsIntegral X.left]
  (o : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) {W : Scheme.{0}} (p : (X ⊗ T).left ⟶ W)
  (y : Γ((X ⊗ T).left, ⊤)) [IsAffineHom p] (hq : IsQuadraticCover p y) (a : Γ(W, ⊤))
  (hy : y * y = p.appTop.hom a) {G G' : W.Modules} [G'.IsQuasicoherent] {Y : G ⟶ G}
  {Y' : G' ⟶ G'} (hY' : Y' ≫ Y' = (globalSmulCenter W a).app G')

include hq hy hY' in
/-- **H4 step 6, for pairs.** For a quadratic cover `p` of `W` by `X × T` (`X` proper and
integral over `ℂ`, `T` arbitrary) and pairs with invertible, isomorphic eigen-quotients: two
morphisms of pairs `G ⟶ G'` whose maps on the eigen-quotients agree along `{o} × T` are equal.
On the overlap `X × Spec B₀₁` this turns the compatibility of the two chart isomorphisms into
the compatibility of their normalisations at the origin (referee correction 5). -/
theorem pair_hom_ext_of_pullback_origin
    [Stacks.Ample.IsInvertibleModule (X ⊗ T).left (eigenQuot p y G Y)]
    (k : eigenQuot p y G Y ≅ eigenQuot p y G' Y') {h h' : G ⟶ G'} (hh : Y ≫ h = h ≫ Y')
    (hh' : Y ≫ h' = h' ≫ Y')
    (h0 : (Scheme.Modules.pullback (lift (toUnit T ≫ o) (𝟙 T)).left).map (map p y h hh) =
      (Scheme.Modules.pullback (lift (toUnit T ≫ o) (𝟙 T)).left).map (map p y h' hh')) :
    h = h' :=
  hom_ext_of_map_eq p y hq a hy hY' hh hh'
    (OriginRigidity.hom_ext_of_pullback_origin o k _ _ h0)

end Rigid

/-! ### Step 7: an isomorphism of chart data on the lines transports `H¹` -/

section LineEquiv

open Polynomial LaurentPolynomial

variable {k : Type*} [CommRing k]
variable {M₀ M₁ M₀₁ : Type*} [AddCommGroup M₀] [Module k[X] M₀]
  [AddCommGroup M₁] [Module k[X] M₁] [AddCommGroup M₀₁] [Module k[T;T⁻¹] M₀₁]
variable {N₀ N₁ N₀₁ : Type*} [AddCommGroup N₀] [Module k[X] N₀]
  [AddCommGroup N₁] [Module k[X] N₁] [AddCommGroup N₀₁] [Module k[T;T⁻¹] N₀₁]

/-- An isomorphism of chart data on `ℙ¹_k`: `k`-linear on the charts, `k[T, T⁻¹]`-linear on the
overlap, compatible with the two restrictions. -/
structure LineEquiv [Module k M₀] [Module k M₁] [Module k N₀] [Module k N₁]
    (G : LineGluing k M₀ M₁ M₀₁) (G' : LineGluing k N₀ N₁ N₀₁) where
  /-- On the chart `l`. -/
  e₀ : M₀ ≃ₗ[k] N₀
  /-- On the chart `l'`. -/
  e₁ : M₁ ≃ₗ[k] N₁
  /-- On the overlap. -/
  e₀₁ : M₀₁ ≃ₗ[k[T;T⁻¹]] N₀₁
  h₀ : ∀ a, e₀₁ (G.res₀ a) = G'.res₀ (e₀ a)
  h₁ : ∀ b, e₀₁ (G.res₁ b) = G'.res₁ (e₁ b)

variable [Module k M₀] [IsScalarTower k k[X] M₀] [Module k M₁] [IsScalarTower k k[X] M₁]
  [Module k M₀₁] [IsScalarTower k k[T;T⁻¹] M₀₁]
  [Module k N₀] [IsScalarTower k k[X] N₀] [Module k N₁] [IsScalarTower k k[X] N₁]
  [Module k N₀₁] [IsScalarTower k k[T;T⁻¹] N₀₁]
  {G : LineGluing k M₀ M₁ M₀₁} {G' : LineGluing k N₀ N₁ N₀₁}

omit [IsScalarTower k k[X] M₀] [IsScalarTower k k[X] M₁] [Module k M₀₁]
  [IsScalarTower k k[T;T⁻¹] M₀₁] [IsScalarTower k k[X] N₀] [IsScalarTower k k[X] N₁]
  [Module k N₀₁] [IsScalarTower k k[T;T⁻¹] N₀₁] in
/-- The isomorphism of the twists by `𝒪(d)`. -/
def LineEquiv.twist (e : LineEquiv G G') (d : ℤ) : LineEquiv (G.twist d) (G'.twist d) where
  e₀ := e.e₀
  e₁ := e.e₁
  e₀₁ := e.e₀₁
  h₀ a := e.h₀ a
  h₁ b := by
    rw [LineGluing.twist_res₁_apply, LineGluing.twist_res₁_apply, map_smul, e.h₁]

/-- **Isomorphic chart data have isomorphic `H¹`.** -/
def LineEquiv.H1Equiv (e : LineEquiv G G') : G.H1 ≃ₗ[k] G'.H1 :=
  LineGluing.H1Congr e.e₀ e.e₁ (e.e₀₁.restrictScalars k) e.h₀ e.h₁

theorem LineEquiv.nontrivial_H1_iff (e : LineEquiv G G') :
    Nontrivial G.H1 ↔ Nontrivial G'.H1 :=
  e.H1Equiv.toEquiv.nontrivial_congr

end LineEquiv

/-! ### The reconstruction, given the isomorphism on the lines -/

section Assembly

open SpecLocus PencilFamily FibreLine

attribute [local instance] specInst polyInst polyTower laurentInst laurentTower

variable {X : Over (Spec (.of ℂ))}

/-- The line `{x} × ℙ¹` through a `ℂ`-point of `X`, written for a morphism `unitOver ⟶ X`. -/
abbrev lineAtPt (x : unitOver ⟶ X) : Line X ℂ := lineThrough x.left (Over.w x)

/-- **The hypothesis of step 7**: for every `ℂ`-point `z`, an isomorphism between the restriction
of `C` to the line through `τ z` and the `N`-twisted restriction of `C'` to the line through `z`.
(In H4, `C` is the configuration of the pencil, `τ z = z + a`, `C'` the reference configuration
and `N` the matrix at `a`; see the module docstring for the steps that produce it.) -/
def LinesIso (C C' : Config X) (τ : (unitOver ⟶ X) → (unitOver ⟶ X))
    (N : Fin (dim C'.m) → ℂ) : Type :=
  ∀ z : unitOver ⟶ X, LineEquiv ((lineAtPt (τ z)).gluing C)
    (((lineAtPt z).gluing C').specTwist ((lineAtPt z).specEnd C') N)

/-- **H4, step 7 (abstract form).** If a set `S` of `ℂ`-points of `X` is read from `H¹` of the
restrictions of `C` to the lines (`x ∈ S ⟺ H¹(C|_{x × ℙ¹}(d)) ≠ 0`) and the restriction of `C`
to the line through `τ z` is the `N`-twisted restriction of `C'` to the line through `z`, then
`τ⁻¹ S = C'(N)`, the locus of `SpecLocusLine.lean` at the twist `d`. -/
theorem preimage_eq_cLocus (C C' : Config X) (S : Set (unitOver ⟶ X)) (d : ℤ)
    (hS : ∀ x, x ∈ S ↔ Nontrivial (((lineAtPt x).gluing C).twist d).H1)
    (τ : (unitOver ⟶ X) → (unitOver ⟶ X)) (N : Fin (dim C'.m) → ℂ) (e : LinesIso C C' τ N) :
    τ ⁻¹' S = cLocus C' N d := by
  ext z
  rw [Set.mem_preimage, hS]
  exact ((e z).twist d).nontrivial_H1_iff

end Assembly

section Pencil

open SpecLocus PencilFamily PencilChart PencilEnd FibreLine LaurentPolynomial
open Module Stacks.Zeta

attribute [local instance] specInst polyInst polyTower laurentInst laurentTower
attribute [local instance] AlgebraicGeometry.modulesLinear famLinear famGmLinear

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

/-- **H4 for the pencil, given step 7's hypothesis.** For the Lazarsfeld–Mukai pencil
`φ - l q : E → i_* 𝒪_C(K - D)` (the hypotheses of `FibreMatrix.finrank_fibreAt_lmE`) with its
configuration `Config.ofPencil` and a map `τ` on `ℂ`-points (in H4, `τ z = z + a`): if the
restriction of that configuration to the line through `τ z` is, for every `z`, isomorphic to the
`N`-twisted restriction of a reference configuration `C'` to the line through `z`, then
`{z | τ z ∈ C} = C'(N)` (at the twist `-1`). -/
theorem preimage_curve_eq_cLocus_lmE (hdim : topologicalKrullDim X.left = 2)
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
    (hft : (kernel (pencilFamily φ q)).IsFiniteType) (C' : Config X)
    (τ : (unitOver ⟶ X) → (unitOver ⟶ X)) (N : Fin (dim C'.m) → ℂ)
    (e : LinesIso (Config.ofPencil φ q hQ h h' Y₀ Y₁ m rel hft) C' τ N) :
    {z : unitOver ⟶ X | (τ z).left.base (IsLocalRing.closedPoint ℂ) ∈
      Set.range (curveι L t).base} = cLocus C' N (-1) := by
  refine preimage_eq_cLocus _ C'
    {x | x.left.base (IsLocalRing.closedPoint ℂ) ∈ Set.range (curveι L t).base} (-1)
    (fun x => ?_) τ N e
  have hx := mem_range_iff_nontrivial_H1_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 q φ hq
    hφ hQ h h' x.left (Over.w x) (IsLocalRing.closedPoint ℂ)
  rw [← gluing_lineThrough_ofPencil φ q x.left (Over.w x) hQ h h' Y₀ Y₁ m rel hft] at hx
  exact hx

end Pencil

end AbelianPetri.Spectral.Reconstruct
