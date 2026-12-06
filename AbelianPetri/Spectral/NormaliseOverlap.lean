/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.NormaliseSign

/-!
# G3 on both charts with one sign: the overlap

Plan J v3, G3, continuing `Spectral/NormaliseSign.lean`. A pencil `(φ', q')` and a reference
`(φ, q)` in normal form (`Count.NormalForms`, same `f`, `f₁ = f.reflect (2 d)`, `d`), with
`Z_{φ'} ⊆ Z_φ`. `NormaliseSign` gives a sign on each chart; here the two signs are shown equal.

## Proved

* (a) `gluing_eq_comp_gmUnit`, `gluing_neg`, `gluing_cond`: the gluing relation of
  `NormalForms` (`T^{-d} •` through `glueIso`) in the form `EigenQuotient.chartOverlapIso` takes
  (composition with `globalSmulCenter (famGm X) (gmUnit X (-d))`), for `Y` and for `-Y`.
* `overlapBase`, `ov₀`, `ov₁`: `Spec B₀₁` over `ℂ` and its maps to the two charts;
  `lift_left_comp_baseMap`, `fibreBaseMapIso`: the fibre over `τ` of a module pulled back along
  `X × T ⟶ X × S` is the fibre over the image of `τ`; `exists_overlap_point`: every `l ≠ 0` is
  the coordinate of a `ℂ`-point of `Spec B₀₁`.
* (b) `nonempty_overlap_fibre_iso`: over a `ℂ`-point of `Spec B₀₁`, an isomorphism of the
  chart-`∞` fibres (pencil vs. reference) gives one of the chart-`0` fibres, through
  `chartOverlapIso` on both sides; `nonempty_fibre_cond_iso`: the chart-`0` fibre of the
  reference with sign `ε` is `cond ε coker(Y(l) - y₀) coker(Y(l) + y₀)`. Together they supply
  `hA₀`, `hA₁` of `NormaliseSign.sign_eq_of_overlap_point`.
* (c) The chart at `∞` of `(φ, q)` is `kernel (pencilFamilyInfty φ q)` with `b₁ 1` over
  `chartBase (f.reflect (2 d))`; since `pencilFamilyInfty φ q` is by definition
  `pencilFamily q φ`, `NormaliseSign.hfib_chartQuot_swap` applies to it with `c₀ = b₁`, and
  `chartOverlapIso` (stated with `f.reflect (2 m)`, `EigenQuotient.prodChart₁_eq`) applies with
  `glueIso`.
* `hfib_both_charts`: one sign `ε ∈ {±1}` such that the hypothesis `hfib` of
  `Reconstruct.existsUnique_pairIso_chart` holds on both charts for the pencil against the
  reference `(G, ε Y)`.

## Not proved

* The chart-`∞` fibres are not computed as cokernels on their own (`Y₁(l⁻¹) ∓ l^{-d} y₀`): they
  are only carried to the chart at `0` through `chartOverlapIso`, which is all the sign needs.
* The hypotheses of `hfib_both_charts` are not discharged here: `¬ IsSquare f` and
  `¬ IsSquare f₁` (not derived from each other), the six invertibility hypotheses
  (`EigenQuotient.isInvertible_chartQuot`), and that the pencil and the reference have the same
  `f`, `f₁` and `d`.
* `existsUnique_pairIso_chart` itself is not applied (it also needs `ν` at the zero section),
  and the reconstructed isomorphisms of the two charts are not glued.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Stacks.Zeta
open CartesianMonoidalCategory Stacks.RegularSequence

namespace AbelianPetri.Spectral.NormaliseOverlap

open AbelianPetri.PencilFamily PencilEndFibre PencilEnd PencilChart EigenQuotient
open ProductSigma DoubleCover LaurentPolynomial NormaliseSign

attribute [local instance] AlgebraicGeometry.modulesLinear PencilEnd.famLinear
  PencilEnd.famGmLinear

/-! ### (a) The gluing relation -/

section Gluing

variable {X : Over (Spec (.of ℂ))} [LocallyOfFiniteType X.hom] {E Q : X.left.Modules}
  [E.IsQuasicoherent] [Q.IsQuasicoherent]

/-- **(a) The gluing relation in the form of `EigenQuotient.chartOverlapIso`.** The relation of
`Count.NormalForms`, `Y₁ = T^{-d} • Y₀` through `glueIso`, is composition with the global
scalar `gmUnit X (-d)` (`PencilEndFibre.smul_eq_comp_globalSmulCenter`). -/
theorem gluing_eq_comp_gmUnit (hQ : Q.IsFiniteType) (φ q : E ⟶ Q)
    (h : ∀ l : ℂ, Epi (φ - l • q)) (h' : ∀ l : ℂ, Epi (q - l • φ))
    (Y₀ : kernel (pencilFamily φ q) ⟶ kernel (pencilFamily φ q))
    (Y₁ : kernel (pencilFamilyInfty φ q) ⟶ kernel (pencilFamilyInfty φ q)) (d : ℕ)
    (rel : (glueIso hQ φ q h h').hom ≫ (Scheme.Modules.pullback (chart X (T (-1)))).map Y₁ ≫
        (glueIso hQ φ q h h').inv =
      (T (-(d : ℤ)) : LaurentPolynomial ℂ) • (Scheme.Modules.pullback (chart X (T 1))).map Y₀) :
    (glueIso hQ φ q h h').hom ≫ (Scheme.Modules.pullback (chart X (T (-1)))).map Y₁ ≫
        (glueIso hQ φ q h h').inv =
      (Scheme.Modules.pullback (chart X (T 1))).map Y₀ ≫
        (globalSmulCenter (famGm X) (gmUnit X (-(d : ℤ)))).app _ :=
  rel.trans (smul_eq_comp_globalSmulCenter (famGmA X) _ _)

/-- The gluing relation for `Y₀`, `Y₁` gives it for `-Y₀`, `-Y₁`. -/
theorem gluing_neg (hQ : Q.IsFiniteType) (φ q : E ⟶ Q)
    (h : ∀ l : ℂ, Epi (φ - l • q)) (h' : ∀ l : ℂ, Epi (q - l • φ))
    (Y₀ : kernel (pencilFamily φ q) ⟶ kernel (pencilFamily φ q))
    (Y₁ : kernel (pencilFamilyInfty φ q) ⟶ kernel (pencilFamilyInfty φ q)) (d : ℕ)
    (rel : (glueIso hQ φ q h h').hom ≫ (Scheme.Modules.pullback (chart X (T (-1)))).map Y₁ ≫
        (glueIso hQ φ q h h').inv =
      (T (-(d : ℤ)) : LaurentPolynomial ℂ) • (Scheme.Modules.pullback (chart X (T 1))).map Y₀) :
    (glueIso hQ φ q h h').hom ≫ (Scheme.Modules.pullback (chart X (T (-1)))).map (-Y₁) ≫
        (glueIso hQ φ q h h').inv =
      (T (-(d : ℤ)) : LaurentPolynomial ℂ) •
        (Scheme.Modules.pullback (chart X (T 1))).map (-Y₀) := by
  rw [Functor.map_neg, Functor.map_neg, Preadditive.neg_comp, Preadditive.comp_neg, rel, smul_neg]

/-- The gluing relation in the form of `chartOverlapIso`, for `±Y₀`, `±Y₁` (`cond ε Y (-Y)`). -/
theorem gluing_cond (hQ : Q.IsFiniteType) (φ q : E ⟶ Q)
    (h : ∀ l : ℂ, Epi (φ - l • q)) (h' : ∀ l : ℂ, Epi (q - l • φ))
    (Y₀ : kernel (pencilFamily φ q) ⟶ kernel (pencilFamily φ q))
    (Y₁ : kernel (pencilFamilyInfty φ q) ⟶ kernel (pencilFamilyInfty φ q)) (d : ℕ)
    (rel : (glueIso hQ φ q h h').hom ≫ (Scheme.Modules.pullback (chart X (T (-1)))).map Y₁ ≫
        (glueIso hQ φ q h h').inv =
      (T (-(d : ℤ)) : LaurentPolynomial ℂ) • (Scheme.Modules.pullback (chart X (T 1))).map Y₀)
    (ε : Bool) :
    (glueIso hQ φ q h h').hom ≫
        (Scheme.Modules.pullback (chart X (T (-1)))).map (cond ε Y₁ (-Y₁)) ≫
        (glueIso hQ φ q h h').inv =
      (Scheme.Modules.pullback (chart X (T 1))).map (cond ε Y₀ (-Y₀)) ≫
        (globalSmulCenter (famGm X) (gmUnit X (-(d : ℤ)))).app _ := by
  cases ε
  · exact gluing_eq_comp_gmUnit hQ φ q h h' _ _ d (gluing_neg hQ φ q h h' Y₀ Y₁ d rel)
  · exact gluing_eq_comp_gmUnit hQ φ q h h' _ _ d rel

end Gluing

/-! ### (b) Points of the overlap and the two charts there -/

section Points

variable (X : Over (Spec (.of ℂ)))

/-- The overlap `Spec B₀₁` over `ℂ`. -/
noncomputable abbrev overlapBase (f : Polynomial ℂ) : Over (Spec (.of ℂ)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Overlap f))))

/-- `Spec B₀₁ ⟶ Spec B₀`, over `ℂ`. -/
noncomputable def ov₀ (f : Polynomial ℂ) : overlapBase f ⟶ chartBase f :=
  Over.homMk (overlapChart₀ f) overlapChart₀_algebraMap

/-- `Spec B₀₁ ⟶ Spec B₁`, over `ℂ`; `B₁` is the chart at `0` of `f.reflect (2 m)`
(`EigenQuotient.prodChart₁_eq`). -/
noncomputable def ov₁ {f : Polynomial ℂ} (m : ℕ) (hf : f.natDegree ≤ 2 * m) :
    overlapBase f ⟶ chartBase (f.reflect (2 * m)) :=
  Over.homMk (overlapChart₁ m hf) (overlapChart₁_algebraMap m hf)

/-- The fibre `X × {τ}` followed by the base change of `g` is the fibre over `g ∘ τ`. -/
theorem lift_left_comp_baseMap {T S : Over (Spec (.of ℂ))} (g : T ⟶ S)
    (τ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ T) :
    (lift (𝟙 X) (toUnit X ≫ τ)).left ≫ baseMap X.hom g.left S.hom (Over.w g) =
      (lift (𝟙 X) (toUnit X ≫ τ ≫ g)).left := by
  rw [SeesawReduced.lift_left_eq_fibre, SeesawReduced.lift_left_eq_fibre]
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, baseMap_fst, SeesawReduced.fibre_fst, SeesawReduced.fibre_fst]
  · rw [Category.assoc, baseMap_snd, SeesawReduced.fibre_snd_assoc, SeesawReduced.fibre_snd,
      Over.comp_left]

/-- **Fibres of a base-changed module.** The restriction to `X × {τ}` of the pullback of `N`
along `X × T ⟶ X × S` is the restriction of `N` to `X × {g ∘ τ}`. -/
noncomputable def fibreBaseMapIso {T S : Over (Spec (.of ℂ))} (g : T ⟶ S)
    (τ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ T) (N : (pullback X.hom S.hom).Modules) :
    (Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj
        ((Scheme.Modules.pullback (baseMap X.hom g.left S.hom (Over.w g))).obj N) ≅
      (Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ ≫ g)).left).obj N :=
  (Scheme.Modules.pullbackComp _ _).app N ≪≫
    (Scheme.Modules.pullbackCongr (lift_left_comp_baseMap X g τ)).app N

variable {X}

/-- **Points of the overlap.** Every `l ≠ 0` is the coordinate `l` of the image in the chart at `0`
of a `ℂ`-point of `Spec B₀₁`: `B₀₁ ⟶ ℂ`, `T ↦ l`, `y ↦ y₀` with `y₀² = f(l)`. -/
theorem exists_overlap_point {f : Polynomial ℂ} (l : ℂ) (hl : l ≠ 0) :
    ∃ τ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ overlapBase f, ptL (τ ≫ ov₀ f) = l := by
  obtain ⟨y₀, hy⟩ := IsAlgClosed.isSquare (f.eval l)
  let ev : LaurentPolynomial ℂ →+* ℂ := LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 l hl)
  let _ : Algebra (LaurentPolynomial ℂ) ℂ := ev.toAlgebra
  have hev : ev (Polynomial.toLaurent f) = f.eval l := by
    have : ev.comp (Polynomial.toLaurent (R := ℂ)) = Polynomial.evalRingHom l := by
      refine Polynomial.ringHom_ext (fun a => ?_) ?_
      · simp [ev, Polynomial.toLaurent_C, LaurentPolynomial.eval₂_C]
      · simp [ev, Polynomial.toLaurent_X, LaurentPolynomial.eval₂_T]
    exact congrArg (fun k => k f) this
  let ψ : Overlap f →ₐ[LaurentPolynomial ℂ] ℂ := QuadraticAlgebra.lift ⟨y₀, by
    rw [zero_smul, add_zero, Algebra.smul_def, mul_one, RingHom.algebraMap_toAlgebra, hev, hy]⟩
  have hC : ∀ a : ℂ, algebraMap ℂ (Overlap f) a =
      algebraMap (LaurentPolynomial ℂ) (Overlap f) (LaurentPolynomial.C a) := fun a => by
    rw [IsScalarTower.algebraMap_apply ℂ (LaurentPolynomial ℂ) (Overlap f) a]
    rfl
  have hψ : ∀ a : ℂ, ψ.toRingHom (algebraMap ℂ (Overlap f) a) = a := fun a => by
    rw [hC]
    change ψ (algebraMap _ _ _) = a
    rw [AlgHom.commutes, RingHom.algebraMap_toAlgebra]
    simp [ev, LaurentPolynomial.eval₂_C]
  refine ⟨pointOfRingHom ψ.toRingHom hψ, ?_⟩
  have hp : ptHom (pointOfRingHom ψ.toRingHom hψ ≫ ov₀ f) =
      ψ.toRingHom.comp (toOverlap₀ f) := by
    have h1 := specMap_ptHom (pointOfRingHom ψ.toRingHom hψ ≫ ov₀ f)
    have h2 : (pointOfRingHom ψ.toRingHom hψ ≫ ov₀ f).left =
        Spec.map (CommRingCat.ofHom (ψ.toRingHom.comp (toOverlap₀ f))) := by
      rw [Over.comp_left, CommRingCat.ofHom_comp, Spec.map_comp]
      rfl
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective (h1.trans h2))
  have hX : toOverlap₀ f (algebraMap (Polynomial ℂ) (Chart₀ f) Polynomial.X) =
      algebraMap (LaurentPolynomial ℂ) (Overlap f) (T 1) := by
    ext <;> simp [toOverlap₀]
  rw [ptL, hp, RingHom.comp_apply, hX]
  change ψ (algebraMap _ _ _) = l
  rw [AlgHom.commutes, RingHom.algebraMap_toAlgebra]
  simp [ev, LaurentPolynomial.eval₂_T]

/-- **(b) The two charts over a point of the overlap.** Let `(G₀, Y₀)`, `(G₁, Y₁)` and
`(G₀', Y₀')`, `(G₁', Y₁')` be glued as `chartOverlapIso` asks. If the eigen-quotients of the chart
at `∞` have isomorphic fibres over the image of a `ℂ`-point `τ` of `Spec B₀₁`, so do those of the
chart at `0`: both fibres are the fibre over `τ` of the pullbacks to `X × Spec B₀₁`, identified
by `chartOverlapIso` (`fibreBaseMapIso`). -/
theorem nonempty_overlap_fibre_iso {f : Polynomial ℂ} (m : ℕ) (hf : f.natDegree ≤ 2 * m)
    {G₀ G₁ G₀' G₁' : (fam X).Modules} (Y₀ : G₀ ⟶ G₀) (Y₁ : G₁ ⟶ G₁) (Y₀' : G₀' ⟶ G₀')
    (Y₁' : G₁' ⟶ G₁')
    (e : (Scheme.Modules.pullback (chart X (T 1))).obj G₀ ≅
      (Scheme.Modules.pullback (chart X (T (-1)))).obj G₁)
    (he : e.hom ≫ (Scheme.Modules.pullback (chart X (T (-1)))).map Y₁ ≫ e.inv =
      (Scheme.Modules.pullback (chart X (T 1))).map Y₀ ≫
        (globalSmulCenter (famGm X) (gmUnit X (-(m : ℤ)))).app _)
    (e' : (Scheme.Modules.pullback (chart X (T 1))).obj G₀' ≅
      (Scheme.Modules.pullback (chart X (T (-1)))).obj G₁')
    (he' : e'.hom ≫ (Scheme.Modules.pullback (chart X (T (-1)))).map Y₁' ≫ e'.inv =
      (Scheme.Modules.pullback (chart X (T 1))).map Y₀' ≫
        (globalSmulCenter (famGm X) (gmUnit X (-(m : ℤ)))).app _)
    (τ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ overlapBase f)
    (H : Nonempty ((Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ ≫ ov₁ m hf)).left).obj
        (chartQuot X (f.reflect (2 * m)) G₁' Y₁') ≅
      (Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ ≫ ov₁ m hf)).left).obj
        (chartQuot X (f.reflect (2 * m)) G₁ Y₁))) :
    Nonempty ((Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ ≫ ov₀ f)).left).obj
        (chartQuot X f G₀' Y₀') ≅
      (Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ ≫ ov₀ f)).left).obj
        (chartQuot X f G₀ Y₀)) := by
  obtain ⟨i⟩ := H
  let F := Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left
  exact ⟨(fibreBaseMapIso X (ov₀ f) τ _).symm ≪≫
    F.mapIso (chartOverlapIso X m hf Y₀' Y₁' e' he').symm ≪≫
    fibreBaseMapIso X (ov₁ m hf) τ _ ≪≫ i ≪≫ (fibreBaseMapIso X (ov₁ m hf) τ _).symm ≪≫
    F.mapIso (chartOverlapIso X m hf Y₀ Y₁ e he) ≪≫ fibreBaseMapIso X (ov₀ f) τ _⟩

end Points

/-! ### Both charts, one sign -/

section Final

open Stacks.AlgebraicGeometry.ReflexiveModules KLVanish DegDiv ExceptionalCurveContraction
open PencilIncidenceFibres PencilEndRestrict SpectralLine EigenFibreClass Normalise

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

/-- The fibre of the eigen-quotient of `cond ε Y (-Y)` over `τ = (l, y₀)` is
`cond ε coker(Y(l) - y₀) coker(Y(l) + y₀)` (`pencilFibreIso`, `Normalise.fibreNegIso`). -/
theorem nonempty_fibre_cond_iso {E Q : X.left.Modules} [E.IsQuasicoherent] [Q.IsQuasicoherent]
    (hQ : Q.IsFiniteType) (φ q : E ⟶ Q) (h : ∀ l : ℂ, Epi (φ - l • q)) {f : Polynomial ℂ}
    (Y : kernel (pencilFamily φ q) ⟶ kernel (pencilFamily φ q))
    (τ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ chartBase f) (ε : Bool) {A : X.left.Modules}
    (hA : Nonempty (A ≅ (Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj
      (chartQuot X f (kernel (pencilFamily φ q)) (cond ε Y (-Y))))) :
    Nonempty (A ≅ cond ε
      (cokernel (fibreEnd hQ φ q h Y (ptL τ) - ptY τ • 𝟙 (kernel (φ - ptL τ • q))))
      (cokernel (fibreEnd hQ φ q h Y (ptL τ) - (-ptY τ) • 𝟙 (kernel (φ - ptL τ • q))))) := by
  cases ε
  · exact hA.map (· ≪≫ fibreNegIso hQ φ q h Y τ)
  · exact hA.map (· ≪≫ pencilFibreIso hQ φ q h Y τ)

/-- **G3 on both charts, with one sign.** A pencil `(φ', q')` and a reference `(φ, q)` in normal
form (`Count.NormalForms`) with the same `f`, `f₁ = f.reflect (2 d)` and `d`, with
`Z_{φ'} ⊆ Z_φ`, `f` and `f₁` not squares, and invertible eigen-quotients on both charts. Then
one sign `ε` serves both charts: for `ε = 1` (left) or `ε = -1` (right) the hypothesis `hfib` of
`Reconstruct.existsUnique_pairIso_chart` holds on the chart at `0` (`chartBase f`, `Y₀ = b₀ 1`)
AND on the chart at `∞` (`chartBase f₁`, `Y₁ = b₁ 1` on `kernel (pencilFamilyInfty φ q)`), for
the pencil against the reference `(G, ε Y)`. Each chart has a sign
(`NormaliseSign.hfib_chartQuot`, `hfib_chartQuot_swap`: the chart at `∞` of `(φ, q)` IS the
chart at `0` of `(q, φ)`, `pencilFamilyInfty φ q = pencilFamily q φ`); at a `ℂ`-point of
`Spec B₀₁` over `l ∉ branchSet L Z_φ`, `l ≠ 0` (`exists_good_value`, `exists_overlap_point`),
the chart-`∞` fibres are carried to the chart-`0` fibres by `chartOverlapIso`
(`nonempty_overlap_fibre_iso`, the gluing of `NormalForms` in the form `gluing_cond`), where they
are `coker(Y(l) ∓ y₀)` (`nonempty_fibre_cond_iso`), so the two signs agree
(`NormaliseSign.sign_eq_of_overlap_point`). -/
theorem hfib_both_charts
    (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)]
    [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    (h2 : h0 (curveOf X L t) D = 2)
    {r : ℕ} (j : trivialSheaf X.left r ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact) (hq : q ≠ 0)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hφ : ∀ c : ℂ, φ ≠ c • q)
    (hdeg : divDeg D = n) (hg : IsSmoothCurveOfGenus X L t (n + 1))
    [(lmE _ s).IsQuasicoherent] [(pushedLineBundle L t (K - D)).IsQuasicoherent]
    (hQ : (pushedLineBundle L t (K - D)).IsFiniteType)
    (h : ∀ l : ℂ, Epi (φ - l • q)) (h₁ : ∀ l : ℂ, Epi (q - l • φ))
    (b₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily φ q))))
    (f : Polynomial ℂ)
    (b₁ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamilyInfty φ q))))
    (f₁ : Polynomial ℂ) (d : ℕ) (hNF : Count.NormalForms hQ φ q h h₁ b₀ f b₁ f₁ d)
    (t' : Γ(L, ⊤)) [IsProper (curveOf X L t')] [Smooth (curveOf X L t')]
    [IsCurve ℂ (curveOf X L t')]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t').subscheme]
    (D' K' : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t').subscheme →₀ ℤ)
    (hKc' : IsCanonicalDivisor (curveOf X L t') K')
    (s' : Fin (h0 (curveOf X L t') D') → (pushedLineBundle L t' D').sections)
    (hD' : IsBasePointFree (curveOf X L t') D') (hs' : IsLMData L t' D' s')
    (h2' : h0 (curveOf X L t') D' = 2)
    {r' : ℕ} (j' : trivialSheaf X.left r' ⟶ lmE _ s')
    (q' : lmE _ s' ⟶ pushedLineBundle L t' (K' - D')) (w' : j' ≫ q' = 0)
    (hS' : (ShortComplex.mk j' q' w').ShortExact) (hq' : q' ≠ 0)
    (φ' : lmE _ s' ⟶ pushedLineBundle L t' (K' - D')) (hφ' : ∀ c : ℂ, φ' ≠ c • q')
    (hdeg' : divDeg D' = n) (hg' : IsSmoothCurveOfGenus X L t' (n + 1))
    [(lmE _ s').IsQuasicoherent] [(pushedLineBundle L t' (K' - D')).IsQuasicoherent]
    (hQ' : (pushedLineBundle L t' (K' - D')).IsFiniteType)
    (h' : ∀ l : ℂ, Epi (φ' - l • q')) (h₁' : ∀ l : ℂ, Epi (q' - l • φ'))
    (b₀' : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily φ' q'))))
    (b₁' : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamilyInfty φ' q'))))
    (hNF' : Count.NormalForms hQ' φ' q' h' h₁' b₀' f b₁' f₁ d)
    (hZ : ∀ a l, InZ L φ' q' a l → InZ L φ q a l) (hsq : ¬ IsSquare f) (hsq₁ : ¬ IsSquare f₁)
    (hN' : Stacks.SheafOfModules.IsInvertible (X ⊗ chartBase f).left.presheaf
      (X ⊗ chartBase f).left.ringCatIsSheaf
        (chartQuot X f (kernel (pencilFamily φ' q')) (endLin (R := Polynomial ℂ) _ (b₀' 1))))
    (hNp : Stacks.SheafOfModules.IsInvertible (X ⊗ chartBase f).left.presheaf
      (X ⊗ chartBase f).left.ringCatIsSheaf
        (chartQuot X f (kernel (pencilFamily φ q)) (endLin (R := Polynomial ℂ) _ (b₀ 1))))
    (hNm : Stacks.SheafOfModules.IsInvertible (X ⊗ chartBase f).left.presheaf
      (X ⊗ chartBase f).left.ringCatIsSheaf
        (chartQuot X f (kernel (pencilFamily φ q)) (-endLin (R := Polynomial ℂ) _ (b₀ 1))))
    (hN₁' : Stacks.SheafOfModules.IsInvertible (X ⊗ chartBase f₁).left.presheaf
      (X ⊗ chartBase f₁).left.ringCatIsSheaf
        (chartQuot X f₁ (kernel (pencilFamilyInfty φ' q')) (endLin (R := Polynomial ℂ) _ (b₁' 1))))
    (hNp₁ : Stacks.SheafOfModules.IsInvertible (X ⊗ chartBase f₁).left.presheaf
      (X ⊗ chartBase f₁).left.ringCatIsSheaf
        (chartQuot X f₁ (kernel (pencilFamilyInfty φ q)) (endLin (R := Polynomial ℂ) _ (b₁ 1))))
    (hNm₁ : Stacks.SheafOfModules.IsInvertible (X ⊗ chartBase f₁).left.presheaf
      (X ⊗ chartBase f₁).left.ringCatIsSheaf
        (chartQuot X f₁ (kernel (pencilFamilyInfty φ q)) (-endLin (R := Polynomial ℂ) _ (b₁ 1)))) :
    ((∀ τ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ chartBase f,
      Nonempty ((Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj
          (chartQuot X f (kernel (pencilFamily φ' q'))
            (endLin (R := Polynomial ℂ) _ (b₀' 1))) ≅
        (Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj
          (chartQuot X f (kernel (pencilFamily φ q))
            (endLin (R := Polynomial ℂ) _ (b₀ 1))))) ∧
    (∀ τ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ chartBase f₁,
      Nonempty ((Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj
          (chartQuot X f₁ (kernel (pencilFamilyInfty φ' q'))
            (endLin (R := Polynomial ℂ) _ (b₁' 1))) ≅
        (Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj
          (chartQuot X f₁ (kernel (pencilFamilyInfty φ q))
            (endLin (R := Polynomial ℂ) _ (b₁ 1)))))) ∨
    ((∀ τ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ chartBase f,
      Nonempty ((Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj
          (chartQuot X f (kernel (pencilFamily φ' q'))
            (endLin (R := Polynomial ℂ) _ (b₀' 1))) ≅
        (Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj
          (chartQuot X f (kernel (pencilFamily φ q))
            (-endLin (R := Polynomial ℂ) _ (b₀ 1))))) ∧
    (∀ τ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ chartBase f₁,
      Nonempty ((Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj
          (chartQuot X f₁ (kernel (pencilFamilyInfty φ' q'))
            (endLin (R := Polynomial ℂ) _ (b₁' 1))) ≅
        (Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj
          (chartQuot X f₁ (kernel (pencilFamilyInfty φ q))
            (-endLin (R := Polynomial ℂ) _ (b₁ 1)))))) := by
  obtain ⟨h₀, hf, hb₁, hf₁, hf0, hfd, rfl, rel⟩ := hNF
  obtain ⟨h₀', hf', hb₁', hf₁', -, -, -, rel'⟩ := hNF'
  obtain ⟨ε₀, H0⟩ : ∃ ε₀ : Bool, ∀ τ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ chartBase f,
      Nonempty ((Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj
          (chartQuot X f (kernel (pencilFamily φ' q'))
            (endLin (R := Polynomial ℂ) _ (b₀' 1))) ≅
        (Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj
          (chartQuot X f (kernel (pencilFamily φ q))
            (cond ε₀ (endLin (R := Polynomial ℂ) _ (b₀ 1))
              (-endLin (R := Polynomial ℂ) _ (b₀ 1))))) := by
    rcases hfib_chartQuot hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 q φ hq hφ hQ h b₀ f h₀ hf
      t' D' K' hKc' s' hD' hs' h2' q' φ' hq' hφ' hQ' h' b₀' h₀' hf' hZ hsq hN' hNp hNm with H | H
    exacts [⟨true, H⟩, ⟨false, H⟩]
  obtain ⟨ε₁, H1⟩ : ∃ ε₁ : Bool, ∀ τ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ chartBase (f.reflect (2 * d)),
      Nonempty ((Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj
          (chartQuot X (f.reflect (2 * d)) (kernel (pencilFamilyInfty φ' q'))
            (endLin (R := Polynomial ℂ) _ (b₁' 1))) ≅
        (Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj
          (chartQuot X (f.reflect (2 * d)) (kernel (pencilFamilyInfty φ q))
            (cond ε₁ (endLin (R := Polynomial ℂ) _ (b₁ 1))
              (-endLin (R := Polynomial ℂ) _ (b₁ 1))))) := by
    rcases hfib_chartQuot_swap hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 j q w hS hq φ hφ hdeg hg
      hQ h₁ b₁ _ hb₁ hf₁ t' D' K' hKc' s' hD' hs' h2' j' q' w' hS' hq' φ' hφ' hdeg' hg' hQ' h₁'
      b₁' hb₁' hf₁' hZ hsq₁ hN₁' hNp₁ hNm₁ with H | H
    exacts [⟨true, H⟩, ⟨false, H⟩]
  have hε : ε₀ = ε₁ := by
    obtain ⟨l, hl0, -, hlB⟩ :=
      exists_good_value hdim hamp n hn hh0 hNS t D K s hD hs j q w hS φ hf0
    obtain ⟨τ, hτ⟩ := exists_overlap_point (f := f) l hl0
    have A1 := nonempty_overlap_fibre_iso d hfd _ _ _ _ (glueIso hQ φ q h h₁)
      (gluing_cond hQ φ q h h₁ _ _ d rel ε₁) (glueIso hQ' φ' q' h' h₁')
      (gluing_eq_comp_gmUnit hQ' φ' q' h' h₁' _ _ d rel') τ (H1 (τ ≫ ov₁ d hfd))
    exact sign_eq_of_overlap_point hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 j q w hS hq φ hφ
      hdeg hg hQ h b₀ f h₀ hf (ptL (τ ≫ ov₀ f)) (ptY (τ ≫ ov₀ f))
      (by rw [pow_two, ptY_mul_self]) (by rw [hτ]; exact hlB) ε₀ ε₁
      (nonempty_fibre_cond_iso hQ φ q h _ _ ε₀ (H0 _))
      (nonempty_fibre_cond_iso hQ φ q h _ _ ε₁ A1)
  subst hε
  cases ε₀
  · exact Or.inr ⟨H0, H1⟩
  · exact Or.inl ⟨H0, H1⟩

end Final

end AbelianPetri.Spectral.NormaliseOverlap
