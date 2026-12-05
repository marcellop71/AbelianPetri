/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.EigenQuotient
import AbelianPetri.Spectral.ProductSigma
import AbelianPetri.Spectral.SeesawReduced

/-!
# The eigen-quotient on the charts `X × Spec B`

Plan J v3, N9′, on the charts of `ProductSigma`: `B = Chart₀ f = ℂ[l][y]/(y² - f)`,
`p = toFam₀ : X × Spec B ⟶ X × 𝔸¹`, `chartY` the function `y`. The chart at `∞` is the same
with `f.reflect (2 * m)` (`prodChart₁_eq`, `toFam₁_eq`).

## Proved

* `existsUnique_of_isPushout`, `isQuadraticCover_of_isPullback`, `isQuadraticCover_toFam₀`:
  `toFam₀` is a quadratic cover in the sense of `EigenQuotient.IsQuadraticCover`.
* `chartY_mul_self`: `y² = p^♯ (polyFn X f)`.
* `chartQuot` (N9′.1), `chartPushIso` (N9′.5): `G ≅ p_* (chartQuot)` for every quasi-coherent
  `G` and `Y` with `Y² = f`; `EigenQuotient.toPush_smul` is the compatibility with `y`.
* `isInvertible_chartQuot` (N9′.4): invertible, in the form `SeesawReduced.seesaw_nonempty_iso`
  takes on `(X ⊗ chartBase f).left`, when `Y` is cyclic for `polyFn X f` at every point.
  `tensor_chartBase_left`, `isReduced_chartBase` (for `f ≠ 0`) and the instance
  `LocallyOfFiniteType (chartBase f).hom` are the other hypotheses of the seesaw on the base.
* `chartFibreIso` (N9′.2): over a `ℂ`-point `t = (l, y₀)` of `Spec B` (`ptL`, `ptY`,
  `ptY_mul_self : y₀² = f(l)`), the restriction to `X × {t}`, along the very morphism the seesaw
  uses, is the cokernel of `Y(l) - y₀` on the restriction of `G` to `X × {l}`.
* `overlapIso`, `chartOverlapIso`: the eigen-quotients of the two charts agree over
  `X × Spec (Overlap f)` when `G₀`, `G₁` are glued over `X × 𝔾_m` with `Y₁ = T^{-m} Y₀`
  (`overlapTo₁_chartY`: `y₁ = T^{-m} y₀`).

## Not proved

* N9′.3: the restriction of `chartQuot` to a slice `{x} × Spec B` is not identified with the
  tilde of a `B`-module.
* The instantiation at `G = kernel (pencilFamily φ q)`, `Y = endLin _ (b₀ 1)` is not written
  out: the hypotheses here are `Y ≫ Y = (globalSmulCenter _ (polyFn X f)).app G`, cyclicity
  (`SpectralLine.isCyclicAt_lmE`), coherence of `p^* G`, and the relation of
  `PencilEnd.exists_normalForms_lmE` rewritten with `PencilEndFibre.smul_eq_comp_globalSmulCenter`
  (`gmUnit X (-m)` is the scalar it produces).
* That `chartOverlapIso` is a cocycle, or matches chosen normalisations at the origin of `X`
  (referee correction 5), is not proved; only `EigenQuotient.proj_scaleIso_hom`,
  `proj_compIso_hom` and `pullback_map_proj_baseChangeIso_hom` describe it on the projections.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.RegularSequence

namespace AbelianPetri.Spectral.EigenQuotient

section Ring

open scoped TensorProduct

/-- In a pushout square of rings, a basis `(1, w)` of one leg stays a basis. -/
theorem existsUnique_of_isPushout {R S Q P : CommRingCat.{0}} {α : R ⟶ S} {β : R ⟶ Q}
    {i : S ⟶ P} {k : Q ⟶ P} (h : IsPushout α β i k) (w : Q)
    (hw : ∀ t : Q, ∃! rs : R × R, t = β.hom rs.1 + β.hom rs.2 * w) (t : P) :
    ∃! rs : S × S, t = i.hom rs.1 + i.hom rs.2 * k.hom w := by
  let _ : Algebra R S := α.hom.toAlgebra
  let _ : Algebra R Q := β.hom.toAlgebra
  let _ : Algebra S P := i.hom.toAlgebra
  let _ : Algebra Q P := k.hom.toAlgebra
  let _ : Algebra R P := (α ≫ i).hom.toAlgebra
  have : IsScalarTower R S P := .of_algebraMap_eq' rfl
  have : IsScalarTower R Q P := .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom h.w)
  have hp : Algebra.IsPushout R Q S P := CommRingCat.isPushout_iff_isPushout.1 h.flip
  let e : Q ⊗[R] S ≃ₗ[Q] P := hp.out.equiv
  have he : ∀ (q : Q) (s : S), e (q ⊗ₜ[R] s) = k.hom q * i.hom s := fun q s => rfl
  have hw' : ∀ t : Q, ∃! rs : R × R, t = rs.1 • (1 : Q) + rs.2 • w := fun t => by
    obtain ⟨rs, h1, h2⟩ := hw t
    refine ⟨rs, h1.trans ?_, fun rs' hr => h2 rs' (hr.trans ?_)⟩
    · rw [Algebra.smul_def, Algebra.smul_def, mul_one]; rfl
    · rw [Algebra.smul_def, Algebra.smul_def, mul_one]; rfl
  have key : ∀ a b : S, e ((1 : Q) ⊗ₜ[R] a + w ⊗ₜ[R] b) = i.hom a + i.hom b * k.hom w :=
    fun a b => by rw [map_add, he, he, map_one, one_mul, mul_comm]
  obtain ⟨a, b, hab⟩ := exists_tmul_add_tmul (R := R) (N := Q) (M := S) 1 w
    (fun t => (hw' t).exists) (e.symm t)
  have h1 : t = i.hom a + i.hom b * k.hom w := by rw [← key, ← hab, e.apply_symm_apply]
  refine ⟨(a, b), h1, fun rs hrs => ?_⟩
  · have hrs' : t = i.hom rs.1 + i.hom rs.2 * k.hom w := hrs
    have h0 : (1 : Q) ⊗ₜ[R] (rs.1 - a) + w ⊗ₜ[R] (rs.2 - b) = 0 := by
      apply e.injective
      rw [key, map_zero, map_sub, map_sub]
      linear_combination hrs'.symm.trans h1
    obtain ⟨h1, h2⟩ := eq_zero_of_tmul_add_tmul (R := R) (N := Q) (M := S) 1 w hw' _ _ h0
    exact Prod.ext (sub_eq_zero.1 h1) (sub_eq_zero.1 h2)

end Ring

section Cover

/-- **A base change of `Spec R[ω]/(ω² - a) → Spec R` is a quadratic cover**, with `y` the
pull-back of `ω`. -/
theorem isQuadraticCover_of_isPullback {V W : Scheme.{0}} {R : Type} [CommRing R] (a : R)
    {p : V ⟶ W} {q : V ⟶ Spec (.of (QuadraticAlgebra R a 0))} {g : W ⟶ Spec (.of R)}
    (h : IsPullback p q g
      (Spec.map (CommRingCat.ofHom (algebraMap R (QuadraticAlgebra R a 0))))) :
    IsQuadraticCover p (q.appTop.hom
      ((Scheme.ΓSpecIso (.of (QuadraticAlgebra R a 0))).inv.hom QuadraticAlgebra.omega)) := by
  intro U hU t
  have hpb := (isPullback_morphismRestrict p U).paste_vert h
  have : IsAffine U.toScheme := hU
  have hpo := isPushout_appTop_of_isPullback hpb
  have hpo' : IsPushout
      ((Scheme.ΓSpecIso (.of R)).inv ≫ (U.ι ≫ g).appTop ≫ U.topIso.hom)
      (CommRingCat.ofHom (algebraMap R (QuadraticAlgebra R a 0)))
      (p.appLE U (p ⁻¹ᵁ U) le_rfl)
      ((Scheme.ΓSpecIso (.of (QuadraticAlgebra R a 0))).inv ≫ q.appTop ≫
        V.presheaf.map (p ⁻¹ᵁ U).leTop.op) := by
    refine hpo.of_iso (Scheme.ΓSpecIso (.of R)) U.topIso
      (Scheme.ΓSpecIso (.of (QuadraticAlgebra R a 0))) (p ⁻¹ᵁ U).topIso ?_ ?_ ?_ ?_
    · simp
    · exact Scheme.ΓSpecIso_naturality _
    · rw [← Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.appTop, Scheme.Hom.resLE_app_top,
        Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    · rw [Iso.hom_inv_id_assoc, Scheme.Hom.comp_appTop, Scheme.Opens.ι_appTop]
      exact (Category.assoc _ _ _).trans
        (congrArg (fun k => q.appTop ≫ k) (V.presheaf.map_comp _ _).symm)
  have hw : ∀ t : QuadraticAlgebra R a 0, ∃! rs : R × R,
      t = algebraMap R _ rs.1 + algebraMap R _ rs.2 * QuadraticAlgebra.omega := fun t => by
    refine ⟨(t.re, t.im), ?_, fun rs hrs => ?_⟩
    · ext <;> simp
    · have h1 := congrArg QuadraticAlgebra.re hrs
      have h2 := congrArg QuadraticAlgebra.im hrs
      simp at h1 h2
      exact Prod.ext h1.symm h2.symm
  exact existsUnique_of_isPushout hpo' QuadraticAlgebra.omega hw t

end Cover

section Overlap

variable {V₀ V₁ W O M : Scheme.{0}} (p₀ : V₀ ⟶ W) (y₀ : Γ(V₀, ⊤)) (p₁ : V₁ ⟶ W) (y₁ : Γ(V₁, ⊤))
  (o₀ : O ⟶ V₀) (o₁ : O ⟶ V₁) (τ : O ⟶ M) (c₀ c₁ : M ⟶ W)

/-- **The two eigen-quotients agree on the overlap.** `G₀`, `G₁` glued over `M` by `e`, with
`Y₁ = u Y₀` through `e` for a unit `u` on `M`, and `y₁ = u y₀` on the overlap `O`. -/
noncomputable def overlapIso (h₀ : o₀ ≫ p₀ = τ ≫ c₀) (h₁ : o₁ ≫ p₁ = τ ≫ c₁)
    (u u' : Γ(M, ⊤)) (hu : u * u' = 1)
    (hy : o₁.appTop.hom y₁ = τ.appTop.hom u * o₀.appTop.hom y₀)
    {G₀ G₁ : W.Modules} (Y₀ : G₀ ⟶ G₀) (Y₁ : G₁ ⟶ G₁)
    (e : (Scheme.Modules.pullback c₀).obj G₀ ≅ (Scheme.Modules.pullback c₁).obj G₁)
    (he : e.hom ≫ (Scheme.Modules.pullback c₁).map Y₁ ≫ e.inv =
      (Scheme.Modules.pullback c₀).map Y₀ ≫ (globalSmulCenter M u).app _) :
    (Scheme.Modules.pullback o₁).obj (eigenQuot p₁ y₁ G₁ Y₁) ≅
      (Scheme.Modules.pullback o₀).obj (eigenQuot p₀ y₀ G₀ Y₀) :=
  baseChangeIso p₁ y₁ o₁ G₁ Y₁ ≪≫ congrIso h₁ hy G₁ Y₁ ≪≫
    compIso _ τ c₁ G₁ Y₁ ≪≫
    mapIso τ _ (Y' := (Scheme.Modules.pullback c₀).map Y₀ ≫ (globalSmulCenter M u).app _)
      e.symm (by rw [Iso.symm_hom, ← he, e.inv_hom_id_assoc]) ≪≫
    scaleIso τ (o₀.appTop.hom y₀) (τ.appTop.hom u) (τ.appTop.hom u')
      (by rw [← map_mul, hu, map_one]) ((Scheme.Modules.pullback c₀).map Y₀) _
      (by rw [Functor.map_comp, pullback_map_globalSmulCenter]) ≪≫
    (compIso _ τ c₀ G₀ Y₀).symm ≪≫ (congrIso h₀ rfl G₀ Y₀).symm ≪≫
    (baseChangeIso p₀ y₀ o₀ G₀ Y₀).symm

end Overlap

section Chart

open AbelianPetri.Spectral.ProductSigma AbelianPetri.Spectral.DoubleCover
open AbelianPetri.PencilFamily AbelianPetri.Spectral.PencilEndRestrict
open MonoidalCategory CartesianMonoidalCategory

variable (X : Over (Spec (.of ℂ))) (f : Polynomial ℂ)

/-- The function `y` on `X × Spec B`, `B = ℂ[l][y]/(y² - f)`. -/
noncomputable def chartY : Γ(prodChart₀ X f, ⊤) :=
  (pullback.snd X.hom (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Chart₀ f))))).appTop.hom
    ((Scheme.ΓSpecIso (.of (Chart₀ f))).inv.hom QuadraticAlgebra.omega)

theorem isQuadraticCover_toFam₀ : IsQuadraticCover (toFam₀ X (f := f)) (chartY X f) :=
  isQuadraticCover_of_isPullback f
    (isPullback_baseMap X.hom (chartMap₀ f) aff1Str chartMap₀_aff1Str)

theorem chartY_mul_self :
    chartY X f * chartY X f = (toFam₀ X (f := f)).appTop.hom (polyFn X f) := by
  have h1 : (QuadraticAlgebra.omega : Chart₀ f) * QuadraticAlgebra.omega =
      algebraMap (Polynomial ℂ) (Chart₀ f) f := by
    rw [QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero]
  have h2 := congrArg (fun k => k.hom f)
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap (Polynomial ℂ) (Chart₀ f))))
  have h3 := congrArg (fun k : prodChart₀ X f ⟶ aff1 => k.appTop.hom
    ((Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv.hom f))
    (baseMap_snd X.hom (chartMap₀ f) aff1Str chartMap₀_aff1Str)
  rw [chartY, ← map_mul, ← map_mul, h1]
  exact (congrArg _ h2).trans h3.symm

/-- **N9′.1 on a chart.** -/
noncomputable abbrev chartQuot (G : (fam X).Modules) (Y : G ⟶ G) : (prodChart₀ X f).Modules :=
  eigenQuot (toFam₀ X (f := f)) (chartY X f) G Y

/-- **N9′.5 on a chart.** -/
noncomputable def chartPushIso {G : (fam X).Modules} [G.IsQuasicoherent] (Y : G ⟶ G)
    (hY : Y ≫ Y = (globalSmulCenter (fam X) (polyFn X f)).app G) :
    G ≅ (Scheme.Modules.pushforward (toFam₀ X (f := f))).obj (chartQuot X f G Y) :=
  pushIso _ _ (isQuadraticCover_toFam₀ X f) (polyFn X f) (chartY_mul_self X f) Y hY

/-- The base of the chart, as an object over `ℂ`. -/
noncomputable abbrev chartBase : Over (Spec (.of ℂ)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Chart₀ f))))

/-- `X × Spec B` is the product the seesaw is stated on. -/
theorem tensor_chartBase_left : (X ⊗ chartBase f).left = prodChart₀ X f := rfl

/-- The chart at `∞` is the chart at `0` of the reflected polynomial. -/
theorem prodChart₁_eq (m : ℕ) : prodChart₁ X m f = prodChart₀ X (f.reflect (2 * m)) := rfl

theorem toFam₁_eq (m : ℕ) : toFam₁ X m (f := f) = toFam₀ X (f := f.reflect (2 * m)) := rfl

instance : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Chart₀ f)))) := by
  rw [← chartMap₀_aff1Str]
  infer_instance

instance : LocallyOfFiniteType (chartBase f).hom :=
  inferInstanceAs (LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Chart₀ f)))))

theorem isReduced_chartBase (hf : f ≠ 0) : IsReduced (chartBase f).left := by
  have := isReduced_chart₀ (k := ℂ) two_ne_zero hf
  dsimp [chartBase]
  infer_instance

instance [LocallyOfFiniteType X.hom] : IsLocallyNoetherian (prodChart₀ X f) :=
  LocallyOfFiniteType.isLocallyNoetherian
    (pullback.fst X.hom (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Chart₀ f)))) ≫ X.hom)

/-- **N9′.4 on a chart**, in the form the seesaw takes. -/
theorem isInvertible_chartQuot [LocallyOfFiniteType X.hom] {G : (fam X).Modules} (Y : G ⟶ G)
    (hG : ((Scheme.Modules.pullback (toFam₀ X (f := f))).obj G).IsCoherent)
    (hc : ∀ z : fam X, SpectralLine.IsCyclicAt Y (polyFn X f) z) :
    Stacks.SheafOfModules.IsInvertible (X ⊗ chartBase f).left.presheaf
      (X ⊗ chartBase f).left.ringCatIsSheaf (chartQuot X f G Y) :=
  have h : Stacks.Ample.IsInvertibleModule (prodChart₀ X f) (chartQuot X f G Y) :=
    isInvertibleModule_eigenQuot _ _ Y (polyFn X f) (chartY_mul_self X f) hG (fun _ => hc _)
  (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 h

/-! ### Fibres over the `ℂ`-points of the base (N9′.2) -/

variable {f} (t : 𝟙_ (Over (Spec (.of ℂ))) ⟶ chartBase f)

/-- The point `t` of `Spec B`, as a ring homomorphism. -/
noncomputable def ptHom : Chart₀ f →+* ℂ := (Spec.preimage t.left).hom

/-- The coordinate `l` of the point `t`. -/
noncomputable def ptL : ℂ := ptHom t (algebraMap (Polynomial ℂ) (Chart₀ f) Polynomial.X)

/-- The coordinate `y` of the point `t`. -/
noncomputable def ptY : ℂ := ptHom t QuadraticAlgebra.omega

theorem specMap_ptHom : Spec.map (CommRingCat.ofHom (ptHom t)) = t.left :=
  Spec.map_preimage t.left

theorem ptHom_algebraMap (a : ℂ) : ptHom t (algebraMap ℂ (Chart₀ f) a) = a := by
  have h : Spec.map (CommRingCat.ofHom (algebraMap ℂ (Chart₀ f)) ≫
      CommRingCat.ofHom (ptHom t)) = Spec.map (𝟙 _) := by
    rw [Spec.map_comp, specMap_ptHom, Spec.map_id]
    exact Over.w t
  exact congrArg (fun k => k.hom a) (Spec.map_injective h)

theorem ptHom_comp_algebraMap :
    (ptHom t).comp (algebraMap (Polynomial ℂ) (Chart₀ f)) = Polynomial.evalRingHom (ptL t) := by
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · rw [Polynomial.coe_evalRingHom, Polynomial.eval_C]
    exact ptHom_algebraMap t a
  · rw [Polynomial.coe_evalRingHom, Polynomial.eval_X]
    rfl

theorem ptY_mul_self : ptY t * ptY t = f.eval (ptL t) := by
  have h1 : (QuadraticAlgebra.omega : Chart₀ f) * QuadraticAlgebra.omega =
      algebraMap (Polynomial ℂ) (Chart₀ f) f := by
    rw [QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero]
  rw [ptY, ← map_mul, h1]
  exact congrArg (fun k => k f) (ptHom_comp_algebraMap t)

theorem fibre_toFam₀ :
    (lift (𝟙 X) (toUnit X ≫ t)).left ≫ toFam₀ X (f := f) = fibreSection X (ptL t) := by
  rw [SeesawReduced.lift_left_eq_fibre]
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, toFam₀, baseMap_fst]
    exact (SeesawReduced.fibre_fst X.hom (chartBase f).hom t.left (Over.w t)).trans
      (fibreSection_famX _).symm
  · rw [Category.assoc, toFam₀, baseMap_snd]
    refine ((SeesawReduced.fibre_snd_assoc X.hom (chartBase f).hom t.left (Over.w t) _).trans
      ?_).trans (fibreSection_famA _).symm
    refine congrArg (fun k => X.hom ≫ k) ?_
    rw [← specMap_ptHom t]
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ptHom_comp_algebraMap]

theorem fibre_chartY :
    (lift (𝟙 X) (toUnit X ≫ t)).left.appTop.hom (chartY X f) =
      X.hom.appTop.hom ((Scheme.ΓSpecIso (.of ℂ)).inv.hom (ptY t)) := by
  rw [SeesawReduced.lift_left_eq_fibre]
  have h2 := congrArg (fun k => k.hom QuadraticAlgebra.omega)
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (ptHom t)))
  have h3 := congrArg (fun k : X.left ⟶ Spec (.of (Chart₀ f)) => k.appTop.hom
    ((Scheme.ΓSpecIso (.of (Chart₀ f))).inv.hom QuadraticAlgebra.omega))
    (SeesawReduced.fibre_snd X.hom (chartBase f).hom t.left (Over.w t))
  refine h3.trans ?_
  rw [← specMap_ptHom t]
  exact congrArg X.hom.appTop.hom h2.symm

/-- **N9′.2.** The restriction of the eigen-quotient to the fibre `X × {t}`, `t = (l, y₀)` with
`y₀² = f(l)`, is the cokernel of `Y(l) - y₀` on the restriction of `G` to `X × {l}`. -/
noncomputable def chartFibreIso (G : (fam X).Modules) (Y : G ⟶ G) :
    (Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ t)).left).obj (chartQuot X f G Y) ≅
      eigenQuot (fibreSection X (ptL t))
        (X.hom.appTop.hom ((Scheme.ΓSpecIso (.of ℂ)).inv.hom (ptY t))) G Y :=
  baseChangeIso _ _ _ G Y ≪≫ congrIso (fibre_toFam₀ X t) (fibre_chartY X t) G Y

/-! ### The two charts on the overlap -/

theorem comp_specMap_appTop {P : Scheme.{0}} {A B : Type} [CommRing A] [CommRing B]
    (σ : A →+* B) (k : P ⟶ Spec (.of B)) (r : A) :
    (k ≫ Spec.map (CommRingCat.ofHom σ)).appTop.hom ((Scheme.ΓSpecIso (.of A)).inv.hom r) =
      k.appTop.hom ((Scheme.ΓSpecIso (.of B)).inv.hom (σ r)) := by
  have h := congrArg (fun k => k.hom r) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom σ))
  rw [Scheme.Hom.comp_appTop]
  exact congrArg k.appTop.hom h.symm

variable (m : ℕ) (hf : f.natDegree ≤ 2 * m)

/-- The unit `T^{-m}` on `X × 𝔾_m`. -/
noncomputable def gmUnit (j : ℤ) : Γ(PencilChart.famGm X, ⊤) :=
  (PencilChart.famGmA X).appTop.hom
    ((Scheme.ΓSpecIso (.of (LaurentPolynomial ℂ))).inv.hom (LaurentPolynomial.T j))

theorem gmUnit_mul (i j : ℤ) : gmUnit X i * gmUnit X j = gmUnit X (i + j) := by
  rw [gmUnit, gmUnit, gmUnit, ← map_mul, ← map_mul, LaurentPolynomial.T_add]

theorem gmUnit_zero : gmUnit X 0 = 1 := by
  rw [gmUnit, LaurentPolynomial.T_zero, map_one, map_one]

/-- `y₁ = T^{-m} y₀` on `X × Spec (Overlap f)`. -/
theorem overlapTo₁_chartY :
    (overlapTo₁ X m hf).appTop.hom (chartY X (f.reflect (2 * m))) =
      (toFamGm X (f := f)).appTop.hom (gmUnit X (-(m : ℤ))) *
        (overlapTo₀ X (f := f)).appTop.hom (chartY X f) := by
  have e : toOverlap₁ m hf (QuadraticAlgebra.omega : Chart₁ m f) =
      algebraMap (LaurentPolynomial ℂ) (Overlap f) (LaurentPolynomial.T (-(m : ℤ))) *
        toOverlap₀ f (QuadraticAlgebra.omega : Chart₀ f) := by
    ext <;> simp [toOverlap₁, toOverlap₀]
  let S : Overlap f →+* Γ(prodOverlap X f, ⊤) :=
    (pullback.snd X.hom (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Overlap f))))).appTop.hom.comp
      (Scheme.ΓSpecIso (.of (Overlap f))).inv.hom
  have h1 : _ = S (toOverlap₁ m hf QuadraticAlgebra.omega) :=
    comp_specMap_appTop (toOverlap₁ m hf)
      (pullback.snd X.hom (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Overlap f)))))
      QuadraticAlgebra.omega
  have h0 : _ = S (toOverlap₀ f QuadraticAlgebra.omega) :=
    comp_specMap_appTop (toOverlap₀ f)
      (pullback.snd X.hom (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Overlap f)))))
      QuadraticAlgebra.omega
  have hg : _ = S (algebraMap (LaurentPolynomial ℂ) (Overlap f)
      (LaurentPolynomial.T (-(m : ℤ)))) :=
    comp_specMap_appTop (algebraMap (LaurentPolynomial ℂ) (Overlap f))
      (pullback.snd X.hom (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Overlap f)))))
      (LaurentPolynomial.T (-(m : ℤ)))
  have hS := (congrArg S e).trans (S.map_mul _ _)
  refine Eq.trans ?_ (h1.trans (hS.trans (congrArg₂ (· * ·) (hg.symm.trans ?_)
    (h0.symm.trans ?_))))
  · exact congrArg (fun k : prodOverlap X f ⟶ Spec (.of (Chart₁ m f)) => k.appTop.hom
      ((Scheme.ΓSpecIso (.of (Chart₁ m f))).inv.hom QuadraticAlgebra.omega))
      (baseMap_snd X.hom (overlapChart₁ m hf) _ (overlapChart₁_algebraMap m hf))
  · exact congrArg (fun k : prodOverlap X f ⟶ PencilChart.gm => k.appTop.hom
      ((Scheme.ΓSpecIso (.of (LaurentPolynomial ℂ))).inv.hom (LaurentPolynomial.T (-(m : ℤ)))))
      (baseMap_snd X.hom (overlapMap f) PencilChart.gmStr overlapMap_gmStr).symm
  · exact congrArg (fun k : prodOverlap X f ⟶ Spec (.of (Chart₀ f)) => k.appTop.hom
      ((Scheme.ΓSpecIso (.of (Chart₀ f))).inv.hom QuadraticAlgebra.omega))
      (baseMap_snd X.hom (overlapChart₀ f) _ overlapChart₀_algebraMap).symm

/-- **The comparison on the overlap.** If `G₀`, `G₁` are glued over `X × 𝔾_m` by `e` and
`Y₁ = T^{-m} Y₀` through `e`, the eigen-quotients of the chart at `∞` (for `reflect (2m) f`) and
of the chart at `0` (for `f`) are isomorphic over `X × Spec (Overlap f)`. -/
noncomputable def chartOverlapIso {G₀ G₁ : (fam X).Modules} (Y₀ : G₀ ⟶ G₀) (Y₁ : G₁ ⟶ G₁)
    (e : (Scheme.Modules.pullback (PencilChart.chart X (LaurentPolynomial.T 1))).obj G₀ ≅
      (Scheme.Modules.pullback (PencilChart.chart X (LaurentPolynomial.T (-1)))).obj G₁)
    (he : e.hom ≫ (Scheme.Modules.pullback
        (PencilChart.chart X (LaurentPolynomial.T (-1)))).map Y₁ ≫ e.inv =
      (Scheme.Modules.pullback (PencilChart.chart X (LaurentPolynomial.T 1))).map Y₀ ≫
        (globalSmulCenter (PencilChart.famGm X) (gmUnit X (-(m : ℤ)))).app _) :
    (Scheme.Modules.pullback (overlapTo₁ X m hf)).obj (chartQuot X (f.reflect (2 * m)) G₁ Y₁) ≅
      (Scheme.Modules.pullback (overlapTo₀ X (f := f))).obj (chartQuot X f G₀ Y₀) :=
  overlapIso (toFam₀ X (f := f)) (chartY X f) (toFam₀ X (f := f.reflect (2 * m)))
    (chartY X (f.reflect (2 * m))) (overlapTo₀ X) (overlapTo₁ X m hf) (toFamGm X)
    (PencilChart.chart X (LaurentPolynomial.T 1)) (PencilChart.chart X (LaurentPolynomial.T (-1)))
    (overlapTo₀_toFam₀ X) (overlapTo₁_toFam₁ X m hf) (gmUnit X (-(m : ℤ))) (gmUnit X m)
    (by rw [gmUnit_mul, neg_add_cancel, gmUnit_zero]) (overlapTo₁_chartY X m hf) Y₀ Y₁ e he

end Chart

end AbelianPetri.Spectral.EigenQuotient
