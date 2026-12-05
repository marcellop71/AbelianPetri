/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.PencilChart
import AbelianPetri.Spectral.LineKernel

/-!
# The family of kernels of the pencil on a line `{x} × ℙ¹`

Plan J, version 2, lemma C2: the bridge from the sheaves of `PencilChart.lean` to the linear
algebra of `LineKernel.lean`, as far as it goes. Setting of `PencilChart.lean`: `φ, q : E → Q`
on `X`, every `φ - l q` and every `q - l φ` onto, the kernels of `p^*φ - l p^*q` and
`p^*q - l' p^*φ` on `X × 𝔸¹`, glued over `X × 𝔾_m` by `glueIso`. Here `x` is a `ℂ`-point of
`X` (a section `x : Spec ℂ → X` of the structure map).

## Proved here

* Sections on an affine scheme as modules over the ring given as a type: `specModule` (the
  instance of Mathlib is not found through `CommRingCat.of`), instances for sheaves on `𝔸¹`
  and `𝔾_m` (over `ℂ[l]`, `ℂ[T, T⁻¹]` and `ℂ`), `gammaMap` (a morphism of sheaves on `Spec S`
  is `S`-linear on global sections) and `gammaPullback σ N : Γ(N) → Γ((Spec σ)^* N)`, the unit
  of the adjunction, which is `σ`-semilinear (`unitTop_smul`, `pushforward_smul`,
  `specMap_app_top`).
* The line: `lineAt x : 𝔸¹ → X × 𝔸¹`, `lineGmAt x : 𝔾_m → X × 𝔾_m`, and
  `lineGmAt_chart : lineGmAt x ≫ chart X a = gmTo a ≫ lineAt x` (with the forms
  `lineGmAt_chartZero`, `lineGmAt_chartInf` for `chartZero ℂ`, `chartInf ℂ`).
* `lineKerZero`, `lineKerInf`: the two kernels pulled back to `{x} × 𝔸¹`; `lineGlue`: the
  restriction of `glueIso` to `{x} × 𝔾_m`, between their pull-backs by `l' ↦ T⁻¹` and
  `l ↦ T`.
* **`fibreGluing φ q x`**: the restriction of the family to `{x} × ℙ¹` as a `LineGluing ℂ`:
  `Γ(𝔸¹, lineKerZero)`, `Γ(𝔸¹, lineKerInf)`, `Γ(𝔾_m, (l ↦ T)^* lineKerZero)`, with
  `res₀ = gammaPullback (chartZero ℂ)` and `res₁ = Γ(lineGlue) ∘ gammaPullback (chartInf ℂ)`.
* `linePullbackIso : (lineAt x)^* p^* M ≅ aff1Str^* x^* M`, and `epi_pullback_lineAt_ι`: if
  the fibre `x^*Q` is zero, the restricted inclusion `(lineAt x)^* ker Ψ → (lineAt x)^* p^*E`
  is an epimorphism.
* C2 reduced to its two inputs (both are instances of `LineKernel.lean`):
  `finrank_sections_fibreGluing_of_iso_const` (`fibreGluing ≅ V ⊗ 𝒪`, `dim V = 2`, gives
  `h⁰(F|_{x × ℙ¹}(-1)) = 0`) and `finrank_sections_fibreGluing_of_exact`
  (`0 → L → fibreGluing → kerGluing a b` with `L ≅ 𝒪(1)`, `a`, `b` independent functionals on a
  plane, gives `h⁰(F|_{x × ℙ¹}(-1)) = 1`).

## Not proved here: C2 itself

The isomorphism type of `fibreGluing` is **not** established: neither hypothesis of the two
theorems above is constructed. What is missing, precisely:

* (M1) For `x^*Q = 0`: that `(lineAt x)^* ker Ψ → (lineAt x)^* p^*E` is a monomorphism (with
  `epi_pullback_lineAt_ι`, an isomorphism). `PencilChart.isKernelPullback` does not apply: it
  is for base change along the base `𝔸¹`, over which `p^*Q` is flat; the line is a base change
  along `x : Spec ℂ → X`, over which `p^*Q` is not flat. One needs that `Q` vanishes near `x`
  (so that `ker Ψ → p^*E` is an isomorphism over a neighbourhood of the line), or that an
  epimorphism of locally free sheaves of the same rank is an isomorphism.
* (M2) `Γ(𝔸¹, aff1Str^* N) ≅ ℂ[l] ⊗ Γ(Spec ℂ, N)` and `Γ(𝔾_m, gmStr^* N) ≅ ℂ[T, T⁻¹] ⊗ Γ(N)`
  for a sheaf `N` on `Spec ℂ`, compatibly with `gammaPullback`: that the restriction of `p^*E`
  to the line is `LineGluing.const ℂ E(x)`, `E(x) = Γ(Spec ℂ, x^*E)`; and `dim E(x) = 2`.
* (M3) The compatibility of `lineGlue` with the inclusions in the pull-back of `E`: the
  pull-back of `PencilChart.glueIso_hom_comp` along `lineGmAt x`, through `squareIso` and
  `linePullbackIso` (coherence of `Scheme.Modules.pullbackComp`). With (M1), (M2) it gives
  `LineGluing.Iso (const ℂ E(x)) (fibreGluing φ q x)` for `x^*Q = 0`.
* (M4) The fibre form of O1 at a point of the curve: `a = φ(x)`, `b = q(x) : E(x) → Q(x)`,
  `dim Q(x) = 1`, every `a - l b` and `b` onto (from `Epi (φ - l • q)`, `Epi q`).
* (M5) For `x` on the curve, the extension. **The restriction is not the kernel of
  `a - l b : E(x) ⊗ 𝒪 → Q(x) ⊗ 𝒪(1)`**: that kernel is `𝒪(-1)` (`LineGluing.kerGluingIso`), of
  rank one. The restriction has rank two; the map `fibreGluing → kerGluing a b` (from (M2),
  (M3)) is onto with kernel the image of `Tor₁(p^*Q, 𝒪_{x × ℙ¹})`. To construct
  `L`, `eL : 𝒪(1) ≅ L`, `i` and `p` of `finrank_sections_fibreGluing_of_exact` one needs the
  local form of `Q` at `x` (`Q_x ≅ 𝒪_{X,x} / (t)`, `t` a nonzerodivisor: `C` is a Cartier divisor
  and `Q = i_* B`), the computation `Tor₁ ≅ ℂ[l]` on each chart with its generator, and that
  the two generators differ by `T` on the overlap. Nothing of this is done.
* That `fibreGluing` is quasi-coherent (`LineGluing.IsLocalizing`) and that its modules are
  free of rank two.
* The statement `x ∈ C ↔ h⁰(F|_{x × ℙ¹}(-1)) ≠ 0` (used in H1) follows from the two theorems
  above once (M1)–(M5) are available; it is not stated here.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace AbelianPetri.Spectral.FibreLine

open PencilFamily PencilChart LaurentPolynomial Scheme.Modules Module

attribute [local instance] AlgebraicGeometry.modulesLinear

/-! ### Global sections on an affine scheme, as modules over the ring -/

/-- The module structure of Mathlib on the sections of a sheaf of modules on `Spec R`, for a
ring `R` given as a type (instance search does not see through `CommRingCat.of`). -/
noncomputable abbrev specModule (R : Type) [CommRing R] (M : (Spec (.of R)).Modules)
    (U : (Spec (.of R)).Opens) : Module R Γ(M, U) :=
  Scheme.Modules.instModuleCarrierCarrierObjOppositeOpensCarrierCarrierCommRingCatSpecAbPresheafOp
    (R := CommRingCat.of R) (M := M) (U := U)

noncomputable instance (M : aff1.Modules) : Module (Polynomial ℂ) Γ(M, ⊤) := specModule _ M ⊤
noncomputable instance (M : gm.Modules) : Module (LaurentPolynomial ℂ) Γ(M, ⊤) := specModule _ M ⊤

noncomputable instance (M : aff1.Modules) : Module ℂ Γ(M, ⊤) :=
  Module.compHom _ (algebraMap ℂ (Polynomial ℂ))
instance (M : aff1.Modules) : IsScalarTower ℂ (Polynomial ℂ) Γ(M, ⊤) :=
  IsScalarTower.of_compHom ℂ (Polynomial ℂ) Γ(M, ⊤)
noncomputable instance (M : gm.Modules) : Module ℂ Γ(M, ⊤) :=
  Module.compHom _ (algebraMap ℂ (LaurentPolynomial ℂ))
instance (M : gm.Modules) : IsScalarTower ℂ (LaurentPolynomial ℂ) Γ(M, ⊤) :=
  IsScalarTower.of_compHom ℂ (LaurentPolynomial ℂ) Γ(M, ⊤)

section Gamma

variable {R S : Type} [CommRing R] [CommRing S]

/-- Global sections of a morphism of modules on `Spec S`, as an `S`-linear map. -/
noncomputable def gammaMap {P P' : (Spec (.of S)).Modules} (f : P ⟶ P') :
    letI := specModule S P ⊤
    letI := specModule S P' ⊤
    Γ(P, ⊤) →ₗ[S] Γ(P', ⊤) :=
  letI := specModule S P ⊤
  letI := specModule S P' ⊤
  { toFun := f.app ⊤
    map_add' := map_add _
    map_smul' := fun r m => by
      refine ((congrArg _ (smul_Spec_def (R := .of S) r m)).trans (Hom.app_smul _ _ _)).trans ?_
      exact (smul_Spec_def (R := .of S) _ _).symm }

theorem pushforward_smul {X Y : Scheme.{0}} (f : X ⟶ Y) (P : X.Modules) (U : Y.Opens)
    (r : Γ(Y, U)) (y : Γ((Scheme.Modules.pushforward f).obj P, U)) :
    r • y = @HSMul.hSMul Γ(X, f ⁻¹ᵁ U) Γ(P, f ⁻¹ᵁ U) Γ(P, f ⁻¹ᵁ U) _ (f.app U r) y := rfl

theorem specMap_app_top (σ : R →+* S) (r : R) :
    (Spec.map (CommRingCat.ofHom σ)).app ⊤
        ((Spec (.of R)).presheaf.map (⊤ : (Spec (.of R)).Opens).leTop.op
          ((Scheme.ΓSpecIso (.of R)).inv r)) =
      (Spec (.of S)).presheaf.map (⊤ : (Spec (.of S)).Opens).leTop.op
        ((Scheme.ΓSpecIso (.of S)).inv (σ r)) := by
  have h := congrArg (fun k => k.hom r) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom σ))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h
  have e : ∀ (Z : Scheme.{0}) (z : Γ(Z, ⊤)),
      Z.presheaf.map (⊤ : Z.Opens).leTop.op z = z := fun Z z => by
    have : (⊤ : Z.Opens).leTop.op = 𝟙 _ := rfl
    rw [this, Z.presheaf.map_id]
    rfl
  rw [e, e]
  exact h.symm

/-- The unit of the pull-back/push-forward adjunction on global sections. -/
noncomputable def unitTop {X Y : Scheme.{0}} (f : X ⟶ Y) (N : Y.Modules) :
    Γ(N, ⊤) ⟶ Γ((Scheme.Modules.pullback f).obj N, ⊤) :=
  ((pullbackPushforwardAdjunction f).unit.app N).app ⊤

theorem unitTop_smul {X Y : Scheme.{0}} (f : X ⟶ Y) (N : Y.Modules) (ρ : Γ(Y, ⊤))
    (m : Γ(N, ⊤)) :
    unitTop f N (ρ • m) =
      @HSMul.hSMul Γ(X, ⊤) Γ((Scheme.Modules.pullback f).obj N, ⊤) _ _ (f.app ⊤ ρ)
        (unitTop f N m) :=
  (Hom.app_smul ((pullbackPushforwardAdjunction f).unit.app N) ρ m).trans
    (pushforward_smul f ((Scheme.Modules.pullback f).obj N) ⊤ ρ _)

/-- Pull-back of global sections along `Spec S → Spec R`, semilinear. -/
noncomputable def gammaPullback (σ : R →+* S) (N : (Spec (.of R)).Modules) :
    letI := specModule R N ⊤
    letI := specModule S ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom σ))).obj N) ⊤
    Γ(N, ⊤) →ₛₗ[σ] Γ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom σ))).obj N, ⊤) :=
  letI := specModule R N ⊤
  letI := specModule S ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom σ))).obj N) ⊤
  { toFun := unitTop (Spec.map (CommRingCat.ofHom σ)) N
    map_add' := map_add _
    map_smul' := fun r m => by
      refine ((congrArg _ (smul_Spec_def (R := .of R) r m)).trans (unitTop_smul _ _ _ _)).trans ?_
      refine Eq.trans ?_ (smul_Spec_def (R := .of S) _ _).symm
      exact congrArg (fun z => z • _) (specMap_app_top σ r) }

end Gamma


/-! ### The line through a point -/

section Line

variable {X : Over (Spec (.of ℂ))} (x : Spec (.of ℂ) ⟶ X.left) (hx : x ≫ X.hom = 𝟙 _)

/-- The line `{x} × 𝔸¹ → X × 𝔸¹` through a `ℂ`-point `x` of `X`. -/
noncomputable def lineAt : aff1 ⟶ fam X :=
  pullback.lift (aff1Str ≫ x) (𝟙 aff1) (by rw [Category.assoc, hx, Category.comp_id,
    Category.id_comp])

@[reassoc (attr := simp)]
theorem lineAt_famX : lineAt x hx ≫ famX X = aff1Str ≫ x := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem lineAt_famA : lineAt x hx ≫ famA X = 𝟙 aff1 := pullback.lift_snd _ _ _

/-- The punctured line `{x} × 𝔾_m → X × 𝔾_m`. -/
noncomputable def lineGmAt : gm ⟶ famGm X :=
  pullback.lift (gmStr ≫ x) (𝟙 gm) (by rw [Category.assoc, hx, Category.comp_id,
    Category.id_comp])

@[reassoc (attr := simp)]
theorem lineGmAt_famGmX : lineGmAt x hx ≫ famGmX X = gmStr ≫ x := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem lineGmAt_famGmA : lineGmAt x hx ≫ famGmA X = 𝟙 gm := pullback.lift_snd _ _ _

theorem lineGmAt_chart (a : LaurentPolynomial ℂ) :
    lineGmAt x hx ≫ chart X a = gmTo a ≫ lineAt x hx := by
  apply pullback.hom_ext
  · rw [Category.assoc, chart_famX, lineGmAt_famGmX, Category.assoc, lineAt_famX,
      ← Category.assoc (gmTo a), gmTo_aff1Str]
  · rw [Category.assoc, chart_famA, lineGmAt_famGmA_assoc, Category.assoc, lineAt_famA,
      Category.comp_id]


theorem lineGmAt_chartZero :
    lineGmAt x hx ≫ chart X (T 1) =
      Spec.map (CommRingCat.ofHom (chartZero ℂ)) ≫ lineAt x hx := by
  rw [lineGmAt_chart, gmTo_T_one]

theorem lineGmAt_chartInf :
    lineGmAt x hx ≫ chart X (T (-1)) =
      Spec.map (CommRingCat.ofHom (chartInf ℂ)) ≫ lineAt x hx := by
  rw [lineGmAt_chart, gmTo_T_neg_one]

end Line

/-! ### The restriction of the family of kernels to `{x} × ℙ¹` -/

section Restriction

/-- Two pull-backs along the two sides of a commutative square. -/
noncomputable def squareIso {W A B Y : Scheme.{0}} {j : W ⟶ A} {c : A ⟶ Y} {g : W ⟶ B}
    {l : B ⟶ Y} (h : j ≫ c = g ≫ l) (K : Y.Modules) :
    (Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback l).obj K) ≅
      (Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback c).obj K) :=
  (Scheme.Modules.pullbackComp g l).app K ≪≫ (Scheme.Modules.pullbackCongr h.symm).app K ≪≫
    ((Scheme.Modules.pullbackComp j c).app K).symm

variable {X : Over (Spec (.of ℂ))} [LocallyOfFiniteType X.hom] {E Q : X.left.Modules}
  [E.IsQuasicoherent] [Q.IsQuasicoherent]
  (φ q : E ⟶ Q) (x : Spec (.of ℂ) ⟶ X.left) (hx : x ≫ X.hom = 𝟙 _)

/-- The family of kernels on the chart `l`, restricted to `{x} × 𝔸¹`. -/
noncomputable abbrev lineKerZero : aff1.Modules :=
  (Scheme.Modules.pullback (lineAt x hx)).obj (kernel (pencilFamily φ q))

/-- The family of kernels on the chart `l' = 1/l`, restricted to `{x} × 𝔸¹`. -/
noncomputable abbrev lineKerInf : aff1.Modules :=
  (Scheme.Modules.pullback (lineAt x hx)).obj (kernel (pencilFamilyInfty φ q))

/-- The restriction of `glueIso` to `{x} × 𝔾_m`. -/
noncomputable def lineGlue (hQ : Q.IsFiniteType) (h : ∀ l : ℂ, Epi (φ - l • q))
    (h' : ∀ l : ℂ, Epi (q - l • φ)) :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (chartInf ℂ)))).obj
        (lineKerInf φ q x hx) ≅
      (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (chartZero ℂ)))).obj
        (lineKerZero φ q x hx) :=
  squareIso (lineGmAt_chartInf x hx) _ ≪≫
    (Scheme.Modules.pullback (lineGmAt x hx)).mapIso (glueIso hQ φ q h h').symm ≪≫
      (squareIso (lineGmAt_chartZero x hx) _).symm

/-- **The restriction of the family of kernels to `{x} × ℙ¹`**, as a sheaf on the line by
charts: the global sections of the two restrictions to `{x} × 𝔸¹`, those of the first one over
`{x} × 𝔾_m`, the pull-back of sections along `l ↦ T`, and the pull-back along `l' ↦ T⁻¹`
followed by the restriction of `glueIso`. -/
noncomputable def fibreGluing (hQ : Q.IsFiniteType) (h : ∀ l : ℂ, Epi (φ - l • q))
    (h' : ∀ l : ℂ, Epi (q - l • φ)) :
    LineGluing ℂ Γ(lineKerZero φ q x hx, ⊤) Γ(lineKerInf φ q x hx, ⊤)
      Γ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (chartZero ℂ)))).obj
        (lineKerZero φ q x hx), ⊤) where
  res₀ := gammaPullback (chartZero ℂ) (lineKerZero φ q x hx)
  res₁ := (gammaMap (lineGlue φ q x hx hQ h h').hom).comp
    (gammaPullback (chartInf ℂ) (lineKerInf φ q x hx))


omit [E.IsQuasicoherent] [Q.IsQuasicoherent] in
/-- The pull-back of `p^*M` to the line `{x} × 𝔸¹` is the pull-back of the fibre `x^*M` from
the point. -/
noncomputable def linePullbackIso (M : X.left.Modules) :
    (Scheme.Modules.pullback (lineAt x hx)).obj ((Scheme.Modules.pullback (famX X)).obj M) ≅
      (Scheme.Modules.pullback aff1Str).obj ((Scheme.Modules.pullback x).obj M) :=
  (Scheme.Modules.pullbackComp (lineAt x hx) (famX X)).app M ≪≫
    (Scheme.Modules.pullbackCongr (lineAt_famX x hx)).app M ≪≫
      ((Scheme.Modules.pullbackComp aff1Str x).app M).symm

omit [E.IsQuasicoherent] [Q.IsQuasicoherent] in
/-- **Off the support of `Q`, the restricted kernel maps onto the restricted `p^*E`**: if the
fibre `x^*Q` is zero, the restriction to `{x} × 𝔸¹` of the inclusion `ker Ψ → p^*E` is an
epimorphism (pull-back is right exact). That it is also a monomorphism is not proved. -/
theorem epi_pullback_lineAt_ι (hQ : Q.IsFiniteType) (h : ∀ l : ℂ, Epi (φ - l • q))
    (hz : IsZero ((Scheme.Modules.pullback x).obj Q)) :
    Epi ((Scheme.Modules.pullback (lineAt x hx)).map (kernel.ι (pencilFamily φ q))) := by
  have hS := shortExact_pencilFamily hQ φ q h
  have hex := hS.exact.map_of_epi_of_preservesCokernel
    (Scheme.Modules.pullback (lineAt x hx)) hS.epi_g inferInstance
  have hzero : IsZero ((Scheme.Modules.pullback (lineAt x hx)).obj
      ((Scheme.Modules.pullback (famX X)).obj Q)) :=
    IsZero.of_iso ((Scheme.Modules.pullback aff1Str).map_isZero hz) (linePullbackIso x hx Q)
  exact hex.epi_f (hzero.eq_of_tgt _ _)

/-- **C2 off the curve, given the trivialisation.** If the restriction of the family of kernels
to `{x} × ℙ¹` is isomorphic to the constant sheaf on a plane `V` (for `V = E(x)` this is what
C2 asserts when `Q(x) = 0`; the isomorphism is *not* constructed here), then
`h⁰(F|_{x × ℙ¹}(-1)) = 0`. -/
theorem finrank_sections_fibreGluing_of_iso_const (hQ : Q.IsFiniteType)
    (h : ∀ l : ℂ, Epi (φ - l • q)) (h' : ∀ l : ℂ, Epi (q - l • φ)) {V : Type*}
    [AddCommGroup V] [Module ℂ V] (hV : finrank ℂ V = 2)
    (e : LineGluing.Iso (LineGluing.const ℂ V) (fibreGluing φ q x hx hQ h h')) :
    finrank ℂ ((fibreGluing φ q x hx hQ h h').twist (-1)).sections = 0 := by
  rw [LineGluing.finrank_sections_twist_of_iso_const e hV]
  rfl

/-- **C2 on the curve, given the extension.** If the restriction `G` of the family of kernels
to `{x} × ℙ¹` sits in `0 → L → G → K` (exact on the charts, `L → G` injective on the three
modules) with `L ≅ 𝒪(1)` and `K` the kernel of `a - l b : V ⊗ 𝒪 → W ⊗ 𝒪(1)` for two independent
functionals on a plane (for `V = E(x)`, `W = Q(x)`, `a = φ(x)`, `b = q(x)` and `L` the `Tor₁`
term this is what C2 asserts when `Q(x) ≠ 0`; the extension is *not* constructed here), then
`h⁰(F|_{x × ℙ¹}(-1)) = 1`. -/
theorem finrank_sections_fibreGluing_of_exact (hQ : Q.IsFiniteType)
    (h : ∀ l : ℂ, Epi (φ - l • q)) (h' : ∀ l : ℂ, Epi (q - l • φ)) {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (hV : finrank ℂ V = 2)
    (hW : finrank ℂ W = 1) {a b : V →ₗ[ℂ] W} (ha : ∀ l : ℂ, Function.Surjective (a - l • b))
    (hb : Function.Surjective b) {N₀ N₁ N₀₁ : Type*} [AddCommGroup N₀]
    [Module (Polynomial ℂ) N₀] [AddCommGroup N₁] [Module (Polynomial ℂ) N₁] [AddCommGroup N₀₁]
    [Module (LaurentPolynomial ℂ) N₀₁] [Module ℂ N₀] [IsScalarTower ℂ (Polynomial ℂ) N₀]
    [Module ℂ N₁] [IsScalarTower ℂ (Polynomial ℂ) N₁] [Module ℂ N₀₁]
    [IsScalarTower ℂ (LaurentPolynomial ℂ) N₀₁] {L : LineGluing ℂ N₀ N₁ N₀₁}
    (eL : LineGluing.Iso (LineGluing.O ℂ 1) L)
    (i : LineGluing.Hom L (fibreGluing φ q x hx hQ h h'))
    (p : LineGluing.Hom (fibreGluing φ q x hx hQ h h') (LineGluing.kerGluing a b))
    (hi₀ : Function.Injective i.f₀) (hi₁ : Function.Injective i.f₁)
    (hi₀₁ : Function.Injective i.f₀₁) (h₀ : Function.Exact i.f₀ p.f₀)
    (h₁ : Function.Exact i.f₁ p.f₁) :
    finrank ℂ ((fibreGluing φ q x hx hQ h h').twist (-1)).sections = 1 := by
  rw [LineGluing.finrank_sections_twist_of_exact eL i p hi₀ hi₁ hi₀₁ h₀ h₁ hV hW ha hb
    (by decide)]
  rfl

end Restriction

end AbelianPetri.Spectral.FibreLine
