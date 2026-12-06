/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.ReconstructM5Square
import AbelianPetri.Spectral.SpectralTypesAssembly

/-!
# M5: the plan — the named inputs of `M5At`

`SpectralTypesAssembly.M5At X L n x` (the hypothesis of `splitThinPoint_of_m5At`, of the same
shape as `HM5` of `ReconstructM5.locusRelation_of_type`) is derived, by Lean, from the following
inputs, each a precise statement (the derivation is `ReconstructM5Norm.m5At_of_inputs_zero`):

* **(1)** `Y₀² = f`, `Y₁² = f₁` for the translate, the twist and the fold: PROVED
  (`ReconstructM5Square`).
* **(2a)** `TranslateInvertible X`: invertibility of both eigen-quotients passes to
  `translateConfig a C`.
* **(2b)** `TwistInvertible X`: it passes to `twistConfig C c` when the matrix has rank one at
  every `ℂ`-point of both charts (`RankOneOn`).
* **(3a)** `TranslateFibre X`: the fibre over `τ` of the eigen-quotient of `t_a^* (G, Y)` is
  `t_a^*` of the fibre of `(G, Y)` (base change of `eigenQuot`).
* **(3b)** `PicZeroTranslate X`: `t_a^* P ≅ P` for `[P] ∈ Pic⁰(X)` (the Pic⁰ bridge).
* **(3c)** `TwistFibre X`: the fibrewise twist calculus — under `RankOneOn` on both charts the
  fibres of the eigen-quotients of `twistConfig C c` and of `C` agree over every `ℂ`-point:
  over `τ = (l, y)` the fibre of the twist is `coker (N(l) - y) ⊗ (fibre of C)` and
  `coker (N(l) - y) ≅ ℂ` (the global calculus `ℒ ⊗ P_N` is NOT needed for `hfib`).
* **(3d)** `LineMatrixRankOne`: a line matrix (`FibreMatrix.IsLineMatrix f d N`) has rank one at
  every `ℂ`-point of the chart `l` (as `mat d (coeffs d N)`) and of the chart `l'` (as
  `matInf d (coeffs d N)`, with `f.reflect (2 d)`).
* **(4)+(5)** `Config.Normalisation C C' f f₁`: the normalisations `ν₀`, `ν₁` along
  `{0} × Spec B_i`, a quadratic cover `p` of `X × 𝔾_m`, the overlap isomorphism `k` and `hcompat`
  — exactly the remaining hypotheses of `nonempty_configIso_of_charts`. It is built in
  `ReconstructM5Norm` from the weaker `Config.ZeroNormalisation` and the fibre hypotheses.

The fibres of both pencils are in `Pic⁰` (`EigenFibreClass.exists_picZero_fibre_chartQuot`,
`_infty`), their charts are invertible (`EigenQuotient.chartQuot_lmE`), the untranslated fibres
agree (`M5At`'s own hypotheses `hfib₀`, `hfib₁`), and the chain
`t_a^* P' ~ P' ~ P ~ t_{a₀}^* P ~ (t_{a₀}^* P)^{-N₀} = refConfig ~ (refConfig)^{N_a}` of
fibrewise isomorphisms (`Config.FibresIso`, an equivalence relation) gives `hfib`.

## Proved here

* `Config.ChartsInvertible`, `fibreQuot`, `Config.FibresIso` (`refl`, `symm`, `trans`),
  `Config.FibresPicZero`, `RankOneOn`, `Config.Normalisation`, and the statements
  `TranslateInvertible`, `TwistInvertible`, `TranslateFibre`, `PicZeroTranslate`,
  `TwistFibre`, `LineMatrixRankOne`.
* `Config.Normalisation.nonempty_iso`: `nonempty_configIso_of_charts` repackaged.
* `isLineMatrix_neg`: `-N` is a line matrix with `N`.
* `fibresIso_translate`: (3a) + (3b) + fibres in `Pic⁰` give `t_a^* C ~ C`.

## Not proved here

The statements (2a), (2b), (3a)–(3d) and `Config.Normalisation` are only defined here. Proved
elsewhere: (2a), (3a), (3b) in `ReconstructM5Translate`, (2b) in `ReconstructM5TwistInv`, (3c) in
`ReconstructM5TwistFibre`, (3d) in `ReconstructM5LineMatrix`; (4)+(5) from
`Config.ZeroNormalisation` in `ReconstructM5Norm`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open Stacks.RegularSequence (globalSmulCenter)
open scoped CategoryTheory.MonObj

noncomputable section

namespace AbelianPetri.Spectral.Reconstruct

open SpecLocus PencilFamily PencilChart PencilEnd LaurentPolynomial EigenQuotient
open PencilEndRestrict ProductSigma DoubleCover FibreMatrix
open Stacks.AlgebraicGeometry.ReflexiveModules KLVanish DegDiv ExceptionalCurveContraction
open PencilIncidenceFibres SpectralLine EigenFibreClass Normalise NormaliseOverlapLM Stacks.Zeta
open FibreLine

attribute [local instance] specInst polyInst polyTower laurentInst laurentTower
attribute [local instance] AlgebraicGeometry.modulesLinear famLinear famGmLinear

/-! ### The inputs, as definitions -/

section Defs

open Stacks.AlgebraicGeometry.ReflexiveModules KLVanish DegDiv ExceptionalCurveContraction

variable {X : Over (Spec (.of ℂ))}

/-- **(2)** Both eigen-quotients of a configuration are invertible. -/
def Config.ChartsInvertible (C : Config X) (f f₁ : Polynomial ℂ) : Prop :=
  Stacks.SheafOfModules.IsInvertible (X ⊗ chartBase f).left.presheaf
      (X ⊗ chartBase f).left.ringCatIsSheaf (chartQuot X f C.G₀ C.Y₀) ∧
    Stacks.SheafOfModules.IsInvertible (X ⊗ chartBase f₁).left.presheaf
      (X ⊗ chartBase f₁).left.ringCatIsSheaf (chartQuot X f₁ C.G₁ C.Y₁)

/-- The fibre over a `ℂ`-point `τ` of the chart of the eigen-quotient of a pair, along the
morphism `x ↦ (x, τ)` of the seesaw. -/
abbrev fibreQuot (f : Polynomial ℂ) (G : (fam X).Modules) (Y : G ⟶ G)
    (τ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ chartBase f) : X.left.Modules :=
  (Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj (chartQuot X f G Y)

/-- **(3)** The eigen-quotients of two configurations are isomorphic on every `X × {τ}`, on
both charts (the `hfib₀`, `hfib₁` of `nonempty_configIso_of_charts`). -/
def Config.FibresIso (C C' : Config X) (f f₁ : Polynomial ℂ) : Prop :=
  (∀ τ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ chartBase f,
      Nonempty (fibreQuot f C.G₀ C.Y₀ τ ≅ fibreQuot f C'.G₀ C'.Y₀ τ)) ∧
    ∀ τ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ chartBase f₁,
      Nonempty (fibreQuot f₁ C.G₁ C.Y₁ τ ≅ fibreQuot f₁ C'.G₁ C'.Y₁ τ)

theorem Config.FibresIso.refl (C : Config X) (f f₁ : Polynomial ℂ) :
    Config.FibresIso C C f f₁ :=
  ⟨fun _ => ⟨Iso.refl _⟩, fun _ => ⟨Iso.refl _⟩⟩

theorem Config.FibresIso.symm {C C' : Config X} {f f₁ : Polynomial ℂ}
    (h : Config.FibresIso C C' f f₁) : Config.FibresIso C' C f f₁ :=
  ⟨fun τ => ⟨(h.1 τ).some.symm⟩, fun τ => ⟨(h.2 τ).some.symm⟩⟩

theorem Config.FibresIso.trans {C C' C'' : Config X} {f f₁ : Polynomial ℂ}
    (h : Config.FibresIso C C' f f₁) (h' : Config.FibresIso C' C'' f f₁) :
    Config.FibresIso C C'' f f₁ :=
  ⟨fun τ => ⟨(h.1 τ).some ≪≫ (h'.1 τ).some⟩, fun τ => ⟨(h.2 τ).some ≪≫ (h'.2 τ).some⟩⟩

/-- The fibres of both eigen-quotients over every `ℂ`-point are invertible of class in
`Pic⁰(X)` (`EigenFibreClass.exists_picZero_fibre_chartQuot` for a pencil). -/
def Config.FibresPicZero [GrpObj X] [IsAbelianVariety ℂ X] (C : Config X)
    (f f₁ : Polynomial ℂ) : Prop :=
  (∀ τ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ chartBase f, ∃ (P : X.left.Modules)
      (_ : Stacks.Ample.IsInvertibleModule X.left P), cls P ∈ Faltings.picZero ℂ X ∧
        Nonempty (fibreQuot f C.G₀ C.Y₀ τ ≅ P)) ∧
    ∀ τ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ chartBase f₁, ∃ (P : X.left.Modules)
      (_ : Stacks.Ample.IsInvertibleModule X.left P), cls P ∈ Faltings.picZero ℂ X ∧
        Nonempty (fibreQuot f₁ C.G₁ C.Y₁ τ ≅ P)

/-- A polynomial matrix has rank exactly one at every `ℂ`-point `τ = (l, y)` of the chart
`y² = f`: `N(l) - y` is nonzero with determinant zero. -/
def RankOneOn (f : Polynomial ℂ) (N : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) : Prop :=
  ∀ τ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ chartBase f,
    N.map (Polynomial.eval (ptL τ)) ≠ ptY τ • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      (N.map (Polynomial.eval (ptL τ)) - ptY τ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0

/-- **(4) + (5)** The data that glue the two chart isomorphisms of
`existsUnique_pairIso_chart`: the normalisations `ν₀`, `ν₁` along `{0} × Spec B_i`, a quadratic
cover `p` of `X × 𝔾_m` by `X × S`, the overlap isomorphism `k`, and the compatibility of the
normalised chart isomorphisms along `{o} × S` (the remaining hypotheses of
`nonempty_configIso_of_charts`). -/
structure Config.Normalisation [GrpObj X] (C C' : Config X) (f f₁ : Polynomial ℂ) where
  /-- The orders agree. -/
  hm : C.m = C'.m
  /-- The normalisation on the chart `l`. -/
  ν₀ : (Scheme.Modules.pullback (zeroSec (X := X) f)).obj (chartQuot X f C.G₀ C.Y₀) ≅
    (Scheme.Modules.pullback (zeroSec (X := X) f)).obj (chartQuot X f C'.G₀ C'.Y₀)
  /-- The normalisation on the chart `l'`. -/
  ν₁ : (Scheme.Modules.pullback (zeroSec (X := X) f₁)).obj (chartQuot X f₁ C.G₁ C.Y₁) ≅
    (Scheme.Modules.pullback (zeroSec (X := X) f₁)).obj (chartQuot X f₁ C'.G₁ C'.Y₁)
  /-- The base of the quadratic cover of the overlap. -/
  S : Over (Spec (.of ℂ))
  /-- The point of `X` along which the overlap maps are compared. -/
  o : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X
  /-- The quadratic cover of `X × 𝔾_m`. -/
  p : (X ⊗ S).left ⟶ famGm X
  isAffineHom : IsAffineHom p
  /-- The square root. -/
  y : Γ((X ⊗ S).left, ⊤)
  hq : IsQuadraticCover p y
  /-- Its square. -/
  a : Γ(famGm X, ⊤)
  hy : y * y = p.appTop.hom a
  qc : ((Scheme.Modules.pullback (chart X (T (-1)))).obj C'.G₁).IsQuasicoherent
  hYo : ovY C' ≫ ovY C' = (globalSmulCenter (famGm X) a).app _
  inv : Stacks.Ample.IsInvertibleModule (X ⊗ S).left
    (eigenQuot p y ((Scheme.Modules.pullback (chart X (T 1))).obj C.G₀)
      ((Scheme.Modules.pullback (chart X (T 1))).map C.Y₀))
  /-- The overlap isomorphism. -/
  k : eigenQuot p y ((Scheme.Modules.pullback (chart X (T 1))).obj C.G₀)
      ((Scheme.Modules.pullback (chart X (T 1))).map C.Y₀) ≅
    eigenQuot p y ((Scheme.Modules.pullback (chart X (T (-1)))).obj C'.G₁) (ovY C')
  hcompat : ∀ (e₀ : C.G₀ ≅ C'.G₀) (h₀ : C.Y₀ ≫ e₀.hom = e₀.hom ≫ C'.Y₀)
    (e₁ : C.G₁ ≅ C'.G₁) (h₁ : C.Y₁ ≫ e₁.hom = e₁.hom ≫ C'.Y₁),
    (Scheme.Modules.pullback (zeroSec (X := X) f)).map
        (map (toFam₀ X) (chartY X f) e₀.hom h₀) = ν₀.hom →
    (Scheme.Modules.pullback (zeroSec (X := X) f₁)).map
        (map (toFam₀ X) (chartY X f₁) e₁.hom h₁) = ν₁.hom →
    (Scheme.Modules.pullback (lift (toUnit S ≫ o) (𝟙 S)).left).map
        (map p y _ (glue_e₁_comm hm e₁ h₁)) =
      (Scheme.Modules.pullback (lift (toUnit S ≫ o) (𝟙 S)).left).map
        (map p y _ (e₀_glue_comm e₀ h₀))

variable (X)

/-- **(2a)** Invertibility of the eigen-quotients passes to the translate. -/
def TranslateInvertible [GrpObj X] : Prop :=
  ∀ (C : Config X) (a : unitOver ⟶ X) (f f₁ : Polynomial ℂ),
    Config.ChartsInvertible C f f₁ → Config.ChartsInvertible (translateConfig a C) f f₁

/-- **(2b)** Invertibility of the eigen-quotients passes to the twist by a matrix of rank one
at every `ℂ`-point of both charts. -/
def TwistInvertible : Prop :=
  ∀ (C : Config X) (c : Fin (dim C.m) → ℂ) (f f₁ : Polynomial ℂ), f ≠ 0 → f₁ ≠ 0 →
    C.Y₀ ≫ C.Y₀ = (globalSmulCenter (fam X) (polyFn X f)).app C.G₀ →
    C.Y₁ ≫ C.Y₁ = (globalSmulCenter (fam X) (polyFn X f₁)).app C.G₁ →
    RankOneOn f (mat C.m c) → RankOneOn f₁ (matInf C.m c) →
    Config.ChartsInvertible C f f₁ → Config.ChartsInvertible (twistConfig C c) f f₁

/-- **(3a)** The fibre of the eigen-quotient of `t_a^* (G, Y)` over `τ` is `t_a^*` of the fibre
of `(G, Y)`. -/
def TranslateFibre [GrpObj X] : Prop :=
  ∀ (a : unitOver ⟶ X) (f : Polynomial ℂ) (G : (fam X).Modules) (Y : G ⟶ G)
    (τ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ chartBase f),
    Nonempty (fibreQuot f ((Scheme.Modules.pullback (transPost a).ψ).obj G)
        ((Scheme.Modules.pullback (transPost a).ψ).map Y) τ ≅
      (Scheme.Modules.pullback (translate X a).left).obj (fibreQuot f G Y τ))

/-- **(3b)** The Pic⁰ bridge: `t_a^* P ≅ P` for `[P] ∈ Pic⁰(X)`. -/
def PicZeroTranslate [GrpObj X] [IsAbelianVariety ℂ X] : Prop :=
  ∀ (a : unitOver ⟶ X) (P : X.left.Modules) (_ : Stacks.Ample.IsInvertibleModule X.left P),
    cls P ∈ Faltings.picZero ℂ X →
      Nonempty ((Scheme.Modules.pullback (translate X a).left).obj P ≅ P)

/-- **(3c)** The fibrewise twist calculus: for a matrix of rank one at every `ℂ`-point of both
charts, the fibres of the eigen-quotients of the twist and of the configuration agree. -/
def TwistFibre : Prop :=
  ∀ (C : Config X) (c : Fin (dim C.m) → ℂ) (f f₁ : Polynomial ℂ),
    RankOneOn f (mat C.m c) → RankOneOn f₁ (matInf C.m c) →
      Config.FibresIso (twistConfig C c) C f f₁

/-- **(3d)** A line matrix has rank one on both charts. -/
def LineMatrixRankOne : Prop :=
  ∀ (f : Polynomial ℂ) (d : ℕ) (N : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)), IsLineMatrix f d N →
    RankOneOn f (mat d (coeffs d N)) ∧ RankOneOn (f.reflect (2 * d)) (matInf d (coeffs d N))

end Defs

/-! ### The reduction -/

section Reduction

open Stacks.AlgebraicGeometry.ReflexiveModules KLVanish DegDiv ExceptionalCurveContraction

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]

/-- `nonempty_configIso_of_charts`, with its inputs (2)–(5) packaged. -/
theorem Config.Normalisation.nonempty_iso {C C' : Config X}
    {f f₁ : Polynomial ℂ} (hf : f ≠ 0) (hf₁ : f₁ ≠ 0)
    (hY : C.Y₀ ≫ C.Y₀ = (globalSmulCenter (fam X) (polyFn X f)).app C.G₀)
    (hY' : C'.Y₀ ≫ C'.Y₀ = (globalSmulCenter (fam X) (polyFn X f)).app C'.G₀)
    (hY₁ : C.Y₁ ≫ C.Y₁ = (globalSmulCenter (fam X) (polyFn X f₁)).app C.G₁)
    (hY₁' : C'.Y₁ ≫ C'.Y₁ = (globalSmulCenter (fam X) (polyFn X f₁)).app C'.G₁)
    (hinv : Config.ChartsInvertible C f f₁) (hinv' : Config.ChartsInvertible C' f f₁)
    (hfib : Config.FibresIso C C' f f₁) (ν : Config.Normalisation C C' f f₁) :
    Nonempty (Config.Iso C C') :=
  have := ν.isAffineHom
  have := ν.qc
  have := ν.inv
  nonempty_configIso_of_charts C C' ν.hm f f₁ hf hf₁ hY hY' hY₁ hY₁' hinv.1 hinv'.1 hinv.2
    hinv'.2 hfib.1 hfib.2 ν.ν₀ ν.ν₁ ν.o ν.p ν.y ν.hq ν.a ν.hy ν.hYo ν.k ν.hcompat

/-- `-N` is a line matrix with `N`. -/
theorem isLineMatrix_neg {f : Polynomial ℂ} {d : ℕ} {N : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)}
    (h : IsLineMatrix f d N) : IsLineMatrix f d (-N) := by
  obtain ⟨hs, hsq, hdeg, htr, hd, hev, hco⟩ := h
  refine ⟨hs, by rw [neg_mul_neg, hsq], fun i j => ?_, by rw [Matrix.trace_neg, htr, neg_zero],
    hd, fun l => ?_, ?_⟩
  · rw [Matrix.neg_apply, Polynomial.natDegree_neg]
    exact hdeg i j
  · intro h0
    refine hev l ?_
    ext i j
    have := congrFun (congrFun h0 i) j
    simpa only [Matrix.map_apply, Matrix.neg_apply, Polynomial.eval_neg, Matrix.zero_apply,
      neg_eq_zero] using this
  · intro h0
    refine hco ?_
    ext i j
    have := congrFun (congrFun h0 i) j
    simpa only [Matrix.map_apply, Matrix.neg_apply, Polynomial.coeff_neg, Matrix.zero_apply,
      neg_eq_zero] using this

/-- **(3a) + (3b)**: a configuration whose fibres are in `Pic⁰` has the fibres of its
translates. -/
theorem fibresIso_translate (hTF : TranslateFibre X) (hPZ : PicZeroTranslate X) (C : Config X)
    (f f₁ : Polynomial ℂ) (hC : Config.FibresPicZero C f f₁) (a : unitOver ⟶ X) :
    Config.FibresIso (translateConfig a C) C f f₁ := by
  refine ⟨fun τ => ?_, fun τ => ?_⟩
  · obtain ⟨P, hP, hc, ⟨e⟩⟩ := hC.1 τ
    obtain ⟨e₁⟩ := hTF a f C.G₀ C.Y₀ τ
    obtain ⟨e₂⟩ := hPZ a P hP hc
    exact ⟨e₁ ≪≫ (Scheme.Modules.pullback (translate X a).left).mapIso e ≪≫ e₂ ≪≫ e.symm⟩
  · obtain ⟨P, hP, hc, ⟨e⟩⟩ := hC.2 τ
    obtain ⟨e₁⟩ := hTF a f₁ C.G₁ C.Y₁ τ
    obtain ⟨e₂⟩ := hPZ a P hP hc
    exact ⟨e₁ ≪≫ (Scheme.Modules.pullback (translate X a).left).mapIso e ≪≫ e₂ ≪≫ e.symm⟩

end Reduction

end AbelianPetri.Spectral.Reconstruct
