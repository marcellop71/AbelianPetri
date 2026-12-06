/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.ReconstructM5Square
import AbelianPetri.Spectral.SpectralTypesAssembly

/-!
# M5: the plan, checked — `M5At` from named sub-lemmas

`SpectralTypesAssembly.M5At X L n x` (the hypothesis of `splitThinPoint_of_m5At`, of the same
shape as `HM5` of `ReconstructM5.locusRelation_of_type`) is derived here, by Lean, from the
following inputs, each a precise statement:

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
* **(4)+(5)** `Config.Normalisation C C' f f₁` (at `x`: `M5NormalisationAt X L n x`): the
  normalisations `ν₀`, `ν₁` along
  `{0} × Spec B_i`, a quadratic cover `p` of `X × 𝔾_m`, the overlap isomorphism `k` and `hcompat`
  — exactly the remaining hypotheses of `nonempty_configIso_of_charts`.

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
* `nonempty_configIso_translate_twist`: **M5 at the level of configurations**, from (2)–(5).
* `M5NormalisationAt X L n x`: (4) + (5) for every M5 pair at `x`.
* `m5At_of_inputs`: `M5At X L n x` from (2a), (2b), (3a)–(3d) and `M5NormalisationAt X L n x`.

## Not proved here

The statements (2a), (2b), (3a)–(3d) and `Config.Normalisation` are hypotheses here. Proved
elsewhere: (2a), (3a), (3b) in `ReconstructM5Translate`, (3c) in `ReconstructM5TwistFibre`, (3d)
in `ReconstructM5LineMatrix`; `ReconstructM5Inputs` combines them. Open: (2b) and (4)+(5).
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

/-- **M5 at the level of configurations**, from the inputs (2)–(5). `P'` (the pencil) and `P`
(the reference) have the same order, `Y₀² = f`, `Y₁² = f₁ = f.reflect (2 m)`, invertible
eigen-quotients with fibres in `Pic⁰`, isomorphic on every `X × {τ}`; `N_a`, `N₀` are line
matrices. Then `t_a^* P' ≅ (refConfig P a₀ N₀)^{N_a}` as soon as the normalisation data (4)+(5)
exist. -/
theorem nonempty_configIso_translate_twist (hTI : TranslateInvertible X)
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
    (ν : Config.Normalisation (translateConfig a P')
      (twistConfig (refConfig P a₀ N₀) (coeffs P.m Na)) f f₁) :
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
  refine ν.nonempty_iso hf hf₁0 ?_ ?_ ?_ ?_ (hTI P' a f f₁ hP'inv)
    (hTwI (refConfig P a₀ N₀) (coeffs P.m Na) f f₁ hf hf₁0
      (by rw [hR₀, smul_id_eq_globalSmulCenter]) (by rw [hR₁, smul_id_eq_globalSmulCenter])
      hra₀ hra₁ hRinv) ?_
  · rw [translateConfig_Y₀_sq a P' f hP'₀, smul_id_eq_globalSmulCenter]
  · rw [twistConfig_Y₀_sq (refConfig P a₀ N₀) (coeffs P.m Na) f hR₀, smul_id_eq_globalSmulCenter]
  · rw [translateConfig_Y₁_sq a P' f₁ hP'₁, smul_id_eq_globalSmulCenter]
  · rw [twistConfig_Y₁_sq (refConfig P a₀ N₀) (coeffs P.m Na) f₁ hR₁, smul_id_eq_globalSmulCenter]
  · exact ((fibresIso_translate hTF hPZ P' f f₁ hP'pic a).trans hfib).trans
      (((fibresIso_translate hTF hPZ P f f₁ hPpic a₀).symm.trans hfibR.symm).trans hfibC'.symm)


end Reduction

/-! ### The target: `SpectralTypesAssembly.M5At` from the inputs -/

section Target

open Stacks.AlgebraicGeometry.ReflexiveModules KLVanish DegDiv ExceptionalCurveContraction
open SpectralTypesAssembly

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L] {n : ℕ}

variable (X L n) in
/-- **(4) + (5) at `x`**: the normalisation data `Config.Normalisation` for every M5 pair of
`SpectralTypesAssembly.M5At X L n x` (same quantifiers as `M5At`, then those of `HM5Pair`
without its fibre hypotheses). -/
def M5NormalisationAt (x : X.left) : Prop :=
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
    (hb : Count.NormalForms P.hQ P.φ P.q P.hepi P.hepi' b₀' f b₁' f₁ i.1)
    (a : unitOver ⟶ X) (U : X.left.Opens) (hxU : Set.range a.left.base ⊆ U)
    (hU : IsZero ((Scheme.Modules.pullback U.ι).obj (pushedLineBundle L P.t (P.K - P.D))))
    (b : Module.Basis (Fin 2) ℂ (fibreAt a.left (lmE _ P.s))),
    Nonempty (Config.Normalisation
      (translateConfig a (Config.ofPencil P.φ P.q P.hQ P.hepi P.hepi'
        (endLin (R := Polynomial ℂ) _ (b₀' 1)) (endLin (R := Polynomial ℂ) _ (b₁' 1)) i.1
        hb.2.2.2.2.2.2.2 hft'))
      (twistConfig (refConfig (Config.ofPencil P₀.φ P₀.q P₀.hQ P₀.hepi P₀.hepi'
          (endLin (R := Polynomial ℂ) _ (c₀ 1)) (endLin (R := Polynomial ℂ) _ (c₁ 1)) i.1
          hc.2.2.2.2.2.2.2 hft) (Over.homMk x₀ hx₀)
          (lineMatrix P₀.φ P₀.q x₀ hx₀ U₀ hxU₀ (hU₀ _) P₀.hQ P₀.hepi P₀.hepi' β
            (endLin (R := Polynomial ℂ) _ (c₀ 1))))
        (coeffs i.1 (lineMatrix P.φ P.q a.left (Over.w a) U hxU hU P.hQ P.hepi P.hepi' b
          (endLin (R := Polynomial ℂ) _ (b₀' 1))))) f f₁)

/-- **M5 at `x` from the inputs (2)–(5)**: `SpectralTypesAssembly.M5At X L n x`, the one
hypothesis of `splitThinPoint_of_m5At` / `petri_pencils_degree_gMinusOne_of_m5At`, from the
statements (2a), (2b), (3a)–(3d) and the normalisation data `M5NormalisationAt X L n x`. -/
theorem m5At_of_inputs (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
      c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
        (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
        Faltings.picZero ℂ X)
    (hTI : TranslateInvertible X) (hTwI : TwistInvertible X) (hTF : TranslateFibre X)
    (hPZ : PicZeroTranslate X) (hTwF : TwistFibre X) (hLM : LineMatrixRankOne) (x : X.left)
    (hNorm : M5NormalisationAt X L n x) : M5At X L n x := by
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
  refine nonempty_configIso_translate_twist hTI hTwI hTF hPZ hTwF hLM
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
      ⟨hb₀, hbf, hb₁, hbf₁, hf0, hfd, hrefl, hbrel⟩ a U hxU hU b).some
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

end AbelianPetri.Spectral.Reconstruct
