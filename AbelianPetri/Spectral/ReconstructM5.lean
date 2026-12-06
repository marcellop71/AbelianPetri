/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.ReconstructAlg
import AbelianPetri.Spectral.NormaliseOverlapLM

/-!
# Reconstruction, M5: the chart assembly, the sign, `LocusRelation` for a type

## Proved here

* `nonempty_configIso_of_charts` (steps 4–6 assembled): two configurations with the same `m`,
  `Y₀² = f`, `Y₁² = f₁` on both sides (as `globalSmulCenter … (polyFn X f)`;
  `smul_id_eq_globalSmulCenter` converts `f • 𝟙`), invertible eigen-quotients on both charts,
  isomorphic on every `X × {τ}` (`hfib`, G3), normalisations `ν₀`, `ν₁` along `{0} × Spec B_i`,
  and the compatibility `hcompat` of the normalised chart isomorphisms along `{o} × S` on the
  overlap (for a quadratic cover `p` of `X × 𝔾_m`) are isomorphic: `existsUnique_pairIso_chart`
  on both charts and `Config.Iso.ofCharts` (`pair_hom_ext_of_pullback_origin`).
* `negBasis`, `normalForms_negBasis`: `(1, -Y₀)`, `(1, -Y₁)` are normal forms with the same
  `f`, `f₁`, `d`.
* `hfib_lmE_ref` (the sign, referee 2026-12-06): `NormaliseOverlapLM.hfib_lmE` against a reference
  whose normal forms are fixed in advance: the pencil gets normal forms with the same `f`, `f₁`
  whose eigen-quotients match, with sign `+1` on both charts, those of the reference with
  `Y = b₀ 1` or with `Y = -b₀ 1`. The two signed references do not depend on the pencil, so the
  sign is absorbed by taking both as reference types.
* `locusRelation_of_type`: for every pencil normalised of the type of the reference with
  `Z_{φ'} ⊆ Z_φ`, `Count.LocusRelation X L (refConfig (Config.ofPencil reference c) a₀ (N₀ c))
  (-1) f t'` for one of the two signed reference forms `c`, given `HM5` (M5 for sign-matched
  pairs, the form the referee found true), via `ReconstructTwist.locusRelation_refConfig`.

## Not proved here (M5 itself: the hypothesis `HM5`)

For `C = translateConfig a (ofPencil pencil)`, `C' = twistConfig (refConfig (ofPencil reference)
a₀ N₀) (coeffs d N_a)`, `nonempty_configIso_of_charts` reduces `HM5` to:
* `Y₁² = f₁` for `translateConfig`, `twistConfig`, `foldConfig` (as for `Y₀`, `ReconstructAlg`)
  and the conversions to `polyFn`;
* invertibility of `chartQuot` on both charts for `C` (cyclicity: `isCyclicAt_lmE` pulled back
  along `t_a × 𝟙`) and for `C'` (needs the twist calculus: `chartQuot (twist_N G) ≅
  chartQuot G ⊗ P_N` on `X × Spec B_i`);
* `hfib` on both charts: `hfib_lmE_ref` gives it untranslated; the bridge is that the fibres
  `ℒ_σ` lie in `Pic⁰(X)` (`EigenFibreClass.cls_fibre_chartQuot_mem_picZero`), so `t_a^* ℒ_σ ≅
  ℒ_σ`, plus the twist calculus for the factor `P_{N₀}^∨ ⊗ P_{N_a}` constant along `X × σ`;
* `ν₀`, `ν₁`: the charts of one isomorphism `P_{N_a} ≅ ℒ₀|_{a₀ × Σ} ⊗ P_{N₀}^∨ ⊗ P_{N_a}` on `Σ`
  (line-matrix identification at `a₀`, then `β(v, w) = det(N v, w) + y det(v, w)`);
* a quadratic cover `p` of `X × 𝔾_m`, the overlap isomorphism `k`, and `hcompat`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open Stacks.RegularSequence (globalSmulCenter)
open scoped CategoryTheory.MonObj

noncomputable section

namespace AbelianPetri.Spectral.Reconstruct

open SpecLocus PencilFamily PencilChart PencilEnd LaurentPolynomial EigenQuotient
open PencilEndRestrict ProductSigma DoubleCover

attribute [local instance] specInst polyInst polyTower laurentInst laurentTower
attribute [local instance] AlgebraicGeometry.modulesLinear famLinear famGmLinear

/-! ### Steps 4–6 on both charts: an isomorphism of configurations -/

section Charts

/-- `f • 𝟙` is multiplication by `polyFn X f`. -/
theorem smul_id_eq_globalSmulCenter {X : Over (Spec (.of ℂ))} (F : (fam X).Modules)
    (f : Polynomial ℂ) : f • 𝟙 F = (globalSmulCenter (fam X) (polyFn X f)).app F :=
  (PencilEndFibre.smul_eq_comp_globalSmulCenter (famA X) f (𝟙 _)).trans (Category.id_comp _)

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]

/-- **M5, steps 4–6 assembled.** Two configurations with the same `m`, `Y₀² = f`, `Y₁² = f₁` on
both sides, invertible eigen-quotients on both charts isomorphic on every `X × {τ}` (G3, `hfib`),
normalisations `ν₀`, `ν₁` along `{0} × Spec B_i` (step 3), and — the normalisation half of
step 6 — the compatibility `hcompat`: the chart isomorphisms normalised by `ν₀`, `ν₁` induce the
same map along `{o} × S` on the overlap, for a quadratic cover `p` of `X × 𝔾_m` by `X × S`. Then
the configurations are isomorphic (`existsUnique_pairIso_chart` twice, `Config.Iso.ofCharts`). -/
theorem nonempty_configIso_of_charts (C C' : Config X) (hm : C.m = C'.m) (f f₁ : Polynomial ℂ)
    (hf : f ≠ 0) (hf₁ : f₁ ≠ 0)
    (hY : C.Y₀ ≫ C.Y₀ = (globalSmulCenter (fam X) (polyFn X f)).app C.G₀)
    (hY' : C'.Y₀ ≫ C'.Y₀ = (globalSmulCenter (fam X) (polyFn X f)).app C'.G₀)
    (hY₁ : C.Y₁ ≫ C.Y₁ = (globalSmulCenter (fam X) (polyFn X f₁)).app C.G₁)
    (hY₁' : C'.Y₁ ≫ C'.Y₁ = (globalSmulCenter (fam X) (polyFn X f₁)).app C'.G₁)
    (hN₀ : Stacks.SheafOfModules.IsInvertible (X ⊗ chartBase f).left.presheaf
      (X ⊗ chartBase f).left.ringCatIsSheaf (chartQuot X f C.G₀ C.Y₀))
    (hN₀' : Stacks.SheafOfModules.IsInvertible (X ⊗ chartBase f).left.presheaf
      (X ⊗ chartBase f).left.ringCatIsSheaf (chartQuot X f C'.G₀ C'.Y₀))
    (hN₁ : Stacks.SheafOfModules.IsInvertible (X ⊗ chartBase f₁).left.presheaf
      (X ⊗ chartBase f₁).left.ringCatIsSheaf (chartQuot X f₁ C.G₁ C.Y₁))
    (hN₁' : Stacks.SheafOfModules.IsInvertible (X ⊗ chartBase f₁).left.presheaf
      (X ⊗ chartBase f₁).left.ringCatIsSheaf (chartQuot X f₁ C'.G₁ C'.Y₁))
    (hfib₀ : ∀ τ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ chartBase f,
      Nonempty ((Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj
          (chartQuot X f C.G₀ C.Y₀) ≅
        (Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj
          (chartQuot X f C'.G₀ C'.Y₀)))
    (hfib₁ : ∀ τ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ chartBase f₁,
      Nonempty ((Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj
          (chartQuot X f₁ C.G₁ C.Y₁) ≅
        (Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj
          (chartQuot X f₁ C'.G₁ C'.Y₁)))
    (ν₀ : (Scheme.Modules.pullback (zeroSec (X := X) f)).obj (chartQuot X f C.G₀ C.Y₀) ≅
      (Scheme.Modules.pullback (zeroSec (X := X) f)).obj (chartQuot X f C'.G₀ C'.Y₀))
    (ν₁ : (Scheme.Modules.pullback (zeroSec (X := X) f₁)).obj (chartQuot X f₁ C.G₁ C.Y₁) ≅
      (Scheme.Modules.pullback (zeroSec (X := X) f₁)).obj (chartQuot X f₁ C'.G₁ C'.Y₁))
    {S : Over (Spec (.of ℂ))} (o : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (p : (X ⊗ S).left ⟶ famGm X) [IsAffineHom p]
    (y : Γ((X ⊗ S).left, ⊤)) (hq : IsQuadraticCover p y) (a : Γ(famGm X, ⊤))
    (hy : y * y = p.appTop.hom a)
    [((Scheme.Modules.pullback (chart X (T (-1)))).obj C'.G₁).IsQuasicoherent]
    (hYo : ovY C' ≫ ovY C' = (globalSmulCenter (famGm X) a).app _)
    [Stacks.Ample.IsInvertibleModule (X ⊗ S).left
      (eigenQuot p y ((Scheme.Modules.pullback (chart X (T 1))).obj C.G₀)
        ((Scheme.Modules.pullback (chart X (T 1))).map C.Y₀))]
    (k : eigenQuot p y ((Scheme.Modules.pullback (chart X (T 1))).obj C.G₀)
        ((Scheme.Modules.pullback (chart X (T 1))).map C.Y₀) ≅
      eigenQuot p y ((Scheme.Modules.pullback (chart X (T (-1)))).obj C'.G₁) (ovY C'))
    (hcompat : ∀ (e₀ : C.G₀ ≅ C'.G₀) (h₀ : C.Y₀ ≫ e₀.hom = e₀.hom ≫ C'.Y₀)
      (e₁ : C.G₁ ≅ C'.G₁) (h₁ : C.Y₁ ≫ e₁.hom = e₁.hom ≫ C'.Y₁),
      (Scheme.Modules.pullback (zeroSec (X := X) f)).map
          (map (toFam₀ X) (chartY X f) e₀.hom h₀) = ν₀.hom →
      (Scheme.Modules.pullback (zeroSec (X := X) f₁)).map
          (map (toFam₀ X) (chartY X f₁) e₁.hom h₁) = ν₁.hom →
      (Scheme.Modules.pullback (lift (toUnit S ≫ o) (𝟙 S)).left).map
          (map p y _ (glue_e₁_comm hm e₁ h₁)) =
        (Scheme.Modules.pullback (lift (toUnit S ≫ o) (𝟙 S)).left).map
          (map p y _ (e₀_glue_comm e₀ h₀))) :
    Nonempty (Config.Iso C C') := by
  have := C.qc₀
  have := C.qc₁
  have := C'.qc₀
  have := C'.qc₁
  obtain ⟨e₀, h₀, hν₀, -⟩ := existsUnique_pairIso_chart f hf C.Y₀ C'.Y₀ hY hY' hN₀ hN₀' hfib₀ ν₀
  obtain ⟨e₁, h₁, hν₁, -⟩ :=
    existsUnique_pairIso_chart f₁ hf₁ C.Y₁ C'.Y₁ hY₁ hY₁' hN₁ hN₁' hfib₁ ν₁
  exact ⟨Config.Iso.ofCharts hm e₀ e₁ h₀ h₁ o p y hq a hy hYo k
    (hcompat e₀ h₀ e₁ h₁ hν₀ hν₁)⟩

end Charts

/-! ### G3 against a fixed reference: one of the two signs of the reference -/

section Sign

open Stacks.AlgebraicGeometry.ReflexiveModules KLVanish DegDiv ExceptionalCurveContraction
open PencilIncidenceFibres SpectralLine EigenFibreClass Normalise NormaliseOverlapLM Stacks.Zeta
open FibreLine FibreMatrix

/-- The negated normal forms `(1, -Y₀)`, `(1, -Y₁)` of a pencil. -/
abbrev negBasis {X : Over (Spec (.of ℂ))} {F : (fam X).Modules}
    (b : Module.Basis (Fin 2) (Polynomial ℂ) (End F)) :
    Module.Basis (Fin 2) (Polynomial ℂ) (End F) :=
  b.unitsSMul (unitsVec (-1) (by norm_num))

/-- The negated normal forms are normal forms, with the same `f`, `f₁`, `d`. -/
theorem normalForms_negBasis {X : Over (Spec (.of ℂ))} [LocallyOfFiniteType X.hom]
    {E Q : X.left.Modules} [E.IsQuasicoherent] [Q.IsQuasicoherent] {hQ : Q.IsFiniteType}
    {φ q : E ⟶ Q}
    {h : ∀ l : ℂ, Epi (φ - l • q)} {h' : ∀ l : ℂ, Epi (q - l • φ)}
    {b₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily φ q)))}
    {f : Polynomial ℂ}
    {b₁ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamilyInfty φ q)))}
    {f₁ : Polynomial ℂ} {d : ℕ} (hNF : Count.NormalForms hQ φ q h h' b₀ f b₁ f₁ d) :
    Count.NormalForms hQ φ q h h' (negBasis b₀) f (negBasis b₁) f₁ d := by
  have hneg := normalForms_smul hNF (-1) (by norm_num)
  rwa [show (-1 : ℂ) * -1 = 1 by norm_num, Polynomial.C_1, one_mul, one_mul] at hneg

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

/-- **G3 against a fixed reference.** For a reference `(φ, q)` with given normal forms
`(b₀, f, b₁, f₁)` of order `i.1`, `monicOf f = i.2`, and a pencil `(φ', q')` normalised of type
`i` with `Z_{φ'} ⊆ Z_φ`: the pencil has normal forms with the same `f`, `f₁` whose eigen-quotients
are isomorphic on every `X × {τ}`, on both charts, to those of the reference with `Y = b₀ 1`
or to those of the reference with `Y = -b₀ 1` (`negBasis`), i.e. to one of two references that
do not depend on the pencil (`NormaliseOverlapLM.hfib_lmE`, with the reference's own forms). -/
theorem hfib_lmE_ref    (hdim : topologicalKrullDim X.left = 2)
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
    (i : ℕ × Polynomial ℂ)
    (b₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily φ q))))
    (f : Polynomial ℂ)
    (b₁ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamilyInfty φ q))))
    (f₁ : Polynomial ℂ) (hNF : Count.NormalForms hQ φ q h h₁ b₀ f b₁ f₁ i.1)
    (hmon : monicOf f = i.2) (Z' : Set ((𝟙_ (Over (Spec (.of ℂ))) ⟶ X) × ℂ))
    (hT' : IsNormalisedOfType L Z' n i hQ' φ' q') (hZ : zSet L φ' q' ⊆ zSet L φ q) :
    ∃ (b₀' : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily φ' q'))))
      (b₁' : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamilyInfty φ' q')))),
      Count.NormalForms hQ' φ' q' h' h₁' b₀' f b₁' f₁ i.1 ∧
      ∃ c₀ ∈ ({b₀, negBasis b₀} : Set _), ∃ c₁ ∈ ({b₁, negBasis b₁} : Set _),
      Count.NormalForms hQ φ q h h₁ c₀ f c₁ f₁ i.1 ∧
      (∀ τ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ chartBase f,
        Nonempty ((Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj
          (chartQuot X f (kernel (pencilFamily φ' q'))
            (endLin (R := Polynomial ℂ) _ (b₀' 1))) ≅
        (Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj
          (chartQuot X f (kernel (pencilFamily φ q))
            (endLin (R := Polynomial ℂ) _ (c₀ 1))))) ∧
      (∀ τ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ chartBase f₁,
        Nonempty ((Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj
          (chartQuot X f₁ (kernel (pencilFamilyInfty φ' q'))
            (endLin (R := Polynomial ℂ) _ (b₁' 1))) ≅
        (Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj
          (chartQuot X f₁ (kernel (pencilFamilyInfty φ q))
            (endLin (R := Polynomial ℂ) _ (c₁ 1))))) := by
  obtain ⟨-, -, hA', hB', c₀, f', c₁, f₁', hNF', hm'⟩ := hT'
  obtain ⟨b₀', b₁', hNFc⟩ := exists_normalForms_eq hNF hNF' (hm'.trans hmon.symm)
  replace hNFc : Count.NormalForms hQ' φ' q' h' h₁' b₀' f b₁' f₁ i.1 := hNFc
  have hneg := normalForms_negBasis hNF
  refine ⟨b₀', b₁', hNFc, ?_⟩
  obtain ⟨h₀, hf, hb₁, hf₁, hf0, hfd, hrefl, hrel⟩ := hNF
  obtain ⟨h₀', hf', hb₁', hf₁', -, -, -, hrel'⟩ := hNFc
  obtain ⟨hn₀, hnf, hnb₁, hnf₁, -, -, -, hnrel⟩ := hneg
  have hsq := NotSquare.not_isSquare hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 j q w hS φ hq hφ
    hdeg hg b₀ f h₀ hf
  have hsq₁ : ¬ IsSquare f₁ := hrefl ▸ NotSquare.not_isSquare_reflect hdim hamp n hn hh0 hNS t D K
    hKc s hD hs h2 j q w hS φ hq hφ hdeg hg b₀ f h₀ hf i.1 hfd
  have I := chartQuot_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 q φ hq hφ hQ h h₁ b₀ f b₁ f₁
    i.1 h₀ hf hb₁ hf₁ hfd hrel
  have I' := chartQuot_lmE hdim hamp n hn hh0 hNS t' D' K' hKc' s' hD' hs' h2' q' φ' hq' hφ' hQ' h'
    h₁' b₀' f b₁' f₁ i.1 h₀' hf' hb₁' hf₁' hfd hrel'
  have In := chartQuot_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 q φ hq hφ hQ h h₁ _ f _ f₁
    i.1 hn₀ hnf hnb₁ hnf₁ hfd hnrel
  rw [endLin_unitsSMul_neg, endLin_unitsSMul_neg] at In
  rcases NormaliseOverlap.hfib_both_charts hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 j q w hS hq
    φ hφ hdeg hg hQ h h₁ b₀ f b₁ f₁ i.1 ⟨h₀, hf, hb₁, hf₁, hf0, hfd, hrefl, hrel⟩ t' D' K' hKc'
    s' hD' hs' h2' j' q' w' hS' hq' φ' hφ' hdeg' hg' hQ' h' h₁' b₀' b₁'
    ⟨h₀', hf', hb₁', hf₁', hf0, hfd, hrefl, hrel'⟩ (fun a l hz => @hZ (a, l) hz) hsq hsq₁
    I'.1 I.1 In.1 I'.2.1 I.2.1 In.2.1 with ⟨hp₀, hp₁⟩ | ⟨hm₀, hm₁⟩
  · exact ⟨b₀, Or.inl rfl, b₁, Or.inl rfl, ⟨h₀, hf, hb₁, hf₁, hf0, hfd, hrefl, hrel⟩, hp₀, hp₁⟩
  · refine ⟨negBasis b₀, Or.inr rfl, negBasis b₁, Or.inr rfl,
      ⟨hn₀, hnf, hnb₁, hnf₁, hf0, hfd, hrefl, hnrel⟩, ?_, ?_⟩
    · rw [endLin_unitsSMul_neg]
      exact hm₀
    · rw [endLin_unitsSMul_neg]
      exact hm₁

/-- **`LocusRelation` for every pencil normalised of the type of the reference** (the form of
the `SpectralTypes` assembly), from M5 for sign-matched pairs. Reference `(φ, q)` on `C_t` with
normal forms `(b₀, f, b₁, f₁)` of order `i.1`, `monicOf f = i.2`; pencil `(φ', q')` on `C_{t'}`
normalised of type `i`, `Z_{φ'} ⊆ Z_φ`. `HM5` is M5 in the form the referee found true: for
normal forms of the pencil and of one of the two signs of the reference whose eigen-quotients
are isomorphic on every `X × {τ}` on both charts (sign `+1`), `t_a^* (pencil) ≅ (C'^j)^{N_a}` for
every `a` off `C_{t'}`, `C'^j = refConfig (ofPencil reference) a₀ (N₀ c₀)`. Conclusion: for one
of the two references (independent of the pencil), `LocusRelation C'^j (-1) f t'`. -/
theorem locusRelation_of_type    (hdim : topologicalKrullDim X.left = 2)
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
    (i : ℕ × Polynomial ℂ)
    (b₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily φ q))))
    (f : Polynomial ℂ)
    (b₁ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamilyInfty φ q))))
    (f₁ : Polynomial ℂ) (hNF : Count.NormalForms hQ φ q h h₁ b₀ f b₁ f₁ i.1)
    (hmon : monicOf f = i.2) (Z' : Set ((𝟙_ (Over (Spec (.of ℂ))) ⟶ X) × ℂ))
    (hT' : IsNormalisedOfType L Z' n i hQ' φ' q') (hZ : zSet L φ' q' ⊆ zSet L φ q)
    [(kernel (pencilFamily φ q)).IsQuasicoherent] [(kernel (pencilFamilyInfty φ q)).IsQuasicoherent]
    (hft : (kernel (pencilFamily φ q)).IsFiniteType)
    [(kernel (pencilFamily φ' q')).IsQuasicoherent]
    [(kernel (pencilFamilyInfty φ' q')).IsQuasicoherent]
    (hft' : (kernel (pencilFamily φ' q')).IsFiniteType) (a₀ : unitOver ⟶ X)
    (N₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily φ q))) →
      Matrix (Fin 2) (Fin 2) (Polynomial ℂ))
    (HM5 : ∀ (c₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily φ q))))
      (c₁ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamilyInfty φ q))))
      (hc : Count.NormalForms hQ φ q h h₁ c₀ f c₁ f₁ i.1)
      (b₀' : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily φ' q'))))
      (b₁' : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamilyInfty φ' q'))))
      (hb : Count.NormalForms hQ' φ' q' h' h₁' b₀' f b₁' f₁ i.1),
      (∀ τ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ chartBase f,
        Nonempty ((Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj
          (chartQuot X f (kernel (pencilFamily φ' q'))
            (endLin (R := Polynomial ℂ) _ (b₀' 1))) ≅
        (Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj
          (chartQuot X f (kernel (pencilFamily φ q))
            (endLin (R := Polynomial ℂ) _ (c₀ 1))))) →
      (∀ τ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ chartBase f₁,
        Nonempty ((Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj
          (chartQuot X f₁ (kernel (pencilFamilyInfty φ' q'))
            (endLin (R := Polynomial ℂ) _ (b₁' 1))) ≅
        (Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj
          (chartQuot X f₁ (kernel (pencilFamilyInfty φ q))
            (endLin (R := Polynomial ℂ) _ (c₁ 1))))) →
      ∀ (a : unitOver ⟶ X) (U : X.left.Opens) (hxU : Set.range a.left.base ⊆ U)
        (hU : IsZero ((Scheme.Modules.pullback U.ι).obj (pushedLineBundle L t' (K' - D'))))
        (b : Module.Basis (Fin 2) ℂ (fibreAt a.left (lmE _ s'))),
        Nonempty (Config.Iso
          (translateConfig a (Config.ofPencil φ' q' hQ' h' h₁'
            (endLin (R := Polynomial ℂ) _ (b₀' 1)) (endLin (R := Polynomial ℂ) _ (b₁' 1)) i.1
            hb.2.2.2.2.2.2.2 hft'))
          (twistConfig (refConfig (Config.ofPencil φ q hQ h h₁
              (endLin (R := Polynomial ℂ) _ (c₀ 1)) (endLin (R := Polynomial ℂ) _ (c₁ 1)) i.1
              hc.2.2.2.2.2.2.2 hft) a₀ (N₀ c₀))
            (coeffs i.1 (lineMatrix φ' q' a.left (Over.w a) U hxU hU hQ' h' h₁' b
              (endLin (R := Polynomial ℂ) _ (b₀' 1))))))) :
    ∃ c₀ ∈ ({b₀, negBasis b₀} : Set _), ∃ c₁ ∈ ({b₁, negBasis b₁} : Set _),
      ∃ hc : Count.NormalForms hQ φ q h h₁ c₀ f c₁ f₁ i.1,
      Count.LocusRelation X L (refConfig (Config.ofPencil φ q hQ h h₁
          (endLin (R := Polynomial ℂ) _ (c₀ 1)) (endLin (R := Polynomial ℂ) _ (c₁ 1)) i.1
          hc.2.2.2.2.2.2.2 hft) a₀ (N₀ c₀)) (-1) f t' := by
  obtain ⟨b₀', b₁', hb, c₀, hc₀, c₁, hc₁, hc, hfib₀, hfib₁⟩ := hfib_lmE_ref hdim hamp n hn hh0 hNS
    t D K hKc s hD hs h2 j q w hS hq φ hφ hdeg hg hQ h h₁ t' D' K' hKc' s' hD' hs' h2' j' q' w'
    hS' hq' φ' hφ' hdeg' hg' hQ' h' h₁' i b₀ f b₁ f₁ hNF hmon Z' hT' hZ
  refine ⟨c₀, hc₀, c₁, hc₁, hc, ?_⟩
  obtain ⟨h₀', hf', hb₁', hf₁', -, -, -, hrel'⟩ := hb
  exact locusRelation_refConfig hdim hamp n hn hh0 hNS t' D' K' hKc' s' hD' hs' h2' j' q' w' hS'
    φ' hq' hφ' hdeg' hg' hQ' h' h₁' b₀' f b₁' f₁ i.1 h₀' hf' hb₁' hf₁' hrel' hft' _ a₀ (N₀ c₀) rfl
    (HM5 c₀ c₁ hc b₀' b₁' ⟨h₀', hf', hb₁', hf₁', hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1,
      hrel'⟩ hfib₀ hfib₁)

end Sign

end AbelianPetri.Spectral.Reconstruct
