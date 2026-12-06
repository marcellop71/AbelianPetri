/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.NormaliseOverlap

/-!
# G3 on both charts for two Lazarsfeld–Mukai pencils of the same type

Plan J v3, G3. `NormaliseOverlap.hfib_both_charts` with its hypotheses discharged for two
Lazarsfeld–Mukai pencils, a reference `(φ, q)` and a pencil `(φ', q')`, both normalised of the
same type `i = (d, g)` (`Normalise.IsNormalisedOfType`) with `Z_{φ'} ⊆ Z_φ`.

## Proved

* `normalForms_smul`: rescaling the second basis vectors by a constant `u ≠ 0`
  (`Module.Basis.unitsSMul`, `unitsVec`) keeps `Count.NormalForms`, with `f`, `f₁` multiplied
  by `u²`; the gluing relation is carried by `PencilEnd.chartEnd_smul`. `endLin_unitsSMul_neg`:
  for `u = -1` the new generator is `-Y`.
* `exists_normalForms_eq`: what the type gives. Two normal forms of the same order `d` with
  `monicOf f' = monicOf f` have `f' = c f`, `c ∈ ℂˣ`; rescaling the pencil's bases by `√c⁻¹`
  gives normal forms with exactly `f` and `f₁` (`f₁ = f.reflect (2 d)`).
* `hfib_lmE`: the conclusion of `hfib_both_charts` for two LM pencils normalised of the same type
  with `zSet L φ' q' ⊆ zSet L φ q`. `¬ IsSquare f` is `NotSquare.not_isSquare`, `¬ IsSquare f₁`
  is `NotSquare.not_isSquare_reflect` (through `DoubleCover.isSquare_reflect_iff`); the six
  invertibility hypotheses are `EigenQuotient.chartQuot_lmE` for the two normal forms and for the
  reference's normal forms negated (`normalForms_smul` with `u = -1`).

## Not proved

* `existsUnique_pairIso_chart` is not applied (it also needs `ν` at the zero section), and the
  isomorphisms of the two charts are not glued.
* The normal forms in the conclusion are existential: the reference keeps those of its type, the
  pencil's are rescaled; uniqueness of the rescaling (up to sign) is not stated.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Stacks.Zeta
open CartesianMonoidalCategory

namespace AbelianPetri.Spectral.NormaliseOverlapLM

open AbelianPetri.PencilFamily PencilEnd PencilChart EigenQuotient LaurentPolynomial

attribute [local instance] AlgebraicGeometry.modulesLinear PencilEnd.famLinear
  PencilEnd.famGmLinear

/-! ### Rescaling normal forms -/

section Rescale

/-- The units `(1, u)` of `ℂ[l]`, `u ≠ 0` a constant. -/
noncomputable def unitsVec (u : ℂ) (hu : u ≠ 0) : Fin 2 → (Polynomial ℂ)ˣ :=
  ![1, Units.map (Polynomial.C : ℂ →+* Polynomial ℂ).toMonoidHom (Units.mk0 u hu)]

theorem unitsSMul_zero {M : Type*} [AddCommGroup M] [Module (Polynomial ℂ) M]
    (b : Module.Basis (Fin 2) (Polynomial ℂ) M) (u : ℂ) (hu : u ≠ 0) :
    b.unitsSMul (unitsVec u hu) 0 = b 0 := by
  rw [Module.Basis.unitsSMul_apply]
  simp [unitsVec]

theorem unitsSMul_one {M : Type*} [AddCommGroup M] [Module (Polynomial ℂ) M]
    (b : Module.Basis (Fin 2) (Polynomial ℂ) M) (u : ℂ) (hu : u ≠ 0) :
    b.unitsSMul (unitsVec u hu) 1 = Polynomial.C u • b 1 := by
  rw [Module.Basis.unitsSMul_apply, Units.smul_def]
  simp [unitsVec]

variable {X : Over (Spec (.of ℂ))} [LocallyOfFiniteType X.hom] {E Q : X.left.Modules}
  [E.IsQuasicoherent] [Q.IsQuasicoherent]

/-- **Rescaling a normal form.** Replacing `Y₀`, `Y₁` by `u Y₀`, `u Y₁` (`u ∈ ℂˣ`) keeps the
normal forms, with `u² f` and `u² f₁`. -/
theorem normalForms_smul {hQ : Q.IsFiniteType} {φ q : E ⟶ Q} {h : ∀ l : ℂ, Epi (φ - l • q)}
    {h' : ∀ l : ℂ, Epi (q - l • φ)}
    {b₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily φ q)))} {f : Polynomial ℂ}
    {b₁ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamilyInfty φ q)))}
    {f₁ : Polynomial ℂ} {d : ℕ} (hNF : Count.NormalForms hQ φ q h h' b₀ f b₁ f₁ d) (u : ℂ)
    (hu : u ≠ 0) :
    Count.NormalForms hQ φ q h h' (b₀.unitsSMul (unitsVec u hu)) (Polynomial.C (u * u) * f)
      (b₁.unitsSMul (unitsVec u hu)) (Polynomial.C (u * u) * f₁) d := by
  obtain ⟨h₀, hf, h₁, hf₁, hf0, hfd, hrefl, hglue⟩ := hNF
  have huu : u * u ≠ 0 := mul_ne_zero hu hu
  refine ⟨by rw [unitsSMul_zero, h₀], ?_, by rw [unitsSMul_zero, h₁], ?_,
    mul_ne_zero (Polynomial.C_ne_zero.2 huu) hf0, by rwa [Polynomial.natDegree_C_mul huu],
    by rw [hrefl, Polynomial.reflect_C_mul], ?_⟩
  · rw [unitsSMul_one, smul_mul_smul_comm, hf, smul_smul, ← Polynomial.C_mul]
  · rw [unitsSMul_one, smul_mul_smul_comm, hf₁, smul_smul, ← Polynomial.C_mul]
  · have e1 := chartEnd_smul (T (-1)) (glueIso hQ φ q h h') (Polynomial.C u)
      (endLin (R := Polynomial ℂ) _ (b₁ 1))
    have e0 := chartEnd_smul (T 1) (Iso.refl _) (Polynomial.C u)
      (endLin (R := Polynomial ℂ) _ (b₀ 1))
    simp only [chartEnd, Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id] at e0 e1
    rw [unitsSMul_one, unitsSMul_one, LinearEquiv.map_smul, LinearEquiv.map_smul, e1, hglue, e0,
      Polynomial.aeval_C, Polynomial.aeval_C, smul_smul, smul_smul, mul_comm]

omit [LocallyOfFiniteType X.hom] in
/-- For `u = -1` the rescaled generator is `-Y`. -/
theorem endLin_unitsSMul_neg {F : (PencilFamily.fam X).Modules}
    (b : Module.Basis (Fin 2) (Polynomial ℂ) (End F)) :
    endLin (R := Polynomial ℂ) _ (b.unitsSMul (unitsVec (-1) (by norm_num)) 1) =
      -endLin (R := Polynomial ℂ) _ (b 1) := by
  rw [unitsSMul_one, LinearEquiv.map_smul, Polynomial.C_neg, Polynomial.C_1, neg_smul, one_smul]

/-- **What the type gives.** Two normal forms of the same order `d` whose polynomials have the same
monic part (`Normalise.monicOf`) differ by a constant `f' = c f`; rescaling the first by `√c⁻¹`
gives normal forms with exactly `f` and `f₁`. -/
theorem exists_normalForms_eq {E' Q' : X.left.Modules} [E'.IsQuasicoherent]
    [Q'.IsQuasicoherent] {hQ : Q.IsFiniteType} {φ q : E ⟶ Q} {h : ∀ l : ℂ, Epi (φ - l • q)}
    {h' : ∀ l : ℂ, Epi (q - l • φ)}
    {b₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily φ q)))} {f : Polynomial ℂ}
    {b₁ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamilyInfty φ q)))}
    {f₁ : Polynomial ℂ} {d : ℕ} (hNF : Count.NormalForms hQ φ q h h' b₀ f b₁ f₁ d)
    {hQ' : Q'.IsFiniteType} {φ' q' : E' ⟶ Q'} {k : ∀ l : ℂ, Epi (φ' - l • q')}
    {k' : ∀ l : ℂ, Epi (q' - l • φ')}
    {c₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily φ' q')))}
    {f' : Polynomial ℂ}
    {c₁ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamilyInfty φ' q')))}
    {f₁' : Polynomial ℂ} (hNF' : Count.NormalForms hQ' φ' q' k k' c₀ f' c₁ f₁' d)
    (hm : Normalise.monicOf f' = Normalise.monicOf f) :
    ∃ (c₀' : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily φ' q'))))
      (c₁' : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamilyInfty φ' q')))),
      Count.NormalForms hQ' φ' q' k k' c₀' f c₁' f₁ d := by
  have hf0 : f ≠ 0 := hNF.2.2.2.2.1
  have hf0' : f' ≠ 0 := hNF'.2.2.2.2.1
  have hl : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hf0
  have hl' : f'.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hf0'
  have hc : f' = Polynomial.C (f'.leadingCoeff * f.leadingCoeff⁻¹) * f := by
    calc f' = f' * Polynomial.C f'.leadingCoeff⁻¹ * Polynomial.C f'.leadingCoeff := by
          rw [mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hl', Polynomial.C_1, mul_one]
      _ = f * Polynomial.C f.leadingCoeff⁻¹ * Polynomial.C f'.leadingCoeff := by
          rw [show f' * Polynomial.C f'.leadingCoeff⁻¹ = Normalise.monicOf f' from rfl, hm]
          rfl
      _ = Polynomial.C (f'.leadingCoeff * f.leadingCoeff⁻¹) * f := by
          rw [Polynomial.C_mul]; ring
  have hc0 : f'.leadingCoeff * f.leadingCoeff⁻¹ ≠ 0 := mul_ne_zero hl' (inv_ne_zero hl)
  obtain ⟨u, hu⟩ := IsAlgClosed.isSquare (f'.leadingCoeff * f.leadingCoeff⁻¹)⁻¹
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hu
    exact inv_ne_zero hc0 hu
  have e1 : Polynomial.C (u * u) * f' = f := by
    rw [hc, ← mul_assoc, ← Polynomial.C_mul, ← hu, inv_mul_cancel₀ hc0, Polynomial.C_1, one_mul]
  have e2 : Polynomial.C (u * u) * f₁' = f₁ := by
    rw [hNF'.2.2.2.2.2.2.1, hNF.2.2.2.2.2.2.1, ← Polynomial.reflect_C_mul, e1]
  have := normalForms_smul hNF' u hu0
  rw [e1, e2] at this
  exact ⟨_, _, this⟩

end Rescale

/-! ### Two Lazarsfeld–Mukai pencils of the same type -/

section LM

open Stacks.AlgebraicGeometry.ReflexiveModules KLVanish DegDiv ExceptionalCurveContraction
open PencilIncidenceFibres PencilEndRestrict SpectralLine EigenFibreClass Normalise

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

/-- **G3 on both charts for two LM pencils of the same type.** A reference `(φ, q)` and a pencil
`(φ', q')`, both Lazarsfeld–Mukai pencils in general position, normalised of the same type `i`
(`IsNormalisedOfType`, possibly for different incidence sets), with `Z_{φ'} ⊆ Z_φ`. Then there
are normal forms with the same `f`, `f₁` and order `i.1` (`exists_normalForms_eq`) for which the
conclusion of `NormaliseOverlap.hfib_both_charts` holds: one sign `ε = ±1` such that the
hypothesis `hfib` of `Reconstruct.existsUnique_pairIso_chart` holds on both charts for the pencil
against the reference `(G, ε Y)`. -/
theorem hfib_lmE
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
    (i : ℕ × Polynomial ℂ) (Z Z' : Set ((𝟙_ (Over (Spec (.of ℂ))) ⟶ X) × ℂ))
    (hT : IsNormalisedOfType L Z n i hQ φ q) (hT' : IsNormalisedOfType L Z' n i hQ' φ' q')
    (hZ : zSet L φ' q' ⊆ zSet L φ q) :
    ∃ (b₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily φ q))))
      (f : Polynomial ℂ)
      (b₁ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamilyInfty φ q))))
      (f₁ : Polynomial ℂ)
      (b₀' : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily φ' q'))))
      (b₁' : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamilyInfty φ' q')))),
      Count.NormalForms hQ φ q h h₁ b₀ f b₁ f₁ i.1 ∧
      Count.NormalForms hQ' φ' q' h' h₁' b₀' f b₁' f₁ i.1 ∧
      (((∀ τ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ chartBase f,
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
            (-endLin (R := Polynomial ℂ) _ (b₁ 1))))))) := by
  obtain ⟨-, -, hA, hB, b₀, f, b₁, f₁, hNF, hm⟩ := hT
  obtain ⟨-, -, hA', hB', c₀, f', c₁, f₁', hNF', hm'⟩ := hT'
  obtain ⟨b₀', b₁', hNFc⟩ := exists_normalForms_eq hNF hNF' (hm'.trans hm.symm)
  replace hNF : Count.NormalForms hQ φ q h h₁ b₀ f b₁ f₁ i.1 := hNF
  replace hNFc : Count.NormalForms hQ' φ' q' h' h₁' b₀' f b₁' f₁ i.1 := hNFc
  refine ⟨b₀, f, b₁, f₁, b₀', b₁', hNF, hNFc, ?_⟩
  have hneg := normalForms_smul hNF (-1) (by norm_num)
  rw [show (-1 : ℂ) * -1 = 1 by norm_num, Polynomial.C_1, one_mul, one_mul] at hneg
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
  exact NormaliseOverlap.hfib_both_charts hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 j q w hS hq
    φ hφ hdeg hg hQ h h₁ b₀ f b₁ f₁ i.1 ⟨h₀, hf, hb₁, hf₁, hf0, hfd, hrefl, hrel⟩ t' D' K' hKc'
    s' hD' hs' h2' j' q' w' hS' hq' φ' hφ' hdeg' hg' hQ' h' h₁' b₀' b₁'
    ⟨h₀', hf', hb₁', hf₁', hf0, hfd, hrefl, hrel'⟩ (fun a l hz => @hZ (a, l) hz) hsq hsq₁
    I'.1 I.1 In.1 I'.2.1 I.2.1 In.2.1

end LM

end AbelianPetri.Spectral.NormaliseOverlapLM
