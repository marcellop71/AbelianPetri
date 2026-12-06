/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.ReconstructM5
import AbelianPetri.Spectral.NormaliseG1Final
import AbelianPetri.Spectral.Theta.SecondCurve

/-!
# The degree `g - 1` case assembled: `SpectralTypes` from M5

`Count.SpectralTypes X L n x` at every point, hence `Rigidity.SplitThinPoint` and the Petri
property for pencils on the generic curve of `|L|`, from ONE named hypothesis: `M5At X L n x`,
which is the hypothesis `HM5` of `Reconstruct.locusRelation_of_type`, verbatim (`HM5Pair`), for
every reference pencil over `x` with the data chosen here.

## The construction (all from `x` alone, before the curve)

* Types: `Normalise.normalisationTypes_refZ` gives a countable `I`, orders `m i`, polynomials
  `g i`, and for every pencil over `x` a normalised `φ'` of some type `(m i, g i)`
  (`IsNormalisedOfType L (refZ X L n x) n`).
* Realised types `J = {i // some PencilAt over x is normalised of type (m i, g i)}`; for each, one
  reference pencil `P₀` (choice), its normal forms `(b₀, f, b₁, f₁)` of order `m i` with
  `monicOf f = g i`, a point `a₀ = x₀` off its curve with an open `U₀` killing every
  `i_* 𝒪_C(D')` (`Theta.exists_point_off_curve_twoStep`), a basis `β` of `E(a₀)` and
  `N₀ c = lineMatrix` of `c 1` at `a₀` in `β`.
* Index `J × Bool × Bool`: `C (k, s₀, s₁) = refSel …`, the reference
  `refConfig (Config.ofPencil P₀ c₀ c₁) a₀ (N₀ c₀)` with `c₀ ∈ {b₀, negBasis b₀}`,
  `c₁ ∈ {b₁, negBasis b₁}` chosen by the two signs (the sign of G3 is absorbed by taking both
  signed references, `locusRelation_of_type`); `f (k, s₀, s₁) = f`; `e = -1`.
* For a pencil over `x`: its normalised `φ'` (as a `PencilAt`), its type `k ∈ J`,
  `locusRelation_of_type` against the reference of `k` (with `Z_{φ'} = Z_x = Z_{φ₀}`), and
  `exists_refSel_eq` locates the signed reference it returns among the `C (k, s₀, s₁)`. The normal
  forms of `φ'` of order `m i = (C _).m` (`refSel_m`) come with the normalisation.

## Proved here

`kernel_props` (the two kernel families of a pencil over `x` are quasi-coherent, the first of
finite type), `refSel_m`, `exists_refSel_eq`, `spectralTypes_of_m5At`, `splitThinPoint_of_m5At`,
`petri_pencils_degree_gMinusOne_of_m5At`.

## NOT proved here

`M5At` itself, i.e. M5 (`HM5` of `locusRelation_of_type`) for a reference pencil over `x` of a
type `i` with the data above and any pencil over `x` normalised of type `i`. What remains for it
is listed in the docstring of `Spectral/ReconstructM5.lean` (`Y₁² = f₁` for the constructions,
invertibility of the eigen-quotients of the translated and twisted configurations, `hfib` after
translation via `Pic⁰`, the normalisations `ν₀`, `ν₁` at the origin, the overlap compatibility).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

noncomputable section

namespace AbelianPetri.Spectral.SpectralTypesAssembly

open SpecLocus PencilFamily PencilChart PencilEnd LaurentPolynomial EigenQuotient
open PencilEndRestrict ProductSigma DoubleCover
open Stacks.AlgebraicGeometry.ReflexiveModules KLVanish DegDiv ExceptionalCurveContraction
open PencilIncidenceFibres SpectralLine EigenFibreClass Normalise NormaliseOverlapLM Stacks.Zeta
open FibreLine FibreMatrix Reconstruct

attribute [local instance] specInst polyInst polyTower laurentInst laurentTower
attribute [local instance] AlgebraicGeometry.modulesLinear famLinear famGmLinear

section Defs

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L] {n : ℕ} {x : X.left}

/-- **M5 for one pair**: the hypothesis `HM5` of `Reconstruct.locusRelation_of_type`, verbatim,
with the reference `(φ, q)` the pencil `P₀` and the pencil `(φ', q')` the pencil `P`. For every
pair of normal forms `(c₀, c₁)` of `P₀` with polynomials `f`, `f₁` and order `i.1`, every pair
`(b₀', b₁')` of `P` with the same `f`, `f₁`, `i.1`, whose eigen-quotients are fibrewise
isomorphic on both charts (sign `+1`, the hypotheses `hfib`), and every `a` off the curve of `P`
with `U`, `b`: `t_a^* (Config.ofPencil P b₀' b₁') ≅ (refConfig (Config.ofPencil P₀ c₀ c₁) a₀
(N₀ c₀))^{N_a}` as configurations, `N_a` the line matrix of `b₀' 1` at `a` in `b`. -/
def HM5Pair (P₀ P : PencilAt X L n x) (i : ℕ × Polynomial ℂ) (f f₁ : Polynomial ℂ)
    [(kernel (pencilFamily P₀.φ P₀.q)).IsQuasicoherent]
    [(kernel (pencilFamilyInfty P₀.φ P₀.q)).IsQuasicoherent]
    (hft : (kernel (pencilFamily P₀.φ P₀.q)).IsFiniteType)
    [(kernel (pencilFamily P.φ P.q)).IsQuasicoherent]
    [(kernel (pencilFamilyInfty P.φ P.q)).IsQuasicoherent]
    (hft' : (kernel (pencilFamily P.φ P.q)).IsFiniteType) (a₀ : unitOver ⟶ X)
    (N₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily P₀.φ P₀.q))) →
      Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) : Prop :=
  ∀ (c₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily P₀.φ P₀.q))))
    (c₁ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamilyInfty P₀.φ P₀.q))))
    (hc : Count.NormalForms P₀.hQ P₀.φ P₀.q P₀.hepi P₀.hepi' c₀ f c₁ f₁ i.1)
    (b₀' : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily P.φ P.q))))
    (b₁' : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamilyInfty P.φ P.q))))
    (hb : Count.NormalForms P.hQ P.φ P.q P.hepi P.hepi' b₀' f b₁' f₁ i.1),
    (∀ τ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ chartBase f,
      Nonempty ((Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj
        (chartQuot X f (kernel (pencilFamily P.φ P.q))
          (endLin (R := Polynomial ℂ) _ (b₀' 1))) ≅
      (Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj
        (chartQuot X f (kernel (pencilFamily P₀.φ P₀.q))
          (endLin (R := Polynomial ℂ) _ (c₀ 1))))) →
    (∀ τ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ chartBase f₁,
      Nonempty ((Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj
        (chartQuot X f₁ (kernel (pencilFamilyInfty P.φ P.q))
          (endLin (R := Polynomial ℂ) _ (b₁' 1))) ≅
      (Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj
        (chartQuot X f₁ (kernel (pencilFamilyInfty P₀.φ P₀.q))
          (endLin (R := Polynomial ℂ) _ (c₁ 1))))) →
    ∀ (a : unitOver ⟶ X) (U : X.left.Opens) (hxU : Set.range a.left.base ⊆ U)
      (hU : IsZero ((Scheme.Modules.pullback U.ι).obj (pushedLineBundle L P.t (P.K - P.D))))
      (b : Module.Basis (Fin 2) ℂ (fibreAt a.left (lmE _ P.s))),
      Nonempty (Config.Iso
        (translateConfig a (Config.ofPencil P.φ P.q P.hQ P.hepi P.hepi'
          (endLin (R := Polynomial ℂ) _ (b₀' 1)) (endLin (R := Polynomial ℂ) _ (b₁' 1)) i.1
          hb.2.2.2.2.2.2.2 hft'))
        (twistConfig (refConfig (Config.ofPencil P₀.φ P₀.q P₀.hQ P₀.hepi P₀.hepi'
            (endLin (R := Polynomial ℂ) _ (c₀ 1)) (endLin (R := Polynomial ℂ) _ (c₁ 1)) i.1
            hc.2.2.2.2.2.2.2 hft) a₀ (N₀ c₀))
          (coeffs i.1 (lineMatrix P.φ P.q a.left (Over.w a) U hxU hU P.hQ P.hepi P.hepi' b
            (endLin (R := Polynomial ℂ) _ (b₀' 1))))))

variable (X L n) in
/-- **The M5 contract at `x`: exactly what the assembly needs.** For every type `i`, every
reference pencil `P₀` over `x` normalised of type `i` (`Z_{φ₀} = refZ X L n x`), every pencil `P`
over `x` normalised of type `i` (so `zSet P = zSet P₀`), every normal forms `(b₀, f, b₁, f₁)`
of `P₀` of order `i.1` with `monicOf f = i.2` (these only assert that some exist), the kernel
instances, every point `x₀` with an open `U₀ ∋ x₀` on which every `i_* 𝒪_{C₀}(D')` vanishes (so
`x₀` is off the curve of `P₀`) and every basis `β` of `E(x₀)`: `HM5Pair` with `f`, `f₁`,
`a₀ = Over.homMk x₀ hx₀` and `N₀ c` the line matrix of `c 1` at `x₀` in `β`. This is `HM5` of
`Reconstruct.locusRelation_of_type` for the reference data `spectralTypes_of_m5At` chooses. -/
def M5At (x : X.left) : Prop :=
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
    (β : Module.Basis (Fin 2) ℂ (fibreAt x₀ (lmE _ P₀.s))),
    HM5Pair P₀ P i f f₁ hft hft' (Over.homMk x₀ hx₀) fun c =>
      lineMatrix P₀.φ P₀.q x₀ hx₀ U₀ hxU₀ (hU₀ _) P₀.hQ P₀.hepi P₀.hepi' β
        (endLin (R := Polynomial ℂ) _ (c 1))

open Classical in
/-- **The reference of a (type, sign, sign)**: `refConfig (Config.ofPencil P₀ c₀ c₁) a₀ (N₀ c₀)`
with `c₀ = b₀` or `negBasis b₀` according to `s₀`, `c₁ = b₁` or `negBasis b₁` according to `s₁`;
the configuration of `(b₀, b₁)` when the signed pair is not a normal form. -/
def refSel (P : PencilAt X L n x) (d : ℕ) (f f₁ : Polynomial ℂ)
    (b₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily P.φ P.q))))
    (b₁ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamilyInfty P.φ P.q))))
    (hnf : Count.NormalForms P.hQ P.φ P.q P.hepi P.hepi' b₀ f b₁ f₁ d)
    [(kernel (pencilFamily P.φ P.q)).IsQuasicoherent]
    [(kernel (pencilFamilyInfty P.φ P.q)).IsQuasicoherent]
    (hft : (kernel (pencilFamily P.φ P.q)).IsFiniteType) (a₀ : unitOver ⟶ X)
    (N₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily P.φ P.q))) →
      Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) (s₀ s₁ : Bool) : Config X :=
  if h : Count.NormalForms P.hQ P.φ P.q P.hepi P.hepi' (cond s₀ b₀ (negBasis b₀)) f
      (cond s₁ b₁ (negBasis b₁)) f₁ d then
    refConfig (Config.ofPencil P.φ P.q P.hQ P.hepi P.hepi'
      (endLin (R := Polynomial ℂ) _ (cond s₀ b₀ (negBasis b₀) 1))
      (endLin (R := Polynomial ℂ) _ (cond s₁ b₁ (negBasis b₁) 1)) d h.2.2.2.2.2.2.2 hft)
      a₀ (N₀ (cond s₀ b₀ (negBasis b₀)))
  else
    refConfig (Config.ofPencil P.φ P.q P.hQ P.hepi P.hepi' (endLin (R := Polynomial ℂ) _ (b₀ 1))
      (endLin (R := Polynomial ℂ) _ (b₁ 1)) d hnf.2.2.2.2.2.2.2 hft) a₀ (N₀ b₀)

theorem refSel_m (P : PencilAt X L n x) (d : ℕ) (f f₁ : Polynomial ℂ)
    (b₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily P.φ P.q))))
    (b₁ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamilyInfty P.φ P.q))))
    (hnf : Count.NormalForms P.hQ P.φ P.q P.hepi P.hepi' b₀ f b₁ f₁ d)
    [(kernel (pencilFamily P.φ P.q)).IsQuasicoherent]
    [(kernel (pencilFamilyInfty P.φ P.q)).IsQuasicoherent]
    (hft : (kernel (pencilFamily P.φ P.q)).IsFiniteType) (a₀ : unitOver ⟶ X)
    (N₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily P.φ P.q))) →
      Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) (s₀ s₁ : Bool) :
    (refSel P d f f₁ b₀ b₁ hnf hft a₀ N₀ s₀ s₁).m = d := by
  unfold refSel
  split_ifs <;> rfl

/-- Every signed reference produced by `locusRelation_of_type` is one of the `refSel`. -/
theorem exists_refSel_eq (P : PencilAt X L n x) (d : ℕ) (f f₁ : Polynomial ℂ)
    (b₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily P.φ P.q))))
    (b₁ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamilyInfty P.φ P.q))))
    (hnf : Count.NormalForms P.hQ P.φ P.q P.hepi P.hepi' b₀ f b₁ f₁ d)
    [(kernel (pencilFamily P.φ P.q)).IsQuasicoherent]
    [(kernel (pencilFamilyInfty P.φ P.q)).IsQuasicoherent]
    (hft : (kernel (pencilFamily P.φ P.q)).IsFiniteType) (a₀ : unitOver ⟶ X)
    (N₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily P.φ P.q))) →
      Matrix (Fin 2) (Fin 2) (Polynomial ℂ))
    (c₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily P.φ P.q))))
    (c₁ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamilyInfty P.φ P.q))))
    (hc₀ : c₀ ∈ ({b₀, negBasis b₀} : Set _)) (hc₁ : c₁ ∈ ({b₁, negBasis b₁} : Set _))
    (hc : Count.NormalForms P.hQ P.φ P.q P.hepi P.hepi' c₀ f c₁ f₁ d) :
    ∃ s₀ s₁ : Bool, refSel P d f f₁ b₀ b₁ hnf hft a₀ N₀ s₀ s₁ =
      refConfig (Config.ofPencil P.φ P.q P.hQ P.hepi P.hepi' (endLin (R := Polynomial ℂ) _ (c₀ 1))
        (endLin (R := Polynomial ℂ) _ (c₁ 1)) d hc.2.2.2.2.2.2.2 hft) a₀ (N₀ c₀) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc₀ hc₁
  rcases hc₀ with rfl | rfl <;> rcases hc₁ with rfl | rfl
  · exact ⟨true, true, by unfold refSel; split_ifs with h0 <;> first | exact absurd hc h0 | rfl⟩
  · exact ⟨true, false, by unfold refSel; split_ifs with h0 <;> first | exact absurd hc h0 | rfl⟩
  · exact ⟨false, true, by unfold refSel; split_ifs with h0 <;> first | exact absurd hc h0 | rfl⟩
  · exact ⟨false, false, by unfold refSel; split_ifs with h0 <;> first | exact absurd hc h0 | rfl⟩

end Defs

section Assembly

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L] {n : ℕ}
  (hdim : topologicalKrullDim X.left = 2) (hamp : Scheme.Modules.IsAmple X.left L)
  (hn : 2 ≤ n) (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
  (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
    c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
      (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
      Faltings.picZero ℂ X)

include hdim hamp hn hh0 hNS

/-- The two families of kernels of a pencil over `x` are quasi-coherent, the first of finite
type (`PencilChart.pencilChart_lmE`: both are finite locally free). -/
theorem kernel_props {x : X.left} (P : PencilAt X L n x) :
    (kernel (pencilFamily P.φ P.q)).IsQuasicoherent ∧
      (kernel (pencilFamilyInfty P.φ P.q)).IsQuasicoherent ∧
      (kernel (pencilFamily P.φ P.q)).IsFiniteType := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsLocallyNoetherian (fam X) :=
    LocallyOfFiniteType.isLocallyNoetherian (famX X ≫ X.hom)
  obtain ⟨h₀, h₁, -⟩ := pencilChart_lmE hdim hamp n hn hh0 hNS P.t P.D P.K P.hKc P.s P.hD P.hs
    P.q P.φ P.hq P.hφ
  have c₀ : (kernel (pencilFamily P.φ P.q)).IsCoherent :=
    @Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFiniteLocallyFree _ _ _
      (SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree _ _ (hM := h₀))
  have c₁ : (kernel (pencilFamilyInfty P.φ P.q)).IsCoherent :=
    @Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFiniteLocallyFree _ _ _
      (SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree _ _ (hM := h₁))
  have e₀ := Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent
    (kernel (pencilFamily P.φ P.q))
  have e₁ := Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent
    (kernel (pencilFamilyInfty P.φ P.q))
  exact ⟨e₀.1, e₁.1, e₀.2⟩

/-- **`SpectralTypes` from M5 at `x`.** References indexed by (realised type, sign of `Y₀`, sign
of `Y₁`), `e = -1`, `f` the reference's polynomial (`monicOf f` is the type's); every pencil over
`x` gets `LocusRelation` from `Reconstruct.locusRelation_of_type` and normal forms of the
reference's order from `Normalise.normalisationTypes_refZ`. -/
theorem spectralTypes_of_m5At (x : X.left) (hM : M5At X L n x) :
    Count.SpectralTypes X L n x := by
  obtain ⟨I, hI, m, g, hT⟩ := normalisationTypes_refZ hdim hamp hn hh0 hNS x
  let J := {i : I // ∃ P : PencilAt X L n x,
    IsNormalisedOfType L (refZ X L n x) n (m i, g i) P.hQ P.φ P.q}
  choose P₀ hT₀ using fun k : J => k.2
  have hF : ∀ k : J, ∃ (b₀ : Module.Basis (Fin 2) (Polynomial ℂ)
      (End (kernel (pencilFamily (P₀ k).φ (P₀ k).q)))) (f : Polynomial ℂ)
      (b₁ : Module.Basis (Fin 2) (Polynomial ℂ)
        (End (kernel (pencilFamilyInfty (P₀ k).φ (P₀ k).q)))) (f₁ : Polynomial ℂ),
      Count.NormalForms (P₀ k).hQ (P₀ k).φ (P₀ k).q (P₀ k).hepi (P₀ k).hepi' b₀ f b₁ f₁
        (m k.1) ∧ monicOf f = g k.1 := fun k => by
    obtain ⟨_, _, _, _, b₀, f, b₁, f₁, hnf, hmon⟩ := hT₀ k
    exact ⟨b₀, f, b₁, f₁, hnf, hmon⟩
  choose b₀ f b₁ f₁ hnf hmon using hF
  have hK := fun k : J => kernel_props hdim hamp hn hh0 hNS (P₀ k)
  have hpt : ∀ k : J, ∃ (x₀ : Spec (.of ℂ) ⟶ X.left) (_ : x₀ ≫ X.hom = 𝟙 _)
      (U₀ : X.left.Opens), Set.range x₀.base ⊆ U₀ ∧
      ∀ D' : ClosedPoint
        (Stacks.RegularSectionSequence.zeroScheme X.left L (P₀ k).t).subscheme →₀ ℤ,
        IsZero ((Scheme.Modules.pullback U₀.ι).obj (pushedLineBundle L (P₀ k).t D')) :=
    fun k => by
      obtain ⟨x₀, hx₀, U₀, hxU₀, hU₀, -⟩ :=
        Theta.exists_point_off_curve_twoStep hdim L hamp n hn hh0 hNS (P₀ k).t
      exact ⟨x₀, hx₀, U₀, hxU₀, hU₀⟩
  choose x₀ hx₀ U₀ hxU₀ hU₀ using hpt
  have hV := fun k : J => finrank_fibreAt_lmE hdim hamp n hn hh0 hNS (P₀ k).t (P₀ k).D (P₀ k).K
    (P₀ k).hKc (P₀ k).s (P₀ k).hD (P₀ k).hs (P₀ k).h2 (P₀ k).q (P₀ k).φ (P₀ k).hq (P₀ k).hφ
    (x₀ k)
  let β : ∀ k : J, Module.Basis (Fin 2) ℂ (fibreAt (x₀ k) (lmE _ (P₀ k).s)) := fun k =>
    haveI := Module.finite_of_finrank_eq_succ (hV k)
    Module.finBasisOfFinrankEq ℂ _ (hV k)
  let N₀ := fun (k : J)
      (c : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily (P₀ k).φ (P₀ k).q))))
      => lineMatrix (P₀ k).φ (P₀ k).q (x₀ k) (hx₀ k) (U₀ k) (hxU₀ k) (hU₀ k _) (P₀ k).hQ
        (P₀ k).hepi (P₀ k).hepi' (β k) (endLin (R := Polynomial ℂ) _ (c 1))
  let C : J × Bool × Bool → Config X := fun k =>
    haveI := (hK k.1).1
    haveI := (hK k.1).2.1
    refSel (P₀ k.1) (m k.1.1) (f k.1) (f₁ k.1) (b₀ k.1) (b₁ k.1) (hnf k.1) (hK k.1).2.2
      (Over.homMk (x₀ k.1) (hx₀ k.1)) (N₀ k.1) k.2.1 k.2.2
  refine ⟨J × Bool × Bool, inferInstance, C, fun k => f k.1, -1, ?_⟩
  intro t _ _ _ _ D K hKc s hD hs h2 hdeg hg hZ₀ r j q w hS φ hq hφ _ _ hQ h h'
  obtain ⟨i, φ', hφ', hN⟩ := hT t D K hKc s hD hs h2 hdeg hg hZ₀ j q w hS φ hq hφ hQ h h'
  obtain ⟨_, _, h₁, h₁', c₀', f', c₁', f₁', hnf', _⟩ := id hN
  let P' : PencilAt X L n x :=
    { t := t, D := D, K := K, hKc := hKc, s := s, hD := hD, hs := hs, h2 := h2, hdeg := hdeg,
      hg := hg, datum := hZ₀, m := r, j := j, q := q, w := w, hS := hS, φ := φ', hq := hq,
      hφ := hφ', hQ := hQ, hepi := h₁, hepi' := h₁' }
  have hN' : IsNormalisedOfType L (refZ X L n x) n (m i, g i) P'.hQ P'.φ P'.q := hN
  let k : J := ⟨i, P', hN'⟩
  obtain ⟨hq₀, hq₁, hft⟩ := kernel_props hdim hamp hn hh0 hNS P'
  have := (hK k).1
  have := (hK k).2.1
  have hZ : zSet L P'.φ P'.q ⊆ zSet L (P₀ k).φ (P₀ k).q := by
    rw [hN'.2.1, (hT₀ k).2.1]
  obtain ⟨c₀, hc₀, c₁, hc₁, hc, hLR⟩ := locusRelation_of_type hdim hamp n hn hh0 hNS (P₀ k).t
    (P₀ k).D (P₀ k).K (P₀ k).hKc (P₀ k).s (P₀ k).hD (P₀ k).hs (P₀ k).h2 (P₀ k).j (P₀ k).q
    (P₀ k).w (P₀ k).hS (P₀ k).hq (P₀ k).φ (P₀ k).hφ (P₀ k).hdeg (P₀ k).hg (P₀ k).hQ
    (P₀ k).hepi (P₀ k).hepi' P'.t P'.D P'.K P'.hKc P'.s P'.hD P'.hs P'.h2 P'.j P'.q P'.w P'.hS
    P'.hq P'.φ P'.hφ P'.hdeg P'.hg P'.hQ P'.hepi P'.hepi'
    (m i, g i) (b₀ k) (f k) (b₁ k) (f₁ k) (hnf k) (hmon k) _ hN' hZ (hK k).2.2 hft
    (Over.homMk (x₀ k) (hx₀ k)) (N₀ k)
    (hM (m i, g i) (P₀ k) (hT₀ k) P' hN' (f k) (f₁ k) (b₀ k) (b₁ k) (hnf k) (hmon k)
      (hK k).2.2 hft (x₀ k) (hx₀ k) (U₀ k) (hxU₀ k) (hU₀ k) (β k))
  obtain ⟨s₀, s₁, e⟩ := exists_refSel_eq (P₀ k) (m i) (f k) (f₁ k) (b₀ k) (b₁ k) (hnf k)
    (hK k).2.2 (Over.homMk (x₀ k) (hx₀ k)) (N₀ k) c₀ c₁ hc₀ hc₁ hc
  have hCm : (C (k, s₀, s₁)).m = m i := refSel_m _ _ _ _ _ _ _ _ _ _ _ _
  refine ⟨(k, s₀, s₁), ?_, φ', hφ', h₁, h₁', c₀', f', c₁', f₁', hCm ▸ hnf'⟩
  change Count.LocusRelation X L (refSel (P₀ k) (m i) (f k) (f₁ k) (b₀ k) (b₁ k) (hnf k)
    (hK k).2.2 (Over.homMk (x₀ k) (hx₀ k)) (N₀ k) s₀ s₁) (-1) (f k) t
  rw [e]
  exact hLR

section Corollaries

open DegreeGMinusOne IncidenceRational Rigidity

/-- **`SplitThinPoint` from M5** at every non-rational point (`Count.splitThinPoint`). -/
theorem splitThinPoint_of_m5At (hM : ∀ x : X.left, IsNonRationalPoint X x → M5At X L n x) :
    SplitThinPoint X L n :=
  Count.splitThinPoint hdim hamp hNS hn hh0 fun x hx =>
    spectralTypes_of_m5At hdim hamp hn hh0 hNS x (hM x hx)

/-- **Pencils in degree `g - 1` from M5.** On an abelian surface with `NS = ℤ[L]`, the generic
curve of `|L|` satisfies the Petri condition for pencils in every degree, given `M5At` at every
non-rational point (`Count.petri_pencils_degree_gMinusOne_of_spectralTypes`). -/
theorem petri_pencils_degree_gMinusOne_of_m5At
    (hM : ∀ x : X.left, IsNonRationalPoint X x → M5At X L n x) :
    Generically X L n (fun t =>
      IsSmoothCurveOfGenus X L t (n + 1) ∧ ∀ d : ℕ, PetriCondition' (curveOf X L t) 1 d) :=
  Count.petri_pencils_degree_gMinusOne_of_spectralTypes hdim hamp hNS hn hh0 fun x hx =>
    spectralTypes_of_m5At hdim hamp hn hh0 hNS x (hM x hx)

end Corollaries

end Assembly

end AbelianPetri.Spectral.SpectralTypesAssembly
