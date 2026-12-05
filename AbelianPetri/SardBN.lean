/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.SardDegree

/-!
# The ingredients of `Sard.ExistsBNPieces`

A Brill–Noether piece needs two things:
* **directions** (`LinearIsDirection`): every linear deformation of `C_t`, `t = Σ cᵢ bᵢ`, is
  `V(t + ε Σ uᵢ bᵢ)` for some `u ∈ ℂⁿ`, i.e. lies over the tangent vector `dualPt c u` of `𝔸ⁿ`
  at `c` (uses `H⁰(X[ε], L[ε]) = H⁰(L) ⊗ ℂ[ε]` and `H⁰(𝒪_X) = ℂ`);
* **a piece with tangents** (`PieceWithTangents`): the stratum `(r, d)` of the relative `W^r_d` over
  `|L|` as a finite-type `W → 𝔸ⁿ`, whose `ℂ`-points carry a failing `(D, K)`, and such that a
  `ℂ[ε]`-lift of the direction `u` at a point forces `𝒪(D)` to extend with its sections along
  `V(t + ε Σ uᵢ bᵢ)`.
`bnPiece_of` composes them into a `BNPiece`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AbelianPetri
namespace Sard

open InfBN Stacks.Zeta

section Directions

variable (X : Over (Spec (.of ℂ))) (L : X.left.Modules) {n : ℕ}

/-- The pullback of a global section along a morphism (unit of `f^* ⊣ f_*`). -/
noncomputable def pullbackGlobal {W Z : Scheme.{0}} (h : W ⟶ Z) (F : Z.Modules) (s : Γ(F, ⊤)) :
    Γ((Scheme.Modules.pullback h).obj F, ⊤) :=
  Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction h).unit.app F) ⊤ s

/-- `ε` as a global function on `X[ε]`. -/
noncomputable def epsFn : Γ(pullback X.hom dualStructure, ⊤) :=
  (pullback.snd X.hom dualStructure).appTop.hom
    ((Scheme.ΓSpecIso (.of (DualNumber ℂ))).inv.hom DualNumber.eps)

/-- The section `t + ε u` of `L[ε]`, `t = Σ cᵢ bᵢ`, `u = Σ uᵢ bᵢ`. -/
noncomputable def sectionEps (b : Fin n → Γ(L, ⊤)) (c u : Fin n → ℂ) : Γ(epsBundle X L, ⊤) :=
  pullbackGlobal (pullback.fst X.hom dualStructure) L (comb X L b c) +
    epsFn X • pullbackGlobal (pullback.fst X.hom dualStructure) L (comb X L b u)

variable {X L}

/-- `v` is the deformation `V(t + ε u)` of `C_t` in direction `u`. -/
def LinearDirection (b : Fin n → Γ(L, ⊤)) (c u : Fin n → ℂ)
    (v : EmbeddedFirstOrder X L (comb X L b c)) : Prop :=
  ∃ e : v.Z ≅ (Stacks.RegularSectionSequence.zeroScheme (pullback X.hom dualStructure)
      (epsBundle X L) (sectionEps X L b c u)).subscheme,
    e.hom ≫ (Stacks.RegularSectionSequence.zeroScheme (pullback X.hom dualStructure)
      (epsBundle X L) (sectionEps X L b c u)).subschemeι = v.ι

/-- A linear direction is a linear deformation. -/
theorem isLinearDeformation_of_direction {b : Fin n → Γ(L, ⊤)} {c u : Fin n → ℂ}
    {v : EmbeddedFirstOrder X L (comb X L b c)} (h : LinearDirection b c u v) :
    IsLinearDeformation v :=
  let ⟨e, he⟩ := h
  ⟨_, e, he⟩

/-- The tangent vector `u` of `𝔸ⁿ` at `c`: `xᵢ ↦ cᵢ + ε uᵢ`. -/
noncomputable def dualPt (c u : Fin n → ℂ) : Spec (.of (DualNumber ℂ)) ⟶ affSp n :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (algebraMap ℂ (DualNumber ℂ))
    fun i => algebraMap ℂ (DualNumber ℂ) (c i) + u i • DualNumber.eps))

theorem dualClosedPoint_dualPt (c u : Fin n → ℂ) :
    dualClosedPoint ≫ dualPt c u = evalPt c := by
  rw [dualPt, dualClosedPoint, ← Spec.map_comp]
  congr 1
  ext1
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · simp
  · simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp,
      Function.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X,
      MvPolynomial.eval_X]
    simp [TrivSqZeroExt.algebraMap_eq_inl]

variable (X L n)

/-- **Linear deformations are directions** of `𝔸ⁿ` (true for `X` proper and integral:
`H⁰(X[ε], L[ε]) = H⁰(L) ⊗ ℂ[ε]`, a section cutting `C_t` on the closed fibre is `λ t + ε u'` with
`λ ∈ H⁰(𝒪_X)^× = ℂ^×`, and `V(λ t + ε u') = V(t + ε λ⁻¹ u')`). -/
def LinearIsDirection : Prop :=
  IsIntegral X.left → IsProper X.hom →
  ∀ (b : Fin n → Γ(L, ⊤)), IsCoordBasis X L b → ∀ (c : Fin n → ℂ),
    IsSmoothCurveOfGenus X L (comb X L b c) (n + 1) →
    ∀ v : EmbeddedFirstOrder X L (comb X L b c), IsLinearDeformation v →
      ∃ u, LinearDirection b c u v

/-- **A Brill–Noether stratum with its tangent property**: the `BNPiece` data, with `realize`
replaced by a failing datum at each `ℂ`-point and, for each direction `u` that lifts to `W`,
extension of `𝒪(D)` along `V(t + ε u)`. -/
structure PieceWithTangents (b : Fin n → Γ(L, ⊤)) (r d : ℕ) where
  W : Scheme.{0}
  s : W ⟶ Spec (.of ℂ)
  ft : LocallyOfFiniteType s
  qc : QuasiCompact s
  p : W ⟶ affSp n
  hover : p ≫ affStr n = s
  cover : ∀ c, FailsWith X L n r d (comb X L b c) →
    ∃ w : Spec (.of ℂ) ⟶ W, w ≫ s = 𝟙 _ ∧ w ≫ p = evalPt c
  realize : ∀ (c : Fin n → ℂ) (w : Spec (.of ℂ) ⟶ W), w ≫ s = 𝟙 _ → w ≫ p = evalPt c →
    IsSmoothCurveOfGenus X L (comb X L b c) (n + 1) ∧
    ∃ (_ : IsProper (curveOf X L (comb X L b c))) (_ : Smooth (curveOf X L (comb X L b c)))
      (_ : IsCurve ℂ (curveOf X L (comb X L b c)))
      (_ : IsLocallyNoetherian
        (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme)
      (D K : ClosedPoint
        (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme →₀ ℤ),
      IsCanonicalDivisor (curveOf X L (comb X L b c)) K ∧
      IsBasePointFree (curveOf X L (comb X L b c)) D ∧
      2 ≤ h0 (curveOf X L (comb X L b c)) D ∧
      (divDeg D = d ∧ h0 (curveOf X L (comb X L b c)) D = r + 1) ∧
      ¬ Function.Injective (petriMap (curveOf X L (comb X L b c)) D K) ∧
      ∀ (u : Fin n → ℂ), (∃ ξ' : Spec (.of (DualNumber ℂ)) ⟶ W,
          dualClosedPoint ≫ ξ' = w ∧ ξ' ≫ p = dualPt c u) →
        ∀ v : EmbeddedFirstOrder X L (comb X L b c), LinearDirection b c u v →
          ExtendsWithSections v D

/-- Every stratum has a piece with tangents. -/
def ExistsPiecesWithTangents : Prop :=
  ∀ b : Fin n → Γ(L, ⊤), IsCoordBasis X L b → ∀ r d : ℕ, 1 ≤ r →
    Nonempty (PieceWithTangents X L n b r d)

variable {X L n}

/-- **A piece with tangents in degree `d < n` is a `BNPiece`**, given that linear deformations are
directions. -/
noncomputable def bnPiece_of [hi : IsIntegral X.left] [hp : IsProper X.hom]
    (hA : LinearIsDirection X L n) {b : Fin n → Γ(L, ⊤)} (hb : IsCoordBasis X L b) {r d : ℕ}
    (hd : d < n) (F : PieceWithTangents X L n b r d) : BNPiece X L n b r d where
  W := F.W
  s := F.s
  ft := F.ft
  qc := F.qc
  p := F.p
  hover := F.hover
  cover := F.cover
  realize c w hws hwp hl := by
    obtain ⟨hs, i1, i2, i3, i4, D, K, hK, hD, h2, hdeg, hni, hext⟩ := F.realize c w hws hwp
    refine ⟨hs, i1, i2, i3, i4, D, K, hK, hD, h2, by omega, hni, fun v hv => ?_⟩
    obtain ⟨u, hu⟩ := hA hi hp b hb c hs v hv
    obtain ⟨ξ', h1, h2'⟩ := hl (dualPt c u) (by rw [dualClosedPoint_dualPt, hwp])
    exact hext u ⟨ξ', h1, h2'⟩ v hu

/-- **`ExistsBNPieces` from its two ingredients.** -/
theorem existsBNPieces_of [IsIntegral X.left] [IsProper X.hom]
    (hA : LinearIsDirection X L n) (hP : ExistsPiecesWithTangents X L n) :
    ExistsBNPieces X L n := fun b hb r d hr hd =>
  let ⟨F⟩ := hP b hb r d hr
  ⟨bnPiece_of hA hb hd F⟩

end Directions

end Sard
end AbelianPetri

namespace AbelianPetri

/-- The named statements left about `(X, L, n)`: `h⁰` of line bundles and the degree bound are
proved, the Brill–Noether pieces reduced to their tangent data. -/
def SurfaceBackground62 (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ) : Prop :=
  CanSeq.CokernelPairing X L ∧ BasePointsClosed X L ∧ BaseLengthBound X L n ∧
    KLTranslations X L n ∧ Sard.LinearIsDirection X L n ∧ Sard.ExistsPiecesWithTangents X L n ∧
    Sard.Pareschi18NormalSpan X L n

/-- **The thesis's theorem from 8 named statements.** -/
theorem mainTheorem_of_62 (hT : Sard.TrivialH0)
    (hX : ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
      topologicalKrullDim X.left = 2 →
      ∀ (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L],
      Scheme.Modules.IsAmple X.left L →
      ∀ n : ℕ, 2 ≤ n → Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n →
      (∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) →
      SurfaceBackground62 X L n) :
    MainTheorem :=
  mainTheorem_of_61 Sard.Deg.degreeBound hT fun X _ _ hdim L _ hamp n hn hh0 hNS => by
    obtain ⟨hc, hcl, hlen, hK, hA, hP, hp⟩ := hX X hdim L hamp n hn hh0 hNS
    exact ⟨hc, hcl, hlen, hK, Sard.existsBNPieces_of hA hP, Sard.lineBundleH0 X L, hp⟩

end AbelianPetri
