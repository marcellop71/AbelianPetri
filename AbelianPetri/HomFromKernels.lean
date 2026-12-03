/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Homogeneous
import AbelianPetri.RRFinite
import AbelianPetri.BasePoints

/-!
# Proposizioni 3.14, 3.15 and Corollario 3.16

`HomFromHomogeneousKernels` split along the thesis, and derived (`homFromHomogeneousKernels_of`):

* `CanonicalMap` (Costruzione, p. 8): the canonical `E_{C,A} → i_*(A^∨ ⊗ K_C)`, onto and nonzero;
* `Prop314` (Proposizione 3.14, with Mukai's 4.10): if `χ(E) ≠ 0`, every `ker φ` is unipotent;
* `ExtensionStable`: the claim Proposizione 3.15 cites from 2.3. A non-split extension
  `0 → 𝒪_X^m → F → E_{C,A} → 0` is `𝒪_X^k ⊕ F''` with `k < m` and `F''` μ_H-stable.
  Proposizione 2.3 proves its analogue for extensions by `⊕ αᵢ` with *distinct*
  `αᵢ ∈ Pic⁰(X)`; here every summand is `𝒪_X`, so 2.3 does not apply as cited. It does hold,
  by a direct argument (sketch, not yet formalised):
  write `F = 𝒪^k ⊕ F''`, `F''` an extension by `V' ⊗ 𝒪` with `V'^∨ → Ext¹(E, 𝒪)` injective,
  so `μ(F'') = H²/(rk E + m') > 0`. For `G ⊆ F''` saturated of smaller rank, `G₁ = G ∩ V' ⊗ 𝒪`,
  `G₂` its image in `E`: if `G₂ = 0` or `rk G₂ < rk E`, stability of `E` with `NS = ℤH`
  (as on p. 20) gives `c₁(G) · H ≤ 0`. If `rk G₂ = rk E`, the only bad case is
  `c₁(G₁) · H = 0`, `c₁(G₂) = c₁(E)`; then `G₁ = W ⊗ 𝒪` (`W ⊊ V'`), `F''/G` is an extension of
  the 0-dimensional `E/G₂` by `(V'/W) ⊗ 𝒪`, split (`Ext¹(𝒪_Z, 𝒪) = 0` on a surface), so
  torsion-freeness forces `G₂ = E` and the pushed-out class in `Ext¹(E, (V'/W) ⊗ 𝒪)` vanishes,
  against the injectivity of `V'^∨ → Ext¹(E, 𝒪)`;
* `Prop315` (the rest of Proposizione 3.15, *given* `ExtensionStable`): if `χ(E) > 0` and
  `ker φ` is homogeneous and unipotent, then `φ = e ≫ can` for a nonzero endomorphism `e`;
* `StableIsSimple`: a nonzero endomorphism of a μ_H-stable sheaf is an isomorphism;
* `HomCount`: if every nonzero `φ` is `e ≫ can` and `End(E)` is a division algebra, the hom is
  one dimensional (`End(E) = ℂ`, `ℂ` algebraically closed).

`IsUnipotent`: an iterated extension of copies of `𝒪_X`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Zeta

namespace AbelianPetri

/-- **Unipotent** sheaves: iterated extensions of `𝒪_X`. -/
inductive IsUnipotent {Y : Scheme.{0}} : Y.Modules → Prop
  | zero {F : Y.Modules} : IsZero F → IsUnipotent F
  | ext {F G : Y.Modules} (ι : G ⟶ F) : Mono ι → IsUnipotent G →
      Nonempty (cokernel ι ≅ SheafOfModules.unit _) → IsUnipotent F

/-- The trivial sheaf `𝒪_X^m`, as an object of `X.Modules`. -/
noncomputable abbrev trivialSheaf (Y : Scheme.{0}) (m : ℕ) : Y.Modules :=
  SheafOfModules.free (Fin m)

section

variable (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- **The canonical map** `E_{C,A} → i_*(A^∨ ⊗ K_C)` of the Costruzione (dual of the defining
sequence; `𝓔xt¹(i_* A, 𝒪_X) = i_*(A^∨ ⊗ K_C)`), onto and nonzero. -/
def CanonicalMap : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections),
    IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
    IsLMData L t D s →
    ∃ can : lmE _ s ⟶ pushedLineBundle L t (K - D), Epi can ∧ can ≠ 0

/-- **Proposizione 3.14.** If `χ(E_{C,A}) ≠ 0` (and every kernel is homogeneous, 3.3), every
`ker φ` is unipotent (of rank `h⁰(A)`). -/
def Prop314 : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections),
    IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
    IsLMData L t D s → chi X (lmE _ s) ≠ 0 →
    (∀ φ : lmE _ s ⟶ pushedLineBundle L t (K - D), φ ≠ 0 → IsHomogeneous X (kernel φ)) →
    ∀ φ : lmE _ s ⟶ pushedLineBundle L t (K - D), φ ≠ 0 → IsUnipotent (kernel φ)

/-- **The claim Proposizione 3.15 takes from 2.3**: a non-split extension of `E_{C,A}` by
`𝒪_X^m` is `𝒪_X^k ⊕ F''` with `k < m` and `F''` μ_H-stable. -/
def ExtensionStable : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections),
    IsBasePointFree (curveOf X L t) D → IsLMData L t D s → 0 < chi X (lmE _ s) →
    ∀ (m : ℕ) (F : X.left.Modules) (f : trivialSheaf X.left m ⟶ F) (g : F ⟶ lmE _ s)
      (w : f ≫ g = 0), (ShortComplex.mk f g w).ShortExact →
      IsEmpty (ShortComplex.mk f g w).Splitting →
      ∃ k < m, ∃ F'' : X.left.Modules,
        Nonempty (F ≅ trivialSheaf X.left k ⊞ F'') ∧ IsMuStable X L F''

/-- **Proposizione 3.15, given `ExtensionStable`.** If `χ(E_{C,A}) > 0` and `ker φ` is
homogeneous and unipotent, `φ` is the canonical map composed with a nonzero endomorphism. -/
def Prop315 : Prop :=
  ExtensionStable X L →
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections),
    IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
    IsLMData L t D s → 0 < chi X (lmE _ s) →
    ∀ can : lmE _ s ⟶ pushedLineBundle L t (K - D), Epi can →
    ∀ φ : lmE _ s ⟶ pushedLineBundle L t (K - D), φ ≠ 0 →
      IsHomogeneous X (kernel φ) → IsUnipotent (kernel φ) →
      ∃ e : lmE _ s ⟶ lmE _ s, e ≠ 0 ∧ φ = e ≫ can

/-- **Stable sheaves are simple**: a nonzero endomorphism of a μ_H-stable sheaf is an
isomorphism. -/
def StableIsSimple : Prop :=
  ∀ (F : X.left.Modules), IsMuStable X L F → ∀ e : F ⟶ F, e ≠ 0 → IsIso e

/-- **The count**: if every nonzero `φ : E → i_*(A^∨ ⊗ K_C)` is `e ≫ can` with `can ≠ 0`, and
every nonzero endomorphism of `E` is invertible, then
`hom(E, i_*(A^∨ ⊗ K_C)) = dim End(E) = 1`. -/
def HomCount : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections),
    IsLMData L t D s →
    ∀ can : lmE _ s ⟶ pushedLineBundle L t (K - D), can ≠ 0 →
    (∀ φ : lmE _ s ⟶ pushedLineBundle L t (K - D), φ ≠ 0 → ∃ e, φ = e ≫ can) →
    (∀ e : lmE _ s ⟶ lmE _ s, e ≠ 0 → IsIso e) →
    homTwist L t D K s = 1

variable {X L}

/-- `HomFromHomogeneousKernels` from Proposizioni 3.14, 3.15 and the facts above. -/
theorem homFromHomogeneousKernels_of {n : ℕ} (hE : LMStableE X L n)
    (hcan : CanonicalMap X L) (h314 : Prop314 X L) (hext : ExtensionStable X L)
    (h315 : Prop315 X L) (hsimple : StableIsSimple X L) (hcount : HomCount X L) :
    HomFromHomogeneousKernels X L := by
  intro t _ _ _ _ D K s hKc hD _ hs hχE hhom
  obtain ⟨can, hcanepi, hcan0⟩ := hcan t D K s hKc hD hs
  have hstab := (hE t D s hD hs).1
  have hunip := h314 t D K s hKc hD hs hχE.ne' hhom
  refine hcount t D K s hs can hcan0 (fun φ hφ => ?_) (fun e he => hsimple _ hstab e he)
  obtain ⟨e, -, he⟩ := h315 hext t D K s hKc hD hs hχE can hcanepi φ hφ (hhom φ hφ) (hunip φ hφ)
  exact ⟨e, he⟩

end

/-- The named statements about one polarised surface, with chapter 3 split. -/
def SurfaceBackgroundFiner (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ) : Prop :=
  Adjunction X L n ∧ chi X L = n ∧ DegreeDivisible X L ∧ BogomolovSemistable X L ∧
    LazarsfeldMukaiStable X L n ∧ LMStableE X L n ∧ ElementaryKernel X L n ∧
    ImageOnCurve X L ∧ MukaiKernelHomogeneous X L ∧ CanonicalMap X L ∧ Prop314 X L ∧
    ExtensionStable X L ∧ Prop315 X L ∧ StableIsSimple X L ∧ HomCount X L ∧
    InfinitesimalCriterion X L n

/-- **The thesis's theorem from the named statements, chapter 3 split** (the curve statements
`RRSpaceFinite` and `BasePointRemoval` are proved: `AbelianPetri.rrSpaceFinite`,
`AbelianPetri.basePointRemoval`). -/
theorem mainTheorem_of_finer
    (hX : ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
      topologicalKrullDim X.left = 2 →
      ∀ (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L],
      Scheme.Modules.IsAmple X.left L →
      ∀ n : ℕ, 2 ≤ n → Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n →
      (∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) →
      SurfaceBackgroundFiner X L n) :
    MainTheorem :=
  mainTheorem_of_fine basePointRemoval rrSpaceFinite fun X _ _ hdim L _ hamp n hn hh0 hNS => by
    obtain ⟨hAdj, hχ, hdiv, hBog, hLM, hE, hK, hImg, hM, hcan, h314, hext, h315, hsimple,
      hcount, h1⟩ := hX X hdim L hamp n hn hh0 hNS
    exact ⟨hAdj, hχ, hdiv, hBog, hLM, hE, hK, hImg, hM,
      homFromHomogeneousKernels_of hE hcan h314 hext h315 hsimple hcount, h1⟩

end AbelianPetri
