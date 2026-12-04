/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.LMBundleMaps

/-!
# Homogeneous kernels: Proposizione 3.3 and the end of chapter 3

* `translate X a = 𝟙 + a`, the translation by a `ℂ`-point (as `Stacks.Groupoids.translate`,
  without commutativity); `IsHomogeneous X F`: `t_a^* F ≅ F` for every `ℂ`-point `a`.
* **Proposizione 3.3** (`prop_3_3`, proved): for every nonzero
  `φ : E_{C,A} → i_*(A^∨ ⊗ K_C)`, `ker φ` is homogeneous. From Proposizione 3.1 `φ` is onto, so
  by the Lemma on p. 20 `ker φ` is μ_H-semistable; `c₁(ker φ) · H = 0` and `χ(ker φ) = 0`
  are computed, and Mukai (Proposizioni 4.14, 4.6) gives homogeneity
  (`MukaiKernelHomogeneous`).
* `homIsOne_of` (proved): chapter 3's conclusion `HomIsOne` from Proposizione 3.3 and
  `HomFromHomogeneousKernels`, which is Proposizioni 3.14, 3.15, Corollario 3.16, the
  simplicity of `E_{C,A}` and `hom = dim Hom(E, i_*(A^∨ ⊗ K_C))`.

**The step to check in Proposizione 3.15.** The iteration `E^{(1)}, E^{(2)}, …` stops because
`λ(E^{(k)}) = λ(E) - k χ(E)` (`AbelianPetri.lam_extension`, with
`AbelianPetri.card_le_of_extension_stable` for the bound). It needs each non-split
`E^{(k)}` to be μ_H-stable "per gli argomenti della proposizione 2.3", but that argument
extends `E` by `⊕ αᵢ` with *distinct* `αᵢ ∈ Pic⁰`, and here every summand is `𝒪_X`. This is
the point `HomFromHomogeneousKernels` carries.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Zeta
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace AbelianPetri

/-- The translation `t_a = 𝟙 + a : X ⟶ X` by a `ℂ`-point `a`. -/
noncomputable def translate (X : Over (Spec (.of ℂ))) [GrpObj X]
    (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) : X ⟶ X :=
  𝟙 X * (toUnit X ≫ a)

/-- `F` is **homogeneous**: `t_a^* F ≅ F` for every `ℂ`-point `a` of `X`. -/
def IsHomogeneous (X : Over (Spec (.of ℂ))) [GrpObj X] (F : X.left.Modules) : Prop :=
  ∀ a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X,
    Nonempty ((Scheme.Modules.pullback (translate X a).left).obj F ≅ F)

section

variable (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ)

/-- **Mukai, Proposizioni 4.14 and 4.6, for `ker φ`.** A μ_H-semistable sheaf with
`λ = 0` is semi-homogeneous (4.14), and a semi-homogeneous sheaf with trivial determinant is
homogeneous (4.6); `det(ker φ) = det E ⊗ det(i_* L)^{-1} = 𝒪_X(C) ⊗ 𝒪_X(-C)`. Here
`λ = 0` is `c₁ · H = 0` and `χ = 0` (with `NS(X) = ℤ c₁(H)`). -/
def MukaiKernelHomogeneous : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections),
    IsBasePointFree (curveOf X L t) D → IsLMData L t D s →
    ∀ φ : lmE _ s ⟶ pushedLineBundle L t (K - D), Epi φ →
      IsMuSemistable X L (kernel φ) → degH X L (kernel φ) = 0 → chi X (kernel φ) = 0 →
      IsHomogeneous X (kernel φ)

/-- **Proposizioni 3.14, 3.15, Corollario 3.16**, with the simplicity of `E_{C,A}` and the count
of the hom: if `χ(E_{C,A}) > 0` and every nonzero `φ : E → i_*(A^∨ ⊗ K_C)` has homogeneous
kernel, every such `φ` is the canonical map up to a scalar, so the hom is one dimensional. -/
def HomFromHomogeneousKernels : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections),
    IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
    2 ≤ h0 (curveOf X L t) D → IsLMData L t D s → 0 < chi X (lmE _ s) →
    (∀ φ : lmE _ s ⟶ pushedLineBundle L t (K - D), φ ≠ 0 → IsHomogeneous X (kernel φ)) →
    homTwist L t D K s = 1

variable {X L n}

/-- **Proposizione 3.3.** For every nonzero `φ : E_{C,A} → i_*(A^∨ ⊗ K_C)`, `ker φ` is
homogeneous. -/
theorem prop_3_3 (hdiv : DegreeDivisible X L) (hχ : 0 < chi X L)
    (hE : LMStableE X L n) (hK : ElementaryKernel X L n) (hBog : BogomolovSemistable X L)
    (hImg : ImageOnCurve X L) (hM : MukaiKernelHomogeneous X L)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (hg : genus (curveOf X L t) = n + 1)
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hφ : φ ≠ 0) :
    IsHomogeneous X (kernel φ) := by
  have hepi := prop_3_1 X L n hdiv hχ hE hK hBog hImg t hg D K hKc s hD hs φ hφ
  have hss := kernel_isMuSemistable X L n hdiv hχ hE hK t D (K - D) s hD hs φ hepi
  obtain ⟨-, hdeg, -, hchiE⟩ := hE t D s hD hs
  obtain ⟨-, -, -, hkdeg, hkchi⟩ := hK t D (K - D) s hD hs φ hepi
  have hKdeg : divDeg K = 2 * (n : ℤ) := by rw [hKc.1, hg]; push_cast; ring
  refine hM t D K s hD hs φ hepi hss (by rw [hkdeg, hdeg, sub_self]) ?_
  rw [hkchi, hchiE, divDeg_sub, hKdeg]; ring

/-- **Chapter 3's conclusion**, `HomIsOne`, from Proposizione 3.3 and
`HomFromHomogeneousKernels`. -/
theorem homIsOne_of (hdim : topologicalKrullDim X.left = 2) (hAdj : Adjunction X L n)
    (hχn : chi X L = n) (hn : 2 ≤ n)
    (hdiv : DegreeDivisible X L)
    (hE : LMStableE X L n) (hK : ElementaryKernel X L n) (hBog : BogomolovSemistable X L)
    (hImg : ImageOnCurve X L) (hM : MukaiKernelHomogeneous X L)
    (hH : HomFromHomogeneousKernels X L) : HomIsOne X L n := by
  intro t _ _ _ _ D K hKc hD h2 hdeg s hs
  have hg : genus (curveOf X L t) = n + 1 :=
    (hAdj t (ne_zero_of_isCurve X L hdim t) inferInstance).2
  have hχ : 0 < chi X L := by rw [hχn]; exact_mod_cast (by omega : 0 < n)
  refine hH t D K s hKc hD h2 hs ?_ fun φ hφ =>
    prop_3_3 hdiv hχ hE hK hBog hImg hM t hg D K hKc s hD hs φ hφ
  obtain ⟨-, -, -, hchiE⟩ := hE t D s hD hs
  rw [hchiE]; omega

end

/-- The named statements about one polarised surface, at the finest grain so far. -/
def SurfaceBackgroundFine (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ) : Prop :=
  Adjunction X L n ∧ chi X L = n ∧ DegreeDivisible X L ∧ BogomolovSemistable X L ∧
    LazarsfeldMukaiStable X L n ∧ LMStableE X L n ∧ ElementaryKernel X L n ∧
    ImageOnCurve X L ∧ MukaiKernelHomogeneous X L ∧ HomFromHomogeneousKernels X L ∧
    InfinitesimalCriterion X L n

/-- **The thesis's theorem from the finest named statements.** -/
theorem mainTheorem_of_fine (hBPR : BasePointRemoval) (hfin : RRSpaceFinite)
    (hX : ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
      topologicalKrullDim X.left = 2 →
      ∀ (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L],
      Scheme.Modules.IsAmple X.left L →
      ∀ n : ℕ, 2 ≤ n → Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n →
      (∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) →
      SurfaceBackgroundFine X L n) :
    MainTheorem :=
  mainTheorem_of hBPR hfin fun X _ _ hdim L _ hamp n hn hh0 hNS => by
    obtain ⟨hAdj, hχ, hdiv, hBog, hLM, hE, hK, hImg, hM, hH, h1⟩ :=
      hX X hdim L hamp n hn hh0 hNS
    exact ⟨hAdj, hLM, hBog, hχ, h1, homIsOne_of hdim hAdj hχ hn hdiv hE hK hBog hImg hM hH⟩

end AbelianPetri
