/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.NoLineBundle

/-!
# The Petri condition on the generic curve of |L| (thesis, chapters 1 and 3)

Part 2 of `MainTheorem`, and then the whole theorem, proved from named statements.

What chapters 1 and 3 prove is the **base case**: on the generic `C ∈ |H|`, for a
base-point-free `A` with `h⁰(A) ≥ 2` and `deg A < g - 1` (that is, `χ(E_{C,A}) > 0`), the
Petri map is injective (`GenericPetriBasePointFree`). Its proof in the thesis:

* chapter 1 (Proposizione 1.8 [Pareschi], Corollario 1.9, Lemma 1.10): if `μ₀(C, A)` is not
  injective for the generic `C`, `E_{C,A}` has a nonzero endomorphism that is not a scalar,
  whose kernel is a subsheaf `φ`;
* chapter 3 (Proposizioni 3.3, 3.14, 3.15, Corollario 3.16), with Mukai's results of
  chapter 4: `ker φ` is homogeneous, then trivial, against `χ(E) > 0`.

The two chapters meet in one number, `hom(E_{C,A}, i_*(A^∨ ⊗ K_C))` (`homTwist`, computed as
`h⁰(C, 𝒪_C(K - D) ⊗ i^* E^∨)`: `E` is locally free and `i^* ⊣ i_*`):

* `HomIsOne` (chapter 3, Corollario 3.16): it is `1` on every smooth `C ∈ |H|` when
  `deg A < g - 1`;
* `InfinitesimalCriterion` (chapter 1, Corollario 1.9 with Lemma 1.10): if it is `1` on every
  smooth `C ∈ |H|`, the Petri map is injective on the generic one.

`genericPetri_of` composes them. Everything around the base case is proved:
`AbelianPetri.petri_of_base_case` extends it to every `A` with `deg A ≠ g - 1`, which also
covers the two cases the thesis leaves implicit (`d > g - 1`, and base-point removal landing in
degree `g - 1`).
-/

open AlgebraicGeometry CategoryTheory Stacks.Zeta

namespace AbelianPetri

/-- **The base case, chapters 1 and 3** (Proposizione 3.2 for base-point-free `A` with
`χ(E_{C,A}) > 0`): on the generic `C ∈ |H|`, which is smooth of genus `n + 1`, the Petri map
is injective for every base-point-free `A` with `h⁰(A) ≥ 2` and `deg A < n = g - 1`. -/
def GenericPetriBasePointFree (X : Over (Spec (.of ℂ))) (L : X.left.Modules) (n : ℕ) : Prop :=
  Generically X L n (fun t =>
    IsSmoothCurveOfGenus X L t (n + 1) ∧
    ∀ [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
      [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
      (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ),
      IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
      2 ≤ h0 (curveOf X L t) D → divDeg D < n → Function.Injective (petriMap (curveOf X L t) D K))

/-! ### The number where chapters 1 and 3 meet -/

section Interface

variable {X : Over (Spec (.of ℂ))} (L : X.left.Modules) (t : Γ(L, ⊤))
  [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]

/-- `𝒪_{C_t}(D)`, the chosen invertible module of the class of `D`. -/
noncomputable def lineBundle
    (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ) :
    (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules :=
  (Stacks.Picard.picardRepresentative _ (divisorClass (curveOf X L t) D)).obj

/-- The data of the Costruzione on p. 8: `s` is a basis of `H⁰(C, A)` (`h⁰(A)` sections, the
evaluation map onto `i_* A`, and no global section in its kernel: `H⁰(X, 𝒪_X) = ℂ`, so
`H⁰(E^∨) = 0` says the `sᵢ` are linearly independent). -/
def IsLMData (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections) : Prop :=
  Epi (evalMap _ s) ∧ hi X (lmDual _ s) 0 = 0

/-- `hom(E_{C,A}, i_*(A^∨ ⊗ K_C)) = h⁰(C, 𝒪_C(K - D) ⊗ i^* E^∨_{C,A})`, for `A = 𝒪_C(D)`. -/
noncomputable def homTwist
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections) : ℕ :=
  haveI : AlgebraicGeometry.SheafOfModules.IsInvertible
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.toRingedSpace.presheaf
      (structureSheafRing
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.toRingedSpace).property
      (lineBundle L t (K - D)) :=
    (Stacks.Picard.picardRepresentative _
      (divisorClass (curveOf X L t) (K - D))).property.toAlgebraicGeometry
  Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t)
    (Scheme.Modules.tensorProductModule _ (lineBundle L t (K - D))
      ((Scheme.Modules.pullback (curveι L t)).obj (lmDual _ s))) 0)

end Interface

/-- `hom(E_{C,A}, i_*(A^∨ ⊗ K_C)) = 1` for every base-point-free `A` with `h⁰(A) ≥ 2` and
`deg A < n` on every smooth `C ∈ |H|`. -/
def HomIsOneOnEverySmoothCurve (X : Over (Spec (.of ℂ))) (L : X.left.Modules) (n : ℕ) : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ),
    IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
    2 ≤ h0 (curveOf X L t) D → divDeg D < n →
    ∀ s, IsLMData L t D s → homTwist L t D K s = 1

/-- **Chapter 3** (Lemma and Proposizione 3.1, Proposizioni 3.3, 3.14, 3.15, Corollario 3.16,
with Proposizione 2.1 for simplicity and Mukai's results of chapter 4): every morphism
`E_{C,A} → i_*(A^∨ ⊗ K_C)` is the canonical one up to an endomorphism of `E_{C,A}`, which is
simple; so the hom is one dimensional when `χ(E_{C,A}) > 0`. -/
def HomIsOne (X : Over (Spec (.of ℂ))) (L : X.left.Modules) (n : ℕ) : Prop :=
  HomIsOneOnEverySmoothCurve X L n

/-- **Chapter 1** (Proposizione 1.8 [Pareschi], Sard's lemma, Corollario 1.9, Lemma 1.10):
`δ(C, A)` is injective exactly when the hom is one dimensional (1.10), and if `δ` is injective
on every smooth curve of `|H|` the Petri map is injective on the generic one (1.8, 1.9). The
thesis states 1.9 for one `(r, d)` at a time; here it is for the base-case class at once, which
is legitimate because for fixed `n` only finitely many `(r, d)` with `d < n` occur. -/
def InfinitesimalCriterion (X : Over (Spec (.of ℂ))) (L : X.left.Modules) (n : ℕ) : Prop :=
  HomIsOneOnEverySmoothCurve X L n → GenericPetriBasePointFree X L n

/-- The base case from chapters 1 and 3. -/
theorem genericPetri_of {X : Over (Spec (.of ℂ))} {L : X.left.Modules} {n : ℕ}
    (h1 : InfinitesimalCriterion X L n) (h3 : HomIsOne X L n) :
    GenericPetriBasePointFree X L n :=
  h1 h3

theorem Generically.mono {X : Over (Spec (.of ℂ))} {L : X.left.Modules} {n : ℕ}
    {P Q : Γ(L, ⊤) → Prop} (h : ∀ t, P t → Q t) (hP : Generically X L n P) :
    Generically X L n Q := by
  obtain ⟨b, R, h1, h2, h3, h4⟩ := hP
  exact ⟨b, R, h1, h2, h3, fun c hc => h _ (h4 c hc)⟩

/-- **Part 2 of the main theorem**, from the base case and two facts about curves. -/
theorem part2_of (X : Over (Spec (.of ℂ))) (L : X.left.Modules) (n : ℕ)
    (hBPR : BasePointRemoval) (hfin : RRSpaceFinite) (hbase : GenericPetriBasePointFree X L n) :
    Generically X L n (fun t =>
      IsSmoothCurveOfGenus X L t (n + 1) ∧
      ∀ r d : ℕ, 1 ≤ r → d ≠ n → PetriCondition' (curveOf X L t) r d) := by
  refine Generically.mono ?_ hbase
  rintro t ⟨hsm, hb⟩
  refine ⟨hsm, fun r d hr hd _ _ _ _ => ?_⟩
  exact petri_of_base_case (curveOf X L t) n hBPR hfin hsm.2
    (fun D K hK hD h2 hdeg => hb D K hK hD h2 hdeg) r d hr hd

/-- The named statements about one polarised surface `(X, L)` with `h⁰(L) = n`. -/
def SurfaceBackground (X : Over (Spec (.of ℂ))) [IsIntegral X.left] (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ) : Prop :=
  Adjunction X L n ∧ LazarsfeldMukaiStable X L n ∧ BogomolovSemistable X L ∧ chi X L = n ∧
    InfinitesimalCriterion X L n ∧ HomIsOne X L n

/-- **The thesis's theorem from the named statements**: two facts about curves, and the
surface statements for every surface the theorem is about. -/
theorem mainTheorem_of (hBPR : BasePointRemoval) (hfin : RRSpaceFinite)
    (hX : ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
      topologicalKrullDim X.left = 2 →
      ∀ (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L],
      Scheme.Modules.IsAmple X.left L →
      ∀ n : ℕ, 2 ≤ n → Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n →
      (∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) →
      SurfaceBackground X L n) :
    MainTheorem := by
  intro X _ _ hdim L _ hamp n hn hh0 hNS
  obtain ⟨hAdj, hLM, hBog, hχ, h1, h3⟩ := hX X hdim L hamp n hn hh0 hNS
  exact ⟨part1_of X L n hn hAdj hBPR hLM (bogomolov_of_semistable hBog) hχ,
    part2_of X L n hBPR hfin (genericPetri_of h1 h3)⟩

end AbelianPetri
