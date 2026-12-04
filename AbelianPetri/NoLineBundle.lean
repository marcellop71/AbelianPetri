/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Sheaves
import AbelianPetri.Curves
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.HypersurfaceCohomology

/-!
# No line bundles below the bound on every smooth curve of |L| (thesis, chapter 2)

Part 1 of `MainTheorem` (Corollario 2.2, extended to line bundles with base points) proved
from named statements. Each named statement is a `Prop` with a thesis reference. It is a
hypothesis of `part1_of`, not an axiom: what part 1 rests on is exactly the list of its
hypotheses.

* `Adjunction`: a smooth `C ∈ |H|` is a smooth projective curve of genus `n + 1`
  (`K_X = 𝒪_X`, `C² = 2n`; Notazione 1.1).
* `BasePointRemoval` (`AbelianPetri.Curves`): a complete linear series with `h⁰ ≥ 1` loses its
  base points without losing sections (Avvertenza, p. 8).
* `LazarsfeldMukaiStable`: the Costruzione of p. 8, the invariants of p. 9, and
  Proposizione 2.1 (`E_{C,A}` is μ_H-stable), stated for `E^∨` (see `AbelianPetri.Sheaves`).
* `Bogomolov`: a μ_H-stable sheaf has `λ ≥ 0` (§2, Proposizione, p. 14).
* `chi X L = n`: `χ(H) = h⁰(H)`, the higher cohomology of an ample line bundle on an abelian
  variety vanishing.
-/

open AlgebraicGeometry CategoryTheory Stacks.Zeta

universe u

namespace AbelianPetri

/-! ### Named statements on the surface -/

section Surface

variable (X : Over (Spec (.of ℂ))) [IsIntegral X.left] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ)

/-- **Notazione 1.1.** Every smooth `C ∈ |H|` is a smooth projective curve of genus `n + 1`. -/
def Adjunction : Prop :=
  ∀ t : Γ(L, ⊤), t ≠ 0 → Smooth (curveOf X L t) → IsSmoothCurveOfGenus X L t (n + 1)

omit [Stacks.Ample.IsInvertibleModule X.left L] [AlgebraicGeometry.IsIntegral X.left] in
/-- **A section cutting out a curve is nonzero** on a surface: the zero section cuts out all of
`X`, and `C_t → X` would then be a homeomorphism onto a space of dimension `2`. -/
theorem ne_zero_of_isCurve [Stacks.Ample.IsInvertibleModule X.left L]
    (hdim : topologicalKrullDim X.left = 2) (t : Γ(L, ⊤)) [IsCurve ℂ (curveOf X L t)] :
    t ≠ 0 := by
  rintro rfl
  let i := (Stacks.RegularSectionSequence.zeroScheme X.left L 0).subschemeι
  have h0 : Stacks.RegularSectionSequence.zeroScheme X.left L 0 = ⊥ :=
    @AlgebraicGeometry.zeroScheme_zero X.left L
      ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).1 ‹_›)
  have hsurj : Function.Surjective i.base := by
    intro y
    have hy : y ∈ Set.range i.base := by
      change y ∈ Set.range (Stacks.RegularSectionSequence.zeroScheme X.left L 0).subschemeι
      rw [Scheme.IdealSheafData.range_subschemeι, h0, Scheme.IdealSheafData.support_bot]
      trivial
    exact hy
  have hh : IsHomeomorph i.base :=
    isHomeomorph_iff_isEmbedding_surjective.2 ⟨i.isClosedEmbedding.isEmbedding, hsurj⟩
  have h1 := hh.topologicalKrullDim_eq
  have h2 : topologicalKrullDim (Stacks.RegularSectionSequence.zeroScheme X.left L 0).subscheme
      = 1 := IsCurve.topologicalKrullDim_eq_one (k := ℂ) (f := curveOf X L 0)
  rw [h2, hdim] at h1
  exact absurd h1 (by decide)

/-- **Costruzione p. 8, p. 9, and Proposizione 2.1.** For a base-point-free `A = 𝒪_C(D)` on a
smooth `C ∈ |H|`, with `h⁰(A) = h`, there is a basis `s` of `H⁰(C, A)` whose evaluation map
`ℂ^h ⊗ 𝒪_X → i_* A` is onto, and its kernel `E^∨_{C,A}` is μ_H-stable with
`rk = h`, `c₁ · H = -H² = -2n`, `χ = χ(E) = (g - 1) - deg A = n - deg A`. -/
def LazarsfeldMukaiStable : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)]
    [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ),
    IsBasePointFree (curveOf X L t) D →
    ∃ s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections,
      Epi (evalMap _ s) ∧
      IsMuStable X L (lmDual _ s) ∧
      rk X (lmDual _ s) = h0 (curveOf X L t) D ∧
      degH X L (lmDual _ s) = -(2 * n : ℤ) ∧
      chi X (lmDual _ s) = n - divDeg D

/-- **Bogomolov's inequality** (§2, p. 14), in Mukai's form: `λ(F) ≥ 0` for μ_H-stable `F`.
`lam` is Mukai's `λ` when `NS(X) = ℤ c₁(H)` and `χ(H) = H²/2`, which is where this is
claimed. -/
def Bogomolov : Prop :=
  ∀ F : X.left.Modules, IsMuStable X L F → 0 ≤ lam X L F

/-- **Bogomolov's inequality** for μ_H-semistable sheaves, the form used on p. 21. -/
def BogomolovSemistable : Prop :=
  ∀ F : X.left.Modules, IsMuSemistable X L F → 0 ≤ lam X L F

end Surface

theorem IsMuStable.isMuSemistable {X : Over (Spec (.of ℂ))} [IsIntegral X.left]
    {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L] {F : X.left.Modules}
    (h : IsMuStable X L F) : IsMuSemistable X L F :=
  ⟨h.1, h.2.1, h.2.2.1, fun G ι hG => (h.2.2.2 G ι hG).le⟩

theorem bogomolov_of_semistable {X : Over (Spec (.of ℂ))} [IsIntegral X.left]
    {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]
    (h : BogomolovSemistable X L) : Bogomolov X L :=
  fun F hF => h F hF.isMuSemistable

/-! ### Corollario 2.2 and part 1 of the main theorem -/

/-- **Corollario 2.2**, from Bogomolov: a μ_H-stable sheaf with the invariants of
`E^∨_{C,A}` has `ρ(A) ≥ -r(r + 2)`. -/
theorem rho_ge_of_bogomolov {n r d' : ℤ} (hn : 0 < n) {lamF : ℚ}
    (hlam : lamF =
      ((-(2 * n) : ℤ) : ℚ) ^ 2 / (4 * (n : ℚ)) - ((r + 1 : ℤ) : ℚ) * ((n - d' : ℤ) : ℚ))
    (hbog : 0 ≤ lamF) : -(r * (r + 2)) ≤ rho (n + 1) r d' := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have key : lamF = ((lmLam (n + 1) (r + 1) d' : ℤ) : ℚ) := by
    rw [hlam, lmLam]; unfold lmCh2; push_cast; field_simp; ring
  rw [key] at hbog
  have h1 : (0 : ℤ) ≤ lmLam (n + 1) (r + 1) d' := by exact_mod_cast hbog
  rw [lmLam_eq_rho] at h1
  have : r + 1 - 1 = r := by ring
  rw [this] at h1
  nlinarith

/-- **Part 1 of the main theorem**, from the named statements. -/
theorem part1_of (X : Over (Spec (.of ℂ))) [IsIntegral X.left] (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ) (hn : 2 ≤ n)
    (hAdj : Adjunction X L n) (hBPR : BasePointRemoval) (hLM : LazarsfeldMukaiStable X L n)
    (hBog : Bogomolov X L) (hχ : chi X L = n) :
    ∀ t : Γ(L, ⊤), t ≠ 0 → Smooth (curveOf X L t) →
      IsSmoothCurveOfGenus X L t (n + 1) ∧
      ∀ r d : ℕ, 1 ≤ r → rho (n + 1) r d < -(r * (r + 2)) →
        NoLineBundle' (curveOf X L t) r d := by
  intro t ht0 ht
  refine ⟨hAdj t ht0 ht, ?_⟩
  intro r d hr hρ _ _ _ _ D hdeg hh0
  obtain ⟨D', hle, hbpf, hh0'⟩ := hBPR (curveOf X L t) D (by omega)
  have hdeg' := divDeg_mono hle
  obtain ⟨s, -, hst, hrk, hdegH, hchi⟩ := hLM t D' hbpf
  have hbog := hBog _ hst
  have hρ' := rho_ge_of_bogomolov (n := n) (r := r) (d' := divDeg D') (by omega)
    (lamF := lam X L (lmDual _ s)) (by
      rw [lam, hdegH, hrk, hchi, hχ, hh0', hh0]; push_cast; ring) hbog
  -- `ρ` grows with the degree, and `deg D' ≤ deg D = d`.
  have hmono : rho (n + 1) r (divDeg D') ≤ rho (n + 1) r d := by
    unfold rho
    have : (0 : ℤ) ≤ (r + 1) * (d - divDeg D') :=
      mul_nonneg (by positivity) (by rw [← hdeg]; linarith)
    nlinarith
  linarith

end AbelianPetri
