/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Rank.CountHigh
import AbelianPetri.Rank.GonalTwo
import AbelianPetri.Rank.PointDefinable

/-!
# No gonal second homomorphism of degree `2`, from (H_U) at codimension one

Item W4a of the plan for the case `k = 2` in every rank. Setting: `X` an abelian surface over
`ℂ` with `NS(X) = ℤ[L]`, `h⁰(L) = n ≥ 2`, `C_t ∈ |L|` smooth of genus `n + 1`, `A = 𝒪(D)`
base-point-free of degree `n` with `h⁰(A) = r + 1`, `r ≥ 1`.

## Proved here

* `PointDefinable.OrbitFinite.toRank`: the local copy of `OrbitFinite` in
  `Rank/PointDefinable.lean` is the definition of `Rank/Hypotheses.lean` (same body).
* **`noGonalTwo_veryGeneric_forall`**: outside countably many hypersurfaces of `|L|`, in one
  coordinate basis, `NoGonalSecondHomAt X L n r 2 t` holds for every `r ≥ 1` at once, on every
  smooth `C_t` of genus `n + 1`. The proof:
  - the coordinate basis `b` of `mainTheorem` (its polynomial `Q₀` is not used: no Petri
    condition and no bound `2r ≤ n` enter the case `k = 2`);
  - one `GaloisData G` for `b` with a model over a countable field `k₁`
    (`PointDefinable.exists_galoisData_hasModel_ge`);
  - the countable set `C` of non-rational points containing `genPt Z₀` for every integral
    `IsGonal 2` curve `Z₀` (`genPt_mem_countable_of_gonalTwo`, unconditional);
  - for each `x ∈ C` finitely many numbers `y_x` with `OrbitFinite G y_x x`
    (`PointDefinable.exists_orbitFinite`), and countably many hypersurfaces outside which no
    coordinate of `c` vanishes and the `n - 1` ratios of `c` are algebraically independent over
    `k₁(y_x)` (`exists_nonvanishing_ratios_independent_adjoin`); one countable family for all
    `x ∈ C` (`exists_hypersurfaces_forall`);
  - at such a `c` and a gonal component `Z₀` of degree `2`: `x = genPt Z₀ ∈ C`, it lies in the
    closure of the dual curve (`mem_closure_dualCurve_of_isGonal`), `HypU₁` at `y_x` gives
    `n - 2` more numbers over which all ratios are algebraic, against
    `false_of_count_over_sub_two`.
* **`noGonalTwo_veryGeneric`**: the per-`r` form asked by the plan (row W4a).

## Hypothesis used, and what is not proved here

* The only hypothesis is `HypU₁` (codimension `≥ 1`, the AIK level; `HypU.toHypU₁` derives it
  from `HypU`). `HypKLM` is not used.
* `HypU₁` itself is not proved. The cases `k = 1` (`noGonalOne`) and `k ≥ 3` (`CountHigh`) and
  the assembly into the final theorem are elsewhere.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory TopologicalSpace
open scoped CategoryTheory.MonObj

namespace AbelianPetri.Rank

open PencilFamily PencilIncidence DegreeGMinusOne IncidenceScheme IncidenceAction
  PencilIncidenceFibres Stacks.Zeta KLVanish

attribute [local instance] AlgebraicGeometry.modulesLinear

/-- The local copy of `OrbitFinite` in `Rank/PointDefinable.lean` is the shared definition of
`Rank/Hypotheses.lean`: the two have the same body. -/
theorem PointDefinable.OrbitFinite.toRank {X : Over (Spec (.of ℂ))} [GrpObj X]
    {L : X.left.Modules} {n : ℕ} {b : Fin n → Γ(L, ⊤)} {G : Spectral.GaloisData X L b} {m : ℕ}
    {y : Fin m → ℂ} {x : X.left} (h : PointDefinable.OrbitFinite G y x) : OrbitFinite G y x :=
  h

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- **No gonal second homomorphism of degree `2`, in every rank at once, very generically, from
(H_U) at codimension one.** In the coordinate basis of `mainTheorem`, outside countably many
hypersurfaces: on every smooth `C_t` of genus `n + 1`, for every `r ≥ 1`, no base-point-free
`g^r_n` has a second homomorphism with an integral gonal component of degree `2` in its
incidence. The generic point of such a component lies in one countable set `C`, each point of
`C` is defined over finitely many numbers `y_x`, and `HypU₁` at `y_x` would make the `n - 1`
ratios of `c`, independent over `k₁(y_x)`, algebraic over `n - 2` more numbers. -/
theorem noGonalTwo_veryGeneric_forall (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) {n : ℕ} (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (hU₁ : HypU₁ X L n) :
    VeryGenerically X L n (fun t => IsSmoothCurveOfGenus X L t (n + 1) →
      ∀ r : ℕ, 1 ≤ r → NoGonalSecondHomAt X L n r 2 t) := by
  have : LocallyOfFiniteType X.hom := inferInstance
  have : QuasiCompact X.hom := inferInstance
  obtain ⟨b, -, hb1, hb2, -, -⟩ := (mainTheorem X hdim L hamp n hn hh0 hNS).2
  have hb : GenericAlg.IsCoordBasis b := ⟨hb1, hb2⟩
  have hk₁ : Countable (⊥ : Subfield ℂ) := by
    rw [← Subfield.closure_empty, ← Cardinal.mk_le_aleph0_iff]
    exact (Subfield.cardinalMk_closure_le_max _).trans (max_le (by simp) le_rfl)
  obtain ⟨G, hG, hcount, -, -⟩ := PointDefinable.exists_galoisData_hasModel_ge X L b ⊥
  have : Countable G.k₁ := hcount
  -- the countable set of generic points of gonal curves of degree `2`
  obtain ⟨C, hCc, hCnr, hCmem⟩ := genPt_mem_countable_of_gonalTwo X L hdim hamp n hn hh0 hNS
  have : Countable C := hCc.to_subtype
  -- each of them defined over finitely many numbers
  choose m y hy using fun x : C => PointDefinable.exists_orbitFinite G hG x.1
  -- one countable family of hypersurfaces for all of them
  obtain ⟨Q, hQ, hind⟩ := exists_hypersurfaces_forall
    (fun (x : C) (c : Fin n → ℂ) => (∀ j, c j ≠ 0) ∧
      ∀ j, AlgebraicIndependent (IntermediateField.adjoin G.k₁ (Set.range (y x)))
        (fun i : {i // i ≠ j} => c i / c j))
    fun x => exists_nonvanishing_ratios_independent_adjoin (k₁ := G.k₁) (y x) n
  refine ⟨b, Q, hb, hQ, fun c hc => ?_⟩
  intro hsm r hr _ _ _ _ D K hKc hD hrD hdeg s hs m' j q w hS hq φ hφ Z hZ Z₀ _ hZ₀Z
    ⟨hgon, htwo⟩
  have hxC : Rigidity.genPt X Z₀ ∈ C := hCmem Z₀ hgon
  obtain ⟨hcne, hcind⟩ := hind c hc ⟨_, hxC⟩
  have hmem := mem_closure_dualCurve_of_isGonal hdim hamp hn hh0 hNS _ D K hKc hD s hs j q w hS φ
    Z hZ Z₀ hZ₀Z hgon
  obtain ⟨y', hy'⟩ := hU₁ b hb G hG (y ⟨_, hxC⟩) _ (hCnr _ hxC) (hy ⟨_, hxC⟩).toRank c r hr hsm
    D K hKc hD hrD hdeg hmem
  exact false_of_count_over_sub_two hn hcne (y ⟨_, hxC⟩) y' hcind hy'

/-- **No gonal second homomorphism of degree `2` in rank `r`, very generically, from (H_U) at
codimension one** (row W4a of the plan): `noGonalTwo_veryGeneric_forall` at one `r`. -/
theorem noGonalTwo_veryGeneric (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) {n : ℕ} (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (hU₁ : HypU₁ X L n) :
    ∀ r, 1 ≤ r → VeryGenerically X L n (fun t => IsSmoothCurveOfGenus X L t (n + 1) →
      NoGonalSecondHomAt X L n r 2 t) := by
  intro r hr
  obtain ⟨b, Q, hb, hQ, h⟩ := noGonalTwo_veryGeneric_forall hdim hamp hn hh0 hNS hU₁
  exact ⟨b, Q, hb, hQ, fun c hc hsm => h c hc hsm r hr⟩

end AbelianPetri.Rank
