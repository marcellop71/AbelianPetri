/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.IncidenceRational

/-!
# Pencils in degree `g - 1` without (C), and the constructibility of the loci over `|L|`

`DegreeGMinusOne.petri_pencils_degree_gMinusOne_of` proves the Petri property for pencils in
every degree on the generic curve of `|L|` from three named statements (G0), (G) and
(C) `HomLocusConstructible`. (C) was used once, to pass from `hom(E, Q) = 1` outside countably
many hypersurfaces (`VeryGenerically`) to `hom = 1` outside one (`Generically`), which is what
`PencilChiZero.petri_of_homIsOne_generic` consumes.

This file shows that **(C) is not needed**: the Sard step can be run at a very general point.
The locus that has to be of finite type is not the locus `hom ≥ 2` but the locus where Petri
fails, and that one is the image of the Brill–Noether piece of the stratum `(1, n)`, which the
repository has (`openExistsPiecesWithTangents`). It also proves the translation between
`DegreeGMinusOne.IsZariskiConstructible` and constructible subsets of `Spec ℂ[x₁, …, xₙ]`,
Chevalley's theorem on `ℂ`-points, and the reduction of (C) itself to a statement on the Picard
atlas, for whoever wants (C) for its own sake.

## Proved here

* `exists_section_of_point`, `exists_point_of_mem_range`: a nonempty scheme locally of finite
  type over `ℂ` has a `ℂ`-point; a closed point of `𝔸^m` in the image of a morphism locally of
  finite type is the image of a `ℂ`-point (Nullstellensatz on the fibre).
* `sardLift_veryGeneral`: **abstract Sard at a very general point**. If the `ℂ`-points of a
  finite-type `W → 𝔸^m` have dense image, then outside any countable family of hypersurfaces
  there is a `ℂ`-point of `W` at which every first-order deformation of the base lifts. Proof:
  the smooth piece `V → W` of `Sard.existsSmoothPiece`, restricted to its smooth locus, is
  smooth over `𝔸^m`, hence flat and open (`UniversallyOpen.of_flat`); its image is a nonempty
  Zariski open, which contains a point outside countably many hypersurfaces
  (`DegreeGMinusOne.exists_eval_ne_zero_of_countable`); over that point there is a `ℂ`-point,
  and it lifts (`Sard.liftAtSmoothPoint`).
* `sardStepPencil_veryGeneral_of`: the Sard step in the stratum `(1, n)` with the same
  refinement (`PencilChiZero.sardStepPencil_of` with countably many hypersurfaces avoided).
* `petri_of_homIsOne_veryGeneric`: `PencilChiZero.petri_of_homIsOne_generic` with
  `VeryGenerically` in place of `Generically` in its hypothesis.
* `petri_pencils_degree_gMinusOne_of_global`: **(G0) and (G) give the Petri property for
  pencils in every degree on the generic curve**, with no constructibility hypothesis;
  `petri_pencils_degree_gMinusOne_of_noRationalQuotient`: the same from (G0) and (G′) of
  `IncidenceRational`.
* `isZariskiConstructible_iff`: `IsZariskiConstructible S` iff `S` is the set of closed points
  `c ∈ ℂ^m` of a constructible subset of `Spec ℂ[x₁, …, x_m]`
  (`isZariskiConstructible_of_isConstructible`, `exists_isConstructible_of_isZariskiConstructible`).
* `isZariskiConstructible_image_points`: **Chevalley on `ℂ`-points**. For `W` of finite type
  over `ℂ` and `W → 𝔸^m`, the set of `c` that are images of `ℂ`-points of `W` is Zariski
  constructible (Mathlib's `Scheme.Hom.isLocallyConstructible_image` and the Nullstellensatz).
* `isZariskiConstructible_failsWith`: on the setting of `mainTheorem`, the Petri-failing locus
  of every stratum `(r, d)`, `r ≥ 1`, is Zariski constructible.
* `homLocusConstructible_of_locallyConstructible`, `homLocusConstructible_of_onStratum`: (C)
  from the constructibility of the jumping pairs `HomJumpAt` in a Picard atlas, in the two forms
  the repository uses for the Brill–Noether strata (`Sard.Realize.LocallyConstructibleC`, and
  `Sard.OnStratumCharts` on the stratum `h⁰ = 2`), through
  `locallyConstructible_of_onStratumCharts`.

## Not proved here

* **(C) itself.** `HomJumpLocallyConstructible` and `HomJumpOnStratum` are definitions of
  `Prop`s, not proved: they need the Lazarsfeld–Mukai bundle `E_{C,A}` in the family over the
  stratum `h⁰ = 2` of the atlas (the kernel of the evaluation of the relative sections, a rank
  `2` bundle on `W × X`), the identification of its fibres with `E_{C_c, D}` and of
  `homTwist` with an `h⁰` on the fibres, and upper semicontinuity of `h⁰` for a locally free
  sheaf of rank `2` (`Sard.h0Locus_determinantal` is stated for invertible sheaves). Nothing in
  the capstone depends on it any more.
* (G0) and (G) remain hypotheses.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Zeta

namespace AbelianPetri.HomLocus

open InfBN DegreeGMinusOne PencilChiZero

/-! ### `ℂ`-points of fibres -/

section Points

/-- The image of the closed point of `Spec ℂ` under `evalPt c` is the closed point `c` of `𝔸^m`. -/
theorem evalPt_closedPoint {m : ℕ} (c : Fin m → ℂ) :
    (Sard.evalPt c).base (IsLocalRing.closedPoint ℂ) = GenericAlg.evalPoint c := by
  apply PrimeSpectrum.ext
  ext f
  change MvPolynomial.eval c f ∈ IsLocalRing.maximalIdeal ℂ ↔ f ∈ RingHom.ker (MvPolynomial.eval c)
  rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot, RingHom.mem_ker]

/-- **Nullstellensatz for schemes**: a nonempty scheme locally of finite type over `ℂ` has a
`ℂ`-point. -/
theorem exists_section_of_point (F : Scheme.{0}) (g : F ⟶ Spec (.of ℂ)) [LocallyOfFiniteType g]
    (z : F) : ∃ σ : Spec (.of ℂ) ⟶ F, σ ≫ g = 𝟙 _ := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hz, -⟩ :=
    F.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z) isOpen_univ
  have hUa : IsAffineOpen U := hU
  have : LocallyOfFiniteType (hUa.fromSpec ≫ g) := inferInstance
  let φ := Spec.preimage (hUa.fromSpec ≫ g)
  have hφ : Spec.map φ = hUa.fromSpec ≫ g := Spec.map_preimage _
  have hft : φ.hom.FiniteType := by
    refine (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 ?_
    rw [hφ]
    infer_instance
  let : Algebra ℂ Γ(F, U) := φ.hom.toAlgebra
  have : Algebra.FiniteType ℂ Γ(F, U) := hft
  obtain ⟨y, -⟩ : z ∈ Set.range hUa.fromSpec := by rw [hUa.range_fromSpec]; exact hz
  have : Nontrivial Γ(F, U) := (PrimeSpectrum.nonempty_iff_nontrivial).1 ⟨y⟩
  obtain ⟨χ⟩ := Sard.exists_algHom_complex Γ(F, U)
  refine ⟨Spec.map (CommRingCat.ofHom χ.toRingHom) ≫ hUa.fromSpec, ?_⟩
  rw [Category.assoc, ← hφ, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext a
  exact χ.commutes a

/-- A closed point `c` of `𝔸^m` in the image of a morphism locally of finite type is the image of
a `ℂ`-point. -/
theorem exists_point_of_mem_range {m : ℕ} {Y : Scheme.{0}} (g : Y ⟶ Sard.affSp m)
    [LocallyOfFiniteType g] (c : Fin m → ℂ)
    (h : ∃ y : Y, g.base y = GenericAlg.evalPoint c) :
    ∃ u : Spec (.of ℂ) ⟶ Y, u ≫ g = Sard.evalPt c := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := g) (g := Sard.evalPt c) y
    (IsLocalRing.closedPoint ℂ) (by rw [evalPt_closedPoint]; exact hy)
  obtain ⟨σ, hσ⟩ := exists_section_of_point (pullback g (Sard.evalPt c)) (pullback.snd _ _) z
  exact ⟨σ ≫ pullback.fst _ _, by rw [Category.assoc, pullback.condition, reassoc_of% hσ]⟩

end Points

/-! ### Sard at a very general point -/

section Sard

/-- **Abstract Sard at a very general point.** A finite-type `ℂ`-scheme over `𝔸^m` whose
`ℂ`-points have dense image has, outside any countable family of hypersurfaces, a `ℂ`-point at
which every first-order deformation of the base lifts. -/
theorem sardLift_veryGeneral {m : ℕ} (W : Scheme.{0}) (s : W ⟶ Spec (.of ℂ))
    [LocallyOfFiniteType s] [QuasiCompact s] (p : W ⟶ Sard.affSp m) (hp : p ≫ Sard.affStr m = s)
    (hd : Sard.PointsDense s p) (Q : ℕ → MvPolynomial (Fin m) ℂ) (hQ : ∀ i, Q i ≠ 0) :
    ∃ (c : Fin m → ℂ) (w : Spec (.of ℂ) ⟶ W), (∀ i, MvPolynomial.eval c (Q i) ≠ 0) ∧
      w ≫ s = 𝟙 _ ∧ w ≫ p = Sard.evalPt c ∧ Sard.LiftsAt p w := by
  obtain ⟨V, ι, c₀, v, _, -, -, hsm⟩ := Sard.existsSmoothPiece m W s p hp hd
  let U := (ι ≫ p).smoothLocus
  have hsmooth : Smooth (U.ι ≫ ι ≫ p) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact Scheme.Opens.ι_preimage_self U
  have key : ∀ (q : (U : Scheme.{0}) ⟶ Sard.affSp m) [Smooth q],
      IsOpen (Set.range q.base) ∧ LocallyOfFiniteType q :=
    fun q _ => ⟨q.isOpenMap.isOpen_range, inferInstance⟩
  obtain ⟨hO, hlft⟩ := @key (U.ι ≫ ι ≫ p) hsmooth
  have hne : (Set.range (U.ι ≫ ι ≫ p).base).Nonempty :=
    ⟨_, ⟨⟨v.base (IsLocalRing.closedPoint ℂ), hsm _⟩, rfl⟩⟩
  obtain ⟨G, hG, hGO⟩ := GenericAlg.exists_poly_of_isOpen _ hO hne
  obtain ⟨c, hc⟩ := exists_eval_ne_zero_of_countable m (fun i => G * Q i)
    fun i => mul_ne_zero hG (hQ i)
  have hcG : MvPolynomial.eval c G ≠ 0 := fun h0 => hc 0 (by rw [map_mul, h0, zero_mul])
  obtain ⟨u, hu⟩ := exists_point_of_mem_range (U.ι ≫ ι ≫ p) c (hGO c hcG)
  have hup : (u ≫ U.ι ≫ ι) ≫ p = Sard.evalPt c := by simpa only [Category.assoc] using hu
  refine ⟨c, u ≫ U.ι ≫ ι, fun i h0 => hc i (by rw [map_mul, h0, mul_zero]), ?_, hup, ?_⟩
  · rw [← hp, ← Category.assoc, hup, Sard.evalPt_affStr]
  · have hl := Sard.liftAtSmoothPoint (U.ι ≫ ι ≫ p) u fun x => by
      rw [Scheme.Hom.smoothLocus_eq_top]; trivial
    exact liftsAt_comp (U.ι ≫ ι) p u (by simpa only [Category.assoc] using hl)

variable {X : Over (Spec (.of ℂ))} {L : X.left.Modules} {n : ℕ}

/-- **The Sard step in the stratum `(1, n)` at a very general point**, from the Brill–Noether
piece with tangents of that stratum. If the curves failing with a base-point-free pencil of
degree `n` are Zariski dense in the open set `Q₀ ≠ 0`, then outside any countable family of
hypersurfaces `Qᵢ = 0` one of them has a failing pencil that extends with its sections along
every deformation inside `|L|`. (`PencilChiZero.sardStepPencil_of` gives one such curve in
`Q₀ ≠ 0`, with no control on countably many hypersurfaces.) -/
theorem sardStepPencil_veryGeneral_of [hi : IsIntegral X.left] [hp : IsProper X.hom]
    (hA : Sard.LinearIsDirection X L n) (hP : Sard.ExistsPiecesWithTangents X L n)
    (b : Fin n → Γ(L, ⊤)) (hb : IsCoordBasis X L b) (Q₀ : MvPolynomial (Fin n) ℂ)
    (hd : ∀ Q : MvPolynomial (Fin n) ℂ,
      (∀ c, MvPolynomial.eval c Q₀ ≠ 0 → Sard.FailsWith X L n 1 n (comb X L b c) →
        MvPolynomial.eval c Q = 0) → Q = 0)
    (Q : ℕ → MvPolynomial (Fin n) ℂ) (hQ : ∀ i, Q i ≠ 0) :
    ∃ c, MvPolynomial.eval c Q₀ ≠ 0 ∧ (∀ i, MvPolynomial.eval c (Q i) ≠ 0) ∧
      SardConclusionPencilAt X L n (comb X L b c) := by
  have hQ₀ : Q₀ ≠ 0 := by
    rintro rfl
    exact one_ne_zero (hd 1 fun c hc => absurd (map_zero _) hc)
  obtain ⟨F⟩ := hP b hb 1 n le_rfl
  have := F.ft
  have := F.qc
  have hdense : Sard.PointsDense F.s F.p := fun Q' hQ' =>
    hd Q' fun c _ hf => hQ' c (F.cover c hf)
  obtain ⟨c, w, hc, hws, hwp, hl⟩ := sardLift_veryGeneral F.W F.s F.p F.hover hdense
    (fun i => Q₀ * Q i) fun i => mul_ne_zero hQ₀ (hQ i)
  obtain ⟨hs, i1, i2, i3, i4, D, K, hK, hD, -, ⟨hdeg, hh⟩, hni, hext⟩ := F.realize c w hws hwp
  refine ⟨c, fun h0 => hc 0 (by rw [map_mul, h0, zero_mul]),
    fun i h0 => hc i (by rw [map_mul, h0, mul_zero]),
    hs, i1, i2, i3, i4, D, K, hK, hD, hh, hdeg, hni, fun v hv => ?_⟩
  obtain ⟨u, hu⟩ := hA hi hp b hb c hs v hv
  obtain ⟨ξ', h1, h2⟩ := hl (Sard.dualPt c u) (by rw [Sard.dualClosedPoint_dualPt, hwp])
  exact hext u ⟨ξ', h1, h2⟩ v hu

end Sard

/-! ### The capstone without (C) -/

section Capstone

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L] {n : ℕ}

/-- **Petri for pencils in every degree on the generic curve of `|L|`, from `hom(E, Q) = 1` on
the very generic curve.** `PencilChiZero.petri_of_homIsOne_generic` with its hypothesis weakened
from `Generically` to `VeryGenerically`: the failing locus is the image of a scheme of finite
type, so if it is Zariski dense the Sard step produces a failing curve outside the countably
many hypersurfaces where `hom = 1` is not known (`sardStepPencil_veryGeneral_of`). -/
theorem petri_of_homIsOne_veryGeneric (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (H : VeryGenerically X L n
      (fun t => IsSmoothCurveOfGenus X L t (n + 1) → HomIsOneAt X L n t)) :
    Generically X L n (fun t =>
      IsSmoothCurveOfGenus X L t (n + 1) ∧ ∀ d : ℕ, PetriCondition' (curveOf X L t) 1 d) := by
  have : IsProper X.hom := inferInstance
  have : IsIntegral X.left := inferInstance
  obtain ⟨b, Q, hb, hQ, hH⟩ := H
  obtain ⟨Q₀, hQ₀, hG⟩ := Generically.ofBasis (mainTheorem X hdim L hamp n hn hh0 hNS).2 hb
  have hb' : IsCoordBasis X L b := hb
  have hG' : ∀ c : Fin n → ℂ, MvPolynomial.eval c Q₀ ≠ 0 →
      IsSmoothCurveOfGenus X L (comb X L b c) (n + 1) ∧
        ∀ r d : ℕ, 1 ≤ r → d ≠ n → PetriCondition' (curveOf X L (comb X L b c)) r d := hG
  have hH' : ∀ c : Fin n → ℂ, (∀ i, MvPolynomial.eval c (Q i) ≠ 0) →
      IsSmoothCurveOfGenus X L (comb X L b c) (n + 1) → HomIsOneAt X L n (comb X L b c) := hH
  by_cases hd : ∀ Q : MvPolynomial (Fin n) ℂ,
      (∀ c, MvPolynomial.eval c Q₀ ≠ 0 → Sard.FailsWith X L n 1 n (comb X L b c) →
        MvPolynomial.eval c Q = 0) → Q = 0
  · exfalso
    obtain ⟨c, -, hcQ, hsm, i1, i2, i3, i4, D, K, hK, hD, h2D, hdeg, hni, hall⟩ :=
      sardStepPencil_veryGeneral_of
        (Sard.linearIsDirection_of Sard.zeroSchemeClosedFibre Sard.sameZeroSchemeUnit)
        (openExistsPiecesWithTangents X hdim L hamp n hn hh0 hNS) b hb' Q₀ hd Q hQ
    obtain ⟨_, s, hs⟩ := lmGeneration X L (comb X L b c) D hD
    have hom : homTwist L (comb X L b c) D K s = 1 := hH' c hcQ hsm D K hK hD h2D hdeg s hs
    obtain ⟨v, hV, hv⟩ := exists_not_extendsWithSections hdim hamp n hn hh0 hNS (comb X L b c)
      D K hK hD (by omega) s hs hom hni
    rcases hV with hV | hV
    · exact hv (hall v hV)
    · exact hv (Sard.trivialExtends_of (Sard.lineBundleH0 X L) Sard.trivialH0 _ v hV D)
  · push Not at hd
    obtain ⟨Q', hQv, hQ'⟩ := hd
    refine ⟨b, Q₀ * Q', hb'.1, hb'.2, mul_ne_zero hQ₀ hQ', fun c hc => ?_⟩
    rw [map_mul] at hc
    obtain ⟨hsm, hpet⟩ := hG' c (left_ne_zero_of_mul hc)
    change IsSmoothCurveOfGenus X L (comb X L b c) (n + 1) ∧
      ∀ d : ℕ, PetriCondition' (curveOf X L (comb X L b c)) 1 d
    refine ⟨hsm, fun d _ _ _ _ => ?_⟩
    have hg : genus (curveOf X L (comb X L b c)) = n + 1 := hsm.2
    by_cases hdn : d = n
    · have h := petriCondition_pencil_of_basePointFree (curveOf X L (comb X L b c))
        (fun e he => hpet 1 e le_rfl (by omega)) (fun D K hK hD h2D hdeg => by
          by_contra hni
          refine right_ne_zero_of_mul hc (hQv c (left_ne_zero_of_mul hc)
            ⟨hsm, ‹_›, ‹_›, ‹_›, ‹_›, D, K, hK, hD, h2D, ?_, hni⟩)
          rw [hdeg, hg, Nat.add_sub_cancel])
      rw [hg, Nat.add_sub_cancel] at h
      rw [hdn]
      exact h
    · exact hpet 1 d le_rfl hdn

/-- **`hom(E, Q) = 1` on the very generic curve, from (G0) and (G)** (`homIsOneAt_of` at each
point outside the hypersurfaces of (G)). -/
theorem homIsOneAt_veryGeneric_of (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (hG0 : GlobalDualCurveInfinite X L n) (hG : GlobalNoEigenCorrespondence X L n) :
    VeryGenerically X L n
      (fun t => IsSmoothCurveOfGenus X L t (n + 1) → HomIsOneAt X L n t) := by
  obtain ⟨b, Q, hb, hQ, hbad⟩ := hG
  exact ⟨b, Q, hb, hQ, fun c hc hsm =>
    homIsOneAt_of hdim hamp n hn hh0 hNS _ (hG0 _ hsm) (hbad c hc hsm)⟩

/-- **The Petri property for pencils in every degree on the generic curve, from (G0) and (G)
alone**: `DegreeGMinusOne.petri_pencils_degree_gMinusOne_of` without its hypothesis (C)
`HomLocusConstructible`. -/
theorem petri_pencils_degree_gMinusOne_of_global (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (hG0 : GlobalDualCurveInfinite X L n) (hG : GlobalNoEigenCorrespondence X L n) :
    Generically X L n (fun t =>
      IsSmoothCurveOfGenus X L t (n + 1) ∧ ∀ d : ℕ, PetriCondition' (curveOf X L t) 1 d) :=
  petri_of_homIsOne_veryGeneric hdim hamp hn hh0 hNS
    (homIsOneAt_veryGeneric_of hdim hamp n hn hh0 hNS hG0 hG)

/-- **The same from (G0) and (G′)** (`IncidenceRational.GlobalNoRationalQuotient`):
`IncidenceRational.petri_pencils_degree_gMinusOne_of_noRationalQuotient` without (C). -/
theorem petri_pencils_degree_gMinusOne_of_noRationalQuotient
    (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (hG0 : GlobalDualCurveInfinite X L n)
    (hG' : IncidenceRational.GlobalNoRationalQuotient X L n) :
    Generically X L n (fun t =>
      IsSmoothCurveOfGenus X L t (n + 1) ∧ ∀ d : ℕ, PetriCondition' (curveOf X L t) 1 d) :=
  petri_pencils_degree_gMinusOne_of_global hdim hamp n hn hh0 hNS hG0
    (IncidenceRational.globalNoEigenCorrespondence_of_noRationalQuotient
      (openKLFinite X hdim L hamp n hn hh0 hNS) n hG')

end Capstone

/-! ### Constructible subsets of `ℂⁿ` and images of `ℂ`-points (Chevalley) -/

section Constructible

open Topology

/-- The closed point `c` lies in `V(I)` iff every `f ∈ I` vanishes at `c`. -/
theorem evalPoint_mem_zeroLocus {m : ℕ} (c : Fin m → ℂ) (I : Set (MvPolynomial (Fin m) ℂ)) :
    GenericAlg.evalPoint c ∈ PrimeSpectrum.zeroLocus I ↔ ∀ f ∈ I, MvPolynomial.eval c f = 0 := by
  rw [PrimeSpectrum.mem_zeroLocus]
  exact Iff.rfl

/-- **From the spectrum to `ℂⁿ`.** The closed points `c ∈ ℂ^m` of a constructible subset of
`Spec ℂ[x₁, …, x_m]` form a Zariski constructible set in the sense of
`DegreeGMinusOne.IsZariskiConstructible`. -/
theorem isZariskiConstructible_of_isConstructible {m : ℕ}
    {T : Set (PrimeSpectrum (MvPolynomial (Fin m) ℂ))} (hT : IsConstructible T) :
    IsZariskiConstructible {c : Fin m → ℂ | GenericAlg.evalPoint c ∈ T} := by
  classical
  obtain ⟨S, rfl⟩ := PrimeSpectrum.exists_constructibleSetData_iff.2 hT
  refine ⟨S.card, fun j => Set.range (S.equivFin.symm j).1.g,
    fun j => {(S.equivFin.symm j).1.f}, ?_⟩
  ext c
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, PrimeSpectrum.ConstructibleSetData.toSet,
    PrimeSpectrum.BasicConstructibleSetData.toSet, Set.mem_sdiff, evalPoint_mem_zeroLocus,
    Set.mem_singleton_iff, forall_eq, exists_eq_left, exists_prop]
  constructor
  · rintro ⟨C, hC, h1, h2⟩
    refine ⟨S.equivFin ⟨C, hC⟩, ?_⟩
    rw [Equiv.symm_apply_apply]
    exact ⟨h1, h2⟩
  · rintro ⟨j, h1, h2⟩
    exact ⟨_, (S.equivFin.symm j).2, h1, h2⟩

/-- **From `ℂⁿ` to the spectrum.** A Zariski constructible subset of `ℂ^m` is the set of closed
points of a constructible subset of `Spec ℂ[x₁, …, x_m]`. -/
theorem exists_isConstructible_of_isZariskiConstructible {m : ℕ} {S : Set (Fin m → ℂ)}
    (hS : IsZariskiConstructible S) :
    ∃ T : Set (PrimeSpectrum (MvPolynomial (Fin m) ℂ)), IsConstructible T ∧
      S = {c | GenericAlg.evalPoint c ∈ T} := by
  obtain ⟨k, I, J, rfl⟩ := hS
  have hcl : ∀ A : Set (MvPolynomial (Fin m) ℂ), IsConstructible (PrimeSpectrum.zeroLocus A) :=
    fun A => by
      have h := (PrimeSpectrum.isClosed_zeroLocus A).isOpen_compl
      have := ((TopologicalSpace.NoetherianSpace.isCompact _).isConstructible h).compl
      rwa [compl_compl] at this
  refine ⟨⋃ j, PrimeSpectrum.zeroLocus (I j) \ PrimeSpectrum.zeroLocus (J j),
    .iUnion fun j => (hcl _).sdiff (hcl _), ?_⟩
  ext c
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_sdiff, evalPoint_mem_zeroLocus, not_forall,
    exists_prop]

/-- **`IsZariskiConstructible` is constructibility in `Spec ℂ[x₁, …, x_m]`**, read on closed
points. -/
theorem isZariskiConstructible_iff {m : ℕ} (S : Set (Fin m → ℂ)) :
    IsZariskiConstructible S ↔
      ∃ T : Set (PrimeSpectrum (MvPolynomial (Fin m) ℂ)), IsConstructible T ∧
        S = {c | GenericAlg.evalPoint c ∈ T} :=
  ⟨exists_isConstructible_of_isZariskiConstructible, by
    rintro ⟨T, hT, rfl⟩
    exact isZariskiConstructible_of_isConstructible hT⟩

/-- **Chevalley, on `ℂ`-points.** The image in `ℂ^m` of the `ℂ`-points of a scheme of finite type
over `ℂ` mapping to `𝔸^m` is Zariski constructible (`Scheme.Hom.isLocallyConstructible_image`,
and the Nullstellensatz on the fibres, `exists_point_of_mem_range`). -/
theorem isZariskiConstructible_image_points {m : ℕ} (W : Scheme.{0}) (s : W ⟶ Spec (.of ℂ))
    [LocallyOfFiniteType s] [QuasiCompact s] (p : W ⟶ Sard.affSp m)
    (hp : p ≫ Sard.affStr m = s) :
    IsZariskiConstructible
      {c : Fin m → ℂ | ∃ w : Spec (.of ℂ) ⟶ W, w ≫ s = 𝟙 _ ∧ w ≫ p = Sard.evalPt c} := by
  subst hp
  have hft : LocallyOfFiniteType p := locallyOfFiniteType_of_comp p (Sard.affStr m)
  have hqc : QuasiCompact p := QuasiCompact.of_comp p (Sard.affStr m)
  have hT : IsConstructible (Set.range p.base) := by
    have h := p.isLocallyConstructible_image (s := Set.univ) IsLocallyConstructible.univ
    rw [Set.image_univ] at h
    exact h.isConstructible
  have hT' : IsConstructible (X := PrimeSpectrum (MvPolynomial (Fin m) ℂ)) (Set.range p.base) :=
    hT
  convert isZariskiConstructible_of_isConstructible hT' using 1
  ext c
  constructor
  · rintro ⟨w, -, hw⟩
    exact ⟨w.base (IsLocalRing.closedPoint ℂ), by rw [← evalPt_closedPoint, ← hw]; rfl⟩
  · intro h
    obtain ⟨u, hu⟩ := exists_point_of_mem_range p c h
    exact ⟨u, by rw [← Category.assoc, hu, Sard.evalPt_affStr], hu⟩

end Constructible

/-! ### The Petri-failing loci are constructible -/

section Failing

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L] {n : ℕ}

/-- **The failing locus of each Brill–Noether stratum is Zariski constructible**, on the setting
of `mainTheorem`: the set of `c` such that `C_c` is smooth and carries a base-point-free `D` with
`h⁰ = r + 1`, `deg D = d` and non-injective Petri map is the image of the `ℂ`-points of the piece
of the stratum `(r, d)` (`openExistsPiecesWithTangents`), a scheme of finite type. -/
theorem isZariskiConstructible_failsWith (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (b : Fin n → Γ(L, ⊤)) (hb : IsCoordBasis X L b) (r d : ℕ) (hr : 1 ≤ r) :
    IsZariskiConstructible {c : Fin n → ℂ | Sard.FailsWith X L n r d (comb X L b c)} := by
  obtain ⟨F⟩ := openExistsPiecesWithTangents X hdim L hamp n hn hh0 hNS b hb r d hr
  have := F.ft
  have := F.qc
  convert isZariskiConstructible_image_points F.W F.s F.p F.hover using 1
  ext c
  constructor
  · exact F.cover c
  · rintro ⟨w, hws, hwp⟩
    obtain ⟨hs, i1, i2, i3, i4, D, K, hK, hD, -, ⟨hdeg, hh⟩, hni, -⟩ := F.realize c w hws hwp
    exact ⟨hs, i1, i2, i3, i4, D, K, hK, hD, hh, hdeg, hni⟩

end Failing

/-! ### (C) reduced to the Picard atlas -/

section Reduction

variable (X : Over (Spec (.of ℂ))) (L : X.left.Modules) (n : ℕ)

/-- The `ℂ`-point `w` over `c` of a family `𝒜` of line bundles on the curves of `|L|` is a
**jumping pair**: `C_c` is smooth of genus `n + 1`, the fibre of `𝒜` at `w` is `𝒪(D)` for a
base-point-free pencil `D` of degree `n`, and `hom(E_{C,D}, Q) ≠ 1` for some canonical `K` and
some Lazarsfeld–Mukai data `s`. -/
def HomJumpAt {b : Fin n → Γ(L, ⊤)} {W : Scheme.{0}} (p : W ⟶ Sard.affSp n)
    (𝒜 : (pullback (Sard.univQ b) p).Modules) (c : Fin n → ℂ) (w : Spec (.of ℂ) ⟶ W) : Prop :=
  IsSmoothCurveOfGenus X L (comb X L b c) (n + 1) ∧
    ∃ (_ : IsProper (curveOf X L (comb X L b c))) (_ : Smooth (curveOf X L (comb X L b c)))
      (_ : IsCurve ℂ (curveOf X L (comb X L b c)))
      (_ : IsLocallyNoetherian
        (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme)
      (D K : ClosedPoint
        (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme →₀ ℤ),
      IsCanonicalDivisor (curveOf X L (comb X L b c)) K ∧
      IsBasePointFree (curveOf X L (comb X L b c)) D ∧
      h0 (curveOf X L (comb X L b c)) D = 2 ∧ divDeg D = n ∧
      (∃ s, IsLMData L (comb X L b c) D s ∧ homTwist L (comb X L b c) D K s ≠ 1) ∧
      Sard.FibreIs X L n p 𝒜 c w D

/-- **The jumping pairs are locally constructible in a Picard atlas** (named; not proved): in the
coordinates of every basis, some atlas `A` of the relative `Pic^n` of the smooth curves of `|L|`
(`Sard.PicardAtlas`, which exists: `openPicardAtlas`) has an affine open cover on each member of
which the jumping pairs are the `ℂ`-points of a finite union of sets `V(I) ∩ D(g)`. -/
def HomJumpLocallyConstructible : Prop :=
  ∀ b : Fin n → Γ(L, ⊤), IsCoordBasis X L b → ∃ A : Sard.PicardAtlas X L n b n,
    Sard.Realize.LocallyConstructibleC A.s
      (fun w₀ => ∃ c, w₀ ≫ A.p = Sard.evalPt c ∧ HomJumpAt X L n A.p A.𝒜 c w₀)

/-- **The jumping pairs are constructible on the stratum `h⁰ = 2` of every Picard atlas** (named;
not proved): `Sard.OnStratumCharts` for `HomJumpAt`, the form in which the repository proves
`Sard.BPFOpenOnStratum`. -/
def HomJumpOnStratum : Prop :=
  ∀ (b : Fin n → Γ(L, ⊤)) (A : Sard.PicardAtlas X L n b n),
    Sard.OnStratumCharts A 1 (HomJumpAt X L n A.p A.𝒜)

variable {X L n}

/-- **(C) from the local constructibility of the jumping pairs in a Picard atlas.** The bad
locus is the image of the jumping pairs (moduli property of the atlas), these are the image of
the `ℂ`-points of a scheme of finite type (`Sard.Realize.realize_of_locallyConstructible`), and
the image of such a scheme in `ℂⁿ` is constructible (`isZariskiConstructible_image_points`). -/
theorem homLocusConstructible_of_locallyConstructible
    (h : HomJumpLocallyConstructible X L n) : HomLocusConstructible X L n := by
  intro b hb
  obtain ⟨A, hA⟩ := h b hb
  have := A.ft
  have := A.qc
  obtain ⟨W, Z, hft, hqc, -, hpts, honto⟩ :=
    Sard.Realize.realize_of_locallyConstructible A.s _ hA
  convert isZariskiConstructible_image_points W (Z ≫ A.s) (Z ≫ A.p)
    (by rw [Category.assoc, A.hover]) using 1
  ext c
  constructor
  · rintro ⟨hsm, hnot⟩
    have hsm' : IsSmoothCurveOfGenus X L (comb X L b c) (n + 1) := hsm
    have hnot' : ¬ HomIsOneAt X L n (comb X L b c) := hnot
    unfold HomIsOneAt at hnot'
    push Not at hnot'
    obtain ⟨i1, i2, i3, i4, D, K, hK, hD, h2, hdeg, s, hs, hne⟩ := hnot'
    obtain ⟨w₀, hw₀, hp₀, hF⟩ := A.onto c hsm' D hdeg
    obtain ⟨w, rfl⟩ := honto w₀ hw₀
      ⟨c, hp₀, hsm', i1, i2, i3, i4, D, K, hK, hD, h2, hdeg, ⟨s, hs, hne⟩, hF⟩
    exact ⟨w, hw₀, hp₀⟩
  · rintro ⟨w, hws, hwp⟩
    obtain ⟨c', hc', hsm, i1, i2, i3, i4, D, K, hK, hD, h2, hdeg, ⟨s, hs, hne⟩, -⟩ := hpts w hws
    obtain rfl : c = c' := Sard.evalPt_injective (hwp.symm.trans hc')
    refine ⟨hsm, fun H => ?_⟩
    change HomIsOneAt X L n (comb X L b c) at H
    exact hne (H D K hK hD h2 hdeg s hs)

/-- **Constructibility on the stratum gives local constructibility**: for a property `P` of the
points of an atlas which forces `h⁰ = r + 1` on the fibre, `Sard.OnStratumCharts` and the
determinantal description of the `h⁰` strata (`Sard.h0Locus_determinantal`) give
`Sard.Realize.LocallyConstructibleC` (the proof of `Sard.failingLocallyConstructible`, for any
`P`). -/
theorem locallyConstructible_of_onStratumCharts {b : Fin n → Γ(L, ⊤)} {d : ℕ}
    (A : Sard.PicardAtlas X L n b d) (r : ℕ)
    (P : (Fin n → ℂ) → (Spec (.of ℂ) ⟶ A.W) → Prop) (hS : Sard.OnStratumCharts A r P)
    (hh : ∀ (c : Fin n → ℂ) (w : Spec (.of ℂ) ⟶ A.W), w ≫ A.p = Sard.evalPt c → P c w →
      Module.finrank ℂ (cohomologyOverField ℂ
        (pullback.snd (pullback.snd (Sard.univQ b) A.p) w)
        ((Scheme.Modules.pullback (pullback.fst (pullback.snd (Sard.univQ b) A.p) w)).obj
          A.𝒜) 0) = r + 1) :
    Sard.Realize.LocallyConstructibleC A.s (fun w₀ => ∃ c, w₀ ≫ A.p = Sard.evalPt c ∧ P c w₀) := by
  intro x
  have := A.ft
  have := A.proper
  have := A.flat
  have := A.inv
  have : IsLocallyNoetherian A.W := LocallyOfFiniteType.isLocallyNoetherian A.s
  obtain ⟨A', _, U, _, hx, a, b', dm, hdet⟩ :=
    Sard.h0Locus_determinantal A.W _ (pullback.snd (Sard.univQ b) A.p) A.𝒜 x
  obtain ⟨κ, _, I, g, hrel⟩ := hS A' U
  refine ⟨A', inferInstance, U, inferInstance, hx,
    κ × ((Fin (a - (r + 1)) → Fin b') × (Fin (a - (r + 1)) → Fin a)), inferInstance,
    fun k => _root_.minorIdeal dm (a - r) ⊔ I k.1,
    fun k => g k.1 * (dm.submatrix k.2.1 k.2.2).det, fun φ hφ => ?_⟩
  have heq := (hdet φ r).2
  constructor
  · intro hP
    have hfin : Module.finrank ℂ (cohomologyOverField ℂ
        (pullback.snd (pullback.snd (Sard.univQ b) A.p) (Spec.map (CommRingCat.ofHom φ) ≫ U))
        ((Scheme.Modules.pullback (pullback.fst (pullback.snd (Sard.univQ b) A.p)
          (Spec.map (CommRingCat.ofHom φ) ≫ U))).obj A.𝒜) 0) = r + 1 := by
      obtain ⟨c, hc, hPc⟩ := hP
      exact hh c _ hc hPc
    obtain ⟨k1, hk1, hk2⟩ := (hrel φ hφ hfin).1 hP
    obtain ⟨hkill, hex⟩ := heq.1 hfin
    obtain ⟨fg, hfg⟩ := (Sard.exists_minor_ne_iff dm φ _).1 hex
    refine ⟨(k1, fg), fun y hy => ?_, ?_⟩
    · obtain ⟨y1, hy1, y2, hy2, rfl⟩ := Submodule.mem_sup.1 hy
      rw [map_add, hkill y1 hy1, hk1 y2 hy2, add_zero]
    · rw [map_mul]
      exact mul_ne_zero hk2 hfg
  · rintro ⟨⟨k1, fg⟩, hk1, hk2⟩
    have hkill : ∀ y ∈ _root_.minorIdeal dm (a - r), φ y = 0 :=
      fun y hy => hk1 y (Ideal.mem_sup_left hy)
    have hk1' : ∀ y ∈ I k1, φ y = 0 := fun y hy => hk1 y (Ideal.mem_sup_right hy)
    simp only at hk2
    rw [map_mul] at hk2
    have hfin := heq.2 ⟨hkill, (Sard.exists_minor_ne_iff dm φ _).2
      ⟨fg, right_ne_zero_of_mul hk2⟩⟩
    exact (hrel φ hφ hfin).2 ⟨k1, hk1', left_ne_zero_of_mul hk2⟩

variable [GrpObj X] [IsAbelianVariety ℂ X] [Stacks.Ample.IsInvertibleModule X.left L]

/-- **(C) from the constructibility of the jumping pairs on the stratum `h⁰ = 2`**, on the
setting of `mainTheorem`: the Picard atlas exists (`openPicardAtlas`), the stratum `h⁰ = 2` is
determinantal (`Sard.h0Locus_determinantal`, `Sard.fibreH0EqH0`), and Chevalley
(`homLocusConstructible_of_locallyConstructible`). -/
theorem homLocusConstructible_of_onStratum (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (h : HomJumpOnStratum X L n) : HomLocusConstructible X L n := by
  refine homLocusConstructible_of_locallyConstructible fun b hb => ?_
  obtain ⟨A⟩ := openPicardAtlas X hdim L hamp n hn hh0 hNS b hb n
  refine ⟨A, locallyConstructible_of_onStratumCharts A 1 _ (h b A) fun c w hc hP => ?_⟩
  obtain ⟨-, i1, i2, i3, i4, D, K, -, -, h2, -, -, hF⟩ := hP
  rw [Sard.fibreH0EqH0 b A.W A.p A.𝒜 c w hc D hF, h2]

end Reduction

end AbelianPetri.HomLocus
