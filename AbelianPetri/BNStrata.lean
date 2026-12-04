/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.CanonicalExists
import StacksFrontier.AlgebraicGeometry.InvertiblePullback.Basic
import StacksFrontier.AlgebraicGeometry.Picard.HilbertSchemeCurveSupplement
import StacksFrontier.AlgebraicGeometry.Picard.HilbertAbelMapDegree
import StacksFrontier.AlgebraicGeometry.Picard.HilbertFamilyPicardClass
import StacksFrontier.AlgebraicGeometry.Picard.DegreeAtLeastGenus
import StacksFrontier.AlgebraicGeometry.Picard.CurvePicardDegree
import StacksFrontier.AlgebraicGeometry.Divisors.DivisorPicardClassPullback
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.RelativeDimensionStrata
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange
import StacksFrontier.AlgebraicGeometry.Divisors.RegularImmersion.LocallyPrincipalFibre
import StacksFrontier.AlgebraicGeometry.Divisors.CartierRegular.LocallyPrincipal
import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionIntegral
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.StalkEquivalence.FieldFiber
import StacksFrontier.AlgebraicGeometry.DivisorFlatPullback.Basic
import StacksFrontier.AlgebraicGeometry.Variety.Curve.SmoothRelativeDimension

/-!
# The Brill–Noether strata over `|L|` (`OpenBNStratumPoincare`)

* `PicardAtlas` (named, true; what Stacks lacks): relative representability of `Pic^d` of the
  universal smooth curve `𝒞_U → U` over the smooth locus `U ⊆ 𝔸ⁿ`, and an étale cover of it
  carrying a Poincaré family `𝒜₀`, with its moduli property: every `ℂ`-point is a curve `C_c`
  with a line bundle `𝒪(D)`, `deg D = d`, and every such pair is a point.
* `BNCut` (named, true): inside any such atlas, the reduced locally closed stratum `W ↪ W₀` of
  `W^r_d` (`h⁰ = r + 1`, base-point free, Petri failing), quasi-compact, with the restricted family
  proper, flat, invertible, of constant `h⁰ = r + 1`, whose `ℂ`-points are exactly the failing
  points of the atlas.
* `bnStratumPoincare_of`: proved, the stratum with its Poincaré family (`realize` and `onto` are
  the atlas's moduli property read through `W ↪ W₀`).
* `openPicardAtlas`: proved, from the Hilbert scheme of degree `d + 2n` divisors of the universal
  curve over the smooth locus, twisted by `L⁻¹` (every class of degree `≥ g` is effective).
* `fibreH0EqH0`, `lineBundleDivisorInvariant`: proved. `BNCut` is left on two statements: base
  point freeness is open on the stratum (`BPFOpenOnStratum`) and Petri failure is a minor condition
  on it (`PetriClosedOnStratum`); `openBNStratumPoincare_of_split`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AbelianPetri
namespace Sard

open InfBN Stacks.Zeta

variable {X : Over (Spec (.of ℂ))} {L : X.left.Modules} {n : ℕ}

variable (X L n) in
/-- The fibre of a family `𝒜` over `pullback (univQ b) p` at the `ℂ`-point `w` (lying over the
curve `C_c`) is `𝒪(D)`, along every identification of `C_c` with the fibre. -/
def FibreIs {b : Fin n → Γ(L, ⊤)} {W : Scheme.{0}} (p : W ⟶ affSp n)
    (𝒜 : (pullback (univQ b) p).Modules) (c : Fin n → ℂ) (w : Spec (.of ℂ) ⟶ W)
    [IsProper (curveOf X L (comb X L b c))] [Smooth (curveOf X L (comb X L b c))]
    [IsCurve ℂ (curveOf X L (comb X L b c))]
    [IsLocallyNoetherian
      (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme]
    (D : ClosedPoint
      (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme →₀ ℤ) :
    Prop :=
  ∀ jW : (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme ⟶
      pullback (univQ b) p,
    jW ≫ pullback.snd (univQ b) p = curveOf X L (comb X L b c) ≫ w →
    jW ≫ pullback.fst (univQ b) p ≫ (univCurve b).subschemeι ≫
        pullback.fst X.hom (affStr n) =
      (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subschemeι →
    Nonempty ((Scheme.Modules.pullback jW).obj 𝒜 ≅ lineBundle L (comb X L b c) D)

variable (X L n) in
/-- The `ℂ`-point `w` over `c` is a failing pair of type `(r, d)`: the fibre is `𝒪(D)` with
`h⁰ = r + 1`, `deg D = d`, `D` base-point free and Petri failing. -/
def FailingAt (r d : ℕ) {b : Fin n → Γ(L, ⊤)} {W : Scheme.{0}} (p : W ⟶ affSp n)
    (𝒜 : (pullback (univQ b) p).Modules) (c : Fin n → ℂ) (w : Spec (.of ℂ) ⟶ W) : Prop :=
  IsSmoothCurveOfGenus X L (comb X L b c) (n + 1) ∧
    ∃ (_ : IsProper (curveOf X L (comb X L b c))) (_ : Smooth (curveOf X L (comb X L b c)))
      (_ : IsCurve ℂ (curveOf X L (comb X L b c)))
      (_ : IsLocallyNoetherian
        (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme)
      (D K : ClosedPoint
        (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme →₀ ℤ),
      IsCanonicalDivisor (curveOf X L (comb X L b c)) K ∧
      IsBasePointFree (curveOf X L (comb X L b c)) D ∧
      h0 (curveOf X L (comb X L b c)) D = r + 1 ∧ divDeg D = d ∧
      ¬ Function.Injective (petriMap (curveOf X L (comb X L b c)) D K) ∧
      FibreIs X L n p 𝒜 c w D

variable (X L n) in
/-- **An étale atlas of the relative `Pic^d` of the universal curve, with a Poincaré family**
(named, true; Stacks has `Pic` of a curve over a field and the Picard functor of a morphism as an
fppf sheaf, not its representability over a base, nor a Poincaré family étale-locally). -/
structure PicardAtlas (b : Fin n → Γ(L, ⊤)) (d : ℕ) where
  W : Scheme.{0}
  s : W ⟶ Spec (.of ℂ)
  ft : LocallyOfFiniteType s
  qc : QuasiCompact s
  p : W ⟶ affSp n
  hover : p ≫ affStr n = s
  proper : IsProper (pullback.snd (univQ b) p)
  flat : Flat (pullback.snd (univQ b) p)
  𝒜 : (pullback (univQ b) p).Modules
  inv : Stacks.Ample.IsInvertibleModule _ 𝒜
  /-- every `ℂ`-point is a smooth curve with a line bundle of degree `d` -/
  fibre : ∀ (c : Fin n → ℂ) (w : Spec (.of ℂ) ⟶ W), w ≫ s = 𝟙 _ → w ≫ p = evalPt c →
    IsSmoothCurveOfGenus X L (comb X L b c) (n + 1) ∧
    ∃ (_ : IsProper (curveOf X L (comb X L b c))) (_ : Smooth (curveOf X L (comb X L b c)))
      (_ : IsCurve ℂ (curveOf X L (comb X L b c)))
      (_ : IsLocallyNoetherian
        (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme)
      (D : ClosedPoint
        (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme →₀ ℤ),
      divDeg D = d ∧ FibreIs X L n p 𝒜 c w D
  /-- every smooth curve with a line bundle of degree `d` is a point -/
  onto : ∀ c, IsSmoothCurveOfGenus X L (comb X L b c) (n + 1) →
    ∀ [IsProper (curveOf X L (comb X L b c))] [Smooth (curveOf X L (comb X L b c))]
      [IsCurve ℂ (curveOf X L (comb X L b c))]
      [IsLocallyNoetherian
        (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme]
      (D : ClosedPoint
        (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme →₀ ℤ),
      divDeg D = d →
      ∃ w : Spec (.of ℂ) ⟶ W, w ≫ s = 𝟙 _ ∧ w ≫ p = evalPt c ∧ FibreIs X L n p 𝒜 c w D

/-- The map from the family restricted along `Z` to the family. -/
noncomputable def atlasLift {b : Fin n → Γ(L, ⊤)} {W₀ W : Scheme.{0}} (p₀ : W₀ ⟶ affSp n)
    (Z : W ⟶ W₀) : pullback (univQ b) (Z ≫ p₀) ⟶ pullback (univQ b) p₀ :=
  pullback.map _ _ _ _ (𝟙 _) Z (𝟙 _) (by simp) (by simp)

@[reassoc (attr := simp)]
theorem atlasLift_fst {b : Fin n → Γ(L, ⊤)} {W₀ W : Scheme.{0}} (p₀ : W₀ ⟶ affSp n)
    (Z : W ⟶ W₀) :
    atlasLift (b := b) p₀ Z ≫ pullback.fst (univQ b) p₀ = pullback.fst (univQ b) (Z ≫ p₀) := by
  simp [atlasLift]

@[reassoc (attr := simp)]
theorem atlasLift_snd {b : Fin n → Γ(L, ⊤)} {W₀ W : Scheme.{0}} (p₀ : W₀ ⟶ affSp n)
    (Z : W ⟶ W₀) :
    atlasLift (b := b) p₀ Z ≫ pullback.snd (univQ b) p₀ = pullback.snd (univQ b) (Z ≫ p₀) ≫ Z := by
  simp [atlasLift]

/-- A fibre of the atlas family is a fibre of the restricted family. -/
theorem FibreIs.restrict {b : Fin n → Γ(L, ⊤)} {W₀ W : Scheme.{0}} {p₀ : W₀ ⟶ affSp n}
    {𝒜 : (pullback (univQ b) p₀).Modules} (Z : W ⟶ W₀) (c : Fin n → ℂ)
    (w : Spec (.of ℂ) ⟶ W)
    [IsProper (curveOf X L (comb X L b c))] [Smooth (curveOf X L (comb X L b c))]
    [IsCurve ℂ (curveOf X L (comb X L b c))]
    [IsLocallyNoetherian
      (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme]
    (D : ClosedPoint
      (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme →₀ ℤ)
    (h : FibreIs X L n p₀ 𝒜 c (w ≫ Z) D) :
    FibreIs X L n (Z ≫ p₀) ((Scheme.Modules.pullback (atlasLift p₀ Z)).obj 𝒜) c w D := by
  intro jW h1 h2
  obtain ⟨e⟩ := h (jW ≫ atlasLift p₀ Z)
    (by rw [Category.assoc, atlasLift_snd, reassoc_of% h1])
    (by rw [Category.assoc, atlasLift_fst_assoc]; exact h2)
  exact ⟨(Scheme.Modules.pullbackComp jW (atlasLift p₀ Z)).app 𝒜 ≪≫ e⟩

/-- **The Brill–Noether stratum inside the atlas** (named, true): the reduced locally closed locus
of `W^r_d` (`h⁰ = r + 1`, base-point free, Petri failing; semicontinuity of `h⁰`, openness of
base-point freeness, closedness of Petri failure on the stratum), with the restricted family. -/
structure BNCut {b : Fin n → Γ(L, ⊤)} {d : ℕ} (A : PicardAtlas X L n b d) (r : ℕ) where
  W : Scheme.{0}
  Z : W ⟶ A.W
  ft : LocallyOfFiniteType (Z ≫ A.s)
  qc : QuasiCompact (Z ≫ A.s)
  red : IsReduced W
  proper : IsProper (pullback.snd (univQ b) (Z ≫ A.p))
  flat : Flat (pullback.snd (univQ b) (Z ≫ A.p))
  inv : Stacks.Ample.IsInvertibleModule _ ((Scheme.Modules.pullback (atlasLift A.p Z)).obj A.𝒜)
  /-- constant `h⁰ = r + 1` on the `ℂ`-fibres of the restricted family -/
  h0fibre : ∀ w : Spec (.of ℂ) ⟶ W, w ≫ Z ≫ A.s = 𝟙 _ →
    Module.finrank ℂ (cohomologyOverField ℂ (pullback.snd (pullback.snd (univQ b) (Z ≫ A.p)) w)
      ((Scheme.Modules.pullback (pullback.fst (pullback.snd (univQ b) (Z ≫ A.p)) w)).obj
        ((Scheme.Modules.pullback (atlasLift A.p Z)).obj A.𝒜)) 0) = r + 1
  /-- its `ℂ`-points are failing points of the atlas -/
  points : ∀ (c : Fin n → ℂ) (w : Spec (.of ℂ) ⟶ W), w ≫ Z ≫ A.s = 𝟙 _ →
    w ≫ Z ≫ A.p = evalPt c → FailingAt X L n r d A.p A.𝒜 c (w ≫ Z)
  /-- and every failing point of the atlas is one of them -/
  onto : ∀ (c : Fin n → ℂ) (w₀ : Spec (.of ℂ) ⟶ A.W), w₀ ≫ A.s = 𝟙 _ → w₀ ≫ A.p = evalPt c →
    FailingAt X L n r d A.p A.𝒜 c w₀ → ∃ w : Spec (.of ℂ) ⟶ W, w ≫ Z = w₀

/-- **The stratum with its Poincaré family, from an atlas and its cut** (proved). -/
noncomputable def bnStratumPoincare_of {b : Fin n → Γ(L, ⊤)} {r d : ℕ}
    (A : PicardAtlas X L n b d) (C : BNCut A r) (hr : 1 ≤ r) (hd : d < n) :
    BNStratumPoincare X L n b r d where
  W := C.W
  s := C.Z ≫ A.s
  ft := C.ft
  qc := C.qc
  red := C.red
  p := C.Z ≫ A.p
  hover := by rw [Category.assoc, A.hover]
  proper := C.proper
  flat := C.flat
  𝒜 := (Scheme.Modules.pullback (atlasLift A.p C.Z)).obj A.𝒜
  inv := C.inv
  h0fibre := C.h0fibre
  realize := by
    intro c w hw hwp
    obtain ⟨hs, i1, i2, i3, i4, D, K, hK, hD, hh, hdeg, hni, hF⟩ := C.points c w hw hwp
    exact ⟨hs, i1, i2, i3, i4, D, K, hK, hD, by omega, by omega, hni, hh,
      FibreIs.restrict C.Z c w D hF⟩
  onto := by
    intro c hs _ _ _ _ D K hK hD hh hdeg hni
    obtain ⟨w₀, hw₀, hp₀, hF⟩ := A.onto c hs D hdeg
    obtain ⟨w, rfl⟩ := C.onto c w₀ hw₀ hp₀
      ⟨hs, inferInstance, inferInstance, inferInstance, inferInstance, D, K, hK, hD, hh, hdeg,
        hni, hF⟩
    exact ⟨w, by rw [← Category.assoc]; exact hw₀, by rw [← Category.assoc]; exact hp₀,
      FibreIs.restrict C.Z c w D hF⟩

/-! ### (a) The `h⁰ ≥ r + 1` locus is determinantal -/

namespace BNCutA

/-- Over `ℂ`: `dim ker d(φ) ≥ r + 1` iff `φ` kills the `(a - r)`-minors of `d`. -/
theorem le_finrank_ker_iff {A : Type} [CommRing A] {a b : ℕ} (d : Matrix (Fin b) (Fin a) A)
    (φ : A →+* ℂ) (r : ℕ) :
    r + 1 ≤ Module.finrank ℂ (LinearMap.ker (d.map φ).mulVecLin) ↔
      ∀ y ∈ _root_.minorIdeal d (a - r), φ y = 0 := by
  have hr := KerDim.rank_add_finrank_ker (d.map φ)
  have hmap : _root_.minorIdeal (d.map φ) (a - r) = Ideal.map φ (_root_.minorIdeal d (a - r)) :=
    StacksDraft.MinorRank.minorIdeal_map φ d (a - r)
  have htop := StacksDraft.MinorRank.minorIdeal_eq_top_iff_le_rank (d.map φ) (a - r)
  constructor
  · intro h y hy
    have hne : _root_.minorIdeal (d.map φ) (a - r) ≠ ⊤ := fun ht => by
      have := htop.1 ht
      omega
    have hbot : _root_.minorIdeal (d.map φ) (a - r) = ⊥ :=
      (Ideal.eq_bot_or_top _).resolve_right hne
    have hmem : φ y ∈ _root_.minorIdeal (d.map φ) (a - r) := by
      rw [hmap]
      exact Ideal.mem_map_of_mem _ hy
    rw [hbot, Ideal.mem_bot] at hmem
    exact hmem
  · intro h
    by_contra hlt
    have hle : a - r ≤ (d.map φ).rank := by omega
    have ht := htop.2 hle
    rw [hmap] at ht
    have hle' : Ideal.map φ (_root_.minorIdeal d (a - r)) ≤ ⊥ := by
      rw [Ideal.map_le_iff_le_comap]
      intro y hy
      rw [Ideal.mem_comap, Ideal.mem_bot]
      exact h y hy
    rw [ht] at hle'
    have h1 : (1 : ℂ) ∈ (⊥ : Ideal ℂ) := hle' Submodule.mem_top
    exact one_ne_zero (Ideal.mem_bot.1 h1)

/-- Over `ℂ`: `dim ker d(φ) = r + 1` iff `φ` kills the `(a - r)`-minors and not all the
`(a - (r + 1))`-minors. -/
theorem finrank_ker_eq_iff {A : Type} [CommRing A] {a b : ℕ} (d : Matrix (Fin b) (Fin a) A)
    (φ : A →+* ℂ) (r : ℕ) :
    Module.finrank ℂ (LinearMap.ker (d.map φ).mulVecLin) = r + 1 ↔
      (∀ y ∈ _root_.minorIdeal d (a - r), φ y = 0) ∧
        ∃ y ∈ _root_.minorIdeal d (a - (r + 1)), φ y ≠ 0 := by
  rw [← le_finrank_ker_iff d φ r]
  have h2 := le_finrank_ker_iff d φ (r + 1)
  constructor
  · intro h
    refine ⟨h.ge, ?_⟩
    by_contra hc
    push Not at hc
    have := h2.2 hc
    omega
  · rintro ⟨h1, y, hy, hne⟩
    have : ¬ (r + 1 + 1 ≤ Module.finrank ℂ (LinearMap.ker (d.map φ).mulVecLin)) :=
      fun h => hne (h2.1 h y hy)
    omega

end BNCutA

/-- **(a) The `h⁰ ≥ r + 1` locus of a proper flat family is determinantal** (proved): near every
point of a locally noetherian base there is an affine open `Spec A` and a matrix `d` over `A` with
`h⁰ ≥ r + 1` at a `ℂ`-point `φ` iff `φ` kills the `(a - r)`-minors of `d`, for every `r`. -/
theorem h0Locus_determinantal (S : Scheme.{0}) [IsLocallyNoetherian S] (P : Scheme.{0})
    (q : P ⟶ S) [IsProper q] [Flat q] (F : P.Modules) [Stacks.Ample.IsInvertibleModule P F]
    (x : S) :
    ∃ (A : Type) (_ : CommRing A) (U : Spec (.of A) ⟶ S) (_ : IsOpenImmersion U),
      x ∈ Set.range U.base ∧ ∃ (a b : ℕ) (d : Matrix (Fin b) (Fin a) A),
        ∀ (φ : A →+* ℂ) (r : ℕ),
          (r + 1 ≤ Module.finrank ℂ (cohomologyOverField ℂ
            (pullback.snd q (Spec.map (CommRingCat.ofHom φ) ≫ U))
            ((Scheme.Modules.pullback
              (pullback.fst q (Spec.map (CommRingCat.ofHom φ) ≫ U))).obj F) 0) ↔
            ∀ y ∈ _root_.minorIdeal d (a - r), φ y = 0) ∧
          (Module.finrank ℂ (cohomologyOverField ℂ
            (pullback.snd q (Spec.map (CommRingCat.ofHom φ) ≫ U))
            ((Scheme.Modules.pullback
              (pullback.fst q (Spec.map (CommRingCat.ofHom φ) ≫ U))).obj F) 0) = r + 1 ↔
            (∀ y ∈ _root_.minorIdeal d (a - r), φ y = 0) ∧
              ∃ y ∈ _root_.minorIdeal d (a - (r + 1)), φ y ≠ 0) := by
  obtain ⟨A, _, U, _, hx, a, b, d, hiso⟩ := Sard.h0BaseChangeComplex S P q F x
  refine ⟨A, inferInstance, U, inferInstance, hx, a, b, d, fun φ r => ?_⟩
  obtain ⟨i⟩ := hiso (.of ℂ) (CommRingCat.ofHom φ)
  have hfin := ((cohomologyOverFieldZeroIsoSections ℂ _ _) ≪≫ i).toLinearEquiv.finrank_eq
  rw [hfin]
  exact ⟨BNCutA.le_finrank_ker_iff d φ r, BNCutA.finrank_ker_eq_iff d φ r⟩

/-- Every `ℂ`-point of `𝔸ⁿ` over `ℂ` is `evalPt c`. -/
theorem exists_evalPt (t : Spec (.of ℂ) ⟶ affSp n) (ht : t ≫ affStr n = 𝟙 _) :
    ∃ c : Fin n → ℂ, t = evalPt c := by
  let ψ := Spec.preimage t
  have hψ : Spec.map ψ = t := Spec.map_preimage t
  have hC : CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin n) ℂ)) ≫ ψ = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, hψ, ht, Spec.map_id]
  refine ⟨fun i => ψ.hom (MvPolynomial.X i), ?_⟩
  rw [← hψ]
  congr 1
  ext1
  apply MvPolynomial.ringHom_ext
  · intro z
    have := congrArg (fun g => CommRingCat.Hom.hom g z) hC
    simpa using this
  · intro i
    simp

variable (X L n) in
/-- **The fibre over a point is the curve** (named, true): if the family `𝒜` has fibre `𝒪(D)` on
`C_c` at `w` (`FibreIs`), its `h⁰` on the fibre over `w` is `h0 C_c D = dim L(D)`. Two facts: the
fibre of `pullback (univQ b) p` over `w` is `C_c`, through a `jW` as in `FibreIs`
(`UniversalCurveBaseChange`), and `H⁰(C, lineBundle D) ≅ L(D)` (`h0` is the Riemann–Roch space of
the function field). -/
def FibreH0EqH0 : Prop :=
  ∀ (b : Fin n → Γ(L, ⊤)) (W : Scheme.{0}) (p : W ⟶ affSp n)
    (𝒜 : (pullback (univQ b) p).Modules) (c : Fin n → ℂ) (w : Spec (.of ℂ) ⟶ W),
    w ≫ p = evalPt c →
    ∀ [IsProper (curveOf X L (comb X L b c))] [Smooth (curveOf X L (comb X L b c))]
      [IsCurve ℂ (curveOf X L (comb X L b c))]
      [IsLocallyNoetherian
        (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme]
      (D : ClosedPoint
        (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme →₀ ℤ),
      FibreIs X L n p 𝒜 c w D →
      Module.finrank ℂ (cohomologyOverField ℂ (pullback.snd (pullback.snd (univQ b) p) w)
        ((Scheme.Modules.pullback (pullback.fst (pullback.snd (univQ b) p) w)).obj 𝒜) 0) =
        h0 (curveOf X L (comb X L b c)) D

/-! ### `FibreH0EqH0` -/

open Stacks.AlgebraicGeometry.SectionsBaseChange in
/-- `h⁰` is invariant under an isomorphism of schemes over `ℂ`. -/
theorem finrank_h0_iso {C Y : Scheme.{0}} (fC : C ⟶ Spec (.of ℂ)) [CompactSpace C]
    [QuasiSeparatedSpace C] (F : C.Modules) [F.IsQuasicoherent] (e : Y ≅ C) :
    Module.finrank ℂ (cohomologyOverField ℂ (e.hom ≫ fC)
      ((Scheme.Modules.pullback e.hom).obj F) 0) =
      Module.finrank ℂ (cohomologyOverField ℂ fC F 0) := by
  have H : IsPullback e.hom (e.hom ≫ fC) fC (𝟙 _) := IsPullback.of_horiz_isIso ⟨by simp⟩
  rw [finrank_h0, finrank_h0]
  obtain ⟨E, -⟩ := exists_linearEquiv_sections_baseChange H F
  let := baseAlgebra (𝟙 (Spec (.of ℂ)))
  let := baseModule fC F ⊤
  let := baseModule (e.hom ≫ fC) ((Scheme.Modules.pullback e.hom).obj F) ⊤
  let : Field Γ(Spec (.of ℂ), ⊤) := isField_ΓSpecℂ.toField
  exact E.finrank_eq.symm.trans Module.finrank_baseChange

/-- `H^n` of isomorphic modules. -/
noncomputable def cohMapIso {Y : Scheme.{0}} (f : Y ⟶ Spec (.of ℂ)) {A B : Y.Modules} (M : A ≅ B)
    (k : ℕ) : cohomologyOverField ℂ f A k ≅ cohomologyOverField ℂ f B k :=
  (ModuleCat.restrictScalars _).mapIso
    (((SheafOfModules.evaluation Y.ringCatSheaf (Opposite.op (⊤ : Y.Opens))).rightDerived k).mapIso
        M)

theorem evalPt_affStr (c : Fin n → ℂ) : evalPt c ≫ affStr n = 𝟙 _ := by
  rw [evalPt, affStr, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change MvPolynomial.eval c (algebraMap ℂ (MvPolynomial (Fin n) ℂ) x) = x
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]

variable (X) in
/-- `g = (id, c) : X → X × 𝔸ⁿ`. -/
noncomputable def gMap (c : Fin n → ℂ) : X.left ⟶ pullback X.hom (affStr n) :=
  pullback.lift (𝟙 _) (X.hom ≫ evalPt c)
    (by rw [Category.id_comp, Category.assoc, evalPt_affStr, Category.comp_id])

@[reassoc (attr := simp)]
theorem gMap_fst (c : Fin n → ℂ) : gMap X c ≫ pullback.fst X.hom (affStr n) = 𝟙 _ :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem gMap_snd (c : Fin n → ℂ) :
    gMap X c ≫ pullback.snd X.hom (affStr n) = X.hom ≫ evalPt c :=
  pullback.lift_snd _ _ _

variable (X) in
theorem isPullback_gMap (c : Fin n → ℂ) :
    IsPullback (gMap X c) X.hom (pullback.snd X.hom (affStr n)) (evalPt c) := by
  refine IsPullback.of_right ?_ (gMap_snd c) (IsPullback.of_hasPullback X.hom (affStr n))
  rw [gMap_fst, evalPt_affStr]
  exact IsPullback.of_horiz_isIso ⟨by simp⟩

/-- `g^* xᵢ = cᵢ`. -/
theorem gMap_coordA (c : Fin n → ℂ) (i : Fin n) :
    (gMap X c).appTop (coordA X i) = scalars X (c i) := by
  have h1 : (gMap X c).appTop (coordA X i) =
      (X.hom ≫ evalPt c).appTop
        ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) ℂ))).inv.hom (MvPolynomial.X i)) := by
    rw [← gMap_snd]; rfl
  rw [h1, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, evalPt, spec_appTop_ΓSpecIso_inv]
  simp only [CommRingCat.hom_ofHom, MvPolynomial.eval_X]
  rfl

theorem appTop_of_eq_id {Y : Scheme.{0}} (f : Y ⟶ Y) (hf : f = 𝟙 _) (r : Γ(Y, ⊤)) :
    f.appTop r = r := by
  subst hf; rfl

/-- **`C_c = g^{-1} 𝒞`.** -/
theorem zeroScheme_comb_eq_comap [Stacks.Ample.IsInvertibleModule X.left L]
    (b : Fin n → Γ(L, ⊤)) (c : Fin n → ℂ) :
    Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c) =
      (univCurve b).comap (gMap X c) := by
  have hL : SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L :=
    inferInstanceAs (Stacks.SheafOfModules.IsInvertible X.left.presheaf _ L)
  have i1 : SheafOfModules.IsInvertible (pullback X.hom (affStr n)).sheaf.obj
      (pullback X.hom (affStr n)).ringCatSheaf.property
      ((Scheme.Modules.pullback (pullback.fst X.hom (affStr n))).obj L) :=
    isInvertible_pullbackObj _ L
  have i2 : SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property
      ((Scheme.Modules.pullback (pullback.fst X.hom (affStr n)) ⋙
        Scheme.Modules.pullback (gMap X c)).obj L) :=
    isInvertible_pullbackObj (gMap X c) _
  have i3 : SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property
      ((Scheme.Modules.pullback (gMap X c ≫ pullback.fst X.hom (affStr n))).obj L) :=
    isInvertible_pullbackObj _ L
  have e1 := GoodNeighbourhood.zeroScheme_pullback_eq_comap (gMap X c)
    ((Scheme.Modules.pullback (pullback.fst X.hom (affStr n))).obj L) (univSection b)
  have hsec : Scheme.Modules.Hom.app
      ((Scheme.Modules.pullbackComp (gMap X c) (pullback.fst X.hom (affStr n))).app L).hom ⊤
      (pullbackGlobalSections (gMap X c)
        ((Scheme.Modules.pullback (pullback.fst X.hom (affStr n))).obj L) (univSection b)) =
      pullbackGlobalSections (gMap X c ≫ pullback.fst X.hom (affStr n)) L (comb X L b c) := by
    rw [univSection, comb, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [SectionsEqualizer.pullbackGlobalSections_smul (gMap X c ≫ pullback.fst X.hom (affStr n)),
      SectionsEqualizer.pullbackGlobalSections_smul (gMap X c), Scheme.Modules.Hom.app_smul,
      pullbackGlobal_eq_pgs, gMap_coordA,
      appTop_of_eq_id _ (gMap_fst c),
      ← SectionsEqualizer.pullbackGlobalSections_comp (gMap X c) _ L (b i)]
    rfl
  have e2 := zeroScheme_eq_of_iso
    ((Scheme.Modules.pullbackComp (gMap X c) (pullback.fst X.hom (affStr n))).app L) hsec
  have e3 := GoodNeighbourhood.zeroScheme_pullback_eq_comap
    (gMap X c ≫ pullback.fst X.hom (affStr n)) L (comb X L b c)
  have e4 : (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).comap
      (gMap X c ≫ pullback.fst X.hom (affStr n)) =
      Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c) := by
    rw [gMap_fst, Scheme.IdealSheafData.comap_id]
  exact e4.symm.trans (e3.symm.trans (e2.symm.trans e1))

/-- **The universal curve over the `ℂ`-point `c` is `C_c`.** -/
theorem exists_curve_isPullback [Stacks.Ample.IsInvertibleModule X.left L]
    (b : Fin n → Γ(L, ⊤)) (c : Fin n → ℂ) :
    ∃ ι' : (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme ⟶
        (univCurve b).subscheme,
      ι' ≫ (univCurve b).subschemeι ≫ pullback.fst X.hom (affStr n) =
        (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subschemeι ∧
      IsPullback ι' (curveOf X L (comb X L b c)) (univQ b) (evalPt c) := by
  rw [curveOf, zeroScheme_comb_eq_comap b c]
  have hC := (GoodNeighbourhood.isPullback_comap_subschemeι (univCurve b) (gMap X c)).flip
  refine ⟨_, ?_, hC.paste_vert (isPullback_gMap X c)⟩
  have hw := hC.w =≫ pullback.fst X.hom (affStr n)
  simp only [Category.assoc, gMap_fst, Category.comp_id] at hw ⊢
  exact hw

/-- **`FibreH0EqH0`, proved**: the fibre over `w` is `C_c` (`exists_curve_isPullback`), `h⁰` is
invariant under that isomorphism (`finrank_h0_iso`, flat base change along `𝟙`), and
`h⁰(C, lineBundle D) = h0 D` (`Sard.lineBundleH0`). -/
theorem fibreH0EqH0 [Stacks.Ample.IsInvertibleModule X.left L] : FibreH0EqH0 X L n := by
  intro b W p 𝒜 c w hw _ _ _ _ D hF
  obtain ⟨ι', hι, hPB⟩ := exists_curve_isPullback (L := L) b c
  let jW : (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme ⟶
      pullback (univQ b) p :=
    pullback.lift ι' (curveOf X L (comb X L b c) ≫ w) (by rw [hPB.w, Category.assoc, hw])
  have hj1 : jW ≫ pullback.snd (univQ b) p = curveOf X L (comb X L b c) ≫ w :=
    pullback.lift_snd _ _ _
  have hj2 : jW ≫ pullback.fst (univQ b) p = ι' := pullback.lift_fst _ _ _
  obtain ⟨E⟩ := hF jW hj1 (by rw [reassoc_of% hj2]; exact hι)
  have S2 : IsPullback jW (curveOf X L (comb X L b c)) (pullback.snd (univQ b) p) w :=
    IsPullback.of_right (by rw [hj2, hw]; exact hPB) hj1 (IsPullback.of_hasPullback _ _)
  let e := S2.isoPullback
  have hs : e.inv ≫ curveOf X L (comb X L b c) = pullback.snd (pullback.snd (univQ b) p) w :=
    S2.isoPullback_inv_snd
  have hf : e.inv ≫ jW = pullback.fst (pullback.snd (univQ b) p) w := S2.isoPullback_inv_fst
  have hA : Stacks.Ample.IsInvertibleModule _ (lineBundle L (comb X L b c) D) :=
    (Stacks.Picard.picardRepresentative _
      (divisorClass (curveOf X L (comb X L b c)) D)).property.toAlgebraicGeometry
  have : (lineBundle L (comb X L b c) D).IsQuasicoherent :=
    Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule _
  have : CompactSpace (Stacks.RegularSectionSequence.zeroScheme X.left L
      (comb X L b c)).subscheme :=
    QuasiCompact.compactSpace_of_compactSpace (curveOf X L (comb X L b c))
  have : QuasiSeparatedSpace
      (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme :=
    quasiSeparatedSpace_of_quasiSeparated (curveOf X L (comb X L b c))
  let M : (Scheme.Modules.pullback (pullback.fst (pullback.snd (univQ b) p) w)).obj 𝒜 ≅
      (Scheme.Modules.pullback e.symm.hom).obj (lineBundle L (comb X L b c) D) :=
    eqToIso (by rw [← hf]) ≪≫ ((Scheme.Modules.pullbackComp e.inv jW).app 𝒜).symm ≪≫
      (Scheme.Modules.pullback e.inv).mapIso E
  rw [← lineBundleH0 X L (comb X L b c) D,
    ← finrank_h0_iso (curveOf X L (comb X L b c)) _ e.symm,
    ← (cohMapIso (e.symm.hom ≫ curveOf X L (comb X L b c)) M 0).toLinearEquiv.finrank_eq,
    Iso.symm_hom, hs]

/-- **The failing locus of an atlas, realised by a reduced finite-type scheme** (named, true):
`BNCut` without the family clauses. -/
structure BNLocus {b : Fin n → Γ(L, ⊤)} {d : ℕ} (A : PicardAtlas X L n b d) (r : ℕ) where
  W : Scheme.{0}
  Z : W ⟶ A.W
  ft : LocallyOfFiniteType (Z ≫ A.s)
  qc : QuasiCompact (Z ≫ A.s)
  red : IsReduced W
  points : ∀ (c : Fin n → ℂ) (w : Spec (.of ℂ) ⟶ W), w ≫ Z ≫ A.s = 𝟙 _ →
    w ≫ Z ≫ A.p = evalPt c → FailingAt X L n r d A.p A.𝒜 c (w ≫ Z)
  onto : ∀ (c : Fin n → ℂ) (w₀ : Spec (.of ℂ) ⟶ A.W), w₀ ≫ A.s = 𝟙 _ → w₀ ≫ A.p = evalPt c →
    FailingAt X L n r d A.p A.𝒜 c w₀ → ∃ w : Spec (.of ℂ) ⟶ W, w ≫ Z = w₀

theorem isPullback_atlasLift {b : Fin n → Γ(L, ⊤)} {W₀ W : Scheme.{0}} (p₀ : W₀ ⟶ affSp n)
    (Z : W ⟶ W₀) :
    IsPullback (atlasLift (b := b) p₀ Z) (pullback.snd (univQ b) (Z ≫ p₀))
      (pullback.snd (univQ b) p₀) Z :=
  IsPullback.of_right (by rw [atlasLift_fst]; exact IsPullback.of_hasPullback _ _)
    (atlasLift_snd p₀ Z) (IsPullback.of_hasPullback _ _)

/-- **`BNCut` from the failing locus and the fibre identification** (proved): properness and
flatness by base change, invertibility by Stacks 0B8L, `h⁰ = r + 1` on the fibres from
`FibreH0EqH0` at the failing pairs. -/
noncomputable def bnCut_of {b : Fin n → Γ(L, ⊤)} {r d : ℕ} (A : PicardAtlas X L n b d)
    (Λ : BNLocus A r) (hF : FibreH0EqH0 X L n) : BNCut A r where
  W := Λ.W
  Z := Λ.Z
  ft := Λ.ft
  qc := Λ.qc
  red := Λ.red
  proper := MorphismProperty.of_isPullback (P := @IsProper) (isPullback_atlasLift A.p Λ.Z) A.proper
  flat := MorphismProperty.of_isPullback (P := @Flat) (isPullback_atlasLift A.p Λ.Z) A.flat
  inv := by
    have := A.inv
    exact Stacks.InvertiblePullback.isInvertibleModule_schemeModulesPullback _ _
  h0fibre := by
    intro w hw
    obtain ⟨c, hc⟩ := exists_evalPt (w ≫ Λ.Z ≫ A.p) (by
      simp only [Category.assoc, A.hover]
      simpa using hw)
    obtain ⟨-, i1, i2, i3, i4, D, K, -, -, hh, -, -, hF'⟩ := Λ.points c w hw hc
    rw [hF b Λ.W (Λ.Z ≫ A.p) _ c w hc D (FibreIs.restrict Λ.Z c w D hF'), hh]
  points := Λ.points
  onto := Λ.onto

variable (X L n) in
/-- Every stratum has a Picard atlas (named, true). -/
def ExistsPicardAtlas : Prop :=
  ∀ b : Fin n → Γ(L, ⊤), IsCoordBasis X L b → ∀ d : ℕ, d < n → Nonempty (PicardAtlas X L n b d)

variable (X L n) in
/-- Every Picard atlas has its Brill–Noether cut (named, true). -/
def ExistsBNCut : Prop :=
  ∀ b : Fin n → Γ(L, ⊤), IsCoordBasis X L b → ∀ r d : ℕ, 1 ≤ r → d < n →
    ∀ A : PicardAtlas X L n b d, Nonempty (BNCut A r)

theorem existsBNStratumPoincare_of (hA : ExistsPicardAtlas X L n) (hC : ExistsBNCut X L n) :
    ExistsBNStratumPoincare X L n :=
  fun b hb r d hr hd =>
    let ⟨A⟩ := hA b hb d hd
    let ⟨C⟩ := hC b hb r d hr hd A
    ⟨bnStratumPoincare_of A C hr hd⟩

namespace Realize

/-- A `ℂ`-point of a coproduct factors through one summand. -/
theorem exists_factor_sigma {ι : Type} {Y : ι → Scheme.{0}} (w : Spec (.of ℂ) ⟶ ∐ Y) :
    ∃ (i : ι) (w' : Spec (.of ℂ) ⟶ Y i), w' ≫ Sigma.ι Y i = w := by
  let z : Spec (.of ℂ) := IsLocalRing.closedPoint ℂ
  obtain ⟨⟨i, y⟩, hy⟩ := (sigmaMk Y).surjective (w.base z)
  have hr : Set.range w.base ⊆ Set.range (Sigma.ι Y i).base := by
    rintro _ ⟨z', rfl⟩
    rw [Subsingleton.elim z' z, ← hy, sigmaMk_mk]
    exact ⟨y, rfl⟩
  exact ⟨i, IsOpenImmersion.lift _ w hr, IsOpenImmersion.lift_fac _ _ _⟩

/-- A `ℂ`-point in the range of an open immersion from `Spec A` is a ring map `A → ℂ`. -/
theorem exists_ringHom_of_mem_range {W₀ : Scheme.{0}} {A : Type} [CommRing A]
    (U : Spec (.of A) ⟶ W₀) [IsOpenImmersion U] (w₀ : Spec (.of ℂ) ⟶ W₀)
    (h : w₀.base (IsLocalRing.closedPoint ℂ) ∈ Set.range U.base) :
    ∃ φ : A →+* ℂ, Spec.map (CommRingCat.ofHom φ) ≫ U = w₀ := by
  have hr : Set.range w₀.base ⊆ Set.range U.base := by
    rintro _ ⟨z', rfl⟩
    rw [Subsingleton.elim z' (IsLocalRing.closedPoint ℂ)]
    exact h
  refine ⟨(Spec.preimage (IsOpenImmersion.lift U w₀ hr)).hom, ?_⟩
  rw [CommRingCat.ofHom_hom, Spec.map_preimage, IsOpenImmersion.lift_fac]

/-- A predicate on `ℂ`-points of `W₀` which on an affine open cover is a finite union of
`V(I) ∩ D(g)`. -/
def LocallyConstructibleC {W₀ : Scheme.{0}} (s₀ : W₀ ⟶ Spec (.of ℂ))
    (Pr : (Spec (.of ℂ) ⟶ W₀) → Prop) : Prop :=
  ∀ x : W₀, ∃ (A : Type) (_ : CommRing A) (U : Spec (.of A) ⟶ W₀) (_ : IsOpenImmersion U),
    x ∈ Set.range U.base ∧ ∃ (κ : Type) (_ : Fintype κ) (I : κ → Ideal A) (g : κ → A),
      ∀ φ : A →+* ℂ, Spec.map (CommRingCat.ofHom φ) ≫ U ≫ s₀ = 𝟙 _ →
        (Pr (Spec.map (CommRingCat.ofHom φ) ≫ U) ↔ ∃ k, (∀ y ∈ I k, φ y = 0) ∧ φ (g k) ≠ 0)

/-- The ring of the piece `V(I) ∩ D(g)`, reduced. -/
abbrev pieceRing {A : Type} [CommRing A] (I : Ideal A) (g : A) : Type :=
  Localization.Away (Ideal.Quotient.mk I g) ⧸ nilradical (Localization.Away (Ideal.Quotient.mk I g))

noncomputable abbrev pieceMap {A : Type} [CommRing A] (I : Ideal A) (g : A) :
    A →+* pieceRing I g :=
  ((Ideal.Quotient.mk _).comp (algebraMap (A ⧸ I) _)).comp (Ideal.Quotient.mk I)

theorem pieceMap_finiteType {A : Type} [CommRing A] (I : Ideal A) (g : A) :
    (pieceMap I g).FiniteType := by
  refine RingHom.FiniteType.comp ?_ (RingHom.FiniteType.of_surjective _
      Ideal.Quotient.mk_surjective)
  refine RingHom.FiniteType.comp
    (RingHom.FiniteType.of_surjective _ Ideal.Quotient.mk_surjective) ?_
  rw [RingHom.finiteType_algebraMap]
  exact IsLocalization.finiteType_of_monoid_fg (Submonoid.powers (Ideal.Quotient.mk I g)) _

instance pieceRing_isReduced {A : Type} [CommRing A] (I : Ideal A) (g : A) :
    _root_.IsReduced (pieceRing I g) :=
  (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical ⊥)

theorem pieceMap_spec {A : Type} [CommRing A] (I : Ideal A) (g : A) (ρ : pieceRing I g →+* ℂ) :
    (∀ y ∈ I, ρ.comp (pieceMap I g) y = 0) ∧ ρ.comp (pieceMap I g) g ≠ 0 := by
  refine ⟨fun y hy => ?_, ?_⟩
  · simp [pieceMap, Ideal.Quotient.eq_zero_iff_mem.2 hy]
  · have hu : IsUnit (algebraMap (A ⧸ I) (Localization.Away (Ideal.Quotient.mk I g))
        (Ideal.Quotient.mk I g)) := IsLocalization.Away.algebraMap_isUnit _
    have := ((hu.map (Ideal.Quotient.mk _)).map ρ)
    exact this.ne_zero

theorem pieceMap_lift {A : Type} [CommRing A] (I : Ideal A) (g : A) (φ : A →+* ℂ)
    (h1 : ∀ y ∈ I, φ y = 0) (h2 : φ g ≠ 0) :
    ∃ ρ : pieceRing I g →+* ℂ, ρ.comp (pieceMap I g) = φ := by
  let ρ1 : A ⧸ I →+* ℂ := Ideal.Quotient.lift I φ h1
  have hu : IsUnit (ρ1 (Ideal.Quotient.mk I g)) := by
    rw [Ideal.Quotient.lift_mk]; exact h2.isUnit
  let ρ2 : Localization.Away (Ideal.Quotient.mk I g) →+* ℂ := IsLocalization.Away.lift _ hu
  let ρ3 : pieceRing I g →+* ℂ := Ideal.Quotient.lift _ ρ2 fun y hy =>
    ((mem_nilradical.1 hy).map ρ2).eq_zero
  refine ⟨ρ3, ?_⟩
  ext y
  change ρ3 (Ideal.Quotient.mk _ (algebraMap (A ⧸ I) _ (Ideal.Quotient.mk I y))) = φ y
  rw [Ideal.Quotient.lift_mk]
  change IsLocalization.Away.lift _ hu (algebraMap (A ⧸ I) _ (Ideal.Quotient.mk I y)) = φ y
  rw [IsLocalization.Away.lift_eq]
  exact Ideal.Quotient.lift_mk I φ h1

/-- **(d) A locally constructible set of `ℂ`-points is the image of the `ℂ`-points of a reduced
scheme of finite type** (proved): the finite disjoint union of the reduced pieces
`Spec ((A_x / I)_g)_red` over a finite affine subcover. -/
theorem realize_of_locallyConstructible {W₀ : Scheme.{0}} (s₀ : W₀ ⟶ Spec (.of ℂ))
    [LocallyOfFiniteType s₀] [QuasiCompact s₀] (Pr : (Spec (.of ℂ) ⟶ W₀) → Prop)
    (h : LocallyConstructibleC s₀ Pr) :
    ∃ (W : Scheme.{0}) (Z : W ⟶ W₀), LocallyOfFiniteType (Z ≫ s₀) ∧ QuasiCompact (Z ≫ s₀) ∧
      IsReduced W ∧ (∀ w : Spec (.of ℂ) ⟶ W, w ≫ Z ≫ s₀ = 𝟙 _ → Pr (w ≫ Z)) ∧
      (∀ w₀ : Spec (.of ℂ) ⟶ W₀, w₀ ≫ s₀ = 𝟙 _ → Pr w₀ → ∃ w, w ≫ Z = w₀) := by
  classical
  have : CompactSpace W₀ := (quasiCompact_iff_compactSpace s₀).1 inferInstance
  choose A instA U instU hxU κ instκ I g hiff using h
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => Set.range (U x).base)
    (fun x => (U x).isOpenEmbedding.isOpen_range) (fun y _ => Set.mem_iUnion.2 ⟨y, hxU y⟩)
  let ι := Σ x : t, κ x
  let R : ι → CommRingCat.{0} := fun i => CommRingCat.of (pieceRing (I i.1 i.2) (g i.1 i.2))
  let π : ∀ i : ι, CommRingCat.of (A i.1) ⟶ R i := fun i =>
    CommRingCat.ofHom (pieceMap (I i.1 i.2) (g i.1 i.2))
  let f : ∀ i : ι, Spec (R i) ⟶ W₀ := fun i => Spec.map (π i) ≫ U i.1
  have hf : ∀ i, LocallyOfFiniteType (f i ≫ s₀) := fun i => by
    have : LocallyOfFiniteType (Spec.map (π i)) :=
      (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
        (pieceMap_finiteType (I i.1 i.2) (g i.1 i.2))
    have : LocallyOfFiniteType (U i.1) := inferInstance
    infer_instance
  have hft : LocallyOfFiniteType (Sigma.desc f ≫ s₀) := by
    have : Sigma.desc f ≫ s₀ = Sigma.desc fun i => f i ≫ s₀ := by
      ext i
      simp
    rw [this]
    have : IsZariskiLocalAtSource @LocallyOfFiniteType :=
      HasRingHomProperty.instIsZariskiLocalAtSource
    exact IsZariskiLocalAtSource.sigmaDesc hf
  have : IsAffine (∐ fun i => Spec (R i)) := IsAffine.of_isIso (sigmaSpec R)
  have : ∀ i, _root_.IsReduced (R i) := fun i => pieceRing_isReduced _ _
  have : IsReduced (∐ fun i => Spec (R i)) := isReduced_of_isOpenImmersion (sigmaSpec R)
  refine ⟨∐ fun i => Spec (R i), Sigma.desc f, hft,
    (quasiCompact_iff_compactSpace _).2 inferInstance, inferInstance, ?_, ?_⟩
  · intro w hw
    obtain ⟨i, w', rfl⟩ := exists_factor_sigma (Y := fun i => Spec (R i)) w
    let ρ := Spec.preimage w'
    have hρ : Spec.map ρ = w' := Spec.map_preimage w'
    have hwZ : (w' ≫ Sigma.ι (fun i => Spec (R i)) i) ≫ Sigma.desc f =
        Spec.map (CommRingCat.ofHom (ρ.hom.comp (pieceMap (I i.1 i.2) (g i.1 i.2)))) ≫ U i.1 := by
      rw [Category.assoc, Sigma.ι_comp_desc, ← hρ]
      change Spec.map ρ ≫ Spec.map (π i) ≫ U i.1 = _
      rw [← Category.assoc, ← Spec.map_comp]
      rfl
    have hw' : ((w' ≫ Sigma.ι (fun i => Spec (R i)) i) ≫ Sigma.desc f) ≫ s₀ = 𝟙 _ := by
      simpa only [Category.assoc] using hw
    rw [hwZ] at hw' ⊢
    obtain ⟨h1, h2⟩ := pieceMap_spec (I i.1 i.2) (g i.1 i.2) ρ.hom
    exact (hiff i.1 _ (by rw [← Category.assoc]; exact hw')).2 ⟨i.2, h1, h2⟩
  · intro w₀ hw₀ hP
    have hmem : w₀.base (IsLocalRing.closedPoint ℂ) ∈ ⋃ x ∈ t, Set.range (U x).base :=
      ht (Set.mem_univ _)
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨x, hx, hxr⟩ := hmem
    obtain ⟨φ, rfl⟩ := exists_ringHom_of_mem_range (U x) w₀ hxr
    obtain ⟨k, hk1, hk2⟩ := (hiff x φ (by rw [← Category.assoc]; exact hw₀)).1 hP
    let i : ι := ⟨⟨x, hx⟩, k⟩
    obtain ⟨ρ, hρ⟩ := pieceMap_lift (I x k) (g x k) φ hk1 hk2
    refine ⟨Spec.map (CommRingCat.ofHom ρ) ≫ Sigma.ι (fun i => Spec (R i)) i, ?_⟩
    rw [Category.assoc, Sigma.ι_comp_desc]
    change Spec.map (CommRingCat.ofHom ρ) ≫ Spec.map (π i) ≫ U x = _
    rw [← Category.assoc, ← Spec.map_comp, ← hρ]
    rfl


end Realize

/-! ### (b) + (c) and the composition -/

theorem exists_minor_ne_iff {A : Type} [CommRing A] {a b : ℕ} (d : Matrix (Fin b) (Fin a) A)
    (φ : A →+* ℂ) (k : ℕ) :
    (∃ y ∈ _root_.minorIdeal d k, φ y ≠ 0) ↔
      ∃ fg : (Fin k → Fin b) × (Fin k → Fin a), φ (d.submatrix fg.1 fg.2).det ≠ 0 := by
  constructor
  · rintro ⟨y, hy, hne⟩
    by_contra hc
    push Not at hc
    apply hne
    have hle : _root_.minorIdeal d k ≤ RingHom.ker φ := by
      refine Ideal.span_le.2 ?_
      rintro _ ⟨f, g, rfl⟩
      exact hc ⟨f, g⟩
    exact (RingHom.mem_ker).1 (hle hy)
  · rintro ⟨⟨f, g⟩, hne⟩
    exact ⟨_, Ideal.subset_span ⟨f, g, rfl⟩, hne⟩

variable (X L n) in
/-- **(b) + (c): base-point freeness is open and Petri failure closed on the `h⁰ = r + 1` stratum**
(named, true): on every affine open `Spec A' ⊆ W₀` of an atlas, among the `ℂ`-points with
`h⁰ = r + 1` the failing ones are a finite union of `V(I) ∩ D(g)`. (Kept as one piece: splitting
it needs base-point freeness and Petri failure to be invariant under `𝒪(D) ≅ 𝒪(D')`, i.e. the
choice of `D` in `FibreIs`.) -/
def FailingConstructibleOnStratum : Prop :=
  ∀ (b : Fin n → Γ(L, ⊤)) (r d : ℕ) (A : PicardAtlas X L n b d) (A' : Type) [CommRing A']
    (U : Spec (.of A') ⟶ A.W) [IsOpenImmersion U],
    ∃ (κ : Type) (_ : Fintype κ) (I : κ → Ideal A') (g : κ → A'),
      ∀ φ : A' →+* ℂ, Spec.map (CommRingCat.ofHom φ) ≫ U ≫ A.s = 𝟙 _ →
        Module.finrank ℂ (cohomologyOverField ℂ
          (pullback.snd (pullback.snd (univQ b) A.p) (Spec.map (CommRingCat.ofHom φ) ≫ U))
          ((Scheme.Modules.pullback (pullback.fst (pullback.snd (univQ b) A.p)
            (Spec.map (CommRingCat.ofHom φ) ≫ U))).obj A.𝒜) 0) = r + 1 →
        ((∃ c, (Spec.map (CommRingCat.ofHom φ) ≫ U) ≫ A.p = evalPt c ∧
            FailingAt X L n r d A.p A.𝒜 c (Spec.map (CommRingCat.ofHom φ) ≫ U)) ↔
          ∃ k, (∀ y ∈ I k, φ y = 0) ∧ φ (g k) ≠ 0)

/-- **The failing locus of an atlas is locally constructible** (proved from (a), `FibreH0EqH0`
and (b) + (c)). -/
theorem failingLocallyConstructible {b : Fin n → Γ(L, ⊤)} {r d : ℕ} (A : PicardAtlas X L n b d)
    (hF : FibreH0EqH0 X L n) (hS : FailingConstructibleOnStratum X L n) :
    Realize.LocallyConstructibleC A.s
      (fun w₀ => ∃ c, w₀ ≫ A.p = evalPt c ∧ FailingAt X L n r d A.p A.𝒜 c w₀) := by
  intro x
  have := A.ft
  have := A.proper
  have := A.flat
  have := A.inv
  have : IsLocallyNoetherian A.W := LocallyOfFiniteType.isLocallyNoetherian A.s
  obtain ⟨A', _, U, _, hx, a, b', dm, hdet⟩ :=
    h0Locus_determinantal A.W _ (pullback.snd (univQ b) A.p) A.𝒜 x
  obtain ⟨κ, _, I, g, hrel⟩ := hS b r d A A' U
  refine ⟨A', inferInstance, U, inferInstance, hx,
    κ × ((Fin (a - (r + 1)) → Fin b') × (Fin (a - (r + 1)) → Fin a)), inferInstance,
    fun k => _root_.minorIdeal dm (a - r) ⊔ I k.1,
    fun k => g k.1 * (dm.submatrix k.2.1 k.2.2).det, fun φ hφ => ?_⟩
  have heq := (hdet φ r).2
  constructor
  · intro hP
    have hh : Module.finrank ℂ (cohomologyOverField ℂ
        (pullback.snd (pullback.snd (univQ b) A.p) (Spec.map (CommRingCat.ofHom φ) ≫ U))
        ((Scheme.Modules.pullback (pullback.fst (pullback.snd (univQ b) A.p)
          (Spec.map (CommRingCat.ofHom φ) ≫ U))).obj A.𝒜) 0) = r + 1 := by
      obtain ⟨c, hc, -, i1, i2, i3, i4, D, K, -, -, hh, -, -, hFib⟩ := hP
      rw [hF b A.W A.p A.𝒜 c _ hc D hFib, hh]
    obtain ⟨k1, hk1, hk2⟩ := (hrel φ hφ hh).1 hP
    obtain ⟨hkill, hex⟩ := heq.1 hh
    obtain ⟨fg, hfg⟩ := (exists_minor_ne_iff dm φ _).1 hex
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
    have hh := heq.2 ⟨hkill, (exists_minor_ne_iff dm φ _).2 ⟨fg, right_ne_zero_of_mul hk2⟩⟩
    exact (hrel φ hφ hh).2 ⟨k1, hk1', left_ne_zero_of_mul hk2⟩

theorem evalPt_injective {c c' : Fin n → ℂ} (h : evalPt c = evalPt c') : c = c' := by
  have h1 := Spec.map_injective h
  funext i
  have := congrArg (fun f => CommRingCat.Hom.hom f (MvPolynomial.X i)) h1
  simpa using this

/-- **The failing locus is realised** (proved, from (d) `realize_of_locallyConstructible`). -/
theorem nonempty_bnLocus {b : Fin n → Γ(L, ⊤)} {r d : ℕ} (A : PicardAtlas X L n b d)
    (hF : FibreH0EqH0 X L n) (hS : FailingConstructibleOnStratum X L n) :
    Nonempty (BNLocus A r) := by
  have := A.ft
  have := A.qc
  obtain ⟨W, Z, hft, hqc, hred, hpts, honto⟩ :=
    Realize.realize_of_locallyConstructible A.s _ (failingLocallyConstructible (r := r) A hF hS)
  exact ⟨{ W := W, Z := Z, ft := hft, qc := hqc, red := hred
           points := fun c w hw hc => by
             obtain ⟨c', hc', hfail⟩ := hpts w hw
             have : c = c' := evalPt_injective (by rw [← hc, ← hc', Category.assoc])
             subst this
             exact hfail
           onto := fun c w₀ hw₀ hc hfail => honto w₀ hw₀ ⟨c, hc, hfail⟩ }⟩

/-- **`ExistsBNCut` from the fibre identification and (b) + (c)** (proved). -/
theorem existsBNCut_of (hF : FibreH0EqH0 X L n) (hS : FailingConstructibleOnStratum X L n) :
    ExistsBNCut X L n :=
  fun _ _ _ _ _ _ A =>
    let ⟨Λ⟩ := nonempty_bnLocus A hF hS
    ⟨bnCut_of A Λ hF⟩


/-! ### `FailingConstructibleOnStratum` split: invariance, (b), (c) -/

variable (X L n) in
/-- **The divisor matters only through its line bundle** (named, true): on `C_t`,
`𝒪(D) ≅ 𝒪(D')` (as the chosen representatives `lineBundle`) gives the same degree, base-point
freeness and Petri injectivity. (`lineBundle` is the representative of `divisorClass D`, so the
iso gives `D ~ D'`; `L(D') = g L(D)` for `D' = D + div g⁻¹`.) -/
def LineBundleDivisorInvariant : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D D' : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ),
    Nonempty (lineBundle L t D ≅ lineBundle L t D') →
      divDeg D = divDeg D' ∧
        (IsBasePointFree (curveOf X L t) D ↔ IsBasePointFree (curveOf X L t) D') ∧
        ∀ K, (Function.Injective (petriMap (curveOf X L t) D K) ↔
          Function.Injective (petriMap (curveOf X L t) D' K))

/-- Two divisors with `FibreIs` at the same point have isomorphic line bundles (proved: both are
`jW^* 𝒜` for the `jW` of `exists_curve_isPullback`). -/
theorem lineBundle_iso_of_fibreIs [Stacks.Ample.IsInvertibleModule X.left L]
    {b : Fin n → Γ(L, ⊤)} {W : Scheme.{0}} {p : W ⟶ affSp n}
    {𝒜 : (pullback (univQ b) p).Modules} {c : Fin n → ℂ} {w : Spec (.of ℂ) ⟶ W}
    (hw : w ≫ p = evalPt c)
    [IsProper (curveOf X L (comb X L b c))] [Smooth (curveOf X L (comb X L b c))]
    [IsCurve ℂ (curveOf X L (comb X L b c))]
    [IsLocallyNoetherian
      (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme]
    {D D' : ClosedPoint
      (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme →₀ ℤ}
    (h : FibreIs X L n p 𝒜 c w D) (h' : FibreIs X L n p 𝒜 c w D') :
    Nonempty (lineBundle L (comb X L b c) D ≅ lineBundle L (comb X L b c) D') := by
  obtain ⟨ι', hι, hPB⟩ := exists_curve_isPullback (L := L) b c
  let jW : (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme ⟶
      pullback (univQ b) p :=
    pullback.lift ι' (curveOf X L (comb X L b c) ≫ w) (by rw [hPB.w, Category.assoc, hw])
  have hj1 : jW ≫ pullback.snd (univQ b) p = curveOf X L (comb X L b c) ≫ w :=
    pullback.lift_snd _ _ _
  have hj2 : jW ≫ pullback.fst (univQ b) p = ι' := pullback.lift_fst _ _ _
  obtain ⟨E⟩ := h jW hj1 (by rw [reassoc_of% hj2]; exact hι)
  obtain ⟨E'⟩ := h' jW hj1 (by rw [reassoc_of% hj2]; exact hι)
  exact ⟨E.symm ≪≫ E'⟩

variable (X L n) in
/-- Base-point freeness at the point `w`. -/
def BPFAt {b : Fin n → Γ(L, ⊤)} {W : Scheme.{0}} (p : W ⟶ affSp n)
    (𝒜 : (pullback (univQ b) p).Modules) (c : Fin n → ℂ) (w : Spec (.of ℂ) ⟶ W) : Prop :=
  ∃ (_ : IsProper (curveOf X L (comb X L b c))) (_ : Smooth (curveOf X L (comb X L b c)))
    (_ : IsCurve ℂ (curveOf X L (comb X L b c)))
    (_ : IsLocallyNoetherian
      (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme)
    (D : ClosedPoint
      (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme →₀ ℤ),
    FibreIs X L n p 𝒜 c w D ∧ IsBasePointFree (curveOf X L (comb X L b c)) D

variable (X L n) in
/-- Petri failure at the point `w`. -/
def PetriFailsAt {b : Fin n → Γ(L, ⊤)} {W : Scheme.{0}} (p : W ⟶ affSp n)
    (𝒜 : (pullback (univQ b) p).Modules) (c : Fin n → ℂ) (w : Spec (.of ℂ) ⟶ W) : Prop :=
  ∃ (_ : IsProper (curveOf X L (comb X L b c))) (_ : Smooth (curveOf X L (comb X L b c)))
    (_ : IsCurve ℂ (curveOf X L (comb X L b c)))
    (_ : IsLocallyNoetherian
      (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme)
    (D K : ClosedPoint
      (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme →₀ ℤ),
    FibreIs X L n p 𝒜 c w D ∧ IsCanonicalDivisor (curveOf X L (comb X L b c)) K ∧
      ¬ Function.Injective (petriMap (curveOf X L (comb X L b c)) D K)

/-- A property `P c w` of the points of an atlas is, on every affine open, a finite union of
`V(I) ∩ D(g)` among the points with `h⁰ = r + 1`. -/
def OnStratumCharts {b : Fin n → Γ(L, ⊤)} {d : ℕ} (A : PicardAtlas X L n b d) (r : ℕ)
    (P : (Fin n → ℂ) → (Spec (.of ℂ) ⟶ A.W) → Prop) : Prop :=
  ∀ (A' : Type) [CommRing A'] (U : Spec (.of A') ⟶ A.W) [IsOpenImmersion U],
    ∃ (κ : Type) (_ : Fintype κ) (I : κ → Ideal A') (g : κ → A'),
      ∀ φ : A' →+* ℂ, Spec.map (CommRingCat.ofHom φ) ≫ U ≫ A.s = 𝟙 _ →
        Module.finrank ℂ (cohomologyOverField ℂ
          (pullback.snd (pullback.snd (univQ b) A.p) (Spec.map (CommRingCat.ofHom φ) ≫ U))
          ((Scheme.Modules.pullback (pullback.fst (pullback.snd (univQ b) A.p)
            (Spec.map (CommRingCat.ofHom φ) ≫ U))).obj A.𝒜) 0) = r + 1 →
        ((∃ c, (Spec.map (CommRingCat.ofHom φ) ≫ U) ≫ A.p = evalPt c ∧
            P c (Spec.map (CommRingCat.ofHom φ) ≫ U)) ↔
          ∃ k, (∀ y ∈ I k, φ y = 0) ∧ φ (g k) ≠ 0)

variable (X L n) in
/-- **(b) Base-point freeness is open on the `h⁰ = r + 1` stratum** (named, true). -/
def BPFOpenOnStratum : Prop :=
  ∀ (b : Fin n → Γ(L, ⊤)) (r d : ℕ) (A : PicardAtlas X L n b d),
    OnStratumCharts A r (BPFAt X L n A.p A.𝒜)

variable (X L n) in
/-- **(c) Petri failure is closed on the `h⁰ = r + 1` stratum** (named, true; the Petri map is a map
of locally free sheaves there, failure is a minor condition). -/
def PetriClosedOnStratum : Prop :=
  ∀ (b : Fin n → Γ(L, ⊤)) (r d : ℕ) (A : PicardAtlas X L n b d),
    OnStratumCharts A r (PetriFailsAt X L n A.p A.𝒜)

/-- **`FailingConstructibleOnStratum` from the invariance, (b) and (c)** (proved). -/
theorem failingConstructibleOnStratum_of [Stacks.Ample.IsInvertibleModule X.left L]
    (hI : LineBundleDivisorInvariant X L) (hB : BPFOpenOnStratum X L n)
    (hP : PetriClosedOnStratum X L n) : FailingConstructibleOnStratum X L n := by
  intro b r d A A' _ U _
  obtain ⟨κ₁, _, I₁, g₁, h₁⟩ := hB b r d A A' U
  obtain ⟨κ₂, _, I₂, g₂, h₂⟩ := hP b r d A A' U
  refine ⟨κ₁ × κ₂, inferInstance, fun k => I₁ k.1 ⊔ I₂ k.2, fun k => g₁ k.1 * g₂ k.2,
    fun φ hφ hh => ?_⟩
  have hws : (Spec.map (CommRingCat.ofHom φ) ≫ U) ≫ A.s = 𝟙 _ := by
    rw [Category.assoc]; exact hφ
  have key : (∃ c, (Spec.map (CommRingCat.ofHom φ) ≫ U) ≫ A.p = evalPt c ∧
      FailingAt X L n r d A.p A.𝒜 c (Spec.map (CommRingCat.ofHom φ) ≫ U)) ↔
      (∃ c, (Spec.map (CommRingCat.ofHom φ) ≫ U) ≫ A.p = evalPt c ∧
        BPFAt X L n A.p A.𝒜 c (Spec.map (CommRingCat.ofHom φ) ≫ U)) ∧
      (∃ c, (Spec.map (CommRingCat.ofHom φ) ≫ U) ≫ A.p = evalPt c ∧
        PetriFailsAt X L n A.p A.𝒜 c (Spec.map (CommRingCat.ofHom φ) ≫ U)) := by
    constructor
    · rintro ⟨c, hc, -, i1, i2, i3, i4, D, K, hK, hD, -, -, hni, hF⟩
      exact ⟨⟨c, hc, i1, i2, i3, i4, D, hF, hD⟩, ⟨c, hc, i1, i2, i3, i4, D, K, hF, hK, hni⟩⟩
    · rintro ⟨⟨c, hc, i1, i2, i3, i4, D, hF, hD⟩, ⟨c', hc', j1, j2, j3, j4, D', K, hF', hK, hni⟩⟩
      have hcc : c' = c := evalPt_injective (hc'.symm.trans hc)
      subst hcc
      obtain ⟨hs, k1, k2, k3, k4, D₀, hdeg₀, hF₀⟩ := A.fibre c' _ hws hc
      obtain ⟨e1⟩ := lineBundle_iso_of_fibreIs hc hF hF'
      obtain ⟨e0⟩ := lineBundle_iso_of_fibreIs hc hF₀ hF
      obtain ⟨hdeg01, -, -⟩ := hI _ D₀ D ⟨e0⟩
      obtain ⟨-, -, hpet⟩ := hI _ D D' ⟨e1⟩
      have hh0 : h0 (curveOf X L (comb X L b c')) D = r + 1 :=
        (fibreH0EqH0 b A.W A.p A.𝒜 c' _ hc D hF).symm.trans hh
      exact ⟨c', hc, hs, i1, i2, i3, i4, D, K, hK, hD, hh0, hdeg01.symm.trans hdeg₀,
        fun hinj => hni ((hpet K).1 hinj), hF⟩
  rw [key, h₁ φ hφ hh, h₂ φ hφ hh]
  constructor
  · rintro ⟨⟨k1, a1, b1⟩, ⟨k2, a2, b2⟩⟩
    refine ⟨(k1, k2), fun y hy => ?_, ?_⟩
    · obtain ⟨y1, hy1, y2, hy2, rfl⟩ := Submodule.mem_sup.1 hy
      rw [map_add, a1 y1 hy1, a2 y2 hy2, add_zero]
    · simp only
      rw [map_mul]
      exact mul_ne_zero b1 b2
  · rintro ⟨⟨k1, k2⟩, a, hb⟩
    simp only at a hb
    rw [map_mul] at hb
    exact ⟨⟨k1, fun y hy => a y (Ideal.mem_sup_left hy), left_ne_zero_of_mul hb⟩,
      ⟨k2, fun y hy => a y (Ideal.mem_sup_right hy), right_ne_zero_of_mul hb⟩⟩

/-- **`ExistsBNCut` from the invariance, (b) and (c)** (proved; `FibreH0EqH0` is proved). -/
theorem existsBNCut_of_split [Stacks.Ample.IsInvertibleModule X.left L]
    (hI : LineBundleDivisorInvariant X L) (hB : BPFOpenOnStratum X L n)
    (hP : PetriClosedOnStratum X L n) : ExistsBNCut X L n :=
  existsBNCut_of fibreH0EqH0 (failingConstructibleOnStratum_of hI hB hP)

end Sard

/-- The relative Picard atlases, on every setting (named, true). -/
def OpenPicardAtlas : Prop :=
  OnEverySetting fun X _ _ L _ n => Sard.ExistsPicardAtlas X L n

/-- The Brill–Noether cuts, on every setting (named, true). -/
def OpenBNCut : Prop :=
  OnEverySetting fun X _ _ L _ n => Sard.ExistsBNCut X L n

theorem openBNStratumPoincare_of (hA : OpenPicardAtlas) (hC : OpenBNCut) :
    OpenBNStratumPoincare :=
  fun X _ _ hdim L _ hamp n hn hh0 hNS =>
    Sard.existsBNStratumPoincare_of (hA X hdim L hamp n hn hh0 hNS) (hC X hdim L hamp n hn hh0 hNS)

/-- The theorem through the Picard atlas and the Brill–Noether cut. -/
theorem mainTheorem_of_openPoints_sard9 (hler : OpenKLChiKernelLe)
    (hA : OpenPicardAtlas) (hCut : OpenBNCut) (hp : OpenPareschi18Split) : MainTheorem :=
  mainTheorem_of_openPoints_chiKernel hler (openBNStratumPoincare_of hA hCut) hp


/-- The fibre identification, on every setting (named, true). -/
def OpenFibreH0EqH0 : Prop :=
  OnEverySetting fun X _ _ L _ n => Sard.FibreH0EqH0 X L n

/-- (b) + (c), on every setting (named, true). -/
def OpenFailingConstructibleOnStratum : Prop :=
  OnEverySetting fun X _ _ L _ n => Sard.FailingConstructibleOnStratum X L n

theorem openBNCut_of (hF : OpenFibreH0EqH0) (hS : OpenFailingConstructibleOnStratum) :
    OpenBNCut :=
  fun X _ _ hdim L _ hamp n hn hh0 hNS =>
    Sard.existsBNCut_of (hF X hdim L hamp n hn hh0 hNS) (hS X hdim L hamp n hn hh0 hNS)

/-- The theorem through the Picard atlas, the fibre identification and (b) + (c). -/
theorem mainTheorem_of_openPoints_sard10 (hler : OpenKLChiKernelLe) (hA : OpenPicardAtlas)
    (hF : OpenFibreH0EqH0) (hS : OpenFailingConstructibleOnStratum)
    (hp : OpenPareschi18Split) : MainTheorem :=
  mainTheorem_of_openPoints_sard9 hler hA (openBNCut_of hF hS) hp


/-- The divisor invariance, on every setting (named, true). -/
def OpenLineBundleDivisorInvariant : Prop :=
  OnEverySetting fun X _ _ L _ _ => Sard.LineBundleDivisorInvariant X L

/-- (b), on every setting (named, true). -/
def OpenBPFOpenOnStratum : Prop :=
  OnEverySetting fun X _ _ L _ n => Sard.BPFOpenOnStratum X L n

/-- (c), on every setting (named, true). -/
def OpenPetriClosedOnStratum : Prop :=
  OnEverySetting fun X _ _ L _ n => Sard.PetriClosedOnStratum X L n

theorem openBNCut_of_split (hI : OpenLineBundleDivisorInvariant) (hB : OpenBPFOpenOnStratum)
    (hP : OpenPetriClosedOnStratum) : OpenBNCut :=
  fun X _ _ hdim L _ hamp n hn hh0 hNS =>
    Sard.existsBNCut_of_split (hI X hdim L hamp n hn hh0 hNS) (hB X hdim L hamp n hn hh0 hNS)
      (hP X hdim L hamp n hn hh0 hNS)

/-- The theorem through the Picard atlas, the divisor invariance, (b) and (c). -/
theorem mainTheorem_of_openPoints_sard11 (hler : OpenKLChiKernelLe) (hA : OpenPicardAtlas)
    (hI : OpenLineBundleDivisorInvariant) (hB : OpenBPFOpenOnStratum)
    (hP : OpenPetriClosedOnStratum) (hp : OpenPareschi18Split) : MainTheorem :=
  mainTheorem_of_openPoints_sard9 hler hA (openBNCut_of_split hI hB hP) hp


end AbelianPetri


open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct

namespace AbelianPetri
namespace Sard

open InfBN Stacks.Zeta

/-! ### Linear equivalence of divisors: function-field algebra -/

/-- Multiplication by `f ≠ 0` as a linear equivalence between two subspaces it identifies. -/
noncomputable def mulRREquiv {k F : Type} [Field k] [Field F] [Algebra k F] {f : F} (hf : f ≠ 0)
    (P Q : Submodule k F) (h : ∀ a, a ∈ P ↔ f * a ∈ Q) : P ≃ₗ[k] Q where
  toFun a := ⟨f * a, (h a).1 a.2⟩
  invFun b := ⟨f⁻¹ * b, (h _).2 (by rw [mul_inv_cancel_left₀ hf]; exact b.2)⟩
  map_add' a b := Subtype.ext (by simp [mul_add])
  map_smul' c a := Subtype.ext (by simp)
  left_inv a := Subtype.ext (by simp [inv_mul_cancel_left₀ hf])
  right_inv b := Subtype.ext (by simp [mul_inv_cancel_left₀ hf])

section CurveAlgebra

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] {C : Scheme.{0}} (g : C ⟶ Spec (.of Ω))
  [IsProper g] [Smooth g] [IsCurve Ω g] [IsLocallyNoetherian C]

theorem divDeg_add_divOf (D : ClosedPoint C →₀ ℤ) {f : C.functionField} (hf : f ≠ 0) :
    divDeg (D + divOf g hf) = divDeg D := by
  have h0 : divDeg (divOf g hf) = 0 := degree_divOf g hf
  unfold divDeg at h0 ⊢
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), h0, add_zero]

omit [IsAlgClosed Ω] in
theorem isBasePointFree_add_divOf_iff (D : ClosedPoint C →₀ ℤ) {f : C.functionField}
    (hf : f ≠ 0) : IsBasePointFree g (D + divOf g hf) ↔ IsBasePointFree g D := by
  let := ffAlg g
  have : IsIntegral C := inferInstance
  constructor
  · intro h x
    obtain ⟨φ, hφ, hφ0, hx⟩ := h x
    refine ⟨f * φ, (mem_rrSpace_add_divOf_iff g hf φ).1 hφ, mul_ne_zero hf hφ0, ?_⟩
    rw [Scheme.ord_mul hf hφ0]
    simp only [Finsupp.coe_add, Pi.add_apply, divOf_apply] at hx
    omega
  · intro h x
    obtain ⟨ψ, hψ, hψ0, hx⟩ := h x
    have hφ0 : f⁻¹ * ψ ≠ 0 := mul_ne_zero (inv_ne_zero hf) hψ0
    have hfφ : f * (f⁻¹ * ψ) = ψ := mul_inv_cancel_left₀ hf ψ
    refine ⟨f⁻¹ * ψ, (mem_rrSpace_add_divOf_iff g hf _).2 (by rw [hfφ]; exact hψ), hφ0, ?_⟩
    have ho := Scheme.ord_mul (x := x.1) hf hφ0
    rw [hfφ] at ho
    simp only [Finsupp.coe_add, Pi.add_apply, divOf_apply]
    omega

omit [IsAlgClosed Ω] in
theorem petriMap_add_divOf_injective_iff (D K : ClosedPoint C →₀ ℤ) {f : C.functionField}
    (hf : f ≠ 0) :
    Function.Injective (petriMap g (D + divOf g hf) K) ↔ Function.Injective (petriMap g D K) := by
  let := ffAlg g
  let α := mulRREquiv hf (rrSpace g (D + divOf g hf)) (rrSpace g D)
    (mem_rrSpace_add_divOf_iff g hf)
  have hK : ∀ a, a ∈ rrSpace g (K - D) ↔ f * a ∈ rrSpace g (K - (D + divOf g hf)) := by
    intro a
    have e : K - (D + divOf g hf) + divOf g hf = K - D := by abel
    rw [← e]
    exact mem_rrSpace_add_divOf_iff g hf a
  let γ := mulRREquiv hf (rrSpace g (K - D)) (rrSpace g (K - (D + divOf g hf))) hK
  have hcomp : petriMap g (D + divOf g hf) K =
      petriMap g D K ∘ₗ (TensorProduct.congr α γ.symm).toLinearMap := by
    apply TensorProduct.ext'
    intro a b
    simp only [petriMap, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      TensorProduct.congr_tmul, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
      Submodule.subtype_apply, LinearMap.mul_apply']
    change (a : C.functionField) * b = (f * a) * (f⁻¹ * b)
    rw [mul_mul_mul_comm, mul_inv_cancel₀ hf, one_mul]
  rw [hcomp, LinearMap.coe_comp, LinearEquiv.coe_coe, EquivLike.injective_comp]

end CurveAlgebra

/-! ### `LineBundleDivisorInvariant` -/

variable {X : Over (Spec (.of ℂ))} {L : X.left.Modules} {n : ℕ}

/-- Isomorphic `lineBundle`s have the same divisor class. -/
theorem divisorClass_eq_of_lineBundle_iso (t : Γ(L, ⊤)) [IsProper (curveOf X L t)]
    [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    {D D' : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ}
    (h : Nonempty (lineBundle L t D ≅ lineBundle L t D')) :
    divisorClass (curveOf X L t) D = divisorClass (curveOf X L t) D' := by
  let A := Stacks.Picard.picardRepresentative
    (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.toRingedSpace
    (divisorClass (curveOf X L t) D)
  let B := Stacks.Picard.picardRepresentative
    (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.toRingedSpace
    (divisorClass (curveOf X L t) D')
  have hA : Stacks.SheafOfModules.picardClass _ _ A.obj A.property =
      divisorClass (curveOf X L t) D := Stacks.Picard.classOf_picardRepresentative _ _
  have hB : Stacks.SheafOfModules.picardClass _ _ B.obj B.property =
      divisorClass (curveOf X L t) D' := Stacks.Picard.classOf_picardRepresentative _ _
  rw [← hA, ← hB]
  exact (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ A.property B.property).2 h

/-- **`LineBundleDivisorInvariant` holds** (proved): `𝒪(D) ≅ 𝒪(D')` gives `D = D' + div f`
(`exists_divOf_eq_of_divisorClass_eq_zero`), and multiplication by `f` identifies
`L(D) ≅ L(D')`, `L(K - D') ≅ L(K - D)` compatibly with the products. -/
theorem lineBundleDivisorInvariant : LineBundleDivisorInvariant X L := by
  intro t _ _ _ _ D D' h
  have hc := divisorClass_eq_of_lineBundle_iso t h
  have h0 : divisorClass (curveOf X L t) (D - D') = 0 := by rw [map_sub, hc, sub_self]
  obtain ⟨f, hf, hfD⟩ := exists_divOf_eq_of_divisorClass_eq_zero (curveOf X L t) h0
  obtain rfl : D = D' + divOf (curveOf X L t) hf := by rw [hfD]; abel
  exact ⟨divDeg_add_divOf _ D' hf, isBasePointFree_add_divOf_iff _ D' hf,
    fun K => petriMap_add_divOf_injective_iff _ D' K hf⟩


end Sard
end AbelianPetri

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AbelianPetri

/-! # The atlas from effective divisors: the twist by `L` -/

namespace Sard

open InfBN Stacks.Zeta

variable {X : Over (Spec (.of ℂ))} {L : X.left.Modules} {n : ℕ}

variable (X L n) in
/-- The fibre at `w` (over `C_c`) of a family of Picard class `κ𝒜` on `pullback (univQ b) p` has
class `κ`, along every identification of `C_c` with the fibre (`FibreIs` on classes). -/
def FibreClassIs {b : Fin n → Γ(L, ⊤)} {W : Scheme.{0}} (p : W ⟶ affSp n)
    (κ𝒜 : Stacks.Picard.ofScheme (pullback (univQ b) p)) (c : Fin n → ℂ) (w : Spec (.of ℂ) ⟶ W)
    (κ : Stacks.Picard.ofScheme
      (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme) : Prop :=
  ∀ jW : (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme ⟶
      pullback (univQ b) p,
    jW ≫ pullback.snd (univQ b) p = curveOf X L (comb X L b c) ≫ w →
    jW ≫ pullback.fst (univQ b) p ≫ (univCurve b).subschemeι ≫
        pullback.fst X.hom (affStr n) =
      (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subschemeι →
    Stacks.Picard.schemePullbackClass jW κ𝒜 = κ

namespace PicTwist

open ExceptionalCurveContraction



variable {X : Over (Spec (.of ℂ))} {L : X.left.Modules} {n : ℕ}

/-- `𝒞 ×_{𝔸ⁿ} W → X`. -/
noncomputable def famToX (b : Fin n → Γ(L, ⊤)) {W : Scheme.{0}} (p : W ⟶ affSp n) :
    pullback (univQ b) p ⟶ X.left :=
  pullback.fst (univQ b) p ≫ (univCurve b).subschemeι ≫ pullback.fst X.hom (affStr n)

/-- The family `𝒜 ⊗ pr_X^* L^{-1}`: the chosen invertible module of class `[𝒜] - pr_X^*[L]`. -/
noncomputable def twistFamily [Stacks.Ample.IsInvertibleModule X.left L] (b : Fin n → Γ(L, ⊤))
    {W : Scheme.{0}} (p : W ⟶ affSp n) (𝒜 : (pullback (univQ b) p).Modules)
    (hA : Stacks.Ample.IsInvertibleModule _ 𝒜) : (pullback (univQ b) p).Modules :=
  (Stacks.Picard.picardRepresentative _
    (cls 𝒜 - Stacks.Picard.schemePullbackClass (famToX b p) (cls L))).obj

theorem isInvertible_twistFamily [Stacks.Ample.IsInvertibleModule X.left L] (b : Fin n → Γ(L, ⊤))
    {W : Scheme.{0}} (p : W ⟶ affSp n) (𝒜 : (pullback (univQ b) p).Modules)
    (hA : Stacks.Ample.IsInvertibleModule _ 𝒜) :
    Stacks.Ample.IsInvertibleModule _ (twistFamily b p 𝒜 hA) :=
  (Stacks.Picard.picardRepresentative _ _).property

theorem cls_twistFamily [Stacks.Ample.IsInvertibleModule X.left L] (b : Fin n → Γ(L, ⊤))
    {W : Scheme.{0}} (p : W ⟶ affSp n) (𝒜 : (pullback (univQ b) p).Modules)
    (hA : Stacks.Ample.IsInvertibleModule _ 𝒜) :
    haveI := isInvertible_twistFamily b p 𝒜 hA
    cls (twistFamily b p 𝒜 hA) =
      cls 𝒜 - Stacks.Picard.schemePullbackClass (famToX b p) (cls L) :=
  Stacks.Picard.classOf_picardRepresentative _ _

section Fibre

variable [Stacks.Ample.IsInvertibleModule X.left L] (t : Γ(L, ⊤))
  [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]

omit [Stacks.Ample.IsInvertibleModule X.left L] [IsProper (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme] in
theorem isInvertible_lineBundle
    (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ) :
    Stacks.Ample.IsInvertibleModule _ (lineBundle L t D) :=
  (Stacks.Picard.picardRepresentative _ _).property

omit [Stacks.Ample.IsInvertibleModule X.left L] [IsProper (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme] in
theorem cls_lineBundle
    (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ) :
    haveI := isInvertible_lineBundle t D
    cls (lineBundle L t D) = divisorClass (curveOf X L t) D :=
  Stacks.Picard.classOf_picardRepresentative _ _

end Fibre

/-- **The fibre of the twisted family**: if the fibre of `𝒜` at `w` has class `κ` and
`L|_C = 𝒪(K)`, the fibre of `𝒜 ⊗ pr_X^* L^{-1}` is `𝒪(D)` for every `D` of class `κ - [K]`. -/
theorem fibreIs_twist [Stacks.Ample.IsInvertibleModule X.left L] {b : Fin n → Γ(L, ⊤)}
    {W : Scheme.{0}} {p : W ⟶ affSp n} {𝒜 : (pullback (univQ b) p).Modules}
    (hA : Stacks.Ample.IsInvertibleModule _ 𝒜) (c : Fin n → ℂ) (w : Spec (.of ℂ) ⟶ W)
    [IsProper (curveOf X L (comb X L b c))] [Smooth (curveOf X L (comb X L b c))]
    [IsCurve ℂ (curveOf X L (comb X L b c))]
    [IsLocallyNoetherian
      (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme]
    (κ : Stacks.Picard.ofScheme
      (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme)
    (K D : ClosedPoint
      (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme →₀ ℤ)
    (hK : cls ((Scheme.Modules.pullback
        (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subschemeι).obj L) =
      divisorClass (curveOf X L (comb X L b c)) K)
    (hD : divisorClass (curveOf X L (comb X L b c)) D =
      κ - divisorClass (curveOf X L (comb X L b c)) K)
    (h : FibreClassIs X L n p (@cls _ 𝒜 hA) c w κ) :
    Sard.FibreIs X L n p (twistFamily b p 𝒜 hA) c w D := by
  intro jW h1 h2
  have e := h jW h1 h2
  have := hA
  have := isInvertible_twistFamily b p 𝒜 hA
  have := isInvertible_lineBundle (comb X L b c) D
  have : Stacks.Ample.IsInvertibleModule _
      ((Scheme.Modules.pullback jW).obj (twistFamily b p 𝒜 hA)) := isInvertible_pullbackObj _ _
  refine nonempty_iso_of_cls_eq ?_
  have h2' : jW ≫ famToX b p =
      (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subschemeι := h2
  rw [← schemePullbackClass_cls jW, cls_twistFamily]
  have hsub : Stacks.Picard.schemePullbackClass jW
      (cls 𝒜 - Stacks.Picard.schemePullbackClass (famToX b p) (cls L)) =
      Stacks.Picard.schemePullbackClass jW (cls 𝒜) -
        Stacks.Picard.schemePullbackClass jW
          (Stacks.Picard.schemePullbackClass (famToX b p) (cls L)) :=
    map_sub (Stacks.Picard.schemePullbackClassHom jW) _ _
  rw [hsub, Stacks.Picard.schemePullbackClass_comp, h2', e, schemePullbackClass_cls, hK, ← hD,
    cls_lineBundle]

end PicTwist

variable (X L n) in
/-- **The atlas of effective divisors of degree `e`** (the relative Hilbert scheme of points of
the universal smooth curve, with `𝒜 = 𝒪(𝒟)` for the universal divisor `𝒟`): `PicardAtlas` with
the fibres read on Picard classes of degree `e` and `onto` on effective Cartier divisors
`I ⊂ C_c` finite locally free of rank `e` over `ℂ` (the `ℂ`-points of the Hilbert scheme). -/
structure DivisorAtlas (b : Fin n → Γ(L, ⊤)) (e : ℕ) where
  W : Scheme.{0}
  s : W ⟶ Spec (.of ℂ)
  ft : LocallyOfFiniteType s
  qc : QuasiCompact s
  p : W ⟶ affSp n
  hover : p ≫ affStr n = s
  proper : IsProper (pullback.snd (univQ b) p)
  flat : Flat (pullback.snd (univQ b) p)
  𝒜 : (pullback (univQ b) p).Modules
  inv : Stacks.Ample.IsInvertibleModule _ 𝒜
  /-- every `ℂ`-point is a smooth curve with a class of degree `e` -/
  fibre : ∀ (c : Fin n → ℂ) (w : Spec (.of ℂ) ⟶ W), w ≫ s = 𝟙 _ → w ≫ p = evalPt c →
    IsSmoothCurveOfGenus X L (comb X L b c) (n + 1) ∧
    ∃ (_ : IsProper (curveOf X L (comb X L b c))) (_ : Smooth (curveOf X L (comb X L b c)))
      (_ : IsCurve ℂ (curveOf X L (comb X L b c)))
      (κ : Stacks.Picard.ofScheme
        (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme),
      Stacks.Picard.picardDegree (curveOf X L (comb X L b c))
        (topologicalKrullDim_le_one (curveOf X L (comb X L b c))) κ = e ∧
      FibreClassIs X L n p (@ExceptionalCurveContraction.cls _ 𝒜 inv) c w κ
  /-- every effective Cartier divisor on a smooth curve, finite locally free of rank `e` over `ℂ`,
  is a point -/
  onto : ∀ c, IsSmoothCurveOfGenus X L (comb X L b c) (n + 1) →
    ∀ [IsProper (curveOf X L (comb X L b c))] [Smooth (curveOf X L (comb X L b c))]
      [IsCurve ℂ (curveOf X L (comb X L b c))]
      (I : (Stacks.RegularSectionSequence.zeroScheme X.left L
          (comb X L b c)).subscheme.IdealSheafData)
      [Stacks.Divisors.IsEffectiveCartierDivisor I],
      Stacks.Morphisms.IsFiniteLocallyFreeOfRank
        (I.subschemeι ≫ curveOf X L (comb X L b c)) e →
      ∃ w : Spec (.of ℂ) ⟶ W, w ≫ s = 𝟙 _ ∧ w ≫ p = evalPt c ∧
        FibreClassIs X L n p (@ExceptionalCurveContraction.cls _ 𝒜 inv) c w
          (Stacks.Divisors.picardClass I)

variable (X L n) in
/-- **`deg L|_C = m` on every smooth `C ∈ |L|` of genus `n + 1`** (true for `m = 2n`, proved in
the setting: `restrictionDegree`). -/
def RestrictionDegree [Stacks.Ample.IsInvertibleModule X.left L] (m : ℤ) : Prop :=
  ∀ t : Γ(L, ⊤), IsSmoothCurveOfGenus X L t (n + 1) →
    ∀ [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
      [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme],
      Stacks.Picard.picardDegree (curveOf X L t) (topologicalKrullDim_le_one (curveOf X L t))
        (ExceptionalCurveContraction.cls ((Scheme.Modules.pullback
          (Stacks.RegularSectionSequence.zeroScheme X.left L t).subschemeι).obj L)) = m

open PicTwist ExceptionalCurveContraction in
/-- **The Picard atlas in degree `d` from the atlas of effective divisors of degree `d + m`**
(proved): twist the universal `𝒪(𝒟)` by `pr_X^* L^{-1}`. `fibre`: `𝒪(I) ⊗ L|_C^{-1}` has degree
`d`. `onto`: `D + K_L` has degree `d + m ≥ g`, so its class is that of an effective Cartier
divisor, finite locally free of that rank over `ℂ` (Riemann–Roch,
`exists_isEffectiveCartierDivisor_of_genus_le_invertibleCurveDegree`). -/
noncomputable def picardAtlas_of_divisorAtlas [Stacks.Ample.IsInvertibleModule X.left L]
    {b : Fin n → Γ(L, ⊤)} {d m : ℕ} (hm : n + 1 ≤ d + m)
    (hdeg : RestrictionDegree X L n m) (E : DivisorAtlas X L n b (d + m)) :
    PicardAtlas X L n b d where
  W := E.W
  s := E.s
  ft := E.ft
  qc := E.qc
  p := E.p
  hover := E.hover
  proper := E.proper
  flat := E.flat
  𝒜 := twistFamily b E.p E.𝒜 E.inv
  inv := isInvertible_twistFamily b E.p E.𝒜 E.inv
  fibre := by
    intro c w hw hwp
    obtain ⟨hs, i1, i2, i3, κ, hId, hF⟩ := E.fibre c w hw hwp
    have i4 : IsLocallyNoetherian
        (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme := hs.1.2.2.2
    obtain ⟨K, hK⟩ := exists_divisorClass_eq (curveOf X L (comb X L b c))
      (cls ((Scheme.Modules.pullback
        (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subschemeι).obj L))
    have hKdeg : divDeg K = m := by
      have h := picardDegree_divisorClass (curveOf X L (comb X L b c)) K
      rw [hK, hdeg _ hs] at h
      exact h.symm
    obtain ⟨D', hD'⟩ := exists_divisorClass_eq (curveOf X L (comb X L b c)) κ
    have hD'deg : divDeg D' = ((d + m : ℕ) : ℤ) := by
      have h := picardDegree_divisorClass (curveOf X L (comb X L b c)) D'
      rw [hD', hId] at h
      exact h.symm
    refine ⟨hs, i1, i2, i3, i4, D' - K, ?_, fibreIs_twist E.inv c w _ K (D' - K) hK.symm
      (by rw [map_sub, hD']) hF⟩
    rw [divDeg_sub, hD'deg, hKdeg]
    push_cast
    ring
  onto := by
    intro c hs _ _ _ _ D hD
    obtain ⟨K, hK⟩ := exists_divisorClass_eq (curveOf X L (comb X L b c))
      (cls ((Scheme.Modules.pullback
        (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subschemeι).obj L))
    have hKdeg : divDeg K = m := by
      have h := picardDegree_divisorClass (curveOf X L (comb X L b c)) K
      rw [hK, hdeg _ hs] at h
      exact h.symm
    have hsum : Stacks.Picard.picardDegree (curveOf X L (comb X L b c))
        (topologicalKrullDim_le_one (curveOf X L (comb X L b c)))
        (divisorClass (curveOf X L (comb X L b c)) (D + K)) = ((d + m : ℕ) : ℤ) := by
      rw [picardDegree_divisorClass]
      have := Deg.divDeg_add (D := D) (E := K)
      unfold divDeg at this hD hKdeg
      rw [this, hD, hKdeg]; push_cast; ring
    let M := Stacks.Picard.picardRepresentative
      (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme.toRingedSpace
      (divisorClass (curveOf X L (comb X L b c)) (D + K))
    have hM : AlgebraicGeometry.SheafOfModules.IsInvertible
        (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme.presheaf
        (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme.ringCatSheaf.2
        M.obj := M.property
    have : IsIntegral
        (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme :=
      inferInstance
    have : IsIso ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (curveOf X L (comb X L b c)).appTop) :=
      isIso_globalSections_of_isAlgClosed ℂ (curveOf X L (comb X L b c))
    have hdegM : invertibleCurveDegree ℂ (curveOf X L (comb X L b c))
        (topologicalKrullDim_le_one (curveOf X L (comb X L b c))) M.obj = ((d + m : ℕ) : ℤ) :=
      hsum
    obtain ⟨I, d', hI, ⟨eI⟩, hrk, hd'⟩ :=
      exists_isEffectiveCartierDivisor_of_genus_le_invertibleCurveDegree ℂ
        (curveOf X L (comb X L b c)) (topologicalKrullDim_le_one (curveOf X L (comb X L b c)))
        M.obj (by rw [hdegM, hs.2]; exact_mod_cast hm)
    have hd'' : d' = d + m := by exact_mod_cast hd'.trans hdegM
    subst hd''
    have hIc : Stacks.Divisors.picardClass I =
        divisorClass (curveOf X L (comb X L b c)) (D + K) := by
      rw [← Stacks.Picard.classOf_picardRepresentative _
        (divisorClass (curveOf X L (comb X L b c)) (D + K))]
      exact (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).2 ⟨eI.symm⟩
    obtain ⟨w, hw, hp, hF⟩ := E.onto c hs I hrk
    exact ⟨w, hw, hp, fibreIs_twist E.inv c w _ K D hK.symm
      (by rw [hIc, map_add, add_sub_cancel_right]) hF⟩


/-! ## The atlas of effective divisors from the Hilbert scheme of points -/

/-- **The Hilbert scheme of points of a proper smooth relative curve, with its universal divisor
class, on `ℂ`-points** (general; PROVED below, `relativeDivisorClass`): `H = Hilb^e_{Y/S}`, proper
over `S`, and `𝔡 = [𝒪(𝒟)]` on `Y ×_S H` for the universal divisor `𝒟`, such that on every fibre
`C = Y_t` over a `ℂ`-point `t` of `S` that is a smooth proper curve: (a) at every `ℂ`-point `w` of
`H` over `t`, `𝔡` restricts to a class of degree `e` on `C`; (b) every effective Cartier divisor
`I ⊂ C`, finite locally free of rank `e` over `ℂ`, is `w^* 𝒟` for a `ℂ`-point `w` over `t`. -/
def RelativeDivisorClass : Prop :=
  ∀ {Y S : Scheme.{0}} (f : Y ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f],
    HasAffineFinitePointsInFibres f → ∀ e : ℕ,
    ∃ (H : Scheme.{0}) (h : H ⟶ S) (_ : IsProper h)
      (𝔡 : Stacks.Picard.ofScheme (pullback f h)),
      ∀ (C : Scheme.{0}) (g : C ⟶ Spec (.of ℂ)) [IsProper g] [Smooth g] [IsCurve ℂ g]
        (j : C ⟶ Y) (t : Spec (.of ℂ) ⟶ S), IsPullback j g f t →
        (∀ w : Spec (.of ℂ) ⟶ H, w ≫ h = t →
          ∃ κ : Stacks.Picard.ofScheme C,
            Stacks.Picard.picardDegree g (topologicalKrullDim_le_one g) κ = e ∧
            ∀ k : C ⟶ pullback f h, k ≫ pullback.fst f h = j → k ≫ pullback.snd f h = g ≫ w →
              Stacks.Picard.schemePullbackClass k 𝔡 = κ) ∧
        (∀ (I : C.IdealSheafData) [Stacks.Divisors.IsEffectiveCartierDivisor I],
          Stacks.Morphisms.IsFiniteLocallyFreeOfRank (I.subschemeι ≫ g) e →
          ∃ w : Spec (.of ℂ) ⟶ H, w ≫ h = t ∧
            ∀ k : C ⟶ pullback f h, k ≫ pullback.fst f h = j → k ≫ pullback.snd f h = g ≫ w →
              Stacks.Picard.schemePullbackClass k 𝔡 = Stacks.Divisors.picardClass I)

namespace HilbPoints

/-- The comparison morphism from the subscheme cut out by the transport of an ideal sheaf along
an isomorphism (copy of `Stacks.Hilbert.idealComapIsoHom`, whose module is not built). -/
noncomputable def idealComapIsoHom {A B : Scheme.{0}} (e : A ≅ B) (I : A.IdealSheafData) :
    (I.comap e.inv).subscheme ⟶ I.subscheme :=
  (I.comapIso e.inv).hom ≫ pullback.snd e.inv I.subschemeι

instance isIso_idealComapIsoHom {A B : Scheme.{0}} (e : A ≅ B) (I : A.IdealSheafData) :
    IsIso (idealComapIsoHom e I) := by
  rw [idealComapIsoHom]
  infer_instance

theorem idealComapIsoHom_comp_subschemeι {A B : Scheme.{0}} (e : A ≅ B) (I : A.IdealSheafData) :
    (I.comap e.inv).subschemeι ≫ e.inv = idealComapIsoHom e I ≫ I.subschemeι := by
  rw [idealComapIsoHom, ← Scheme.IdealSheafData.comapIso_hom_fst I e.inv, Category.assoc,
    Category.assoc, pullback.condition]

theorem comap_inv_comap_hom {A B : Scheme.{0}} (e : A ≅ B) (I : A.IdealSheafData) :
    (I.comap e.inv).comap e.hom = I := by
  rw [← Scheme.IdealSheafData.comap_comp, e.hom_inv_id, Scheme.IdealSheafData.comap_id]

/-- Finite local freeness of a given rank transports along an isomorphism of ambient schemes
(copy of `Stacks.Hilbert.isFiniteLocallyFreeOfRank_comap_of_iso`). -/
theorem isFiniteLocallyFreeOfRank_comap_of_iso {A B T : Scheme.{0}} (e : A ≅ B) {qA : A ⟶ T}
    {qB : B ⟶ T} (hq : e.hom ≫ qB = qA) (I : A.IdealSheafData) (d : ℕ)
    [Stacks.Morphisms.IsFiniteLocallyFreeOfRank (I.subschemeι ≫ qA) d] :
    Stacks.Morphisms.IsFiniteLocallyFreeOfRank ((I.comap e.inv).subschemeι ≫ qB) d := by
  have hqB : e.inv ≫ qA = qB := by rw [← hq, Iso.inv_hom_id_assoc]
  have hfac : idealComapIsoHom e I ≫ I.subschemeι ≫ qA =
      ((I.comap e.inv).subschemeι ≫ qB) ≫ 𝟙 T := by
    rw [Category.comp_id, ← Category.assoc, ← idealComapIsoHom_comp_subschemeι, Category.assoc,
      hqB]
  exact Stacks.Morphisms.IsFiniteLocallyFreeOfRank.of_isPullback
    (f := I.subschemeι ≫ qA) (IsPullback.of_horiz_isIso ⟨hfac⟩)

end HilbPoints

open Stacks.Hilbert HilbPoints in
/-- **`RelativeDivisorClass` holds**: Stacks' Hilbert scheme of points of a relative curve
(`Stacks.Hilbert.Curve.scheme`, Tags 0B9A, 0B9I), its universal family and
`RepresentsHilbertFunctorOfRank.naturality`. -/
theorem relativeDivisorClass : RelativeDivisorClass := by
  intro Y S f _ _ hf e
  let X : Over S := Over.mk f
  have : SmoothOfRelativeDimension 1 X.hom := inferInstanceAs (SmoothOfRelativeDimension 1 f)
  have : IsSeparated X.hom := inferInstanceAs (IsSeparated f)
  have : IsProper X.hom := inferInstanceAs (IsProper f)
  let Hs : Over S := Curve.scheme X hf e
  let rep : RepresentsHilbertFunctorOfRank X Hs e := Curve.represents X hf e
  have hprop : IsProper Hs.hom := Curve.isProper_scheme X hf e
  let F : HilbertFamily X Hs e := rep.family (𝟙 Hs)
  refine ⟨Hs.left, Hs.hom, hprop, F.picardClass, ?_⟩
  intro C g _ _ _ j t ipb
  let T : Over S := Over.mk t
  let θ : C ≅ pullback f t := ipb.isoPullback
  have hθ1 : θ.hom ≫ pullback.fst f t = j := ipb.isoPullback_hom_fst
  have hθ2 : θ.hom ≫ pullback.snd f t = g := ipb.isoPullback_hom_snd
  have key : ∀ (wO : T ⟶ Hs) (k : C ⟶ pullback f Hs.hom), k ≫ pullback.fst f Hs.hom = j →
      k ≫ pullback.snd f Hs.hom = g ≫ wO.left →
      Stacks.Picard.schemePullbackClass k F.picardClass =
        Stacks.Picard.schemePullbackClass θ.hom (rep.family wO).picardClass := by
    intro wO k hk1 hk2
    have hk : k = θ.hom ≫ familyBaseChangeMap X wO := by
      apply pullback.hom_ext
      · rw [hk1, Category.assoc]
        have : familyBaseChangeMap X wO ≫ pullback.fst f Hs.hom = pullback.fst f t := by
          simp [familyBaseChangeMap, X, T]
        rw [this, hθ1]
      · rw [hk2, Category.assoc]
        have : familyBaseChangeMap X wO ≫ pullback.snd f Hs.hom = pullback.snd f t ≫ wO.left := by
          simp [familyBaseChangeMap, X, T]
        rw [this, reassoc_of% hθ2]
    rw [hk, ← Stacks.Picard.schemePullbackClass_comp]
    congr 1
    exact F.schemePullbackClass_picardClass (rep.family wO) _
      (by simpa only [Category.comp_id] using rep.naturality wO (𝟙 Hs))
  have hdimC := topologicalKrullDim_le_one g
  have hdimP : topologicalKrullDim ↥(pullback f t : Scheme.{0}) ≤ 1 := by
    rw [← IsHomeomorph.topologicalKrullDim_eq _ (Scheme.homeoOfIso θ).isHomeomorph]
    exact hdimC
  have : IsProper (pullback.snd f t) := inferInstance
  constructor
  · intro w hw
    let wO : T ⟶ Hs := Over.homMk w hw
    refine ⟨Stacks.Picard.schemePullbackClass θ.hom (rep.family wO).picardClass, ?_,
      fun k hk1 hk2 => key wO k hk1 hk2⟩
    have hE := (rep.family wO).isEffectiveCartierDivisor_ideal
    have hrk := (rep.family wO).isFiniteLocallyFreeOfRank
    have h1 := invertibleCurveDegreeHom_schemePullbackClass_of_isIso ℂ θ.hom hθ2 hdimP hdimC
      (rep.family wO).picardClass
    have h2 := @invertibleCurveDegreeHom_picardClass_of_isFiniteLocallyFreeOfRank ℂ _ _
      (pullback.snd f t) _ hdimP (rep.family wO).ideal hE e hrk
    exact h1.trans (((congrArg _ ((rep.family wO).picardClass_eq hE)).trans h2))
  · intro I _ hI
    have := hI
    have hrk : Stacks.Morphisms.IsFiniteLocallyFreeOfRank
        ((I.comap θ.inv).subschemeι ≫ pullback.snd f t) e :=
      isFiniteLocallyFreeOfRank_comap_of_iso θ hθ2 I e
    let Z : HilbertFamily X T e := ⟨I.comap θ.inv, hrk⟩
    let wO : T ⟶ Hs := rep.family.symm Z
    have hZ : rep.family wO = Z := Equiv.apply_symm_apply _ _
    refine ⟨wO.left, Over.w wO, fun k hk1 hk2 => ?_⟩
    rw [key wO k hk1 hk2, hZ]
    have hZe := Z.isEffectiveCartierDivisor_ideal
    have : Stacks.Divisors.IsEffectiveCartierDivisor (I.comap θ.inv) := hZe
    have : Stacks.Divisors.IsPullbackDefined θ.hom (I.comap θ.inv) := by
      change Stacks.Divisors.IsEffectiveCartierDivisor ((I.comap θ.inv).comap θ.hom)
      rw [comap_inv_comap_hom]
      infer_instance
    rw [Z.picardClass_eq hZe]
    exact (Stacks.Divisors.schemePullbackClass_picardClass θ.hom (I.comap θ.inv)).trans
      (Stacks.Divisors.picardClass_congr (comap_inv_comap_hom θ I))

variable (X L n) in
/-- **The smooth locus of the linear system** (existence PROVED below, `openSmoothLocus`): an open
`U ⊆ 𝔸ⁿ` over which the
universal curve is smooth of relative dimension one, with finite sets of points of a fibre in an
affine open (the family is projective), and whose `ℂ`-points are exactly the smooth curves of
genus `n + 1`. (`U` is the complement of the image of the non-smooth locus of the proper map
`univQ b`; `0 ∉ U` because the fibre there is `X`.) -/
structure SmoothLocus (b : Fin n → Γ(L, ⊤)) where
  U : (affSp n).Opens
  smooth : SmoothOfRelativeDimension 1 (pullback.snd (univQ b) U.ι)
  affine : HasAffineFinitePointsInFibres (pullback.snd (univQ b) U.ι)
  mem_iff : ∀ c : Fin n → ℂ, (∃ t : Spec (.of ℂ) ⟶ U.toScheme, t ≫ U.ι = evalPt c) ↔
    IsSmoothCurveOfGenus X L (comb X L b c) (n + 1)

variable (X L n) in
/-- **The fibre of the universal curve over `c` is `C_c`** (named, true; the `ℂ`-point analogue
of the proved `universalCurveBaseChange` for `Spec ℂ[ε]`: `univSection b` pulls back to
`comb b c` along `(id, c) : X → X × 𝔸ⁿ`, and zero schemes commute with base change). -/
def UniversalCurveFibre (b : Fin n → Γ(L, ⊤)) : Prop :=
  ∀ c : Fin n → ℂ,
    ∃ jc : (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme ⟶
        (univCurve b).subscheme,
      IsPullback jc (curveOf X L (comb X L b c)) (univQ b) (evalPt c) ∧
      jc ≫ (univCurve b).subschemeι ≫ pullback.fst X.hom (affStr n) =
        (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subschemeι

/-! ### The fibre of the universal curve over a `ℂ`-point (proved) -/

namespace CurveFibre

variable (X) in
/-- `(id, c) : X → X × 𝔸ⁿ`. -/
noncomputable def gMap (c : Fin n → ℂ) : X.left ⟶ pullback X.hom (affStr n) :=
  pullback.lift (𝟙 _) (X.hom ≫ evalPt c)
    (by rw [Category.id_comp, Category.assoc, evalPt_affStr, Category.comp_id])

@[reassoc (attr := simp)]
theorem gMap_fst (c : Fin n → ℂ) : gMap X c ≫ pullback.fst X.hom (affStr n) = 𝟙 _ :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem gMap_snd (c : Fin n → ℂ) :
    gMap X c ≫ pullback.snd X.hom (affStr n) = X.hom ≫ evalPt c :=
  pullback.lift_snd _ _ _

variable (X) in
/-- `X = (X × 𝔸ⁿ) ×_{𝔸ⁿ} {c}`. -/
theorem isPullback_gMap (c : Fin n → ℂ) :
    IsPullback (gMap X c) X.hom (pullback.snd X.hom (affStr n)) (evalPt c) := by
  refine IsPullback.of_right ?_ (gMap_snd c) (IsPullback.of_hasPullback X.hom (affStr n))
  rw [gMap_fst, evalPt_affStr]
  exact IsPullback.id_horiz X.hom

/-- `(id, c)^* xᵢ = cᵢ`. -/
theorem gMap_coordA (c : Fin n → ℂ) (i : Fin n) :
    (gMap X c).appTop (coordA X i) = scalars X (c i) := by
  have h1 : (gMap X c).appTop (coordA X i) =
      (X.hom ≫ evalPt c).appTop
        ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) ℂ))).inv.hom (MvPolynomial.X i)) := by
    rw [← gMap_snd]; rfl
  rw [h1, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, spec_appTop_ΓSpecIso_inv]
  simp only [CommRingCat.hom_ofHom, MvPolynomial.eval_X]
  rfl

/-- The zero scheme of `Σ cᵢ k^* bᵢ` on `k^* L` for `k = id`. -/
theorem zeroScheme_congr_id [Stacks.Ample.IsInvertibleModule X.left L] (k : X.left ⟶ X.left)
    (hk : k = 𝟙 _) (b : Fin n → Γ(L, ⊤)) (c : Fin n → ℂ) :
    Stacks.RegularSectionSequence.zeroScheme _ ((Scheme.Modules.pullback k).obj L)
        (∑ i, scalars X (c i) • pullbackGlobalSections k L (b i)) =
      Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c) := by
  subst hk
  have hL : SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L :=
    inferInstanceAs (Stacks.SheafOfModules.IsInvertible X.left.presheaf _ L)
  have e4 := GoodNeighbourhood.zeroScheme_pullback_eq_comap (𝟙 X.left) L (comb X L b c)
  rw [Scheme.IdealSheafData.comap_id] at e4
  have hsum : (∑ i, scalars X (c i) • pullbackGlobalSections (𝟙 X.left) L (b i)) =
      pullbackGlobalSections (𝟙 X.left) L (comb X L b c) := by
    rw [comb, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [SectionsEqualizer.pullbackGlobalSections_smul]
    simp
  exact (congrArg (Stacks.RegularSectionSequence.zeroScheme X.left
    ((Scheme.Modules.pullback (𝟙 X.left)).obj L)) hsum).trans e4

/-- **`C_c = (id, c)^{-1} 𝒞`.** -/
theorem curve_eq_comap [Stacks.Ample.IsInvertibleModule X.left L] (b : Fin n → Γ(L, ⊤))
    (c : Fin n → ℂ) :
    Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c) =
      (univCurve b).comap (gMap X c) := by
  have hL : SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L :=
    inferInstanceAs (Stacks.SheafOfModules.IsInvertible X.left.presheaf _ L)
  have i1 : SheafOfModules.IsInvertible (pullback X.hom (affStr n)).sheaf.obj
      (pullback X.hom (affStr n)).ringCatSheaf.property
      ((Scheme.Modules.pullback (pullback.fst X.hom (affStr n))).obj L) :=
    isInvertible_pullbackObj _ L
  have i2 : SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property
      ((Scheme.Modules.pullback (pullback.fst X.hom (affStr n)) ⋙
        Scheme.Modules.pullback (gMap X c)).obj L) :=
    isInvertible_pullbackObj (gMap X c) _
  have i3 : SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property
      ((Scheme.Modules.pullback (gMap X c ≫ pullback.fst X.hom (affStr n))).obj L) :=
    isInvertible_pullbackObj _ L
  have e1 := GoodNeighbourhood.zeroScheme_pullback_eq_comap (gMap X c)
    ((Scheme.Modules.pullback (pullback.fst X.hom (affStr n))).obj L) (univSection b)
  have hsec : Scheme.Modules.Hom.app
      ((Scheme.Modules.pullbackComp (gMap X c) (pullback.fst X.hom (affStr n))).app L).hom ⊤
      (pullbackGlobalSections (gMap X c)
        ((Scheme.Modules.pullback (pullback.fst X.hom (affStr n))).obj L) (univSection b)) =
      ∑ i, scalars X (c i) •
        pullbackGlobalSections (gMap X c ≫ pullback.fst X.hom (affStr n)) L (b i) := by
    rw [univSection, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [SectionsEqualizer.pullbackGlobalSections_smul, Scheme.Modules.Hom.app_smul,
      pullbackGlobal_eq_pgs, gMap_coordA,
      ← SectionsEqualizer.pullbackGlobalSections_comp (gMap X c) _ L (b i)]
    rfl
  have e2 := zeroScheme_eq_of_iso
    ((Scheme.Modules.pullbackComp (gMap X c) (pullback.fst X.hom (affStr n))).app L) hsec
  have e3 := zeroScheme_congr_id (gMap X c ≫ pullback.fst X.hom (affStr n)) (gMap_fst c) b c
  exact e3.symm.trans (e2.symm.trans e1)

end CurveFibre

open CurveFibre in
/-- **`UniversalCurveFibre` holds.** -/
theorem universalCurveFibre [Stacks.Ample.IsInvertibleModule X.left L] (b : Fin n → Γ(L, ⊤)) :
    UniversalCurveFibre X L n b := by
  intro c
  suffices H : ∀ I : X.left.IdealSheafData, I = (univCurve b).comap (gMap X c) →
      ∃ jc : I.subscheme ⟶ (univCurve b).subscheme,
        IsPullback jc (I.subschemeι ≫ X.hom) (univQ b) (evalPt c) ∧
        jc ≫ (univCurve b).subschemeι ≫ pullback.fst X.hom (affStr n) = I.subschemeι from
    H _ (curve_eq_comap b c)
  intro I hI
  subst hI
  have hC := (GoodNeighbourhood.isPullback_comap_subschemeι (univCurve b) (gMap X c)).flip
  refine ⟨_, hC.paste_vert (isPullback_gMap X c), ?_⟩
  have hw := hC.w =≫ pullback.fst X.hom (affStr n)
  simp only [Category.assoc, gMap_fst, Category.comp_id] at hw ⊢
  exact hw

instance locallyOfFiniteType_affStr (m : ℕ) : LocallyOfFiniteType (affStr m) :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
    (RingHom.finiteType_algebraMap.2 inferInstance)

open ExceptionalCurveContraction in
/-- **The atlas of effective divisors of degree `e`** (proved from the smooth locus):
the Hilbert scheme of points of the universal curve over the smooth locus, with `𝒜 = 𝒪(𝒟)`. -/
theorem nonempty_divisorAtlas [IsProper X.hom] {b : Fin n → Γ(L, ⊤)}
    (hR : RelativeDivisorClass) (SL : SmoothLocus X L n b) (hF : UniversalCurveFibre X L n b)
    (e : ℕ) : Nonempty (DivisorAtlas X L n b e) := by
  have := SL.smooth
  have : Smooth (pullback.snd (univQ b) SL.U.ι) :=
    SmoothOfRelativeDimension.smooth 1 (pullback.snd (univQ b) SL.U.ι)
  have : IsProper (univQ b) := inferInstance
  have : IsProper (pullback.snd (univQ b) SL.U.ι) := inferInstance
  obtain ⟨H, h, hh, 𝔡, hpts⟩ := hR (pullback.snd (univQ b) SL.U.ι) SL.affine e
  let φ := pullbackLeftPullbackSndIso (univQ b) SL.U.ι h
  have hsnd : pullback.snd (univQ b) (h ≫ SL.U.ι) =
      φ.inv ≫ pullback.snd (pullback.snd (univQ b) SL.U.ι) h :=
    (pullbackLeftPullbackSndIso_inv_snd_snd (univQ b) SL.U.ι h).symm
  let A := Stacks.Picard.picardRepresentative (pullback (univQ b) (h ≫ SL.U.ι)).toRingedSpace
    (Stacks.Picard.schemePullbackClass φ.inv 𝔡)
  have hAinv : Stacks.Ample.IsInvertibleModule _ A.obj := A.property
  have hAcls : @cls _ A.obj hAinv = Stacks.Picard.schemePullbackClass φ.inv 𝔡 :=
    Stacks.Picard.classOf_picardRepresentative _ _
  -- the fibre square over `U` and the comparison of the two families
  have key : ∀ (c : Fin n → ℂ) (t : Spec (.of ℂ) ⟶ SL.U.toScheme), t ≫ SL.U.ι = evalPt c →
      ∃ j : (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme ⟶
          pullback (univQ b) SL.U.ι,
        IsPullback j (curveOf X L (comb X L b c)) (pullback.snd (univQ b) SL.U.ι) t ∧
        ∀ w : Spec (.of ℂ) ⟶ H, w ≫ h = t → ∀ κ,
          (∀ k : (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme ⟶
              pullback (pullback.snd (univQ b) SL.U.ι) h,
            k ≫ pullback.fst _ h = j → k ≫ pullback.snd _ h = curveOf X L (comb X L b c) ≫ w →
            Stacks.Picard.schemePullbackClass k 𝔡 = κ) →
          FibreClassIs X L n (h ≫ SL.U.ι) (@cls _ A.obj hAinv) c w κ := by
    intro c t ht
    obtain ⟨jc, hpb, hjc⟩ := hF c
    have hw' : jc ≫ univQ b = (curveOf X L (comb X L b c) ≫ t) ≫ SL.U.ι := by
      rw [hpb.w, Category.assoc, ht]
    refine ⟨pullback.lift jc (curveOf X L (comb X L b c) ≫ t) hw', ?_, ?_⟩
    · refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _)
        (IsPullback.of_hasPullback (univQ b) SL.U.ι)
      rw [pullback.lift_fst, ht]
      exact hpb
    · intro w hw κ hk jW h1 h2
      rw [hAcls, Stacks.Picard.schemePullbackClass_comp]
      have hjW : jW ≫ pullback.fst (univQ b) (h ≫ SL.U.ι) = jc := by
        rw [← cancel_mono (univCurve b).subschemeι]
        apply pullback.hom_ext
        · rw [Category.assoc, Category.assoc, Category.assoc, h2, hjc]
        · have hc := pullback.condition (f := univQ b) (g := h ≫ SL.U.ι)
          have e1 : (jW ≫ pullback.fst (univQ b) (h ≫ SL.U.ι)) ≫ univQ b = jc ≫ univQ b := by
            rw [Category.assoc, hc, reassoc_of% h1, hpb.w, reassoc_of% hw, ht]
          simpa only [Category.assoc] using e1
      refine hk (jW ≫ φ.inv) ?_ ?_
      · apply pullback.hom_ext
        · rw [Category.assoc, Category.assoc, pullback.lift_fst,
            pullbackLeftPullbackSndIso_inv_fst, hjW]
        · rw [Category.assoc, Category.assoc, pullback.lift_snd,
            pullbackLeftPullbackSndIso_inv_fst_snd, reassoc_of% h1, hw]
      · rw [Category.assoc, pullbackLeftPullbackSndIso_inv_snd_snd, h1]
  refine ⟨{
    W := H
    s := (h ≫ SL.U.ι) ≫ affStr n
    ft := inferInstance
    qc := inferInstance
    p := h ≫ SL.U.ι
    hover := rfl
    proper := by rw [hsnd]; infer_instance
    flat := by rw [hsnd]; infer_instance
    𝒜 := A.obj
    inv := hAinv
    fibre := ?_
    onto := ?_ }⟩
  · intro c w hw hwp
    have hs : IsSmoothCurveOfGenus X L (comb X L b c) (n + 1) :=
      (SL.mem_iff c).1 ⟨w ≫ h, by rw [Category.assoc]; exact hwp⟩
    obtain ⟨i1, i2, i3, i4⟩ := hs.1
    obtain ⟨j, ipb, hkey⟩ := key c (w ≫ h) (by rw [Category.assoc]; exact hwp)
    obtain ⟨κ, hdeg, hk⟩ := (hpts _ (curveOf X L (comb X L b c)) j (w ≫ h) ipb).1 w rfl
    exact ⟨hs, i1, i2, i3, κ, hdeg, hkey w rfl _ hk⟩
  · intro c hs _ _ _ I _ hdeg
    obtain ⟨t, ht⟩ := (SL.mem_iff c).2 hs
    obtain ⟨j, ipb, hkey⟩ := key c t ht
    obtain ⟨w, hw, hk⟩ := (hpts _ (curveOf X L (comb X L b c)) j t ipb).2 I hdeg
    refine ⟨w, ?_, by rw [reassoc_of% hw, ht], hkey w hw _ hk⟩
    rw [Category.assoc, reassoc_of% hw, reassoc_of% ht, evalPt_affStr]

variable (X L n) in
/-- The smooth locus, for every coordinate basis (proved on the setting: `openSmoothLocus`). -/
def ExistsSmoothLocus : Prop :=
  ∀ b : Fin n → Γ(L, ⊤), IsCoordBasis X L b → Nonempty (SmoothLocus X L n b)

/-- **`ExistsPicardAtlas` from the smooth locus** (proved; the Hilbert scheme of points of the
universal curve over it, twisted by `L^{-1}`). -/
theorem existsPicardAtlas_of [IsProper X.hom] [Stacks.Ample.IsInvertibleModule X.left L]
    (hn : 1 ≤ n) (hS : ExistsSmoothLocus X L n)
    (hdeg : RestrictionDegree X L n ((2 * n : ℕ) : ℤ)) : ExistsPicardAtlas X L n := by
  intro b hb d _
  obtain ⟨SL⟩ := hS b hb
  obtain ⟨E⟩ := nonempty_divisorAtlas relativeDivisorClass SL (universalCurveFibre b) (d + 2 * n)
  exact ⟨picardAtlas_of_divisorAtlas (by omega) hdeg E⟩

end Sard

/-- **`deg L|_C = 2n`** on the setting (proved, from `restriction_numericallyCanonical`). -/
theorem restrictionDegree (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]
    (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n) :
    Sard.RestrictionDegree X L n ((2 * n : ℕ) : ℤ) := by
  intro t hs _ _ _ _
  obtain ⟨hM, hd, -⟩ := restriction_numericallyCanonical X hdim L hamp n hh0 t
  rw [hs.2] at hd
  refine Eq.trans ?_ (hd.trans (by push_cast; ring))
  rfl

/-- The smooth loci, on every setting (proved: `openSmoothLocus`). -/
def OpenSmoothLocus : Prop :=
  OnEverySetting fun X _ _ L _ n => Sard.ExistsSmoothLocus X L n

/-- **`OpenPicardAtlas` from the smooth locus of the linear system** (proved). -/
theorem openPicardAtlas_of (hS : OpenSmoothLocus) : OpenPicardAtlas :=
  fun X _ _ hdim L _ hamp n hn hh0 hNS =>
    haveI : IsProper X.hom := inferInstance
    Sard.existsPicardAtlas_of (by omega) (hS X hdim L hamp n hn hh0 hNS)
      (restrictionDegree X hdim L hamp n hh0)


end AbelianPetri

namespace AbelianPetri
namespace Sard

/-! ## The smooth locus of the linear system -/

namespace SmoothGen

/-- The points of the source near which `f` is smooth of relative dimension one. -/
def Good {D S : Scheme.{0}} (f : D ⟶ S) : Set D :=
  {x | ∃ W : D.Opens, x ∈ W ∧ SmoothOfRelativeDimension 1 (W.ι ≫ f)}

theorem isOpen_good {D S : Scheme.{0}} (f : D ⟶ S) : IsOpen (Good f) :=
  isOpen_iff_forall_mem_open.mpr fun _ ⟨W, hx, hW⟩ => ⟨W, fun _ hy => ⟨W, hy, hW⟩, W.2, hx⟩

/-- **The open of the base over which a proper morphism is smooth of relative dimension one**,
away from a closed set `K`: a point `s ∉ K` lies in it exactly when `f` is smooth of relative
dimension one near every point of the fibre over `s`. -/
theorem exists_open {D S : Scheme.{0}} (f : D ⟶ S) [IsProper f] (K : Set S) (hK : IsClosed K) :
    ∃ U : S.Opens, SmoothOfRelativeDimension 1 (pullback.snd f U.ι) ∧
      ∀ s : S, s ∈ U ↔ s ∉ K ∧ ∀ x : D, f x = s → x ∈ Good f := by
  have hcl : IsClosed (f '' (Good f)ᶜ ∪ K) :=
    (f.isClosedMap _ (isOpen_good f).isClosed_compl).union hK
  let U : S.Opens := ⟨(f '' (Good f)ᶜ ∪ K)ᶜ, hcl.isOpen_compl⟩
  have hmem : ∀ s : S, s ∈ U ↔ s ∉ K ∧ ∀ x : D, f x = s → x ∈ Good f := by
    intro s
    change s ∉ (f '' (Good f)ᶜ ∪ K) ↔ _
    constructor
    · intro h
      refine ⟨fun hs => h (Or.inr hs), fun x hx => ?_⟩
      by_contra hxg
      exact h (Or.inl ⟨x, hxg, hx⟩)
    · rintro ⟨h1, h2⟩ (⟨x, hxg, hx⟩ | hs)
      · exact hxg (h2 x hx)
      · exact h1 hs
  refine ⟨U, ?_, hmem⟩
  let p := pullback.fst f U.ι
  let q := pullback.snd f U.ι
  have hgood : ∀ z : ↥(pullback f U.ι), p z ∈ Good f := by
    intro z
    refine ((hmem (f (p z))).1 ?_).2 (p z) rfl
    have hc : f (p z) = U.ι (q z) := by
      have := congrArg (fun k : pullback f U.ι ⟶ S => k z) (pullback.condition (f := f) (g := U.ι))
      simpa only [Scheme.Hom.comp_apply] using this
    rw [hc]
    exact (q z).2
  choose W hzW hW using hgood
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{0} 1) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @SmoothOfRelativeDimension.{0} 1)
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @SmoothOfRelativeDimension.{0} 1)
    (fun z => p ⁻¹ᵁ W z) ?_ fun z => ?_
  · exact eq_top_iff.2 fun z _ => TopologicalSpace.Opens.mem_iSup.2 ⟨z, hzW z⟩
  · have sq : IsPullback (p ∣_ W z) ((p ⁻¹ᵁ W z).ι ≫ q) ((W z).ι ≫ f) U.ι :=
      (isPullback_morphismRestrict p (W z)).paste_vert (IsPullback.of_hasPullback f U.ι)
    exact (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback sq (hW z)

/-- **Flat near a point of a smooth curve fibre ⟹ smooth of relative dimension one there.** -/
theorem good_of_flat {D S C : Scheme.{0}} (f : D ⟶ S) [LocallyOfFinitePresentation f]
    (g : C ⟶ Spec (.of ℂ)) [Smooth g] [IsCurve ℂ g] (j : C ⟶ D) (t : Spec (.of ℂ) ⟶ S)
    (sq : IsPullback j g f t) (y : C) (W : D.Opens) (hy : j y ∈ W) [Flat (W.ι ≫ f)] :
    j y ∈ Good f := by
  have h1 : SmoothOfRelativeDimension 1 g := smoothOfRelativeDimension_one_of_isCurve ℂ g
  have key : ∀ {A : Scheme.{0}} (i : A ⟶ D),
      IsPullback (pullback.fst i j) (pullback.snd i j ≫ g) (i ≫ f) t :=
    fun i => (IsPullback.of_hasPullback i j).paste_vert sq
  have hsm : ∀ {A : Scheme.{0}} (i : A ⟶ D) [IsOpenImmersion i],
      SmoothOfRelativeDimension (0 + 1) (pullback.snd i j ≫ g) := fun i _ => inferInstance
  -- the point lies in the smooth locus of `W.ι ≫ f`
  let xW : W := ⟨j y, hy⟩
  have hxW : xW ∈ (W.ι ≫ f).smoothLocus := by
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := W.ι) (g := j) xW y rfl
    have := hsm W.ι
    have : Smooth (pullback.snd W.ι j ≫ g) := SmoothOfRelativeDimension.smooth (0 + 1) _
    have e := Scheme.Hom.smoothLocus_eq_preimage_of_isPullback (key W.ι) (Or.inl inferInstance)
    rw [Scheme.Hom.smoothLocus_eq_top] at e
    have : z ∈ (pullback.fst W.ι j) ⁻¹ᵁ (W.ι ≫ f).smoothLocus := e ▸ trivial
    rw [← hz]
    exact this
  -- the relative dimension stratum through the point
  let Sm := (W.ι ≫ f).smoothLocus
  let g2 : Sm.toScheme ⟶ S := Sm.ι ≫ W.ι ≫ f
  have : Smooth g2 := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact eq_top_iff.2 fun x _ => x.2
  let x2 : Sm := ⟨xW, hxW⟩
  let d := relativeDimensionFunction g2 (isCohenMacaulay_fiber_of_smooth g2) x2
  let R := relativeDimensionOpen g2 (isCohenMacaulay_fiber_of_smooth g2) d
  have hx2 : x2 ∈ R := (mem_relativeDimensionOpen g2 _ d x2).2 rfl
  have hR : SmoothOfRelativeDimension d (R.ι ≫ g2) :=
    smoothOfRelativeDimension_relativeDimensionOpen g2 d
  let i3 : R.toScheme ⟶ D := R.ι ≫ Sm.ι ≫ W.ι
  have hi3 : i3 ≫ f = R.ι ≫ g2 := by simp only [i3, g2, Category.assoc]
  have hd : SmoothOfRelativeDimension d (i3 ≫ f) := hi3 ▸ hR
  have hd1 : d = 1 := by
    obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := i3) (g := j)
      (⟨x2, hx2⟩ : R) y rfl
    have := hsm i3
    have : SmoothOfRelativeDimension d (pullback.snd i3 j ≫ g) :=
      (smoothOfRelativeDimension_isStableUnderBaseChange d).of_isPullback (key i3) hd
    have h := (fiberDimensionAt_eq_of_smoothOfRelativeDimension (pullback.snd i3 j ≫ g) d
        z).symm.trans
      (fiberDimensionAt_eq_of_smoothOfRelativeDimension (pullback.snd i3 j ≫ g) (0 + 1) z)
    exact_mod_cast h
  refine ⟨i3.opensRange, ⟨(⟨x2, hx2⟩ : R), rfl⟩, ?_⟩
  have e : i3.opensRange.ι ≫ f = i3.isoOpensRange.inv ≫ i3 ≫ f := by
    rw [← Category.assoc, Scheme.Hom.isoOpensRange_inv_comp]
  rw [e]
  have : SmoothOfRelativeDimension (0 + d) (i3.isoOpensRange.inv ≫ i3 ≫ f) := inferInstance
  rw [hd1] at this
  exact this

end SmoothGen

namespace SmoothGen

/-- A base change of `f` all of whose points land in the good locus is smooth of relative
dimension one. -/
theorem smooth_of_good {D S C T : Scheme.{0}} (f : D ⟶ S) (g : C ⟶ T) (j : C ⟶ D) (t : T ⟶ S)
    (sq : IsPullback j g f t) (h : ∀ y : C, j y ∈ Good f) : SmoothOfRelativeDimension 1 g := by
  choose W hyW hW using h
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{0} 1) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @SmoothOfRelativeDimension.{0} 1)
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @SmoothOfRelativeDimension.{0} 1)
    (fun y => j ⁻¹ᵁ W y) ?_ fun y => ?_
  · exact eq_top_iff.2 fun y _ => TopologicalSpace.Opens.mem_iSup.2 ⟨y, hyW y⟩
  · have sq' : IsPullback (j ∣_ W y) ((j ⁻¹ᵁ W y).ι ≫ g) ((W y).ι ≫ f) t :=
      (isPullback_morphismRestrict j (W y)).paste_vert sq
    exact (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback sq' (hW y)

/-- Every point of the fibre comes from the base change. -/
theorem exists_fibre_point {D S C T : Scheme.{0}} {f : D ⟶ S} {g : C ⟶ T} {j : C ⟶ D}
    {t : T ⟶ S} (sq : IsPullback j g f t) (x : D) (p : T) (h : f x = t p) : ∃ y : C, j y = x := by
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := t) x p h
  refine ⟨sq.isoPullback.inv z, ?_⟩
  have := congrArg (fun k : pullback f t ⟶ D => k z) sq.isoPullback_inv_fst
  simp only [Scheme.Hom.comp_apply] at this
  rw [this, hz]

end SmoothGen

open InfBN

variable {X : Over (Spec (.of ℂ))} {L : X.left.Modules} {n : ℕ}

variable (X L n) in
/-- **The universal curve is flat over `𝔸ⁿ` near every point over a nonzero section** (PROVED below,
`univFlatAt`: `univCurve b ⊂ X × 𝔸ⁿ` is cut out by one equation, which restricts to the nonzero
section
`comb b c` on the integral fibre `X` — a relative effective Cartier divisor, Tag 062Y). -/
def UnivFlatAt (b : Fin n → Γ(L, ⊤)) : Prop :=
  ∀ c : Fin n → ℂ, comb X L b c ≠ 0 → ∀ (x : (univCurve b).subscheme) (p : Spec (.of ℂ)),
    univQ b x = evalPt c p →
    ∃ W : (univCurve b).subscheme.Opens, x ∈ W ∧ Flat (W.ι ≫ univQ b)

/-- **Finite sets of points of the universal curve over an open of `𝔸ⁿ` lie in affine opens**
(proved, from the ampleness of `L` on `X`: over an affine open of the base, the universal curve
is affine over `X`). -/
theorem affine_univ [Stacks.Ample.IsInvertibleModule X.left L]
    (hamp : Stacks.Ample.IsAmple X.left L) (b : Fin n → Γ(L, ⊤)) (U : (affSp n).Opens) :
    HasAffineFinitePointsInFibres (pullback.snd (univQ b) U.ι) := by
  refine hasAffineFinitePointsInFibres_of_forall_isAffineOpen _ fun V hV E hE => ?_
  let q := pullback.snd (univQ b) U.ι
  let p := pullback.fst (univQ b) U.ι
  have sq : IsPullback (q ∣_ V) ((q ⁻¹ᵁ V).ι ≫ p) (V.ι ≫ U.ι) (univQ b) :=
    ((isPullback_morphismRestrict q V).flip.paste_horiz
      (IsPullback.of_hasPullback (univQ b) U.ι)).flip
  have : IsAffine V.toScheme := hV
  have : IsAffineHom (V.ι ≫ U.ι) := inferInstance
  have : IsAffineHom ((q ⁻¹ᵁ V).ι ≫ p) :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) sq inferInstance
  let α : (q ⁻¹ᵁ V).toScheme ⟶ X.left :=
    ((q ⁻¹ᵁ V).ι ≫ p) ≫ (univCurve b).subschemeι ≫ pullback.fst X.hom (affStr n)
  have : IsAffineHom (affStr n) := inferInstance
  have : IsAffineHom (pullback.fst X.hom (affStr n)) :=
    MorphismProperty.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasPullback X.hom (affStr n)).flip inferInstance
  have : IsAffineHom ((univCurve b).subschemeι ≫ pullback.fst X.hom (affStr n)) := inferInstance
  have : IsAffineHom α := by dsimp only [α]; infer_instance
  obtain ⟨A, hA, hEA⟩ :=
    Stacks.AmpleAffineAvoidance.exists_affineOpen_containing_finite_of_ample L hamp
      (hE.image (fun x => α x))
  exact ⟨α ⁻¹ᵁ A, hA.preimage α, fun x hx => hEA ⟨x, hx, rfl⟩⟩

/-- Distinct coefficient vectors give distinct points of `𝔸ⁿ`. -/
theorem evalPt_eq_zero (c : Fin n → ℂ) (p p' : Spec (.of ℂ))
    (h : evalPt c p = evalPt (0 : Fin n → ℂ) p') : c = 0 := by
  funext i
  let P : PrimeSpectrum (MvPolynomial (Fin n) ℂ) := evalPt c p
  let P' : PrimeSpectrum (MvPolynomial (Fin n) ℂ) := evalPt (0 : Fin n → ℂ) p'
  let q' : PrimeSpectrum ℂ := p'
  have hPP : P = P' := h
  have h1 : (MvPolynomial.X i - MvPolynomial.C (c i) : MvPolynomial (Fin n) ℂ) ∈ P.asIdeal := by
    change MvPolynomial.eval c (MvPolynomial.X i - MvPolynomial.C (c i)) ∈
      (show PrimeSpectrum ℂ from p).asIdeal
    simp
  rw [hPP] at h1
  have h2 : MvPolynomial.eval (0 : Fin n → ℂ) (MvPolynomial.X i - MvPolynomial.C (c i)) ∈
      q'.asIdeal := h1
  simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, Pi.zero_apply, zero_sub,
    neg_mem_iff] at h2
  by_contra hne
  exact q'.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h2 (IsUnit.mk0 _ hne))

/-- **The smooth locus of the linear system, from flatness of the universal curve** (proved). -/
theorem nonempty_smoothLocus [IsIntegral X.left] [IsProper X.hom]
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Stacks.Ample.IsAmple X.left L)
    (b : Fin n → Γ(L, ⊤)) (hb : IsCoordBasis X L b) (hAdj : Adjunction X L n)
    (h0 : ¬ IsSmoothCurveOfGenus X L 0 (n + 1)) (hFl : UnivFlatAt X L n b) :
    Nonempty (SmoothLocus X L n b) := by
  have : IsProper (univQ b) := inferInstance
  have hK : IsClosed (Set.range (evalPt (0 : Fin n → ℂ))) := by
    have : IsProper (evalPt (0 : Fin n → ℂ) ≫ affStr n) := by
      rw [evalPt_affStr]; infer_instance
    have : IsProper (evalPt (0 : Fin n → ℂ)) := IsProper.of_comp _ (affStr n)
    exact (evalPt (0 : Fin n → ℂ)).isClosedMap.isClosed_range
  obtain ⟨U, hU, hmem⟩ := SmoothGen.exists_open (univQ b) _ hK
  refine ⟨⟨U, hU, affine_univ hamp b U, fun c => ?_⟩⟩
  obtain ⟨jc, hpb, -⟩ := universalCurveFibre b c
  have hw : ∀ y, univQ b (jc y) = evalPt c (curveOf X L (comb X L b c) y) := fun y => by
    have := congrArg (fun k : _ ⟶ affSp n => k y) hpb.w
    simpa only [Scheme.Hom.comp_apply] using this
  constructor
  · rintro ⟨t, ht⟩
    have hin : ∀ p, evalPt c p ∈ U := fun p => by
      have := congrArg (fun k : Spec (.of ℂ) ⟶ affSp n => k p) ht
      simp only [Scheme.Hom.comp_apply] at this
      rw [← this]
      exact (t p).2
    have hc : c ≠ 0 := by
      rintro rfl
      obtain ⟨p⟩ := (inferInstance : Nonempty (Spec (.of ℂ)))
      exact ((hmem _).1 (hin p)).1 ⟨p, rfl⟩
    have hne : comb X L b c ≠ 0 := fun h => hc (hb.2 c h)
    have hsm : SmoothOfRelativeDimension 1 (curveOf X L (comb X L b c)) :=
      SmoothGen.smooth_of_good _ _ jc _ hpb fun y =>
        ((hmem _).1 (hin (curveOf X L (comb X L b c) y))).2 (jc y) (hw y)
    exact hAdj _ hne (SmoothOfRelativeDimension.smooth 1 _)
  · intro hs
    have hne : comb X L b c ≠ 0 := by
      intro h
      rw [h] at hs
      exact h0 hs
    obtain ⟨hprop, hsmooth, hcurve, -⟩ := hs.1
    have hin : ∀ p, evalPt c p ∈ U := fun p => by
      refine (hmem _).2 ⟨?_, fun x hx => ?_⟩
      · rintro ⟨p', hp'⟩
        have hc := evalPt_eq_zero c p p' hp'.symm
        refine hne ?_
        rw [hc]
        simp [comb]
      · obtain ⟨y, rfl⟩ := SmoothGen.exists_fibre_point hpb x p hx
        obtain ⟨W, hW, hflat⟩ := hFl c hne (jc y) p hx
        exact SmoothGen.good_of_flat (univQ b) _ jc _ hpb y W hW
    refine ⟨IsOpenImmersion.lift U.ι (evalPt c) ?_, IsOpenImmersion.lift_fac _ _ _⟩
    rintro _ ⟨p, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact hin p

/-! ### Flatness of the universal curve near a nonzero section (proved, Tag 062Y) -/

namespace UnivFlat

/-- A `ℂ`-point of a `ℂ`-scheme identifies `Spec ℂ` with the spectrum of the residue field of
its image. -/
theorem exists_iso_residue {S : Scheme.{0}} (t : Spec (.of ℂ) ⟶ S) (r : S ⟶ Spec (.of ℂ))
    (hr : t ≫ r = 𝟙 _) (p : Spec (.of ℂ)) :
    ∃ e : Spec (.of ℂ) ≅ Spec (S.residueField (t p)),
      e.hom ≫ S.fromSpecResidueField (t p) = t := by
  have := isIso_fromSpecResidueField_of_field ℂ p
  let e0 : Spec (.of ℂ) ⟶ Spec (S.residueField (t p)) :=
    inv ((Spec (.of ℂ)).fromSpecResidueField p) ≫ Spec.map (t.residueFieldMap p)
  have he0 : e0 ≫ S.fromSpecResidueField (t p) = t := by
    rw [Category.assoc, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
      IsIso.inv_hom_id_assoc]
  let ε : S.residueField (t p) ⟶ CommRingCat.of ℂ := Spec.preimage e0
  let ρ : CommRingCat.of ℂ ⟶ S.residueField (t p) :=
    Spec.preimage (S.fromSpecResidueField (t p) ≫ r)
  have hρε : ρ ≫ ε = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, Spec.map_id, ← Category.assoc,
      he0, hr]
  have hbij : Function.Bijective ε.hom := ⟨ε.hom.injective, fun z => ⟨ρ.hom z, by
    have := congrArg (fun φ : CommRingCat.of ℂ ⟶ CommRingCat.of ℂ => φ.hom z) hρε
    simpa using this⟩⟩
  have : IsIso ε := (ConcreteCategory.isIso_iff_bijective ε).mpr hbij
  have : IsIso e0 := by
    rw [← Spec.map_preimage e0]
    infer_instance
  exact ⟨asIso e0, he0⟩

end UnivFlat

open Stacks.Divisors in
/-- **`UnivFlatAt` holds** (proved): the universal curve is a relative effective Cartier divisor
of `X × 𝔸ⁿ → 𝔸ⁿ` near every point over a nonzero section. -/
theorem univFlatAt [IsIntegral X.left] [Flat X.hom] [LocallyOfFinitePresentation X.hom]
    [Stacks.Ample.IsInvertibleModule X.left L] (b : Fin n → Γ(L, ⊤)) : UnivFlatAt X L n b := by
  intro c hne x p hx
  let pr : pullback X.hom (affStr n) ⟶ affSp n := pullback.snd X.hom (affStr n)
  let Z := univCurve b
  have : Flat pr := MorphismProperty.of_isPullback (P := @Flat)
    (IsPullback.of_hasPullback X.hom (affStr n)) inferInstance
  have : LocallyOfFinitePresentation pr := MorphismProperty.of_isPullback
    (P := @LocallyOfFinitePresentation) (IsPullback.of_hasPullback X.hom (affStr n)) inferInstance
  have : AlgebraicGeometry.SheafOfModules.IsInvertible (pullback X.hom (affStr n)).sheaf.obj
      (pullback X.hom (affStr n)).ringCatSheaf.property
      ((Scheme.Modules.pullback (pullback.fst X.hom (affStr n))).obj L) :=
    isInvertible_pullbackObj (pullback.fst X.hom (affStr n)) L
  let x' : ↥(pullback X.hom (affStr n)) := Z.subschemeι x
  have hx' : pr x' = evalPt c p := hx
  have hsupp : x' ∈ Z.support := by
    exact (Set.ext_iff.1 (Scheme.IdealSheafData.range_subschemeι Z) x').1 ⟨x, rfl⟩
  have hE : ∀ s : ↥(affSp n), s = evalPt c p →
      IsEffectiveCartierDivisor (Z.comap (pr.fiberι s)) := by
    rintro _ rfl
    obtain ⟨e, he⟩ := UnivFlat.exists_iso_residue (evalPt c) (affStr n) (evalPt_affStr c) p
    have sq : IsPullback (CurveFibre.gMap X c) (X.hom ≫ e.hom) pr
        ((affSp n).fromSpecResidueField (evalPt c p)) :=
      (CurveFibre.isPullback_gMap X c).of_iso (Iso.refl _) (Iso.refl _) e (Iso.refl _)
        (by simp) (by simp) (by simp [pr]) (by simp [he])
    let θ : X.left ≅ pr.fiber (evalPt c p) := sq.isoPullback
    have hθ : θ.hom ≫ pr.fiberι (evalPt c p) = CurveFibre.gMap X c := sq.isoPullback_hom_fst
    have h1 : (Z.comap (pr.fiberι (evalPt c p))).comap θ.hom =
        Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c) := by
      rw [← Scheme.IdealSheafData.comap_comp, hθ]
      exact (CurveFibre.curve_eq_comap b c).symm
    have h2 : IsEffectiveCartierDivisor ((Z.comap (pr.fiberι (evalPt c p))).comap θ.hom) := by
      rw [h1]
      exact isEffectiveCartierDivisor_zeroScheme_of_ne_zero _ _ hne
    have h3 := isPullbackDefined_of_flat θ.inv _ h2
    change IsEffectiveCartierDivisor
      (((Z.comap (pr.fiberι (evalPt c p))).comap θ.hom).comap θ.inv) at h3
    rwa [← Scheme.IdealSheafData.comap_comp, θ.inv_hom_id, Scheme.IdealSheafData.comap_id] at h3
  obtain ⟨V, hxV, -, -, hflat⟩ :=
    exists_isRelativeEffectiveCartierDivisor_of_ideal_isPrincipal pr Z x' hsupp
      (Stacks.Divisors.isLocallyPrincipal_zeroScheme _ _ _ x')
      ⟨⊤, trivial, isPullbackDefined_of_flat (⊤ : (pr.fiber (pr x')).Opens).ι _ (hE _ hx')⟩
  refine ⟨Z.subschemeι ⁻¹ᵁ V, hxV, ?_⟩
  have s1 := GoodNeighbourhood.isPullback_comap_subschemeι Z V.ι
  have s2 := isPullback_morphismRestrict Z.subschemeι V
  have a1 : (s2.isoIsPullback _ _ s1).hom ≫ (Z.comap V.ι).subschemeι = Z.subschemeι ∣_ V :=
    s2.isoIsPullback_hom_fst _ _ s1
  have e : (Z.subschemeι ⁻¹ᵁ V).ι ≫ univQ b =
      (s2.isoIsPullback _ _ s1).hom ≫ (Z.comap V.ι).subschemeι ≫ V.ι ≫ pr := by
    rw [reassoc_of% a1, ← reassoc_of% s2.w]
  rw [e]
  infer_instance
end Sard

/-- **The smooth locus of `|L|`, on every setting** (proved). -/
theorem openSmoothLocus : OpenSmoothLocus := by
  intro X _ _ hdim L _ hamp n hn hh0 hNS b hb
  have : IsProper X.hom := inferInstance
  have : Smooth X.hom := smooth_hom X
  have : Flat X.hom := inferInstance
  have hχ : chi X L = n := by rw [chi_eq_h0 X hdim L hamp, hh0]
  have hAdj := adjunction_of X hdim L hamp n (chiStructureZero X hdim L hamp) hχ
  exact Sard.nonempty_smoothLocus (Stacks.PowerFamilyBridge.isAmple_of_modulesIsAmple _ _ hamp)
    b hb hAdj (not_isSmoothCurveOfGenus_zero X hdim L (n + 1)).2 (Sard.univFlatAt b)

/-- **`OpenPicardAtlas`** (proved, no hypothesis). -/
theorem openPicardAtlas : OpenPicardAtlas := openPicardAtlas_of openSmoothLocus

end AbelianPetri


namespace AbelianPetri

open AlgebraicGeometry CategoryTheory

/-- The divisor invariance, on every setting (proved). -/
theorem openLineBundleDivisorInvariant : OpenLineBundleDivisorInvariant :=
  fun _ _ _ _ _ _ _ _ _ _ _ => Sard.lineBundleDivisorInvariant

/-- **`OpenBNStratumPoincare` from (b) and (c) alone** (proved: `openPicardAtlas`,
`fibreH0EqH0`, `lineBundleDivisorInvariant`). -/
theorem openBNStratumPoincare_of_split (hB : OpenBPFOpenOnStratum)
    (hP : OpenPetriClosedOnStratum) : OpenBNStratumPoincare :=
  openBNStratumPoincare_of openPicardAtlas
    (openBNCut_of_split openLineBundleDivisorInvariant hB hP)

/-- The theorem from the four remaining named statements. -/
theorem mainTheorem_of_openPoints_sard12 (hler : OpenKLChiKernelLe) (hB : OpenBPFOpenOnStratum)
    (hP : OpenPetriClosedOnStratum) (hp : OpenPareschi18Split) : MainTheorem :=
  mainTheorem_of_openPoints_chiKernel hler (openBNStratumPoincare_of_split hB hP) hp


end AbelianPetri
