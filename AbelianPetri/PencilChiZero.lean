/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.PencilAllDegrees

/-!
# Pencils in degree `g - 1` through `hom(E, Q) = 1`

`mainTheorem` gives the Petri property on the generic curve of `|L|` for `d ≠ g - 1 = n`. This
file isolates where its proof uses `d ≠ n`, and proves what the existing lemmas give in degree
`n` for pencils, with `hom(E_{C,A}, i_*(A^∨ ⊗ K_C)) = 1` as a hypothesis.

## Where `mainTheorem` uses `d ≠ n`

Part 2 is `part2_of`: `petri_of_base_case` (`Curves.lean`) reduces `d ≠ n` to base-point-free `A`
with `deg A < n`, and the base case `GenericPetriBasePointFree` is `InfinitesimalCriterion`
applied to `HomIsOne` (`genericPetri_of`).

* `petri_of_base_case` uses `d ≠ n` (passage to `K - D`, base-point removal).
* `HomIsOne` uses `deg A < n`: `P315.tower` needs `χ(E_{C,A}) > 0`.
* `InfinitesimalCriterion` (chapter 1: Lemma 1.10, Proposizione 1.8, Sard) does not use the
  bound in any proof step that is mathematics, but **its statement and the definitions of its last
  steps carry `deg A < n`**: `HomIsOneOnEverySmoothCurve`, `GenericPetriBasePointFree`,
  `DeltaInjectiveOnEverySmoothCurve`, `BaseCaseAt`, `Sard.SardConclusionAt`, `Sard.Pareschi18For`,
  `Sard.BNPiece` and `Sard.ExistsBNPieces`, with the pigeonhole over the strata `Fin n × Fin n` in
  `Sard.failsWith_of_failsAt` and `Sard.sardLinear_of_pieces`.

Both halves of chapter 1 are available in every degree:

* **The infinitesimal half.** `Linear.pareschi18Vanishing_of` is proved for an arbitrary bound, so
  `Sard.Pareschi18For X L N` holds for every `N` (`pareschi18For`), and Lemma 1.10
  (`Costruzione.delta_injective`) has no degree hypothesis.
* **The Sard half.** The Brill–Noether strata `(r, d)` and their pieces, from `Sard.PicardAtlas`
  to `Sard.PieceWithTangents`, are built for every `d` (their `realize` fields record
  `deg D = d`, and `h⁰(D) = r + 1` from `Sard.PieceUniversal` on); the bound `d < n` enters only
  where a piece is read as a `Sard.BNPiece` (`Sard.bnPiece_of`). The stratum `(1, n)` is used
  here.

## Proved here

* `exists_not_extendsWithSections`: on a smooth `C_t`, for a base-point-free `A` with
  `h⁰(A) ≥ 2` in **any** degree, if `hom(E_{C,A}, i_*(A^∨ ⊗ K_C)) = 1` and the Petri map of `A`
  is not injective, there is a first-order deformation of `C_t`, inside `|L|` or by a translation,
  along which `A` does not extend with its sections.
* `homTwist_eq_finrank_hom`: the number `homTwist` the proof consumes is
  `dim Hom(E_{C,A}, i_*(A^∨ ⊗ K_C))` (for the `ℂ`-structure `Scheme.Modules.linearOverBase`).
* `petriCondition_pencil_of_basePointFree`: on a curve, Petri for pencils in degree `g - 1` from
  lower degrees and the base-point-free pencils of degree `g - 1`.
* `sardStepPencil`: **the Sard step in the stratum `(r, d) = (1, n)` (`SardStepPencil`), proved**
  on the setting of `mainTheorem`. It is the statement `Sard.SardLinear` for the stratum
  `(1, n)`, on a Zariski open set `Q₀ ≠ 0` of `|L|` (so that `hom = 1` is needed on the generic
  curve only, not on every smooth curve). The proof is that of `Sard.sardLinear_of_pieces` on
  the piece with tangents of the stratum `(1, n)` (`openExistsPiecesWithTangents`,
  `sardStepPencil_of`), with abstract Sard applied to the base change of the piece to
  `Spec ℂ[x]_{Q₀}` (`sardLift_localized`).
* `petri_of_homIsOne_generic`: **if** on the generic curve of `|L|` every base-point-free pencil
  of degree `n` has `hom = 1` (`HomIsOneAt`), then on the generic curve the Petri map of every
  pencil, in every degree, is injective.

## Not proved here

* **`hom = 1` in degree `n` is a hypothesis** (`HomIsOneAt`); `KernelsChiZero.lean` and
  `KernelsEigen.lean` are the steps towards it.
-/

open AlgebraicGeometry CategoryTheory TensorProduct Stacks.Zeta

namespace AbelianPetri
namespace PencilChiZero

open InfBN

/-! ### On one curve -/

section Curve

variable {C : Scheme.{0}} (f : C ⟶ Spec (.of ℂ)) [IsProper f] [Smooth f] [IsCurve ℂ f]
  [IsLocallyNoetherian C]

/-- **Petri for pencils in degree `g - 1`** from Petri for pencils in lower degrees and Petri for
the base-point-free pencils of degree `g - 1` (base-point removal, the thesis's reduction, p. 8). -/
theorem petriCondition_pencil_of_basePointFree
    (hlow : ∀ d : ℕ, (d : ℤ) < genus f - 1 → PetriCondition f 1 d)
    (hbpf : ∀ D K : ClosedPoint C →₀ ℤ, IsCanonicalDivisor f K → IsBasePointFree f D →
      h0 f D = 2 → divDeg D = ((genus f - 1 : ℕ) : ℤ) → Function.Injective (petriMap f D K)) :
    PetriCondition f 1 (genus f - 1) := by
  intro D K hK hdeg hh0
  obtain ⟨D', hle, hbpf', hh⟩ := basePointRemoval f D (by omega)
  refine petri_of_removal f hle hh (by omega) ?_
  have hd0 : 0 ≤ divDeg D' := Sanity.deg_nonneg_of_h0_pos f (by omega)
  have hd1 := divDeg_mono hle
  by_cases hlt : divDeg D' < genus f - 1
  · exact hlow (divDeg D').toNat (by omega) D' K hK (by omega) (by omega)
  · exact hbpf D' K hK hbpf' (by omega) (by omega)

end Curve

/-! ### The infinitesimal half, in every degree -/

section Infinitesimal

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

/-- **Proposizione 1.8 for linear and trivial deformations, with any bound `N` on the degree.**
The proof of `openPareschi18Vanishing` does not use the bound `deg A < n` of its statement. -/
theorem pareschi18For (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) (N : ℕ) :
    Sard.Pareschi18For X L N (Sard.linOrTriv X L) := by
  have : IsProper X.hom := inferInstance
  have hl : Linear.LiftsAll X L (nTrans L) := by
    intro t _ _ _ _ _ D K s _ hs
    have ht : t ≠ 0 := ne_zero_of_isCurve X L hdim t
    refine ⟨DualNat.nuCup L t, ?_, ?_⟩
    · exact LinLift.linearLift_of_cover L t D K s
        (SplitBuild.linearCover_of_epsSplit L t D K s hs (LinearSplit.linearEpsSplit L t D s))
    · exact LinLift.translationLift_of_cover L t D K s _
        (SplitBuild.translationCover_of_epsSplit L t D K s hs ht _
          (TransEps.translationEpsSplit_of L t D s
            (fun ξ => TwistProof.translationTwist L t D ξ)))
  have hv := Linear.pareschi18Vanishing_of hdim hamp n hh0 (KerTor.kerRestrictClass hdim L)
    (normalIsCanonical X L hdim) (nTrans L) hl N
  have hi := translationsIndependentConcrete_of_decomp hdim L hamp (TPD.twoParamDecomp L)
    (openTangentKernelZeroPic X hdim L hamp n hn hh0 hNS)
  exact pareschi18For_of_explicit (pareschi18Explicit_of_split hdim hamp _ hv hi)

/-- **`hom(E, Q) = 1` and a failing Petri map give a deformation along which `A` does not extend
with its sections**, in every degree. -/
theorem exists_not_extendsWithSections (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hK : IsCanonicalDivisor (curveOf X L t) K) (hD : IsBasePointFree (curveOf X L t) D)
    (h2 : 2 ≤ h0 (curveOf X L t) D)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections) (hs : IsLMData L t D s)
    (hom : homTwist L t D K s = 1)
    (hni : ¬ Function.Injective (petriMap (curveOf X L t) D K)) :
    ∃ v : EmbeddedFirstOrder X L t, Sard.linOrTriv X L t v ∧ ¬ ExtendsWithSections v D := by
  have hdeg : divDeg D < (((divDeg D).toNat + 1 : ℕ) : ℤ) := by
    have := Int.self_le_toNat (divDeg D)
    push_cast
    omega
  obtain ⟨c, d, hex, hw⟩ := pareschi18For hdim hamp n hn hh0 hNS _ t D K hK hD h2 hdeg s hs
  have hinj := c.delta_injective d hex hom
  let := Stacks.Zeta.ffAlg (curveOf X L t)
  obtain ⟨w, hw0⟩ := exists_ker_ne_zero hni
  have hδw : c.delta d w ≠ 0 := fun h => hw0 (hinj (h.trans (c.delta d).map_zero.symm))
  exact hw w hδw

end Infinitesimal


/-! ### `homTwist` is the dimension of `Hom(E, Q)` -/

section HomSpace

/-- `h⁰(C, B ⊗ i^* D') = dim Hom_Y(E, i_* B)` for `E` finite locally free on `Y` and
`D' ≅ E^∨` (`h0TwistLinearEquiv`), at the spelling of `homTwist`. -/
theorem finrank_h0_tensor_pullback_eq_finrank_hom {C Y : Scheme.{0}} (i : C ⟶ Y)
    (p : Y ⟶ Spec (.of ℂ)) (g : C ⟶ Spec (.of ℂ)) (hg : i ≫ p = g) (E D' : Y.Modules)
    (hE : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} E)
    (e : D' ≅ Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf E) (B : C.Modules)
    [hB : AlgebraicGeometry.SheafOfModules.IsInvertible C.toRingedSpace.presheaf
      (structureSheafRing C.toRingedSpace).property B]
    (P : Y.Modules) (hP : (Scheme.Modules.pushforward i).obj B = P) :
    letI := Scheme.Modules.linearOverBase p
    Module.finrank ℂ (cohomologyOverField ℂ g
      (Scheme.Modules.tensorProductModule _ B ((Scheme.Modules.pullback i).obj D')) 0) =
      Module.finrank ℂ (E ⟶ P) := by
  subst hg hP
  let := Scheme.Modules.linearOverBase p
  let f : (Scheme.Modules.pullback i).obj D' ≅
      Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf ((Scheme.Modules.pullback i).obj E) :=
    (Scheme.Modules.pullback i).mapIso e ≪≫ Stacks.FundamentalGroup.pullbackDualSheafIso i _ hE
  rw [finrank_cohomologyOverField_eq_of_iso ℂ (i ≫ p)
    (((Stacks.SheafOfModules.Tensor.sheafTensor _).obj B).mapIso f)]
  exact (h0TwistLinearEquiv i p E hE B).finrank_eq


variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

/-- **`homTwist` is `dim Hom(E_{C,A}, i_*(A^∨ ⊗ K_C))`**, for Lazarsfeld–Mukai data on an abelian
surface. -/
theorem homTwist_eq_finrank_hom (hdim : topologicalKrullDim X.left = 2)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections) (hs : IsLMData L t D s) :
    letI := Scheme.Modules.linearOverBase X.hom
    homTwist L t D K s = Module.finrank ℂ (lmE _ s ⟶ pushedLineBundle L t (K - D)) := by
  have : Smooth X.hom := smooth_hom X
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hF := isFiniteLocallyFree_lmDual_of_isLMData hdim L t D s hs
  have hc : (lmDual _ s).IsCoherent :=
    @Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFiniteLocallyFree X.left _ _ hF
  have hr : Stacks.AlgebraicGeometry.ReflexiveModules.IsReflexive (lmDual _ s) :=
    (@isReflexive_iff_isFiniteLocallyFree_of_isRegular_of_dim_le_two X.left
      (isRegular_of_smooth_over_field X.hom) hdim.le _ hc).2 hF
  have hE := isFiniteLocallyFree_lmE X hdim s hc
  let e : lmDual _ s ≅ Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf (lmE _ s) :=
    @asIso _ _ _ _ (Stacks.AlgebraicGeometry.ReflexiveModules.toDoubleDual (lmDual _ s)) hr
  have hB := (Stacks.Picard.picardRepresentative _
      (divisorClass (curveOf X L t) (K - D))).property.toAlgebraicGeometry
  exact finrank_h0_tensor_pullback_eq_finrank_hom (curveι L t) X.hom (curveOf X L t) rfl
    (lmE _ s) (lmDual _ s) hE e (lineBundle L t (K - D)) (hB := hB)
    (pushedLineBundle L t (K - D)) rfl

end HomSpace

/-! ### The generic curve -/

section Generic

variable (X : Over (Spec (.of ℂ))) (L : X.left.Modules) (n : ℕ)

/-- **`hom(E_{C,A}, i_*(A^∨ ⊗ K_C)) = 1` for the base-point-free pencils of degree `n = g - 1` on
`C_t`**, in the form `Costruzione.delta_injective` consumes (`homTwist`, the dimension of
`H⁰(C, 𝒪_C(K - D) ⊗ i^* E^∨)`). -/
def HomIsOneAt (t : Γ(L, ⊤)) : Prop :=
  ∀ [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ),
    IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
    h0 (curveOf X L t) D = 2 → divDeg D = n →
    ∀ s, IsLMData L t D s → homTwist L t D K s = 1

/-- At `t`: `C_t` is smooth of genus `n + 1` and carries a base-point-free pencil of degree `n`
whose Petri map is not injective and which extends with its sections along every deformation of
`C_t` inside `|L|`. The body of `Sard.SardConclusionAt` for linear deformations, in the stratum
`(r, d) = (1, n)`. -/
def SardConclusionPencilAt (t : Γ(L, ⊤)) : Prop :=
  IsSmoothCurveOfGenus X L t (n + 1) ∧
    ∃ (_ : IsProper (curveOf X L t)) (_ : Smooth (curveOf X L t)) (_ : IsCurve ℂ (curveOf X L t))
      (_ : IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme)
      (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ),
      IsCanonicalDivisor (curveOf X L t) K ∧ IsBasePointFree (curveOf X L t) D ∧
      h0 (curveOf X L t) D = 2 ∧ divDeg D = n ∧
      ¬ Function.Injective (petriMap (curveOf X L t) D K) ∧
      ∀ v : EmbeddedFirstOrder X L t, Sard.IsLinearDeformation v → ExtendsWithSections v D

/-- **The Sard step over `|L|` in the stratum `(r, d) = (1, n)`, on a Zariski open set** (the
statement; proved on the setting of `mainTheorem` as `sardStepPencil`). If the curves that fail
with a base-point-free pencil of degree `n` are Zariski dense in the open set `Q₀ ≠ 0` of the
coordinates `b`, one of them, in that open set, has a failing pencil that extends with its
sections along every deformation inside `|L|`.

For `Q₀ = 1` this is `Sard.SardLinear` with `(1, n)` in place of the strata `d < n`
(`Sard.sardLinear_of_pieces`); see the module docstring. -/
def SardStepPencil : Prop :=
  ∀ b : Fin n → Γ(L, ⊤), IsCoordBasis X L b → ∀ Q₀ : MvPolynomial (Fin n) ℂ,
    (∀ Q : MvPolynomial (Fin n) ℂ,
      (∀ c, MvPolynomial.eval c Q₀ ≠ 0 → Sard.FailsWith X L n 1 n (comb X L b c) →
        MvPolynomial.eval c Q = 0) → Q = 0) →
    ∃ c, MvPolynomial.eval c Q₀ ≠ 0 ∧ SardConclusionPencilAt X L n (comb X L b c)

variable {X L n}

open Limits

/-- A first-order lifting property of `ι ≫ q` at `w` is one of `q` at `w ≫ ι`. -/
theorem liftsAt_comp {W' W Y : Scheme.{0}} (ι : W' ⟶ W) (q : W ⟶ Y) (w : Spec (.of ℂ) ⟶ W')
    (h : Sard.LiftsAt (ι ≫ q) w) : Sard.LiftsAt q (w ≫ ι) := by
  intro ξ hξ
  obtain ⟨ξ', h1, h2⟩ := h ξ (by rw [hξ, Category.assoc])
  exact ⟨ξ' ≫ ι, by rw [← Category.assoc, h1], by rw [Category.assoc, h2]⟩

/-- **Abstract Sard on a basic open set of the base**: if the `ℂ`-points of `W` over the open set
`Q₀ ≠ 0` of `𝔸^m` have dense image, one of them, over that open set, lifts every first-order
deformation of the base (`Sard.SardLift` on the base change of `W` to `Spec ℂ[x]_{Q₀}`). -/
theorem sardLift_localized (hS : Sard.SardLift) {m : ℕ} (W : Scheme.{0}) (s : W ⟶ Spec (.of ℂ))
    [LocallyOfFiniteType s] [QuasiCompact s] (p : W ⟶ Sard.affSp m) (hp : p ≫ Sard.affStr m = s)
    (Q₀ : MvPolynomial (Fin m) ℂ)
    (hd : ∀ Q : MvPolynomial (Fin m) ℂ,
      (∀ c, MvPolynomial.eval c Q₀ ≠ 0 →
        (∃ w : Spec (.of ℂ) ⟶ W, w ≫ s = 𝟙 _ ∧ w ≫ p = Sard.evalPt c) →
        MvPolynomial.eval c Q = 0) → Q = 0) :
    ∃ (c : Fin m → ℂ) (w : Spec (.of ℂ) ⟶ W), MvPolynomial.eval c Q₀ ≠ 0 ∧ w ≫ s = 𝟙 _ ∧
      w ≫ p = Sard.evalPt c ∧ Sard.LiftsAt p w := by
  let j : Spec (.of (Localization.Away Q₀)) ⟶ Sard.affSp m :=
    Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin m) ℂ) (Localization.Away Q₀)))
  have hj : IsOpenImmersion j := inferInstance
  have hι : IsOpenImmersion (pullback.fst p j) := inferInstance
  have : QuasiCompact (pullback.fst p j) := inferInstance
  have hdense : Sard.PointsDense (pullback.fst p j ≫ s) (pullback.fst p j ≫ p) := by
    intro Q hQ
    refine hd Q fun c hc ⟨w, hws, hwp⟩ => hQ c ?_
    let ψ : Localization.Away Q₀ →+* ℂ :=
      IsLocalization.Away.lift Q₀ (g := MvPolynomial.eval c) (isUnit_iff_ne_zero.2 hc)
    have hv : Spec.map (CommRingCat.ofHom ψ) ≫ j = Sard.evalPt c := by
      rw [← Spec.map_comp]
      congr 1
      ext1
      exact IsLocalization.Away.lift_comp Q₀ (isUnit_iff_ne_zero.2 hc)
    refine ⟨pullback.lift w (Spec.map (CommRingCat.ofHom ψ)) (by rw [hwp, hv]), ?_, ?_⟩
    · rw [pullback.lift_fst_assoc, hws]
    · rw [pullback.lift_fst_assoc, hwp]
  obtain ⟨c, w, hws, hwp, hl⟩ := hS m (pullback p j) (pullback.fst p j ≫ s)
    (pullback.fst p j ≫ p) (by rw [Category.assoc, hp]) hdense
  refine ⟨c, w ≫ pullback.fst p j, ?_, by rw [Category.assoc, hws], by rw [Category.assoc, hwp],
    liftsAt_comp _ p w hl⟩
  let φ := Spec.preimage (w ≫ pullback.snd p j)
  have hφ : Spec.map φ = w ≫ pullback.snd p j := Spec.map_preimage _
  have h : CommRingCat.ofHom (algebraMap (MvPolynomial (Fin m) ℂ) (Localization.Away Q₀)) ≫ φ =
      CommRingCat.ofHom (MvPolynomial.eval c) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hφ, Category.assoc, ← pullback.condition]
    exact hwp
  have hu := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away Q₀) Q₀).map φ.hom
  have h2 : φ.hom (algebraMap (MvPolynomial (Fin m) ℂ) (Localization.Away Q₀) Q₀) =
      MvPolynomial.eval c Q₀ := congrArg (fun f => f.hom Q₀) h
  rw [h2] at hu
  exact hu.ne_zero

/-- **The Sard step in the stratum `(1, n)` from the Brill–Noether pieces with tangents**, given
that linear deformations are directions and abstract Sard: `Sard.sardLinear_of_pieces` for the one
stratum `(1, n)`, over the open set `Q₀ ≠ 0`. -/
theorem sardStepPencil_of [hi : IsIntegral X.left] [hp : IsProper X.hom]
    (hA : Sard.LinearIsDirection X L n) (hP : Sard.ExistsPiecesWithTangents X L n)
    (hS : Sard.SardLift) : SardStepPencil X L n := by
  intro b hb Q₀ hd
  obtain ⟨F⟩ := hP b hb 1 n le_rfl
  have := F.ft
  have := F.qc
  obtain ⟨c, w, hc, hws, hwp, hl⟩ := sardLift_localized hS F.W F.s F.p F.hover Q₀ fun Q hQ =>
    hd Q fun c hc hf => hQ c hc (F.cover c hf)
  obtain ⟨hs, i1, i2, i3, i4, D, K, hK, hD, -, ⟨hdeg, hh⟩, hni, hext⟩ := F.realize c w hws hwp
  refine ⟨c, hc, hs, i1, i2, i3, i4, D, K, hK, hD, hh, hdeg, hni, fun v hv => ?_⟩
  obtain ⟨u, hu⟩ := hA hi hp b hb c hs v hv
  obtain ⟨ξ', h1, h2⟩ := hl (Sard.dualPt c u) (by rw [Sard.dualClosedPoint_dualPt, hwp])
  exact hext u ⟨ξ', h1, h2⟩ v hu

variable [GrpObj X] [IsAbelianVariety ℂ X] [Stacks.Ample.IsInvertibleModule X.left L]

/-- **The Brill–Noether pieces with their tangent data, in every stratum `(r, d)`, on every
setting** (the chain from `openBNStratumPoincare`, which has no bound on `d`). -/
theorem openExistsPiecesWithTangents : OpenExistsPiecesWithTangents :=
  openExistsPiecesWithTangents_of (Sard.h0EpsUpperBound_of Sard.epsSequence)
    (openPiecesWithTangentBounds_of openUniversalCurveBaseChange
      (openPiecesUniversal_of (Sard.grauertDualNumbers_of_twoTerm h0TwoTermComplex)
        (openBNStratumFamily_of openBNStratumPoincare)))

/-- **The Sard step over `|L|` in the stratum `(r, d) = (1, n)`, on a Zariski open set, proved**
on the setting of `mainTheorem`. -/
theorem sardStepPencil (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) :
    SardStepPencil X L n := by
  have : IsProper X.hom := inferInstance
  have : IsIntegral X.left := inferInstance
  exact sardStepPencil_of
    (Sard.linearIsDirection_of Sard.zeroSchemeClosedFibre Sard.sameZeroSchemeUnit)
    (openExistsPiecesWithTangents X hdim L hamp n hn hh0 hNS)
    (Sard.sardLift_of Sard.existsSmoothPiece Sard.liftAtSmoothPoint)

/-- **Petri for pencils in every degree on the generic curve of `|L|`, from `hom(E, Q) = 1` on
the generic curve.** If on the generic curve of `|L|` every base-point-free pencil `A` of degree
`n = g - 1` has `hom(E_{C,A}, i_*(A^∨ ⊗ K_C)) = 1` (`HomIsOneAt`), then on the generic curve,
which is smooth, the Petri map of every pencil is injective. The Sard step in the stratum
`(1, n)` is `sardStepPencil`. For `d ≠ g - 1` this is `mainTheorem`. -/
theorem petri_of_homIsOne_generic (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (H : Generically X L n (fun t => IsSmoothCurveOfGenus X L t (n + 1) → HomIsOneAt X L n t)) :
    Generically X L n (fun t =>
      IsSmoothCurveOfGenus X L t (n + 1) ∧ ∀ d : ℕ, PetriCondition' (curveOf X L t) 1 d) := by
  have : IsProper X.hom := inferInstance
  obtain ⟨b, Q₀, h1, h2, hQ₀, hG⟩ :=
    Generically.and (mainTheorem X hdim L hamp n hn hh0 hNS).2 H
  have hb : IsCoordBasis X L b := ⟨h1, h2⟩
  have hG' : ∀ c : Fin n → ℂ, MvPolynomial.eval c Q₀ ≠ 0 →
      (IsSmoothCurveOfGenus X L (comb X L b c) (n + 1) ∧
        ∀ r d : ℕ, 1 ≤ r → d ≠ n → PetriCondition' (curveOf X L (comb X L b c)) r d) ∧
      (IsSmoothCurveOfGenus X L (comb X L b c) (n + 1) → HomIsOneAt X L n (comb X L b c)) := hG
  by_cases hd : ∀ Q : MvPolynomial (Fin n) ℂ,
      (∀ c, MvPolynomial.eval c Q₀ ≠ 0 → Sard.FailsWith X L n 1 n (comb X L b c) →
        MvPolynomial.eval c Q = 0) → Q = 0
  · exfalso
    obtain ⟨c, hc, hsm, i1, i2, i3, i4, D, K, hK, hD, h2D, hdeg, hni, hall⟩ :=
      sardStepPencil hdim hamp hn hh0 hNS b hb Q₀ hd
    obtain ⟨-, hH⟩ := hG' c hc
    obtain ⟨_, s, hs⟩ := lmGeneration X L (comb X L b c) D hD
    have hom : homTwist L (comb X L b c) D K s = 1 := hH hsm D K hK hD h2D hdeg s hs
    obtain ⟨v, hV, hv⟩ := exists_not_extendsWithSections hdim hamp n hn hh0 hNS (comb X L b c)
      D K hK hD (by omega) s hs hom hni
    rcases hV with hV | hV
    · exact hv (hall v hV)
    · exact hv (Sard.trivialExtends_of (Sard.lineBundleH0 X L) Sard.trivialH0 _ v hV D)
  · push Not at hd
    obtain ⟨Q, hQv, hQ⟩ := hd
    refine ⟨b, Q₀ * Q, h1, h2, mul_ne_zero hQ₀ hQ, fun c hc => ?_⟩
    rw [map_mul] at hc
    obtain ⟨⟨hsm, hpet⟩, -⟩ := hG' c (left_ne_zero_of_mul hc)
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

end Generic

end PencilChiZero
end AbelianPetri
