/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Lemma110


/-!
# The family side of Corollario 1.9 (Proposizione 1.8 [Pareschi] + Sard)

The route avoids building the relative `W^r_d` as a scheme in the *interfaces*: the two halves
meet in one intrinsic notion, an **embedded first-order deformation** `v` of `C_t ⊂ X` (a closed
subscheme of `X[ε] = X ×_ℂ Spec ℂ[ε]`, flat over `ℂ[ε]`, with closed fibre `C_t`) along which
`A = 𝒪_C(D)` **extends with all its sections** (`h⁰(Z, A_ε) = 2 h⁰(C, A)` over `ℂ`, i.e.
`H⁰(A_ε)` is free of rank `h⁰(A)` over `ℂ[ε]`). These are exactly the tangent vectors of the
Hilbert scheme at `[C]` (`H⁰(N_C) = H⁰(K_C)`, dimension `g`) and of `W^r_d(U_C)` at `(C, A)`.

* `SardStep` (families: relative `W^r_d`, generic smoothness, translations): if the Petri
  failure locus is Zariski dense in `H⁰(X, L)`, some failing `(C_t, A)` has *every* embedded
  first-order deformation extending.
* `Pareschi18` (one curve: Prop. 1.8 + Serre duality): for the thesis's Costruzione, every
  `w ∈ ker μ₀` with `δ w ≠ 0` gives an embedded first-order deformation along which `A` does
  not extend.
* `Lemma110` (`infalg`, proved): `hom = 1 ⇒ δ` injective.

Translations are essential: the deformations inside `|L|` (`t + ε t'`) only reach the
codimension-2 subspace `H⁰(L)/⟨t⟩ ⊂ H⁰(K_C)`; the remaining two directions deform `L` in
`Pic⁰(X)` (equivalently translate `C`). `EmbeddedFirstOrder` quantifies over all closed
subschemes of `X[ε]`, so it contains them. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits


namespace AbelianPetri

namespace InfBN

open Stacks.Zeta

variable (X : Over (Spec (.of ℂ))) (L : X.left.Modules)

/-- The section `∑ cᵢ bᵢ` (same as `infbertini`'s `comb`). -/
noncomputable def comb {n : ℕ} (b : Fin n → Γ(L, ⊤)) (c : Fin n → ℂ) : Γ(L, ⊤) :=
  ∑ i, scalars X (c i) • b i

/-- `b` is a coordinate basis of `H⁰(X, L)` (the first two clauses of `Generically`). -/
def IsCoordBasis {n : ℕ} (b : Fin n → Γ(L, ⊤)) : Prop :=
  (∀ t : Γ(L, ⊤), ∃ c : Fin n → ℂ, t = comb X L b c) ∧ (∀ c : Fin n → ℂ, comb X L b c = 0 → c = 0)

/-- The base-case conclusion on one curve `C_t` (the body of `GenericPetriBasePointFree`). -/
def BaseCaseAt (n : ℕ) (t : Γ(L, ⊤)) : Prop :=
  ∀ [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ),
    IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
    2 ≤ h0 (curveOf X L t) D → divDeg D < n → Function.Injective (petriMap (curveOf X L t) D K)

/-- `C_t` is smooth of genus `n + 1` and the base case fails on it. -/
def FailsAt (n : ℕ) (t : Γ(L, ⊤)) : Prop :=
  IsSmoothCurveOfGenus X L t (n + 1) ∧ ¬ BaseCaseAt X L n t

/-- The failure locus is Zariski dense in the coordinates `b`: no nonzero polynomial vanishes
on it. -/
def FailureDense (n : ℕ) (b : Fin n → Γ(L, ⊤)) : Prop :=
  ∀ Q : MvPolynomial (Fin n) ℂ,
    (∀ c, FailsAt X L n (comb X L b c) → MvPolynomial.eval c Q = 0) → Q = 0

/-! ### First-order deformations -/

/-- `Spec ℂ[ε] → Spec ℂ`. -/
noncomputable abbrev dualStructure : Spec (.of (DualNumber ℂ)) ⟶ Spec (.of ℂ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ (DualNumber ℂ)))

/-- The closed point `Spec ℂ → Spec ℂ[ε]` (`ε ↦ 0`). -/
noncomputable abbrev dualClosedPoint : Spec (.of ℂ) ⟶ Spec (.of (DualNumber ℂ)) :=
  Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)

/-- **An embedded first-order deformation of `C_t ⊂ X`**: a closed subscheme `Z ⊂ X[ε]`, flat
over `ℂ[ε]`, whose closed fibre is `C_t`, compatibly with `C_t ⊂ X`. A tangent vector of the
Hilbert scheme of `X` at `[C_t]`. -/
structure EmbeddedFirstOrder (t : Γ(L, ⊤)) where
  Z : Scheme.{0}
  ι : Z ⟶ pullback X.hom dualStructure
  isClosedImmersion : IsClosedImmersion ι
  flat : Flat (ι ≫ pullback.snd X.hom dualStructure)
  j : (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme ⟶ Z
  isPullback : IsPullback j (curveOf X L t) (ι ≫ pullback.snd X.hom dualStructure) dualClosedPoint
  compat : j ≫ ι ≫ pullback.fst X.hom dualStructure =
    (Stacks.RegularSectionSequence.zeroScheme X.left L t).subschemeι

variable {X L} in
/-- **`𝒪_C(D)` extends along `v` with all its sections**: an invertible `A_ε` on `Z` restricting
to `𝒪_C(D)` with `h⁰(Z, A_ε) = 2 h⁰(C, D)` (from `0 → A → A_ε → A → 0`, `h⁰(A_ε) ≤ 2 h⁰(A)`
with equality iff every section of `A` lifts). A tangent vector of `W^r_d(U_C)` over `v`. -/
def ExtendsWithSections {t : Γ(L, ⊤)}
    [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (v : EmbeddedFirstOrder X L t)
    (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ) :
    Prop :=
  ∃ Aε : v.Z.Modules, Stacks.Ample.IsInvertibleModule v.Z Aε ∧
    Nonempty ((Scheme.Modules.pullback v.j).obj Aε ≅ lineBundle L t D) ∧
    Module.finrank ℂ (cohomologyOverField ℂ (v.ι ≫ pullback.fst X.hom dualStructure ≫ X.hom)
      Aε 0) = 2 * h0 (curveOf X L t) D

/-! ### The named statements of the family side -/

/-- **Generic smoothness of `C ∈ |L|`** (`infbertini`): generic `C_t` is smooth of genus
`n + 1`. -/
def SmoothGenerically (n : ℕ) : Prop :=
  Generically X L n (fun t => IsSmoothCurveOfGenus X L t (n + 1))

/-- **Sard step** (Corollario 1.9, the family half). If the Petri failure locus is Zariski
dense in `H⁰(X, L)`, there is a failing `(C_t, A = 𝒪(D))` at which every embedded
first-order deformation of `C_t` extends with `A` and its sections (the differential of
`π : W^r_d(U) → U` is onto at a smooth point of a dominating component of the failure locus,
and `U` is open in the Hilbert scheme, smooth of dimension `g = h⁰(N_C)`). -/
def SardStep (n : ℕ) : Prop :=
  ∀ b : Fin n → Γ(L, ⊤), IsCoordBasis X L b → FailureDense X L n b →
  ∃ t : Γ(L, ⊤), IsSmoothCurveOfGenus X L t (n + 1) ∧
    ∃ (_ : IsProper (curveOf X L t)) (_ : Smooth (curveOf X L t)) (_ : IsCurve ℂ (curveOf X L t))
      (_ : IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme)
      (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ),
      IsCanonicalDivisor (curveOf X L t) K ∧ IsBasePointFree (curveOf X L t) D ∧
      2 ≤ h0 (curveOf X L t) D ∧ divDeg D < n ∧
      ¬ Function.Injective (petriMap (curveOf X L t) D K) ∧
      ∀ v : EmbeddedFirstOrder X L t, ExtendsWithSections v D

/-- **Proposizione 1.8 [Pareschi]** with Serre duality, on one curve: for the thesis's
Costruzione `c` and its connecting map `d`, an element `w ∈ ker μ₀` with `δ(C, A) w ≠ 0` gives an
embedded first-order deformation along which `A` does not extend with its sections
(`im dπ ⊆ ann(im δ)`, and `H⁰(N_C) = H⁰(K_C) = H¹(𝒪_C)^∨` separates `δ w ≠ 0`).
Existential in `(c, d)`: `Costruzione` does not pin its maps, the statement is for the thesis's
one. -/
def Pareschi18 (n : ℕ) : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ),
    IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
    2 ≤ h0 (curveOf X L t) D → divDeg D < n →
    ∀ s, IsLMData L t D s →
    ∃ (c : Costruzione L t D K s) (d : cohomologyOverField ℂ (curveOf X L t) c.S.X₃ 0 ⟶
        cohomologyOverField ℂ (curveOf X L t) c.S.X₁ 1),
      Function.Exact (cohomologyOverFieldMap ℂ (curveOf X L t) c.S.g 0) d ∧
      ∀ w, c.delta d w ≠ 0 → ∃ v : EmbeddedFirstOrder X L t, ¬ ExtendsWithSections v D

/-- `Pareschi18` split into its two mathematical ingredients, through a pairing
`ν v ∈ H¹(C, 𝒪_C)^∨` (the normal section of `v` in `H⁰(N_C) = H⁰(K_C)`, then Serre duality):
**(1.8 proper)** `A` extends along `v` ⇒ `ν v` kills `im δ`; **(Hilbert tangent + duality)**
the `ν v` separate the points of `H¹(C, 𝒪_C)`. -/
def Pareschi18Split (n : ℕ) : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ),
    IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
    2 ≤ h0 (curveOf X L t) D → divDeg D < n →
    ∀ s, IsLMData L t D s →
    ∃ (c : Costruzione L t D K s) (d : cohomologyOverField ℂ (curveOf X L t) c.S.X₃ 0 ⟶
        cohomologyOverField ℂ (curveOf X L t) c.S.X₁ 1)
      (ν : EmbeddedFirstOrder X L t →
        Module.Dual ℂ (cohomologyOverField ℂ (curveOf X L t) (structureModule _) 1)),
      Function.Exact (cohomologyOverFieldMap ℂ (curveOf X L t) c.S.g 0) d ∧
      (∀ v, ExtendsWithSections v D → ∀ w, ν v (c.delta d w) = 0) ∧
      (∀ η, η ≠ 0 → ∃ v, ν v η ≠ 0)

end InfBN
end AbelianPetri

/-! ## Proved composition (no sorry) -/

namespace AbelianPetri
namespace InfBN

open Stacks.Zeta

variable {X : Over (Spec (.of ℂ))} {L : X.left.Modules} {n : ℕ}

/-- A non-injective linear map has a nonzero kernel element (no `AddCommGroup` needed). -/
theorem exists_ker_ne_zero {R M N : Type*} [Ring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] {f : M →ₗ[R] N} (h : ¬ Function.Injective f) :
    ∃ w : LinearMap.ker f, w ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  intro x y hxy
  have hk : x + (-1 : R) • y ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker, map_add, map_smul, hxy, ← one_smul R (f y), smul_smul, ← add_smul]
    simp
  have h0 : x + (-1 : R) • y = 0 := congrArg Subtype.val (hc ⟨_, hk⟩)
  have hy : (-1 : R) • y + y = 0 := by
    conv_lhs => rhs; rw [← one_smul R y]
    rw [← add_smul]; simp
  calc x = x + ((-1 : R) • y + y) := by rw [hy, add_zero]
    _ = (x + (-1 : R) • y) + y := (add_assoc _ _ _).symm
    _ = y := by rw [h0, zero_add]

/-- The two ingredients of Proposizione 1.8 give the form Corollario 1.9 consumes. -/
theorem pareschi18_of_split (h : Pareschi18Split X L n) : Pareschi18 X L n := by
  intro t _ _ _ _ D K hK hD h2 hdeg s hs
  obtain ⟨c, d, ν, hex, h18, hsep⟩ := h t D K hK hD h2 hdeg s hs
  refine ⟨c, d, hex, fun w hw => ?_⟩
  obtain ⟨v, hv⟩ := hsep _ hw
  exact ⟨v, fun hext => hv (h18 v hext w)⟩

set_option maxHeartbeats 1000000 in
-- the elaboration of this proof is long
set_option synthInstance.maxHeartbeats 400000 in
/-- **Corollario 1.9** from generic smoothness, the Sard step and Proposizione 1.8: if the
failure locus were dense, Sard gives a failing `(C, A)` where every first-order deformation
extends; `δ` injective (hypothesis) and `ker μ₀ ≠ 0` give a nonzero `δ w`, and 1.8 a deformation
that does not extend. So a nonzero polynomial vanishes on the failure locus. -/
theorem corollary19_of [IsIntegral X.left] [IsProper X.hom]
    (hsm : SmoothGenerically X L n) (hsard : SardStep X L n) (hp : Pareschi18 X L n) :
    Corollary19 X L n := by
  intro hδ
  obtain ⟨b, Q₀, h1, h2, hQ₀, hsmQ⟩ := hsm
  have hb : IsCoordBasis X L b := ⟨h1, h2⟩
  by_cases hd : FailureDense X L n b
  · exfalso
    obtain ⟨t, _, _, _, _, _, D, K, hK, hD, h2D, hdeg, hni, hall⟩ := hsard b hb hd
    obtain ⟨_, s, hs⟩ := lmGeneration X L t D hD
    obtain ⟨c, d, hex, hw⟩ := hp t D K hK hD h2D hdeg s hs
    have hinj := hδ t D K hK hD h2D hdeg s hs c d hex
    let := Stacks.Zeta.ffAlg (curveOf X L t)
    obtain ⟨w, hw0⟩ := exists_ker_ne_zero hni
    have hδw : c.delta d w ≠ 0 := fun h => hw0 (hinj (h.trans (c.delta d).map_zero.symm))
    obtain ⟨v, hv⟩ := hw w hδw
    exact hv (hall v)
  · unfold FailureDense at hd
    push Not at hd
    obtain ⟨Q, hQv, hQ⟩ := hd
    refine ⟨b, Q₀ * Q, h1, h2, mul_ne_zero hQ₀ hQ, fun c hc => ?_⟩
    rw [map_mul] at hc
    have hs := hsmQ c (left_ne_zero_of_mul hc)
    refine ⟨hs, ?_⟩
    by_contra hbc
    exact right_ne_zero_of_mul hc (hQv c ⟨hs, hbc⟩)

/-- **`InfinitesimalCriterion`** from the family side and `infalg`'s Lemma 1.10. -/
theorem infinitesimalCriterion_of [IsIntegral X.left] [IsProper X.hom]
    (hsm : SmoothGenerically X L n) (hsard : SardStep X L n) (hp : Pareschi18 X L n) :
    InfinitesimalCriterion X L n :=
  infinitesimalCriterion_of_corollary19 (corollary19_of hsm hsard hp)

end InfBN
end AbelianPetri

namespace AbelianPetri

/-- The named statements left, chapter 1 split into generic smoothness, the Sard step and
Proposizione 1.8. -/
def SurfaceBackground51 (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ) : Prop :=
  Bogo.ChiEndFormula X L ∧ CanSeq.CokernelOnCurve X L ∧ InfBN.SmoothGenerically X L n ∧
    InfBN.SardStep X L n ∧ InfBN.Pareschi18 X L n

/-- **The thesis's theorem from 5 named statements**, chapter 1 reduced to its three
ingredients. -/
theorem mainTheorem_of_51
    (hX : ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
      topologicalKrullDim X.left = 2 →
      ∀ (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L],
      Scheme.Modules.IsAmple X.left L →
      ∀ n : ℕ, 2 ≤ n → Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n →
      (∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) →
      SurfaceBackground51 X L n) :
    MainTheorem :=
  mainTheorem_of_50 fun X _ _ hdim L _ hamp n hn hh0 hNS => by
    obtain ⟨hC, hq, hsm, hsard, hp⟩ := hX X hdim L hamp n hn hh0 hNS
    exact ⟨hC, hq, InfBN.infinitesimalCriterion_of hsm hsard hp⟩

end AbelianPetri
