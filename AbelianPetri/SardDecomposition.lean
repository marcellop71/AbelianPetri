/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.CharZeroBertini

/-!
# The Sard step (Corollario 1.9, family half), decomposed

* `SardStepFor V`: `SardStep` restricted to a class `V` of embedded first-order deformations.
  `SardStep` is `SardStepFor ⊤` (`sardStepFor_of_sardStep`).
* The class used: `IsLinearDeformation` (`Z = V(s)` for a section `s` of `L` pulled back to
  `X[ε]`, i.e. `t + ε u`, deformations inside `|L|`) or `IsTrivialDeformation` (`Z ≅ C × Spec ℂ[ε]`
  over `ℂ[ε]`; translations by tangent vectors of `X` are of this kind).
* `corollary19_of_normalSpan`: `SardStepFor (linear ∨ trivial)` meets `Pareschi18Normal`'s
  `deform` provided the normal sections `u` with `deform u` linear or trivial span `H⁰(N_C)`
  (`Pareschi18NormalSpan`). No linearity of the extension condition in `u` is needed: `ν` is
  linear.
* `sardStepFor_sup`: trivial deformations always extend (`TrivialExtends`), so only the linear
  part (`SardLinear`) needs the family argument.
* `sardLinear_of_family`: `SardLinear` from a finite-type Brill–Noether family over `𝔸ⁿ`
  (`BNFamily`, the geometric input) and an abstract generic-smoothness lifting `SardLift`;
  `sardLift_of`: `SardLift` from `ExistsSmoothPiece` (generic smoothness, char 0) and
  `LiftAtSmoothPoint` (infinitesimal lifting at a smooth point).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AbelianPetri
namespace Sard

open Stacks.Zeta InfBN

/-! ### Two explicit classes of first-order deformations -/

section Classes

variable {X : Over (Spec (.of ℂ))} {L : X.left.Modules} {t : Γ(L, ⊤)}

/-- `L` pulled back to `X[ε] = X ×_ℂ Spec ℂ[ε]`. -/
noncomputable abbrev epsBundle (X : Over (Spec (.of ℂ))) (L : X.left.Modules) :
    (pullback X.hom dualStructure).Modules :=
  (Scheme.Modules.pullback (pullback.fst X.hom dualStructure)).obj L

/-- **Deformation inside `|L|`**: `Z` is the zero scheme in `X[ε]` of a section of `L[ε]`
(necessarily `λ t + ε u`, `λ ≠ 0`, since `H⁰(X[ε], L[ε]) = H⁰(L) ⊗ ℂ[ε]`), compatibly with
`Z ⊂ X[ε]`. -/
def IsLinearDeformation (v : EmbeddedFirstOrder X L t) : Prop :=
  ∃ (s : Γ(epsBundle X L, ⊤))
    (e : v.Z ≅ (Stacks.RegularSectionSequence.zeroScheme (pullback X.hom dualStructure)
      (epsBundle X L) s).subscheme),
    e.hom ≫ (Stacks.RegularSectionSequence.zeroScheme (pullback X.hom dualStructure)
      (epsBundle X L) s).subschemeι = v.ι

/-- **Abstractly trivial deformation**: `Z ≅ C_t × Spec ℂ[ε]` over `ℂ[ε]`, restricting to the
identity of `C_t` on the closed fibre. Translations of `C_t` by tangent vectors of `X` are such. -/
def IsTrivialDeformation (v : EmbeddedFirstOrder X L t) : Prop :=
  ∃ e : v.Z ≅ pullback (curveOf X L t) dualStructure,
    e.hom ≫ pullback.snd _ _ = v.ι ≫ pullback.snd X.hom dualStructure ∧
    v.j ≫ e.hom ≫ pullback.fst _ _ = 𝟙 _

end Classes

variable (X : Over (Spec (.of ℂ))) (L : X.left.Modules)

/-- A class of first-order deformations of each `C_t`. -/
abbrev DeformationClass := ∀ t : Γ(L, ⊤), EmbeddedFirstOrder X L t → Prop

/-- Linear or trivial. -/
def linOrTriv : DeformationClass X L := fun _ v => IsLinearDeformation v ∨ IsTrivialDeformation v

/-! ### The Sard conclusion for a class of deformations -/

/-- At `t`: `C_t` smooth of genus `n+1`, a failing `(D, K)`, and `𝒪(D)` extends with its sections
along every deformation of class `V`. -/
def SardConclusionAt (n : ℕ) (V : DeformationClass X L) (t : Γ(L, ⊤)) : Prop :=
  IsSmoothCurveOfGenus X L t (n + 1) ∧
    ∃ (_ : IsProper (curveOf X L t)) (_ : Smooth (curveOf X L t)) (_ : IsCurve ℂ (curveOf X L t))
      (_ : IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme)
      (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ),
      IsCanonicalDivisor (curveOf X L t) K ∧ IsBasePointFree (curveOf X L t) D ∧
      2 ≤ h0 (curveOf X L t) D ∧ divDeg D < n ∧
      ¬ Function.Injective (petriMap (curveOf X L t) D K) ∧
      ∀ v : EmbeddedFirstOrder X L t, V t v → ExtendsWithSections v D

/-- **`SardStep` for the class `V`.** -/
def SardStepFor (n : ℕ) (V : DeformationClass X L) : Prop :=
  ∀ b : Fin n → Γ(L, ⊤), IsCoordBasis X L b → FailureDense X L n b →
    ∃ t, SardConclusionAt X L n V t

/-- The linear part: Sard over `|L|` alone (no Hilbert scheme, no translations). -/
abbrev SardLinear (n : ℕ) : Prop := SardStepFor X L n (fun _ v => IsLinearDeformation v)

/-- **Trivial deformations extend**: `A_ε = pr^* A` on `C × Spec ℂ[ε]`, and
`H⁰(C × Spec ℂ[ε], pr^* A) = H⁰(A) ⊗ ℂ[ε]` (flat base change). -/
def TrivialExtends : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (v : EmbeddedFirstOrder X L t), IsTrivialDeformation v →
    ∀ D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ,
      ExtendsWithSections v D

/-- `Pareschi18` restricted to deformations of class `V`. -/
def Pareschi18For (n : ℕ) (V : DeformationClass X L) : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ),
    IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
    2 ≤ h0 (curveOf X L t) D → divDeg D < n →
    ∀ s, IsLMData L t D s →
    ∃ (c : Costruzione L t D K s) (d : cohomologyOverField ℂ (curveOf X L t) c.S.X₃ 0 ⟶
        cohomologyOverField ℂ (curveOf X L t) c.S.X₁ 1),
      Function.Exact (cohomologyOverFieldMap ℂ (curveOf X L t) c.S.g 0) d ∧
      ∀ w, c.delta d w ≠ 0 → ∃ v : EmbeddedFirstOrder X L t, V t v ∧ ¬ ExtendsWithSections v D

/-- `deform`'s normal sections with a linear or trivial deformation span `H⁰(C, N_C)`. -/
def DeformSpans (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)]
    [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (deform : cohomologyOverField ℂ (curveOf X L t) (normalBundle L t) 0 →
      EmbeddedFirstOrder X L t) : Prop :=
  Submodule.span ℂ {u | linOrTriv X L t (deform u)} = ⊤

/-- **Proposizione 1.8 on normal sections, on a spanning set of deformations.** The clause is
asked only where `deform u` is linear or trivial: `deform` need only be honest there (elsewhere
any value would do, and a trivial one always extends). Prop. 1.8 says it for every deformation
along which `A` extends, so in particular for these. Spanning: `deform (i^* s) = V(t + ε s)` is
linear for `s ∈ H⁰(L)`, the normal sections of translations are trivial, and together they span
`H⁰(N_C)` since `H⁰(L) → H⁰(N_C)` has cokernel `H¹(𝒪_X)` and `T_0 X → H¹(𝒪_X)` is `dφ_L`, an
isomorphism. -/
def Pareschi18NormalSpan (n : ℕ) : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ),
    IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
    2 ≤ h0 (curveOf X L t) D → divDeg D < n →
    ∀ s, IsLMData L t D s →
    ∃ (c : Costruzione L t D K s) (d : cohomologyOverField ℂ (curveOf X L t) c.S.X₃ 0 ⟶
        cohomologyOverField ℂ (curveOf X L t) c.S.X₁ 1)
      (α : normalBundle L t ≅ omegaC L t)
      (deform : cohomologyOverField ℂ (curveOf X L t) (normalBundle L t) 0 →
        EmbeddedFirstOrder X L t),
      Function.Exact (cohomologyOverFieldMap ℂ (curveOf X L t) c.S.g 0) d ∧
      (∀ u, linOrTriv X L t (deform u) → ExtendsWithSections (deform u) D →
        ∀ w, nu L t α u (c.delta d w) = 0) ∧
      DeformSpans X L t deform

/-! ### Compositions -/

variable {X L} {n : ℕ}

theorem sardStepFor_of_sardStep (V : DeformationClass X L) (h : SardStep X L n) :
    SardStepFor X L n V := by
  intro b hb hd
  obtain ⟨t, hs, i1, i2, i3, i4, D, K, hK, hD, h2, hdeg, hni, hall⟩ := h b hb hd
  exact ⟨t, hs, i1, i2, i3, i4, D, K, hK, hD, h2, hdeg, hni, fun v _ => hall v⟩

theorem sardStepFor_mono {V V' : DeformationClass X L} (hVV : ∀ t v, V t v → V' t v)
    (h : SardStepFor X L n V') : SardStepFor X L n V := by
  intro b hb hd
  obtain ⟨t, hs, i1, i2, i3, i4, D, K, hK, hD, h2, hdeg, hni, hall⟩ := h b hb hd
  exact ⟨t, hs, i1, i2, i3, i4, D, K, hK, hD, h2, hdeg, hni, fun v hv => hall v (hVV t v hv)⟩

theorem pareschi18_of_for (V : DeformationClass X L) (h : Pareschi18For X L n V) :
    Pareschi18 X L n := by
  intro t _ _ _ _ D K hK hD h2 hdeg s hs
  obtain ⟨c, d, hex, hw⟩ := h t D K hK hD h2 hdeg s hs
  exact ⟨c, d, hex, fun w hw0 => (hw w hw0).imp fun _ h => h.2⟩

/-- **Linear + trivial from linear**: trivial deformations extend for free. -/
theorem sardStepFor_sup (hlin : SardLinear X L n) (htriv : TrivialExtends X L) :
    SardStepFor X L n (linOrTriv X L) := by
  intro b hb hd
  obtain ⟨t, hs, i1, i2, i3, i4, D, K, hK, hD, h2, hdeg, hni, hall⟩ := hlin b hb hd
  refine ⟨t, hs, i1, i2, i3, i4, D, K, hK, hD, h2, hdeg, hni, fun v hv => ?_⟩
  rcases hv with hv | hv
  · exact hall v hv
  · exact htriv t v hv D

set_option maxHeartbeats 1000000 in
-- the elaboration of this proof is long
set_option synthInstance.maxHeartbeats 400000 in
/-- **Corollario 1.9 for a class `V`** (same proof as `corollary19_of`). -/
theorem corollary19_of_for [IsIntegral X.left] [IsProper X.hom] (V : DeformationClass X L)
    (hsm : SmoothGenerically X L n) (hsard : SardStepFor X L n V) (hp : Pareschi18For X L n V) :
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
    obtain ⟨v, hV, hv⟩ := hw w hδw
    exact hv (hall v hV)
  · unfold FailureDense at hd
    push Not at hd
    obtain ⟨Q, hQv, hQ⟩ := hd
    refine ⟨b, Q₀ * Q, h1, h2, mul_ne_zero hQ₀ hQ, fun c hc => ?_⟩
    rw [map_mul] at hc
    have hs := hsmQ c (left_ne_zero_of_mul hc)
    refine ⟨hs, ?_⟩
    by_contra hbc
    exact right_ne_zero_of_mul hc (hQv c ⟨hs, hbc⟩)

/-- A linear functional vanishing on a spanning set vanishes. -/
theorem eq_zero_of_span_top {M : Type*} [AddCommGroup M] [Module ℂ M] {S : Set M}
    (hS : Submodule.span ℂ S = ⊤) (f : M →ₗ[ℂ] ℂ) (hf : ∀ u ∈ S, f u = 0) (u : M) : f u = 0 := by
  have : Submodule.span ℂ S ≤ LinearMap.ker f := Submodule.span_le.2 fun x hx => hf x hx
  rw [hS] at this
  exact this Submodule.mem_top

/-- The spanning version of Proposizione 1.8 gives `Pareschi18For (linear ∨ trivial)`. -/
theorem pareschi18For_of_normalSpan (h : Pareschi18NormalSpan X L n) :
    Pareschi18For X L n (linOrTriv X L) := by
  intro t _ _ _ _ D K hK hD h2 hdeg s hs
  obtain ⟨c, d, α, deform, hex, h18, hspan⟩ := h t D K hK hD h2 hdeg s hs
  refine ⟨c, d, hex, fun w hw => ?_⟩
  by_contra hcon
  push Not at hcon
  -- every `deform u` with `u` in the spanning set extends, so `ν u (δ w) = 0` there
  have hzero : ∀ u, nu L t α u (c.delta d w) = 0 := by
    refine eq_zero_of_span_top hspan
      ((LinearMap.applyₗ (c.delta d w)).comp (nu L t α).toLinearMap) (fun u hu => ?_)
    exact h18 u hu (hcon _ hu) w
  obtain ⟨u, hu⟩ := nu_separates L t α _ hw
  exact hu (hzero u)

/-- **Corollario 1.9 from Sard over `|L|`, trivial extension, and Proposizione 1.8 on normal
sections with the spanning clause.** -/
theorem corollary19_of_normalSpan [IsIntegral X.left] [IsProper X.hom]
    (hsm : SmoothGenerically X L n) (hlin : SardLinear X L n) (htriv : TrivialExtends X L)
    (hp : Pareschi18NormalSpan X L n) : Corollary19 X L n :=
  corollary19_of_for (linOrTriv X L) hsm (sardStepFor_sup hlin htriv)
    (pareschi18For_of_normalSpan hp)

/-- With the unrestricted `SardStep`, `Pareschi18Normal` suffices (repo composition). -/
theorem corollary19_of_normal [IsIntegral X.left] [IsProper X.hom]
    (hsm : SmoothGenerically X L n) (hsard : SardStep X L n) (hp : Pareschi18Normal X L n) :
    Corollary19 X L n :=
  corollary19_of hsm hsard (pareschi18_of_normal hp)

/-! ### Density: finitely many strata -/

set_option linter.unusedFintypeInType false in
/-- **Pigeonhole for Zariski density**: if a finite union is dense (no nonzero polynomial vanishes
on it), one of the pieces is. -/
theorem exists_dense_of_iUnion {m : ℕ} {ι : Type*} [Fintype ι] (S : ι → Set (Fin m → ℂ))
    (h : ∀ Q : MvPolynomial (Fin m) ℂ, (∀ c ∈ ⋃ i, S i, MvPolynomial.eval c Q = 0) → Q = 0) :
    ∃ i, ∀ Q : MvPolynomial (Fin m) ℂ, (∀ c ∈ S i, MvPolynomial.eval c Q = 0) → Q = 0 := by
  classical
  by_contra hne
  push Not at hne
  choose Q hQ hQ0 using hne
  apply Finset.prod_ne_zero_iff.2 (fun i _ => hQ0 i) (h (∏ i, Q i) fun c hc => ?_)
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hc
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hQ i c hi)

/-! ### The family argument -/

/-- Affine `n`-space over `ℂ`. -/
noncomputable abbrev affSp (m : ℕ) : Scheme.{0} := Spec (.of (MvPolynomial (Fin m) ℂ))

/-- Its structure map. -/
noncomputable abbrev affStr (m : ℕ) : affSp m ⟶ Spec (.of ℂ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin m) ℂ)))

/-- The `ℂ`-point `c` of `𝔸^m`. -/
noncomputable abbrev evalPt {m : ℕ} (c : Fin m → ℂ) : Spec (.of ℂ) ⟶ affSp m :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.eval c))

/-- Every first-order deformation of `w ≫ q` lifts to one of `w`. -/
def LiftsAt {W Y : Scheme.{0}} (q : W ⟶ Y) (w : Spec (.of ℂ) ⟶ W) : Prop :=
  ∀ ξ : Spec (.of (DualNumber ℂ)) ⟶ Y, dualClosedPoint ≫ ξ = w ≫ q →
    ∃ ξ' : Spec (.of (DualNumber ℂ)) ⟶ W, dualClosedPoint ≫ ξ' = w ∧ ξ' ≫ q = ξ

/-- The images of the `ℂ`-points of `W` are Zariski dense in `ℂ^m`. -/
def PointsDense {m : ℕ} {W : Scheme.{0}} (s : W ⟶ Spec (.of ℂ)) (p : W ⟶ affSp m) : Prop :=
  ∀ Q : MvPolynomial (Fin m) ℂ,
    (∀ c, (∃ w : Spec (.of ℂ) ⟶ W, w ≫ s = 𝟙 _ ∧ w ≫ p = evalPt c) →
      MvPolynomial.eval c Q = 0) → Q = 0

/-- **Abstract Sard (lifting form)**: a finite-type `ℂ`-scheme over `𝔸^m` whose `ℂ`-points have
dense image has a `ℂ`-point at which every first-order deformation of the base lifts. -/
def SardLift : Prop :=
  ∀ (m : ℕ) (W : Scheme.{0}) (s : W ⟶ Spec (.of ℂ)) [LocallyOfFiniteType s] [QuasiCompact s]
    (p : W ⟶ affSp m), p ≫ affStr m = s → PointsDense s p →
    ∃ (c : Fin m → ℂ) (w : Spec (.of ℂ) ⟶ W), w ≫ s = 𝟙 _ ∧ w ≫ p = evalPt c ∧ LiftsAt p w

/-- **Generic smoothness, pointwise** (char 0): a reduced dominating component's smooth locus
`V → W` has a `ℂ`-point at which `V → 𝔸^m` is smooth. -/
def ExistsSmoothPiece : Prop :=
  ∀ (m : ℕ) (W : Scheme.{0}) (s : W ⟶ Spec (.of ℂ)) [LocallyOfFiniteType s] [QuasiCompact s]
    (p : W ⟶ affSp m), p ≫ affStr m = s → PointsDense s p →
    ∃ (V : Scheme.{0}) (ι : V ⟶ W) (c : Fin m → ℂ) (v : Spec (.of ℂ) ⟶ V)
      (_ : LocallyOfFinitePresentation (ι ≫ p)),
      v ≫ ι ≫ s = 𝟙 _ ∧ v ≫ ι ≫ p = evalPt c ∧ ∀ x, v x ∈ (ι ≫ p).smoothLocus

/-- **Infinitesimal lifting at a smooth point.** -/
def LiftAtSmoothPoint : Prop :=
  ∀ {V Y : Scheme.{0}} (q : V ⟶ Y) [LocallyOfFinitePresentation q] (v : Spec (.of ℂ) ⟶ V),
    (∀ x, v x ∈ q.smoothLocus) → LiftsAt q v

/-! ### Infinitesimal lifting at a smooth point (proved) -/

/-- `ℂ[ε]` has a single prime, `(ε)`. -/
theorem dualNumber_prime_eq (p : Ideal (DualNumber ℂ)) [hp : p.IsPrime] :
    p = RingHom.ker (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom := by
  ext x
  constructor
  · intro hx
    by_contra hne
    have hu : IsUnit x := (TrivSqZeroExt.isUnit_iff_isUnit_fst).2
      (isUnit_iff_ne_zero.2 (by simpa using hne))
    exact hp.ne_top (p.eq_top_of_isUnit_mem hx hu)
  · intro hx
    have h0 : x.fst = 0 := by simpa using hx
    have hsq : x * x = 0 := by
      refine TrivSqZeroExt.ext ?_ ?_ <;> simp [h0]
    exact hp.mem_or_mem (hsq ▸ p.zero_mem) |>.elim id id

instance : Subsingleton (PrimeSpectrum (DualNumber ℂ)) :=
  ⟨fun x y => PrimeSpectrum.ext
    (by rw [dualNumber_prime_eq x.asIdeal, dualNumber_prime_eq y.asIdeal])⟩

instance : Subsingleton (Spec (.of (DualNumber ℂ))) :=
  inferInstanceAs (Subsingleton (PrimeSpectrum (DualNumber ℂ)))

instance : Subsingleton (Spec (.of ℂ)) :=
  inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))

/-- **Ring-level infinitesimal lifting** along `ℂ[ε] → ℂ` for a formally smooth `f`. -/
theorem exists_dual_lift {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : f.FormallySmooth) (φξ : A →+* DualNumber ℂ) (φv : B →+* ℂ)
    (h : (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom.comp φξ = φv.comp f) :
    ∃ ψ : B →+* DualNumber ℂ, ψ.comp f = φξ ∧
      (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom.comp ψ = φv := by
  let : Algebra A B := f.toAlgebra
  let : Algebra A (DualNumber ℂ) := φξ.toAlgebra
  let : Algebra A ℂ := ((TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom.comp φξ).toAlgebra
  have : Algebra.FormallySmooth A B := hf
  let g : DualNumber ℂ →ₐ[A] ℂ :=
    { (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom with commutes' := fun _ => rfl }
  let φ : B →ₐ[A] ℂ := { φv with commutes' := fun a => (RingHom.congr_fun h a).symm }
  have hs : Function.Surjective g := fun z => ⟨TrivSqZeroExt.inl z, rfl⟩
  have key : RingHom.ker (g : DualNumber ℂ →+* ℂ) * RingHom.ker (g : DualNumber ℂ →+* ℂ) ≤ ⊥ := by
    refine Ideal.mul_le.2 fun x hx y hy => ?_
    have hx0 : x.fst = 0 := hx
    have hy0 : y.fst = 0 := hy
    rw [Ideal.mem_bot]
    refine TrivSqZeroExt.ext ?_ ?_ <;> simp [hx0, hy0]
  have hn : IsNilpotent (RingHom.ker (g : DualNumber ℂ →+* ℂ)) :=
    ⟨2, by
      rw [Submodule.pow_succ, Submodule.pow_one]; exact le_bot_iff.1 key⟩
  refine ⟨(Algebra.FormallySmooth.liftOfSurjective φ g hs hn).toRingHom, ?_, ?_⟩
  · refine RingHom.ext fun a => ?_
    exact (Algebra.FormallySmooth.liftOfSurjective φ g hs hn).commutes a
  · refine RingHom.ext fun b => ?_
    have := AlgHom.congr_fun (Algebra.FormallySmooth.comp_liftOfSurjective φ g hs hn) b
    exact this

set_option maxHeartbeats 400000 in
-- the elaboration of this proof is long
/-- **Infinitesimal lifting at a smooth point** (`LiftAtSmoothPoint`, stated inline). -/
theorem liftsAt_of_smoothLocus {V Y : Scheme.{0}} (q : V ⟶ Y) [LocallyOfFinitePresentation q]
    (v : Spec (.of ℂ) ⟶ V) (hv : ∀ x, v x ∈ q.smoothLocus)
    (ξ : Spec (.of (DualNumber ℂ)) ⟶ Y) (hξ : dualClosedPoint ≫ ξ = v ≫ q) :
    ∃ ξ' : Spec (.of (DualNumber ℂ)) ⟶ V, dualClosedPoint ≫ ξ' = v ∧ ξ' ≫ q = ξ := by
  let x0 : Spec (.of ℂ) := IsLocalRing.closedPoint ℂ
  obtain ⟨U, hU, V', hV', hVU, hx, hsm⟩ :=
    exists_smooth_of_formallySmooth_stalk q (v x0) (hv x0)
  have hvr : Set.range v ⊆ Set.range hV'.fromSpec := by
    rw [hV'.range_fromSpec]
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y x0]
  have hξr : Set.range ξ ⊆ Set.range hU.fromSpec := by
    rw [hU.range_fromSpec]
    rintro _ ⟨y, rfl⟩
    rw [Subsingleton.elim y (dualClosedPoint x0)]
    have : ξ (dualClosedPoint x0) = q (v x0) := by
      rw [← Scheme.Hom.comp_apply, hξ, Scheme.Hom.comp_apply]
    rw [this]
    exact hVU hx
  let v0 := IsOpenImmersion.lift hV'.fromSpec v hvr
  let ξ0 := IsOpenImmersion.lift hU.fromSpec ξ hξr
  have hv0 : v0 ≫ hV'.fromSpec = v := IsOpenImmersion.lift_fac _ _ _
  have hξ0 : ξ0 ≫ hU.fromSpec = ξ := IsOpenImmersion.lift_fac _ _ _
  let φv := Spec.preimage v0
  let φξ := Spec.preimage ξ0
  have hφv : Spec.map φv = v0 := Spec.map_preimage _
  have hφξ : Spec.map φξ = ξ0 := Spec.map_preimage _
  have hcomp : dualClosedPoint ≫ ξ0 = v0 ≫ Spec.map (q.appLE U V' hVU) := by
    rw [← cancel_mono hU.fromSpec, Category.assoc, hξ0, hξ, Category.assoc,
      IsAffineOpen.SpecMap_appLE_fromSpec q hU hV' hVU, ← Category.assoc, hv0]
  have hring : (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom.comp φξ.hom =
      φv.hom.comp (q.appLE U V' hVU).hom := by
    rw [← hφξ, ← hφv, ← Spec.map_comp, ← Spec.map_comp] at hcomp
    have := Spec.map_injective hcomp
    exact congrArg CommRingCat.Hom.hom this
  obtain ⟨ψ, hψ1, hψ2⟩ := exists_dual_lift (q.appLE U V' hVU).hom hsm.formallySmooth φξ.hom
    φv.hom hring
  refine ⟨Spec.map (CommRingCat.ofHom ψ) ≫ hV'.fromSpec, ?_, ?_⟩
  · rw [← Category.assoc, ← Spec.map_comp, ← hv0, ← hφv]
    congr 2
    ext1
    exact hψ2
  · rw [Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec q hU hV' hVU, ← Category.assoc,
      ← Spec.map_comp, ← hξ0, ← hφξ]
    congr 2
    ext1
    exact hψ1

/-- **`LiftAtSmoothPoint`, proved.** -/
theorem liftAtSmoothPoint : LiftAtSmoothPoint := by
  intro V Y q _ v hv ξ hξ
  exact liftsAt_of_smoothLocus q v hv ξ hξ

theorem sardLift_of (h1 : ExistsSmoothPiece) (h2 : LiftAtSmoothPoint) : SardLift := by
  intro m W s _ _ p hp hd
  obtain ⟨V, ι, c, v, _, hvs, hvp, hsm⟩ := h1 m W s p hp hd
  refine ⟨c, v ≫ ι, by simpa using hvs, by simpa using hvp, fun ξ hξ => ?_⟩
  obtain ⟨ξ', h1', h2'⟩ := h2 (ι ≫ p) v hsm ξ (by simpa using hξ)
  exact ⟨ξ' ≫ ι, by rw [← Category.assoc, h1'], by rw [Category.assoc, h2']⟩

variable (X L n) in
/-- **A Brill–Noether family over `|L|`** in the coordinates `b`: a finite-type `ℂ`-scheme
`W → 𝔸^n` (the reduced failure strata of the relative `W^r_d`, `h⁰ = r + 1` exactly,
base-point free, Petri failing, over the open of smooth `C_t`; finitely many `(r, d)`) whose
`ℂ`-points cover the failure locus, and such that at a `ℂ`-point where every tangent direction
of `𝔸^n` lifts, the curve fails with a `D` extending along every linear deformation (a
`ℂ[ε]`-point of `W^r_d` with `h⁰ = r + 1` at the closed point is an `A_ε` all of whose sections
lift; every linear deformation of `C_t` is `V(t + ε u)` for a direction `u` of `𝔸^n`). -/
structure BNFamily (b : Fin n → Γ(L, ⊤)) where
  W : Scheme.{0}
  s : W ⟶ Spec (.of ℂ)
  ft : LocallyOfFiniteType s
  qc : QuasiCompact s
  p : W ⟶ affSp n
  hover : p ≫ affStr n = s
  cover : ∀ c, FailsAt X L n (comb X L b c) →
    ∃ w : Spec (.of ℂ) ⟶ W, w ≫ s = 𝟙 _ ∧ w ≫ p = evalPt c
  realize : ∀ (c : Fin n → ℂ) (w : Spec (.of ℂ) ⟶ W), w ≫ s = 𝟙 _ → w ≫ p = evalPt c →
    LiftsAt p w → SardConclusionAt X L n (fun _ v => IsLinearDeformation v) (comb X L b c)

variable (X L n) in
/-- The geometric input: a Brill–Noether family exists for every coordinate basis. -/
def ExistsBNFamily : Prop := ∀ b : Fin n → Γ(L, ⊤), IsCoordBasis X L b → Nonempty (BNFamily X L n b)

/-- **`SardLinear` from the family and abstract Sard.** -/
theorem sardLinear_of_family (hF : ExistsBNFamily X L n) (hS : SardLift) : SardLinear X L n := by
  intro b hb hd
  obtain ⟨F⟩ := hF b hb
  have := F.ft
  have := F.qc
  obtain ⟨c, w, hws, hwp, hl⟩ := hS n F.W F.s F.p F.hover fun Q hQ =>
    hd Q fun c hc => hQ c (F.cover c hc)
  exact ⟨_, F.realize c w hws hwp hl⟩

/-- **Corollario 1.9 from the decomposed Sard step.** -/
theorem corollary19_of_decomposed [IsIntegral X.left] [IsProper X.hom]
    (hsm : SmoothGenerically X L n) (hF : ExistsBNFamily X L n) (h1 : ExistsSmoothPiece)
    (htriv : TrivialExtends X L) (hp : Pareschi18NormalSpan X L n) :
    Corollary19 X L n :=
  corollary19_of_normalSpan hsm (sardLinear_of_family hF (sardLift_of h1 liftAtSmoothPoint))
    htriv hp

end Sard
end AbelianPetri

namespace AbelianPetri

/-- The named statements left about `(X, L, n)`, the Sard step decomposed (with
`Sard.ExistsSmoothPiece`, which is about schemes over `ℂ` in general). -/
def SurfaceBackground56 (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ) : Prop :=
  CanSeq.CokernelClass X L ∧ BertiniInput X L n ∧ Sard.ExistsBNFamily X L n ∧
    Sard.TrivialExtends X L ∧ Sard.Pareschi18NormalSpan X L n

/-- **The thesis's theorem from 6 named statements**: the Sard step over `|L|` alone (no Hilbert
scheme, no translations; trivial deformations extend), generic smoothness pointwise. -/
theorem mainTheorem_of_56 (hS : Sard.ExistsSmoothPiece)
    (hX : ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
      topologicalKrullDim X.left = 2 →
      ∀ (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L],
      Scheme.Modules.IsAmple X.left L →
      ∀ n : ℕ, 2 ≤ n → Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n →
      (∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) →
      SurfaceBackground56 X L n) :
    MainTheorem :=
  mainTheorem_of_50 fun X _ _ hdim L _ hamp n hn hh0 hNS => by
    obtain ⟨hc, hb, hF, htriv, hp⟩ := hX X hdim L hamp n hn hh0 hNS
    exact ⟨chiEndFormula X hdim L hamp n hn hh0 hNS, CanSeq.cokernelOnCurve_of_class X hdim L hc,
      infinitesimalCriterion_of_corollary19 (Sard.corollary19_of_decomposed
        (smoothGenerically_of_bertiniInput X hdim L hamp n hn hh0 hb) hF hS htriv hp)⟩

end AbelianPetri
