/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.CanonicalNormal
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniSmoothIrreducibleMember
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniImmersionQuasiCompact
import StacksFrontier.RingTheory.Smooth.LocusBaseChange
import StacksFrontier.AlgebraicGeometry.Descent.SmoothAlgebra
import StacksFrontier.RingTheory.GeometricallyRegular.FieldExtension
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniUniversalDivisorIrreducible
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniSmooth
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniUniversalFamilyChart
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniGeneratingSystem
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniParameterFunctionField
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniCommonZeroSet

/-!
# Bertini in characteristic 0 for a base-point-free system

`GenericAlg` collects generic conditions on `|L|`; `CharZeroBertini` proves Bertini:

* `exists_smooth_away_of_isRegularRing`: `P` a domain with perfect fraction field, `T` regular of
  finite presentation over `P` ⇒ `P → T` is smooth away from `V(s)` for some `s ≠ 0`.
* `smooth_ulq`, `exists_smooth_away`: `A[x]/(∑ fᵢxᵢ)` is smooth over `A` when `(fᵢ) = A`, and
  (Lemma G) smooth over `k[x]` away from some `s ≠ 0` when `A` is smooth over `k`, `char k = 0`.
* `exists_basicOpen_subset_smoothLocus`, `forGeneral_smooth_of_charZero`: **Bertini in
  characteristic 0 for a base-point-free linear system** on a smooth quasi-compact `X` (no
  immersion hypothesis), in the library's `ForGeneral` form.
* `genericSmoothCurve_of_generates`: for `|L|` on the abelian surface, if `L` is globally
  generated, the generic `C_t` is a smooth curve of genus `n + 1`.
-/

/-!
# Generic conditions on `|L|`

`Generically X L n P` (Statement.lean) fixes one basis `b` of `Γ(L)`. Here:

* `GenericAlg.Generically.ofBasis`: the choice of basis is irrelevant, any other coordinate
  basis works with another nonzero polynomial (change of coordinates is linear);
* `GenericAlg.Generically.and`, `.forall_finite`: finite conjunctions of generic conditions;
* `GenericAlg.generically_of_isOpen`, `generically_iff_isOpen`: the bridge from Zariski opens of
  `𝔸ⁿ = Spec ℂ[x₁, …, xₙ]` (as `PrimeSpectrum`) to the polynomial formulation;
* `GenericAlg.exists_coordBasis`: a coordinate basis exists when `h⁰(L) = n ≥ 1`;
* `GenericAlg.genericSmoothCurve_of_genericSmooth`: Bertini for `|L|` reduced to the generic
  smoothness of `C_t` (the genus and `t ≠ 0` come for free, via `adjunction_of`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AbelianPetri
namespace GenericAlg

variable {X : Over (Spec (.of ℂ))} {L : X.left.Modules} {n : ℕ}

/-- `∑ cᵢ bᵢ`. -/
noncomputable def comb (b : Fin n → Γ(L, ⊤)) (c : Fin n → ℂ) : Γ(L, ⊤) :=
  ∑ i, scalars X (c i) • b i

/-- `b` is a `ℂ`-basis of `Γ(L)`: the first two clauses of `Generically`. -/
def IsCoordBasis (b : Fin n → Γ(L, ⊤)) : Prop :=
  (∀ t : Γ(L, ⊤), ∃ c : Fin n → ℂ, t = comb b c) ∧ (∀ c : Fin n → ℂ, comb b c = 0 → c = 0)

theorem generically_iff (P : Γ(L, ⊤) → Prop) :
    Generically X L n P ↔ ∃ (b : Fin n → Γ(L, ⊤)) (Q : MvPolynomial (Fin n) ℂ),
      IsCoordBasis b ∧ Q ≠ 0 ∧ ∀ c, MvPolynomial.eval c Q ≠ 0 → P (comb b c) := by
  constructor
  · rintro ⟨b, Q, h1, h2, h3, h4⟩; exact ⟨b, Q, ⟨h1, h2⟩, h3, h4⟩
  · rintro ⟨b, Q, ⟨h1, h2⟩, h3, h4⟩; exact ⟨b, Q, h1, h2, h3, h4⟩

theorem comb_add (b : Fin n → Γ(L, ⊤)) (c d : Fin n → ℂ) :
    comb b (c + d) = comb b c + comb b d := by
  simp only [comb, Pi.add_apply, map_add, add_smul, Finset.sum_add_distrib]

theorem comb_smul (b : Fin n → Γ(L, ⊤)) (a : ℂ) (c : Fin n → ℂ) :
    comb b (a • c) = scalars X a • comb b c := by
  simp only [comb, Pi.smul_apply, smul_eq_mul, map_mul, mul_smul, Finset.smul_sum]

theorem comb_injective {b : Fin n → Γ(L, ⊤)} (hb : IsCoordBasis b) :
    Function.Injective (comb b) := by
  intro c d h
  have h' := comb_add b (c - d) d
  rw [sub_add_cancel, h] at h'
  have h0 : comb b (c - d) = 0 := by
    have := congrArg (· - comb b d) h'
    simpa using this.symm
  exact sub_eq_zero.1 (hb.2 _ h0)

/-- The coordinates of a section in the basis `b`. -/
noncomputable def coordOf {b : Fin n → Γ(L, ⊤)} (hb : IsCoordBasis b) (t : Γ(L, ⊤)) :
    Fin n → ℂ :=
  (hb.1 t).choose

theorem comb_coordOf {b : Fin n → Γ(L, ⊤)} (hb : IsCoordBasis b) (t : Γ(L, ⊤)) :
    comb b (coordOf hb t) = t :=
  (hb.1 t).choose_spec.symm

/-- The change of coordinates from `b'` to `b`: `comb b (T c) = comb b' c`. -/
noncomputable def transition {b : Fin n → Γ(L, ⊤)} (hb : IsCoordBasis b) (b' : Fin n → Γ(L, ⊤)) :
    (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) where
  toFun c := coordOf hb (comb b' c)
  map_add' c d := comb_injective hb (by simp only [comb_add, comb_coordOf])
  map_smul' a c := comb_injective hb (by simp only [comb_smul, comb_coordOf, RingHom.id_apply])

theorem comb_transition {b : Fin n → Γ(L, ⊤)} (hb : IsCoordBasis b) (b' : Fin n → Γ(L, ⊤))
    (c : Fin n → ℂ) : comb b (transition hb b' c) = comb b' c :=
  comb_coordOf hb _

/-- A polynomial composed with a linear map of `ℂⁿ` is a polynomial. -/
theorem exists_poly_comp (T : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (Q : MvPolynomial (Fin n) ℂ) :
    ∃ Q' : MvPolynomial (Fin n) ℂ, ∀ c, MvPolynomial.eval c Q' = MvPolynomial.eval (T c) Q := by
  classical
  refine ⟨MvPolynomial.bind₁ (fun i => ∑ j, MvPolynomial.C
    (T (fun k => if j = k then 1 else 0) i) * MvPolynomial.X j) Q, fun c => ?_⟩
  have h := MvPolynomial.eval₂Hom_bind₁ (RingHom.id ℂ) c (fun i => ∑ j, MvPolynomial.C
    (T (fun k => if j = k then 1 else 0) i) * MvPolynomial.X j) Q
  change MvPolynomial.eval₂Hom (RingHom.id ℂ) c _ = MvPolynomial.eval₂Hom (RingHom.id ℂ) (T c) Q
  rw [h]
  refine congrArg (fun v => MvPolynomial.eval₂Hom (RingHom.id ℂ) v Q) ?_
  funext i
  rw [LinearMap.pi_apply_eq_sum_univ T c]
  simp [Finset.sum_apply, mul_comm]

/-- **Basis independence.** If `P` holds generically, it holds generically in every coordinate
basis `b'`. -/
theorem _root_.AbelianPetri.Generically.ofBasis {P : Γ(L, ⊤) → Prop} (h : Generically X L n P)
    {b' : Fin n → Γ(L, ⊤)} (hb' : IsCoordBasis b') :
    ∃ Q' : MvPolynomial (Fin n) ℂ, Q' ≠ 0 ∧
      ∀ c, MvPolynomial.eval c Q' ≠ 0 → P (comb b' c) := by
  obtain ⟨b, Q, hb, hQ, hP⟩ := (generically_iff P).1 h
  let T := transition hb b'
  obtain ⟨Q', hQ'⟩ := exists_poly_comp T Q
  refine ⟨Q', ?_, fun c hc => ?_⟩
  · -- `T` is bijective, and `Q` does not vanish everywhere
    have hTinj : Function.Injective T := by
      intro c d hcd
      apply comb_injective hb'
      rw [← comb_transition hb b' c, ← comb_transition hb b' d]
      exact congrArg (comb b) hcd
    have hTsurj : Function.Surjective T :=
      LinearMap.surjective_of_injective hTinj
    intro h0
    apply hQ
    apply MvPolynomial.funext
    intro x
    obtain ⟨c, rfl⟩ := hTsurj x
    rw [← hQ', h0]
    simp
  · rw [hQ'] at hc
    have := hP _ hc
    rwa [comb_transition] at this

/-- **Conjunction.** -/
theorem _root_.AbelianPetri.Generically.and {P P' : Γ(L, ⊤) → Prop} (h : Generically X L n P)
    (h' : Generically X L n P') : Generically X L n (fun t => P t ∧ P' t) := by
  obtain ⟨b, Q, hb, hQ, hP⟩ := (generically_iff P).1 h
  obtain ⟨Q', hQ', hP'⟩ := Generically.ofBasis h' hb
  refine (generically_iff _).2 ⟨b, Q * Q', hb, mul_ne_zero hQ hQ', fun c hc => ?_⟩
  rw [map_mul] at hc
  exact ⟨hP c (left_ne_zero_of_mul hc), hP' c (right_ne_zero_of_mul hc)⟩

/-- Some generic condition holds (a coordinate basis exists). -/
theorem _root_.AbelianPetri.Generically.true {P : Γ(L, ⊤) → Prop} (h : Generically X L n P) :
    Generically X L n (fun _ => True) :=
  Generically.mono (fun _ _ => trivial) h

/-- **Finite conjunctions.** `h0` supplies the basis when the family is empty. -/
theorem _root_.AbelianPetri.Generically.forall_finite {ι : Type*} [Finite ι]
    {P : ι → Γ(L, ⊤) → Prop}
    (h0 : Generically X L n (fun _ => True)) (h : ∀ j, Generically X L n (P j)) :
    Generically X L n (fun t => ∀ j, P j t) := by
  classical
  have := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, Generically X L n (fun t => ∀ j ∈ s, P j t) by
    exact Generically.mono (fun t ht j => ht j (Finset.mem_univ j)) (this Finset.univ)
  intro s
  induction s using Finset.induction_on with
  | empty => exact Generically.mono (fun _ _ j hj => absurd hj (Finset.notMem_empty j)) h0
  | insert a s ha ih =>
    refine Generically.mono ?_ (Generically.and (h a) ih)
    rintro t ⟨h1, h2⟩ j hj
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact h1
    · exact h2 j hj

/-- **The generic section is nonzero** (`n ≥ 1`): multiply by the first coordinate. -/
theorem _root_.AbelianPetri.Generically.ne_zero {P : Γ(L, ⊤) → Prop} (hn : 1 ≤ n)
    (h : Generically X L n P) : Generically X L n (fun t => t ≠ 0 ∧ P t) := by
  obtain ⟨b, Q, hb, hQ, hP⟩ := (generically_iff P).1 h
  let i0 : Fin n := ⟨0, by omega⟩
  let R : MvPolynomial (Fin n) ℂ := MvPolynomial.X i0 * Q
  have hR : R ≠ 0 := mul_ne_zero (MvPolynomial.X_ne_zero i0) hQ
  have key : ∀ c : Fin n → ℂ, MvPolynomial.eval c R ≠ 0 → c ≠ 0 ∧ MvPolynomial.eval c Q ≠ 0 := by
    intro c hc
    simp only [R, map_mul, MvPolynomial.eval_X] at hc
    refine ⟨fun h0 => ?_, right_ne_zero_of_mul hc⟩
    subst h0
    exact left_ne_zero_of_mul hc rfl
  refine (generically_iff _).2 ⟨b, R, hb, hR, fun c hc => ?_⟩
  obtain ⟨h1, h2⟩ := key c hc
  exact ⟨fun h0 => h1 (hb.2 c h0), hP c h2⟩

/-- **Generic conditions are not vacuous**: some nonzero section satisfies `P`. -/
theorem _root_.AbelianPetri.Generically.exists {P : Γ(L, ⊤) → Prop} (hn : 1 ≤ n)
    (h : Generically X L n P) :
    ∃ t, t ≠ 0 ∧ P t := by
  obtain ⟨b, Q, hb, hQ, hP⟩ := (generically_iff _).1 (Generically.ne_zero hn h)
  by_contra hne
  apply hQ
  apply MvPolynomial.funext
  intro c
  by_contra hc
  exact hne ⟨_, hP c (by simpa using hc)⟩

/-! ### Zariski opens of `𝔸ⁿ` -/

/-- The closed point of `𝔸ⁿ_ℂ = Spec ℂ[x₁, …, xₙ]` with coordinates `c`. -/
noncomputable def evalPoint (c : Fin n → ℂ) : PrimeSpectrum (MvPolynomial (Fin n) ℂ) :=
  ⟨RingHom.ker (MvPolynomial.eval c), RingHom.ker_isPrime _⟩

theorem evalPoint_mem_basicOpen (c : Fin n → ℂ) (Q : MvPolynomial (Fin n) ℂ) :
    evalPoint c ∈ PrimeSpectrum.basicOpen Q ↔ MvPolynomial.eval c Q ≠ 0 := by
  rw [PrimeSpectrum.mem_basicOpen]
  simp [evalPoint, RingHom.mem_ker]

/-- **A nonempty Zariski open of `𝔸ⁿ` contains a nonempty `D(Q)`.** -/
theorem exists_poly_of_isOpen (U : Set (PrimeSpectrum (MvPolynomial (Fin n) ℂ)))
    (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ Q : MvPolynomial (Fin n) ℂ, Q ≠ 0 ∧ ∀ c, MvPolynomial.eval c Q ≠ 0 → evalPoint c ∈ U := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨_, ⟨Q, rfl⟩, hpQ, hQU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hp hU
  refine ⟨Q, ?_, fun c hc => hQU ((evalPoint_mem_basicOpen c Q).2 hc)⟩
  rintro rfl
  exact (PrimeSpectrum.mem_basicOpen _ _).1 hpQ (Ideal.zero_mem _)

/-- **From an open of `𝔸ⁿ` to `Generically`.** If `P` holds at the section with coordinates `c`
whenever the point `c` of `𝔸ⁿ` lies in a nonempty Zariski open `U`, `P` holds generically. -/
theorem generically_of_isOpen {b : Fin n → Γ(L, ⊤)} (hb : IsCoordBasis b) {P : Γ(L, ⊤) → Prop}
    (U : Set (PrimeSpectrum (MvPolynomial (Fin n) ℂ))) (hU : IsOpen U) (hne : U.Nonempty)
    (hP : ∀ c, evalPoint c ∈ U → P (comb b c)) : Generically X L n P := by
  obtain ⟨Q, hQ, hQU⟩ := exists_poly_of_isOpen U hU hne
  exact (generically_iff P).2 ⟨b, Q, hb, hQ, fun c hc => hP c (hQU c hc)⟩

/-- The same with an open of the scheme `Spec ℂ[x₁, …, xₙ]`. -/
theorem generically_of_opens {b : Fin n → Γ(L, ⊤)} (hb : IsCoordBasis b) {P : Γ(L, ⊤) → Prop}
    (U : (Spec (.of (MvPolynomial (Fin n) ℂ))).Opens)
    (hne : (U : Set (Spec (.of (MvPolynomial (Fin n) ℂ)))).Nonempty)
    (hP : ∀ c, (show Spec (.of (MvPolynomial (Fin n) ℂ)) from evalPoint c) ∈ U →
      P (comb b c)) :
    Generically X L n P :=
  generically_of_isOpen hb (U : Set (Spec (.of (MvPolynomial (Fin n) ℂ)))) U.2 hne hP

/-- **`Generically` is exactly "on a nonempty Zariski open of `𝔸ⁿ`"**, in any coordinate
basis. -/
theorem generically_iff_isOpen {b : Fin n → Γ(L, ⊤)} (hb : IsCoordBasis b)
    (P : Γ(L, ⊤) → Prop) :
    Generically X L n P ↔ ∃ U : Set (PrimeSpectrum (MvPolynomial (Fin n) ℂ)),
      IsOpen U ∧ U.Nonempty ∧ ∀ c, evalPoint c ∈ U → P (comb b c) := by
  constructor
  · intro h
    obtain ⟨Q, hQ, hP⟩ := Generically.ofBasis h hb
    refine ⟨PrimeSpectrum.basicOpen Q, (PrimeSpectrum.basicOpen Q).2, ?_,
      fun c hc => hP c ((evalPoint_mem_basicOpen c Q).1 hc)⟩
    obtain ⟨c, hc⟩ : ∃ c, MvPolynomial.eval c Q ≠ 0 := by
      by_contra hne
      push Not at hne
      exact hQ (MvPolynomial.funext fun c => by simpa using hne c)
    exact ⟨evalPoint c, (evalPoint_mem_basicOpen c Q).2 hc⟩
  · rintro ⟨U, hU, hne, hP⟩
    exact generically_of_isOpen hb U hU hne hP

/-! ### A coordinate basis exists -/

/-- **A coordinate basis of `Γ(L)` exists** when `h⁰(L) = n ≥ 1`: a `ℂ`-basis of
`H⁰(X, L)` read through `cohomologyOverFieldZeroIsoSections`. -/
theorem exists_coordBasis (X : Over (Spec (.of ℂ))) (L : X.left.Modules) (hn : 1 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n) :
    ∃ b : Fin n → Γ(L, ⊤), IsCoordBasis b := by
  have : Module.Finite ℂ (cohomologyOverField ℂ X.hom L 0) :=
    Module.finite_of_finrank_pos (by omega)
  let B := Module.finBasisOfFinrankEq ℂ _ hh0
  let e := cohomologyOverFieldZeroIsoSections ℂ X.hom L
  have hlin : ∀ c : Fin n → ℂ,
      comb (fun i => e.hom.hom (B i)) c = e.hom.hom (∑ i, c i • B i) := by
    intro c
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    rfl
  refine ⟨fun i => e.hom.hom (B i), fun t => ⟨B.repr (e.inv.hom t), ?_⟩, fun c hc => ?_⟩
  · rw [hlin, B.sum_repr]
    change t = (e.inv ≫ e.hom).hom t
    rw [e.inv_hom_id]
    rfl
  · rw [hlin] at hc
    have h0 : ∑ i, c i • B i = 0 := by
      apply e.toLinearEquiv.injective
      rw [map_zero]
      exact hc
    funext i
    exact Fintype.linearIndependent_iff.1 B.linearIndependent c h0 i

/-- With `h⁰(L) = n ≥ 1`, the trivial condition holds generically (the basis needed by
`Generically.forall_finite`). -/
theorem generically_true (X : Over (Spec (.of ℂ))) (L : X.left.Modules) (hn : 1 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n) :
    Generically X L n (fun _ => True) := by
  obtain ⟨b, hb⟩ := exists_coordBasis X L hn hh0
  exact (generically_iff _).2 ⟨b, 1, hb, one_ne_zero, fun _ _ => trivial⟩

/-! ### Bertini for `|L|`, reduced to generic smoothness of `C_t` -/

/-- **The open ingredient of Bertini for `|L|`**: the zero scheme `C_t` of the generic section
is smooth over `ℂ` (with `t = 0`, `C_0 = X` is smooth too, so this says nothing about curves:
`adjunction_of` does the rest). -/
def GenericSmoothMember (X : Over (Spec (.of ℂ))) (L : X.left.Modules) (n : ℕ) : Prop :=
  Generically X L n (fun t => Smooth (curveOf X L t))

/-- **Bertini for `|L|` from generic smoothness**: the generic `C_t` is a smooth projective
curve of genus `n + 1` (`t ≠ 0` generically, then `adjunction_of`, which uses `χ(𝒪_X) = 0` and
`χ(L) = h⁰(L) = n`, both proved). -/
theorem genericSmoothCurve_of_genericSmoothMember (X : Over (Spec (.of ℂ))) [GrpObj X]
    [IsAbelianVariety ℂ X] (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L)
    (n : ℕ) (hn : 1 ≤ n) (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hsm : GenericSmoothMember X L n) :
    Generically X L n (fun t => IsSmoothCurveOfGenus X L t (n + 1)) := by
  have hχ : chi X L = n := by rw [chi_eq_h0 X hdim L hamp, hh0]
  have hAdj := adjunction_of X hdim L hamp n (chiStructureZero X hdim L hamp) hχ
  exact Generically.mono (fun t ht => hAdj t ht.1 ht.2) (Generically.ne_zero hn hsm)

end GenericAlg
end AbelianPetri


/-!
# Bertini for `|L|` through the Stacks family of divisors (agent `infbertini`)

`sectionsFamily X L` is the standing situation of the Stacks Bertini files
(`Stacks.Bertini.FamilyDivisors`) for the complete linear system `|L|`: `V = Γ(X, L)`, `ψ = id`.

* `genericSmoothMember_of_forGeneral`: the library's notion "for general `v`" (one nonempty open
  of `𝔸^r_ℂ`, all field-valued points) gives the project's `Generically`.
* `genericSmoothCurve_of_isImmersive`: when `L` is globally generated and `φ_L : X → 𝐏(V)` is an
  immersion, Stacks 0FD6 (proved in the library) gives Bertini for `|L|`.
-/


namespace AbelianPetri
namespace GenericAlg

variable (X : Over (Spec (.of ℂ))) (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]

/-- `Γ(X, L)` over `ℂ` is the Stacks `globalSections`; it is `H⁰(X, L)`. -/
noncomputable def h0EquivGlobalSections :
    cohomologyOverField ℂ X.hom L 0 ≃ₗ[ℂ] Stacks.Bertini.globalSections ℂ X.hom L :=
  (cohomologyOverFieldZeroIsoSections ℂ X.hom L).toLinearEquiv

/-- **The complete linear system `|L|` as a Stacks family of divisors.** -/
noncomputable abbrev sectionsFamily
    [FiniteDimensional ℂ (Stacks.Bertini.globalSections ℂ X.hom L)] :
    Stacks.Bertini.FamilyDivisors.{0, 0} :=
  letI : _root_.AlgebraicGeometry.SheafOfModules.IsInvertible X.left.sheaf.obj
      X.left.ringCatSheaf.property L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).1 ‹_›
  { k := ℂ
    V := Stacks.Bertini.globalSections ℂ X.hom L
    X := X.left
    toBase := X.hom
    L := L
    ψ := LinearMap.id
    basis := Module.finBasis ℂ _ }

variable {X L}

omit [Stacks.Ample.IsInvertibleModule X.left L] in
theorem finiteDimensional_globalSections {n : ℕ} (hn : 1 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n) :
    FiniteDimensional ℂ (Stacks.Bertini.globalSections ℂ X.hom L) := by
  have : Module.Finite ℂ (cohomologyOverField ℂ X.hom L 0) :=
    Module.finite_of_finrank_pos (by omega)
  exact (h0EquivGlobalSections X L).finiteDimensional

omit [Stacks.Ample.IsInvertibleModule X.left L] in
theorem finrank_globalSections {n : ℕ}
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n) :
    Module.finrank ℂ (Stacks.Bertini.globalSections ℂ X.hom L) = n :=
  (h0EquivGlobalSections X L).finrank_eq.symm.trans hh0

/-- The smoothness statement of the Stacks Bertini files for `|L|`. -/
def ForGeneralSmooth [FiniteDimensional ℂ (Stacks.Bertini.globalSections ℂ X.hom L)] : Prop :=
  (sectionsFamily X L).ForGeneral (fun K _ _ w =>
    ∀ a : Fin (Module.finrank (sectionsFamily X L).k (sectionsFamily X L).V) → K,
      w = ∑ i, TensorProduct.tmul (sectionsFamily X L).k ((sectionsFamily X L).basis i) (a i) →
        Smooth (((sectionsFamily X L).specializedDivisor K a).subschemeι ≫
          (sectionsFamily X L).baseChangeToSpec K))

/-- A nonempty open of the parameter space contains the `ℂ`-points where a nonzero
polynomial does not vanish. -/
theorem exists_poly_parameterPoint_mem (D : Stacks.Bertini.FamilyDivisors.{0, 0})
    (U : D.parameterBase.Opens) (hU : (U : Set D.parameterBase).Nonempty) :
    ∃ F : MvPolynomial D.basisIndex D.k, F ≠ 0 ∧ ∀ c : Fin (Module.finrank D.k D.V) → D.k,
      MvPolynomial.eval (fun i => c i.down) F ≠ 0 →
        ∀ p : Spec (.of D.k), D.parameterPoint c p ∈ U := by
  obtain ⟨x, hx⟩ := hU
  obtain ⟨f, hfU, hxf⟩ :=
    (isAffineOpen_top D.parameterBase).exists_basicOpen_le (V := U) ⟨x, hx⟩ trivial
  set F := D.parameterBaseΓEquiv.symm f
  have hfF : f = D.parameterBaseΓEquiv F := by simp [F]
  have hF : F ≠ 0 := by
    rintro hF0
    rw [hfF, hF0, map_zero, Scheme.basicOpen_zero] at hxf
    exact hxf
  refine ⟨F, hF, fun c hc p => hfU ?_⟩
  change p ∈ D.parameterPoint c ⁻¹ᵁ D.parameterBase.basicOpen f
  rw [Scheme.preimage_basicOpen_top, hfF, D.parameterPoint_appTop_parameterBaseΓEquiv,
    Scheme.basicOpen_of_isUnit]
  · trivial
  · exact ((isUnit_iff_ne_zero.mpr hc).map (Scheme.ΓSpecIso (.of D.k)).inv.hom)

/-- **From the library's "for general `v`" to the project's `Generically`.** -/
theorem genericSmoothMember_of_forGeneral {n : ℕ} (hn : 1 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (h : have := finiteDimensional_globalSections hn hh0; ForGeneralSmooth (X := X) (L := L)) :
    GenericSmoothMember X L n := by
  have := finiteDimensional_globalSections hn hh0
  have hr : Module.finrank ℂ (Stacks.Bertini.globalSections ℂ X.hom L) = n :=
    finrank_globalSections hh0
  subst hr
  obtain ⟨U, hUne, hU⟩ := h
  obtain ⟨F, hF, hFU⟩ := exists_poly_parameterPoint_mem (sectionsFamily X L) U hUne
  let b : Fin (Module.finrank ℂ (Stacks.Bertini.globalSections ℂ X.hom L)) → Γ(L, ⊤) :=
    fun i => (sectionsFamily X L).sectionOf ((sectionsFamily X L).basis i)
  have hcomb : ∀ c, comb b c =
      (sectionsFamily X L).sectionOf (∑ i, c i • (sectionsFamily X L).basis i) := by
    intro c
    change _ = LinearMap.id (∑ i, c i • (sectionsFamily X L).basis i)
    rw [LinearMap.id_apply]
    rfl
  have hb : IsCoordBasis b := by
    refine ⟨fun t => ⟨(sectionsFamily X L).basis.repr
      (show (sectionsFamily X L).V from t), ?_⟩, fun c hc => ?_⟩
    · rw [hcomb, (sectionsFamily X L).basis.sum_repr]
      rfl
    · rw [hcomb] at hc
      funext i
      exact Fintype.linearIndependent_iff.1 (sectionsFamily X L).basis.linearIndependent c hc i
  have hQ : MvPolynomial.rename (fun j : (sectionsFamily X L).basisIndex => j.down) F ≠ 0 := by
    intro h0
    apply hF
    apply MvPolynomial.rename_injective _ (fun a b hab => ULift.ext hab)
    rw [map_zero]
    exact h0
  refine (generically_iff _).2 ⟨b, _, hb, hQ, fun c hc => ?_⟩
  rw [MvPolynomial.eval_rename] at hc
  have hsm := hU ℂ c (hFU c hc) c rfl
  have hsm' := (sectionsFamily X L).smooth_divisor_of_smooth_specializedDivisor c hsm
  rw [hcomb]
  exact hsm'

/-- **Bertini for `|L|` when `φ_L` is an immersion** (Stacks 0FD6, proved in the library):
if `L` is generated by its sections and `X → 𝐏(Γ(L))` is an immersion, the generic `C_t` is a
smooth projective curve of genus `n + 1`. -/
theorem genericSmoothCurve_of_isImmersive [GrpObj X] [IsAbelianVariety ℂ X]
    (hdim : topologicalKrullDim X.left = 2) (hamp : Scheme.Modules.IsAmple X.left L)
    {n : ℕ} (hn : 1 ≤ n) (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hgen : have := finiteDimensional_globalSections hn hh0; (sectionsFamily X L).Generates)
    {m : ℕ} (b : have := finiteDimensional_globalSections hn hh0;
      Module.Basis (Fin (m + 1)) ℂ (sectionsFamily X L).V)
    (himm : have := finiteDimensional_globalSections hn hh0;
      (sectionsFamily X L).IsImmersive b ((sectionsFamily X L).generatesBy_basis hgen b)) :
    Generically X L n (fun t => IsSmoothCurveOfGenus X L t (n + 1)) := by
  have := finiteDimensional_globalSections hn hh0
  refine genericSmoothCurve_of_genericSmoothMember X hdim L hamp n hn hh0 ?_
  refine genericSmoothMember_of_forGeneral hn hh0 ?_
  have : Smooth (sectionsFamily X L).toBase := smooth_hom X
  have : IsAlgClosed (sectionsFamily X L).k := Complex.isAlgClosed
  exact (sectionsFamily X L).forGeneral_smooth_specializedDivisor_of_generates_pointwise_of_basis'
    hgen b himm

end GenericAlg
end AbelianPetri

/-!
# Generic smoothness of the universal hypersurface `∑ xᵢ fᵢ = 0`, ring level (agent `infbertini`)

`A` smooth over a field `k` of characteristic `0`, `f : ι → A` generating the unit ideal.
`T = A[x]/(∑ fᵢ xᵢ)` is smooth over `A` (Jacobian `∂/∂xⱼ = fⱼ`), hence regular; the generic fibre
over `k[x]` is a localization of `T`, hence regular, hence smooth over the perfect field
`k(x)`; by flat base change of the smooth locus (Stacks 00TG) every prime of `T` over the generic
point of `Spec k[x]` is smooth, and since the smooth locus is open a single nonzero `s ∈ k[x]`
does it: `T` is smooth over `k[x]` at every prime not containing `s`.
-/

open MvPolynomial

universe u

namespace AbelianPetri.CharZeroBertini

/-- Copy of the private `smooth_of_preSubmersive_family_jacobians_span` (Stacks
`Deformation/Examples/Geometric/Smoothing/GenericSmoothness.lean`). -/
theorem smooth_of_family_jacobians_span {R S : Type u}
    [CommRing R] [CommRing S] [Algebra R S]
    {ι σ τ : Type u} [Finite ι] [Finite σ] [Finite τ]
    (P : τ → Algebra.PreSubmersivePresentation R S ι σ)
    (hspan : Ideal.span (Set.range fun i => (P i).jacobian) = ⊤) :
    RingHom.Smooth (algebraMap R S) := by
  have hloc : RingHom.Locally RingHom.IsStandardSmooth (algebraMap R S) := by
    refine ⟨Set.range (fun i => (P i).jacobian), hspan, ?_⟩
    rintro _ ⟨i, rfl⟩
    let T := Localization.Away ((P i).jacobian)
    let : Algebra S T := inferInstance
    let : IsLocalization.Away ((P i).jacobian) T := inferInstance
    let : Algebra R T := inferInstance
    let : IsScalarTower R S T := inferInstance
    let Q : Algebra.SubmersivePresentation S T Unit Unit :=
      Algebra.SubmersivePresentation.localizationAway T ((P i).jacobian)
    let P' := Q.toPreSubmersivePresentation.comp (P i)
    have hunit : IsUnit P'.jacobian := by
      rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
        Algebra.smul_def]
      exact (IsLocalization.Away.algebraMap_isUnit ((P i).jacobian)).mul Q.jacobian_isUnit
    let Q' : Algebra.SubmersivePresentation R T (Unit ⊕ ι) (Unit ⊕ σ) :=
      ⟨P', hunit⟩
    change RingHom.IsStandardSmooth ((algebraMap S T).comp (algebraMap R S))
    rw [← IsScalarTower.algebraMap_eq R S T]
    exact (RingHom.isStandardSmooth_algebraMap).mpr Q'.isStandardSmooth
  exact (RingHom.smooth_iff_locally_isStandardSmooth).2 hloc

section Jacobian

variable {A : Type u} [CommRing A] {ι : Type u} [Fintype ι] (f : ι → A)

/-- `A[x]/(∑ fᵢ xᵢ)`. -/
abbrev ULQ := MvPolynomial ι A ⧸ Ideal.span {Algebra.universalLinearForm f}

/-- Its presentation with one relation. -/
noncomputable def ulPres : Algebra.Presentation A (ULQ f) ι PUnit.{u+1} :=
  (Algebra.Presentation.naive
    (v := fun _ : PUnit.{u + 1} => Algebra.universalLinearForm f)).ofAlgEquiv
    (Ideal.quotientEquivAlgOfEq A (by rw [Set.range_const]))

theorem ulPres_relation (i : PUnit.{u + 1}) :
    (ulPres f).relation i = Algebra.universalLinearForm f := by
  simp [ulPres, Algebra.Presentation.ofAlgEquiv_relation]

theorem ulPres_algebraMap (x : MvPolynomial ι A) :
    algebraMap (ulPres f).Ring (ULQ f) x = Ideal.Quotient.mk _ x := by
  have hval : ∀ i : ι, (ulPres f).val i =
      Ideal.Quotient.mk (Ideal.span {Algebra.universalLinearForm f}) (X i) := by
    intro i
    simp [ulPres, Algebra.Presentation.ofAlgEquiv,
      Algebra.Generators.ofAlgEquiv_val, Algebra.Generators.naive_val]
  rw [Algebra.Generators.algebraMap_apply]
  have h : (MvPolynomial.aeval (ulPres f).val : MvPolynomial ι A →ₐ[A] _) =
      Ideal.Quotient.mkₐ A _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [hval]
  exact DFunLike.congr_fun h x

variable [DecidableEq ι]

/-- `{j} ↪ ι`. -/
def unitEmb (j : ι) : PUnit.{u+1} ↪ ι := ⟨fun _ => j, fun _ _ _ => rfl⟩

/-- The pre-submersive presentation with Jacobian `∂/∂xⱼ`. -/
noncomputable def ulPre (j : ι) : Algebra.PreSubmersivePresentation A (ULQ f) ι PUnit.{u+1} :=
  Algebra.PreSubmersivePresentation.mk (ulPres f) (unitEmb j) (unitEmb j).injective

omit [DecidableEq ι] in
theorem ulPre_jacobian (j : ι) : (ulPre f j).jacobian = algebraMap A (ULQ f) (f j) := by
  classical
  rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Matrix.det_unique,
    Algebra.PreSubmersivePresentation.jacobiMatrix_apply,
    show (ulPre f j).map default = j from rfl,
    show (ulPre f j).relation default = Algebra.universalLinearForm f from
      ulPres_relation f default]
  change algebraMap (ulPres f).Ring (ULQ f) _ = _
  rw [ulPres_algebraMap]
  simp [Algebra.universalLinearForm, Pi.single_apply]
  rfl

omit [DecidableEq ι] in
/-- **`A[x]/(∑ fᵢxᵢ)` is smooth over `A`** when the `fᵢ` generate the unit ideal. -/
theorem smooth_ulq (hf : Ideal.span (Set.range f) = ⊤) : Algebra.Smooth A (ULQ f) := by
  refine RingHom.smooth_algebraMap.mp (smooth_of_family_jacobians_span (fun j => ulPre f j) ?_)
  simp only [ulPre_jacobian]
  have : Set.range (fun j => algebraMap A (ULQ f) (f j)) =
      (algebraMap A (ULQ f)) '' Set.range f := Set.range_comp _ _
  rw [this, ← Ideal.map_span, hf, Ideal.map_top]

end Jacobian

section Generic

/-- **Generic smoothness over a domain with perfect fraction field.** If `T` is a regular ring of
finite presentation over a domain `P` whose fraction field is perfect, then some nonzero `s ∈ P`
has `P → T` smooth at every prime of `T` not containing `s`. -/
theorem exists_smooth_away_of_isRegularRing {P T : Type u} [CommRing P] [IsDomain P]
    [PerfectField (FractionRing P)] [CommRing T] [Algebra P T] [Algebra.FinitePresentation P T]
    [IsRegularRing T] :
    ∃ s : P, s ≠ 0 ∧ ∀ Q : PrimeSpectrum T,
      algebraMap P T s ∉ Q.asIdeal → Q ∈ Algebra.smoothLocus P T := by
  let M := Algebra.algebraMapSubmonoid T (nonZeroDivisors P)
  let F := FractionRing P
  let R := Localization M
  let : Algebra F R := localizationAlgebra (Rₘ := F) (Sₘ := R) (nonZeroDivisors P) T
  have : IsScalarTower P F R := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply P T R x]
    exact (IsLocalization.map_eq (S := F) (Q := R) (T := M)
      (g := algebraMap P T) _ x).symm
  have : Algebra.IsPushout P T F R :=
    Algebra.isPushout_of_isLocalization (nonZeroDivisors P) F T R
  have : IsRegularRing R := IsRegularRing.of_isLocalization M R
  have : Algebra.FinitePresentation F R := by
    have : Algebra.IsPushout P F T R := Algebra.IsPushout.symm inferInstance
    exact Algebra.FinitePresentation.equiv (R := F)
      (A := TensorProduct P F T) (B := R)
      (Algebra.IsPushout.equiv P F T R)
  have : Algebra.Smooth F R := Stacks.RingTheory.SmoothDescent.smooth_of_isRegularRing F R
  have hloc : Algebra.smoothLocus F R = Set.univ :=
    Algebra.smoothLocus_eq_univ_iff.2 inferInstance
  have hcomap := Algebra.smoothLocus_comap_of_isPushout P T F R
  have hdisj : ∀ (Q : Ideal T) (hQ : Q.IsPrime), Disjoint (M : Set T) Q →
      (⟨Q, hQ⟩ : PrimeSpectrum T) ∈ Algebra.smoothLocus P T := by
    intro Q hQ hd
    have hQ' := IsLocalization.isPrime_of_isPrime_disjoint M R Q hQ hd
    have hmem : (⟨Ideal.map (algebraMap T R) Q, hQ'⟩ : PrimeSpectrum R) ∈
        Algebra.smoothLocus F R := by rw [hloc]; trivial
    rw [← hcomap] at hmem
    have heq := IsLocalization.under_map_of_isPrime_disjoint M R hQ hd
    have hpt : (⟨Q, hQ⟩ : PrimeSpectrum T) =
        PrimeSpectrum.comap (algebraMap T R) ⟨_, hQ'⟩ := PrimeSpectrum.ext heq.symm
    rw [hpt]
    exact hmem
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1
    (Algebra.isOpen_smoothLocus (R := P) (A := T)).isClosed_compl
  have hnd : ¬ Disjoint (I : Set T) M := by
    intro hd
    obtain ⟨p, hp, hIp, hpd⟩ := Ideal.exists_le_prime_disjoint I M hd
    have h1 := hdisj p hp hpd.symm
    have h2 : (⟨p, hp⟩ : PrimeSpectrum T) ∈ (Algebra.smoothLocus P T)ᶜ := by
      rw [hI]
      exact hIp
    exact h2 h1
  obtain ⟨t, htI, htM⟩ := Set.not_disjoint_iff.1 hnd
  obtain ⟨s, hs, rfl⟩ := Submonoid.mem_map.1 htM
  refine ⟨s, nonZeroDivisors.ne_zero hs, fun Q hQ => ?_⟩
  by_contra hns
  have hc : Q ∈ (Algebra.smoothLocus P T)ᶜ := hns
  rw [hI] at hc
  exact hQ (hc htI)

set_option linter.unusedDecidableInType false in
/-- `A[x]/(∑ fᵢxᵢ)` is regular when `A` is smooth over a field and the `fᵢ` generate `A`. -/
theorem isRegularRing_ulq {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A]
    [Algebra.Smooth k A] {ι : Type u} [Fintype ι] [DecidableEq ι] (f : ι → A)
    (hf : Ideal.span (Set.range f) = ⊤) : IsRegularRing (ULQ f) := by
  have : Algebra.Smooth A (ULQ f) := smooth_ulq f hf
  have : Algebra.Smooth k (ULQ f) := Algebra.Smooth.comp k A (ULQ f)
  exact Algebra.isRegularRing_of_smooth k (ULQ f)

set_option linter.unusedDecidableInType false in
set_option synthInstance.maxHeartbeats 400000 in
-- instance search through the quotient of the polynomial algebra is long
/-- **Lemma G (ring level, characteristic `0`).** For `A` smooth over a field `k` of
characteristic `0` and `f` generating the unit ideal, `k[x] → A[x]/(∑ fᵢxᵢ)` is smooth at every
prime avoiding some nonzero `s ∈ k[x]`. -/
theorem exists_smooth_away {k : Type u} [Field k] [CharZero k] {A : Type u} [CommRing A]
    [Algebra k A] [Algebra.Smooth k A] {ι : Type u} [Fintype ι] [DecidableEq ι] (f : ι → A)
    (hf : Ideal.span (Set.range f) = ⊤) :
    ∃ s : MvPolynomial ι k, s ≠ 0 ∧ ∀ Q : PrimeSpectrum (ULQ f),
      ((Ideal.Quotient.mk _).comp (MvPolynomial.map (algebraMap k A))) s ∉ Q.asIdeal →
        Q ∈ @Algebra.smoothLocus _ _ _ _
          ((Ideal.Quotient.mk _).comp (MvPolynomial.map (algebraMap k A))).toAlgebra := by
  let : Algebra (MvPolynomial ι k) (ULQ f) :=
    ((Ideal.Quotient.mk _).comp (MvPolynomial.map (algebraMap k A))).toAlgebra
  have : Algebra.Smooth A (ULQ f) := smooth_ulq f hf
  have : Algebra.Smooth k (ULQ f) := Algebra.Smooth.comp k A (ULQ f)
  have : IsRegularRing (ULQ f) := Algebra.isRegularRing_of_smooth k (ULQ f)
  have : IsScalarTower k (MvPolynomial ι k) (ULQ f) :=
    IsScalarTower.of_algebraMap_eq (R := k) (S := MvPolynomial ι k) (A := ULQ f) fun x => by
      change _ = Ideal.Quotient.mk _ (MvPolynomial.map _ (MvPolynomial.C x))
      rw [MvPolynomial.map_C]
      rfl
  have : Algebra.FiniteType (MvPolynomial ι k) (ULQ f) :=
    Algebra.FiniteType.of_restrictScalars_finiteType k _ _
  have : Algebra.FinitePresentation (MvPolynomial ι k) (ULQ f) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have : CharZero (FractionRing (MvPolynomial ι k)) :=
    charZero_of_injective_ringHom (IsFractionRing.injective (MvPolynomial ι k) _)
  exact exists_smooth_away_of_isRegularRing

end Generic

section Scheme

open AlgebraicGeometry CategoryTheory Stacks.Bertini

universe v

variable (D : FamilyDivisors.{u, v})

/-- The chart ring `Γ(U)` of a smooth `X` is smooth over `k`. -/
theorem smooth_chartRingHom [Smooth D.toBase] (U : D.X.Opens) [IsAffine U.toScheme] :
    (FamilyDivisors.chartRingHom (D := D) U).Smooth := by
  have hcomp : FamilyDivisors.chartRingHom (D := D) U =
      ((U.ι ≫ D.toBase).appTop).hom.comp ((Scheme.ΓSpecIso (.of D.k)).inv).hom := rfl
  rw [hcomp]
  have h1 : (((U.ι ≫ D.toBase).appTop).hom).Smooth :=
    HasRingHomProperty.appTop @Smooth (U.ι ≫ D.toBase) inferInstance
  exact RingHom.Smooth.comp (RingHom.Smooth.of_bijective
    (f := ((Scheme.ΓSpecIso (.of D.k)).inv).hom)
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of D.k)).inv)) h1

/-- On a chart, a base-point-free system has chart equations generating the unit ideal. -/
theorem span_chartEquationIndex (hbpf : D.commonZeroSet = ∅) (c : D.Chart) :
    Ideal.span (Set.range (D.chartEquationIndex c.U c.triv)) = ⊤ := by
  rw [FamilyDivisors.range_chartEquationIndex]
  by_contra hne
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  let x : c.U.toScheme := c.U.toScheme.isoSpec.inv ⟨m, hm.isPrime⟩
  have hxm : c.U.toScheme.toSpecΓ x = ⟨m, hm.isPrime⟩ := by
    rw [← Scheme.isoSpec_hom]
    change (c.U.toScheme.isoSpec.inv ≫ c.U.toScheme.isoSpec.hom) _ = _
    rw [Iso.inv_hom_id]
    rfl
  have hx : x ∈ c.U.toScheme.zeroLocus (U := ⊤)
      ((Ideal.span (Set.range (D.chartEquation c.triv)) : Ideal _) : Set Γ(c.U.toScheme, ⊤)) := by
    rw [← Scheme.toSpecΓ_preimage_zeroLocus]
    change c.U.toScheme.toSpecΓ x ∈ (PrimeSpectrum.zeroLocus
      ((Ideal.span (Set.range (D.chartEquation c.triv)) : Ideal Γ(c.U.toScheme, ⊤)) :
        Set Γ(c.U.toScheme, ⊤)) : Set (PrimeSpectrum Γ(c.U.toScheme, ⊤)))
    rw [hxm]
    exact hle
  have h := FamilyDivisors.image_zeroLocus_subset_commonZeroSet c.triv ⟨x, hx, rfl⟩
  rw [hbpf] at h
  exact h

/-- The ring of `H_univ` over a chart is regular. -/
theorem isRegularRing_chart [Smooth D.toBase] (hbpf : D.commonZeroSet = ∅) (c : D.Chart) :
    IsRegularRing Γ(D.universalDivisorScheme, D.chartDivisorOpen c.U) := by
  let : Algebra D.k Γ(c.U.toScheme, ⊤) := (FamilyDivisors.chartRingHom c.U).toAlgebra
  have : Algebra.Smooth D.k Γ(c.U.toScheme, ⊤) :=
    RingHom.smooth_algebraMap.1 (smooth_chartRingHom D c.U)
  classical
  have h : IsRegularRing (MvPolynomial D.basisIndex Γ(c.U.toScheme, ⊤) ⧸
      Ideal.span {∑ j, MvPolynomial.C (D.chartEquationIndex c.U c.triv j) * MvPolynomial.X j}) :=
    isRegularRing_ulq (k := D.k) _ (span_chartEquationIndex D hbpf c)
  exact IsRegularRing.of_ringEquiv (D.chartSubschemeΓEquiv c.U c.triv).symm

/-- **Generic smoothness of `H_univ → 𝔸^r` (characteristic `0`).** For a base-point-free system
on a quasi-compact smooth `X` over a field of characteristic `0`, the universal family is smooth
over a nonempty basic open `D(d)` of the parameter space. -/
theorem exists_basicOpen_subset_smoothLocus [Smooth D.toBase] [CharZero D.k] [CompactSpace D.X]
    (hbpf : D.commonZeroSet = ∅) :
    ∃ d : Γ(D.parameterBase, ⊤), d ≠ 0 ∧
      (D.universalFamilyMap ⁻¹ᵁ D.parameterBase.basicOpen d : Set D.universalDivisorScheme) ⊆
        D.universalFamilyMap.smoothLocus := by
  have := D.locallyOfFinitePresentation_universalFamilyMap
  have : IsDomain Γ(D.parameterBase, ⊤) :=
    Function.Injective.isDomain D.parameterBaseΓEquiv.symm.toRingHom
      D.parameterBaseΓEquiv.symm.injective
  have : CharZero Γ(D.parameterBase, ⊤) :=
    charZero_of_injective_ringHom (f := D.parameterBaseΓEquiv.toRingHom)
      D.parameterBaseΓEquiv.injective
  have : CharZero (FractionRing Γ(D.parameterBase, ⊤)) :=
    charZero_of_injective_ringHom (IsFractionRing.injective Γ(D.parameterBase, ⊤) _)
  have hs : ∀ c : D.Chart, ∃ s : Γ(D.parameterBase, ⊤), s ≠ 0 ∧
      ∀ (z : D.universalDivisorScheme) (hz : z ∈ D.chartDivisorOpen c.U),
        D.universalFamilyMap z ∈ D.parameterBase.basicOpen s →
          z ∈ D.universalFamilyMap.smoothLocus := by
    intro c
    have hV := D.isAffineOpen_chartDivisorOpen c.U
    let : Algebra Γ(D.parameterBase, ⊤) Γ(D.universalDivisorScheme, D.chartDivisorOpen c.U) :=
      (D.universalFamilyMap.appLE ⊤ (D.chartDivisorOpen c.U) le_top).hom.toAlgebra
    have : Algebra.FinitePresentation Γ(D.parameterBase, ⊤)
        Γ(D.universalDivisorScheme, D.chartDivisorOpen c.U) :=
      HasRingHomProperty.appLE @LocallyOfFinitePresentation D.universalFamilyMap inferInstance
        ⟨⊤, isAffineOpen_top _⟩ ⟨_, hV⟩ le_top
    have := isRegularRing_chart D hbpf c
    obtain ⟨s, hs0, hs⟩ := exists_smooth_away_of_isRegularRing (P := Γ(D.parameterBase, ⊤))
      (T := Γ(D.universalDivisorScheme, D.chartDivisorOpen c.U))
    refine ⟨s, hs0, fun z hz hzs => ?_⟩
    rw [Scheme.Hom.mem_smoothLocus,
      formallySmooth_stalkMap_iff ⊤ (isAffineOpen_top _) _ hV le_top hz]
    apply hs
    intro hmem
    have e := Scheme.basicOpen_appLE D.universalFamilyMap (D.chartDivisorOpen c.U) ⊤ le_top s
    have h1 : z ∈ D.universalDivisorScheme.basicOpen
        (algebraMap Γ(D.parameterBase, ⊤) Γ(D.universalDivisorScheme, D.chartDivisorOpen c.U) s) :=
      (congrArg (z ∈ ·) e).mpr ⟨hz, hzs⟩
    have h3 : hV.primeIdealOf ⟨z, hz⟩ ∈ hV.fromSpec ⁻¹ᵁ D.universalDivisorScheme.basicOpen
        (algebraMap Γ(D.parameterBase, ⊤) Γ(D.universalDivisorScheme, D.chartDivisorOpen c.U) s) :=
      (Scheme.Hom.mem_preimage _).2 (by rw [hV.fromSpec_primeIdealOf]; exact h1)
    have h2 := (congrArg (hV.primeIdealOf ⟨z, hz⟩ ∈ ·) (hV.fromSpec_preimage_basicOpen
      (algebraMap Γ(D.parameterBase, ⊤)
        Γ(D.universalDivisorScheme, D.chartDivisorOpen c.U) s))).mp h3
    exact h2 hmem
  classical
  choose s hs0 hs using hs
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun c : D.Chart => (c.U : Set D.X))
    (fun c => c.U.isOpen) (by
      intro x _
      obtain ⟨c, -, hx⟩ := D.exists_chart_le ⊤ x trivial
      exact Set.mem_iUnion.2 ⟨c, hx⟩)
  refine ⟨∏ c ∈ F, s c, Finset.prod_ne_zero_iff.2 fun c _ => hs0 c, fun z hz => ?_⟩
  obtain ⟨c, hcF, hxc⟩ : ∃ c ∈ F,
      (𝔸(D.basisIndex; D.X) ↘ D.X) (D.universalDivisor.subschemeι z) ∈ c.U := by
    have := hF (Set.mem_univ ((𝔸(D.basisIndex; D.X) ↘ D.X) (D.universalDivisor.subschemeι z)))
    simpa using this
  have hzc : z ∈ D.chartDivisorOpen c.U := by
    change D.universalDivisor.subschemeι z ∈ (D.chartOpen c.U : D.parameterSpace.Opens)
    rw [FamilyDivisors.chartOpen_coe]
    exact hxc
  apply hs c z hzc
  have hz' : D.universalFamilyMap z ∈ D.parameterBase.basicOpen (∏ c ∈ F, s c) := hz
  rw [← Finset.mul_prod_erase F s hcF, Scheme.basicOpen_mul] at hz'
  exact hz'.1

/-- **Bertini in characteristic `0` for a base-point-free linear system** (no immersion
hypothesis): a general member of a base-point-free system on a smooth quasi-compact `X` over a
field of characteristic `0` is smooth. -/
theorem forGeneral_smooth_of_charZero [Smooth D.toBase] [CharZero D.k] [CompactSpace D.X]
    (hgen : D.Generates) :
    D.ForGeneral (fun K _ _ w =>
      ∀ a : Fin (Module.finrank D.k D.V) → K,
        w = ∑ i, TensorProduct.tmul D.k (D.basis i) (a i) →
          Smooth ((D.specializedDivisor K a).subschemeι ≫ D.baseChangeToSpec K)) := by
  obtain ⟨d, hd0, hd⟩ :=
    exists_basicOpen_subset_smoothLocus D (D.commonZeroSet_eq_empty_of_generates hgen)
  have := D.locallyOfFinitePresentation_universalFamilyMap
  refine D.smooth_specializedDivisor_forGeneral _ ?_ hd
  have := D.isIntegral_parameterBase
  rw [Set.nonempty_iff_ne_empty]
  intro h
  have hbot : D.parameterBase.basicOpen d = ⊥ :=
    TopologicalSpace.Opens.ext (h.trans TopologicalSpace.Opens.coe_bot.symm)
  exact hd0 ((Scheme.isNilpotent_iff_basicOpen_eq_bot d).2 hbot).eq_zero

end Scheme

end AbelianPetri.CharZeroBertini

namespace AbelianPetri
namespace GenericAlg

open AlgebraicGeometry CategoryTheory

variable {X : Over (Spec (.of ℂ))} {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

/-- **Bertini for a base-point-free `|L|` on the abelian surface** (characteristic `0`, no
immersion hypothesis): if `|L|` has no base points, the generic `C_t` is a smooth projective curve
of genus `n + 1`. -/
theorem genericSmoothCurve_of_generates [GrpObj X] [IsAbelianVariety ℂ X]
    (hdim : topologicalKrullDim X.left = 2) (hamp : Scheme.Modules.IsAmple X.left L)
    {n : ℕ} (hn : 1 ≤ n) (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hgen : have := finiteDimensional_globalSections hn hh0; (sectionsFamily X L).Generates) :
    Generically X L n (fun t => IsSmoothCurveOfGenus X L t (n + 1)) := by
  have := finiteDimensional_globalSections hn hh0
  refine genericSmoothCurve_of_genericSmoothMember X hdim L hamp n hn hh0 ?_
  refine genericSmoothMember_of_forGeneral hn hh0 ?_
  have : Smooth (sectionsFamily X L).toBase := smooth_hom X
  have : CompactSpace (sectionsFamily X L).X :=
    QuasiCompact.compactSpace_of_compactSpace X.hom
  exact CharZeroBertini.forGeneral_smooth_of_charZero (sectionsFamily X L) hgen

end GenericAlg
end AbelianPetri

namespace AbelianPetri

open AlgebraicGeometry CategoryTheory

/-- **`|L|` has no base points** (the sections of `L` generate it). For a `(1, n)` polarisation
with `NS = ℤL` this holds for `n ≥ 3`; for `n = 2` there are 4 base points. -/
def LinearSystemBasePointFree (X : Over (Spec (.of ℂ))) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] : Prop :=
  ∀ [FiniteDimensional ℂ (Stacks.Bertini.globalSections ℂ X.hom L)],
    (GenericAlg.sectionsFamily X L).Generates

/-- **Bertini for `|L|`**, as left: `|L|` base-point-free for `n ≥ 3`, and the generic curve
smooth for `n = 2` (base points). -/
def BertiniInput (X : Over (Spec (.of ℂ))) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ) : Prop :=
  (3 ≤ n → LinearSystemBasePointFree X L) ∧ (n = 2 → InfBN.SmoothGenerically X L n)

/-- `SmoothGenerically` from `BertiniInput` (`GenericAlg.genericSmoothCurve_of_generates`). -/
theorem smoothGenerically_of_bertiniInput (X : Over (Spec (.of ℂ))) [GrpObj X]
    [IsAbelianVariety ℂ X] (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L)
    (n : ℕ) (hn : 2 ≤ n) (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (h : BertiniInput X L n) : InfBN.SmoothGenerically X L n := by
  rcases Nat.lt_or_ge n 3 with h2 | h3
  · exact h.2 (by omega)
  · have hn1 : 1 ≤ n := by omega
    have := GenericAlg.finiteDimensional_globalSections hn1 hh0
    exact GenericAlg.genericSmoothCurve_of_generates hdim hamp hn1 hh0 (h.1 h3)

/-- The 4 named statements left, Bertini reduced to base-point-freeness for `n ≥ 3`. -/
def SurfaceBackground55 (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ) : Prop :=
  CanSeq.CokernelClass X L ∧ BertiniInput X L n ∧ InfBN.SardStep X L n ∧
    InfBN.Pareschi18Normal X L n

/-- **The thesis's theorem from 4 named statements**, Bertini proved in characteristic `0`. -/
theorem mainTheorem_of_55
    (hX : ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
      topologicalKrullDim X.left = 2 →
      ∀ (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L],
      Scheme.Modules.IsAmple X.left L →
      ∀ n : ℕ, 2 ≤ n → Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n →
      (∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) →
      SurfaceBackground55 X L n) :
    MainTheorem :=
  mainTheorem_of_54 fun X _ _ hdim L _ hamp n hn hh0 hNS => by
    obtain ⟨hc, hb, hsard, hp⟩ := hX X hdim L hamp n hn hh0 hNS
    exact ⟨hc, smoothGenerically_of_bertiniInput X hdim L hamp n hn hh0 hb, hsard, hp⟩

end AbelianPetri
