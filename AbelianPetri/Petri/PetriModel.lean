/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.KLFirstOrder
import AbelianPetri.Petri.StratumLocal

/-!
# `PetriClosedOnStratum` from a local Petri matrix model

* `PetriMatrixModel X L n` (named): near every point of an atlas, finitely many reduced pieces
  `((A'/J)_h)_red` covering the `h⁰ = r + 1` points, and on each a matrix whose value at a
  `ℂ`-point is injective iff the Petri map of the fibre is.
* `petriLocal_of_model`: proved, `PetriMatrixModel → OnStratumLocal … PetriFailsAt`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

set_option synthInstance.maxHeartbeats 200000

namespace AbelianPetri
namespace Sard

open InfBN Stacks.Zeta

variable {X : Over (Spec (.of ℂ))} {L : X.left.Modules} {n : ℕ}

namespace PetriModel

/-! ### Algebra of a piece -/

/-- Every element of the piece ring is a fraction `a / g^k`. -/
theorem exists_mul_pow_eq {A : Type} [CommRing A] (I : Ideal A) (g : A)
    (y : Realize.pieceRing I g) :
    ∃ (a : A) (k : ℕ), y * Realize.pieceMap I g g ^ k = Realize.pieceMap I g a := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨⟨p, ⟨_, k, rfl⟩⟩, hp⟩ :=
    IsLocalization.surj (Submonoid.powers (Ideal.Quotient.mk I g)) z
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective p
  refine ⟨a, k, ?_⟩
  simp only at hp
  change Ideal.Quotient.mk _ z *
      (Ideal.Quotient.mk _ (algebraMap (A ⧸ I) _ (Ideal.Quotient.mk I g))) ^ k =
    Ideal.Quotient.mk _ (algebraMap (A ⧸ I) _ (Ideal.Quotient.mk I a))
  rw [← map_pow, ← map_pow, ← map_mul, hp]

/-- A point of the piece kills an ideal of the piece ring iff the point of the chart kills its
contraction. -/
theorem kills_iff_kills_comap {A : Type} [CommRing A] (I : Ideal A) (g : A)
    (N : Ideal (Realize.pieceRing I g)) (ρ : Realize.pieceRing I g →+* ℂ) :
    (∀ y ∈ N, ρ y = 0) ↔
      ∀ a ∈ N.comap (Realize.pieceMap I g), ρ.comp (Realize.pieceMap I g) a = 0 := by
  constructor
  · intro h a ha
    exact h _ ha
  · intro h y hy
    obtain ⟨a, k, hak⟩ := exists_mul_pow_eq I g y
    have ha : a ∈ N.comap (Realize.pieceMap I g) := by
      rw [Ideal.mem_comap, ← hak]
      exact N.mul_mem_right _ hy
    have h0 := h a ha
    rw [RingHom.comp_apply, ← hak, map_mul, map_pow] at h0
    have hg : ρ (Realize.pieceMap I g g) ≠ 0 := (Realize.pieceMap_spec I g ρ).2
    exact (mul_eq_zero.1 h0).resolve_right (pow_ne_zero _ hg)

/-- Over `ℂ`: a matrix map fails to be injective iff the point kills the maximal minors. -/
theorem not_injective_iff_minors {B : Type} [CommRing B] {a b : ℕ} (M : Matrix (Fin b) (Fin a) B)
    (ρ : B →+* ℂ) :
    ¬ Function.Injective (M.map ρ).mulVecLin ↔ ∀ y ∈ _root_.minorIdeal M a, ρ y = 0 := by
  have h := BNCutA.le_finrank_ker_iff M ρ 0
  rw [Nat.sub_zero] at h
  rw [← h, ← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  omega

end PetriModel

/-! ### The local chart statement and the matrix model -/

variable (X L n) in
/-- **The Petri matrix model** (named, true): near every point of an atlas there is an affine open
`Spec A'`, finitely many reduced pieces `((A'/J_i)_{h_i})_red` containing every `ℂ`-point with
`h⁰ = r + 1`, and on each piece a matrix `M_i` such that, at every `ℂ`-point `ρ` of the piece with
`h⁰ = r + 1`, `M_i(ρ)` is injective iff the Petri map of the fibre `(C_c, 𝒪(D), K)` is, for every
divisor `D` of the fibre and every canonical `K`.

(On the reduced `h⁰ = r + 1` stratum, `π_*𝒜` and `π_*(ω ⊗ 𝒜^∨)` are locally free of ranks `r + 1`
and `r + 1 - d + n`, `π_*ω` of rank `n + 1`, all commuting with base change; `M_i` is the matrix of
`π_*𝒜 ⊗ π_*(ω ⊗ 𝒜^∨) → π_*ω` in local frames.) -/
def PetriMatrixModel : Prop :=
  ∀ (b : Fin n → Γ(L, ⊤)) (r d : ℕ) (A : PicardAtlas X L n b d) (x : A.W),
    ∃ (A' : Type) (_ : CommRing A') (U : Spec (.of A') ⟶ A.W) (_ : IsOpenImmersion U),
      x ∈ Set.range U.base ∧
      ∃ (κ : Type) (_ : Fintype κ) (J : κ → Ideal A') (h : κ → A') (m k : κ → ℕ)
        (M : ∀ i, Matrix (Fin (m i)) (Fin (k i)) (Realize.pieceRing (J i) (h i))),
        (∀ φ : A' →+* ℂ, Spec.map (CommRingCat.ofHom φ) ≫ U ≫ A.s = 𝟙 _ →
          Module.finrank ℂ (cohomologyOverField ℂ
            (pullback.snd (pullback.snd (univQ b) A.p) (Spec.map (CommRingCat.ofHom φ) ≫ U))
            ((Scheme.Modules.pullback (pullback.fst (pullback.snd (univQ b) A.p)
              (Spec.map (CommRingCat.ofHom φ) ≫ U))).obj A.𝒜) 0) = r + 1 →
          ∃ i, (∀ y ∈ J i, φ y = 0) ∧ φ (h i) ≠ 0) ∧
        ∀ (i : κ) (ρ : Realize.pieceRing (J i) (h i) →+* ℂ),
          Spec.map (CommRingCat.ofHom (ρ.comp (Realize.pieceMap (J i) (h i)))) ≫ U ≫ A.s = 𝟙 _ →
          Module.finrank ℂ (cohomologyOverField ℂ
            (pullback.snd (pullback.snd (univQ b) A.p)
              (Spec.map (CommRingCat.ofHom (ρ.comp (Realize.pieceMap (J i) (h i)))) ≫ U))
            ((Scheme.Modules.pullback (pullback.fst (pullback.snd (univQ b) A.p)
              (Spec.map (CommRingCat.ofHom (ρ.comp (Realize.pieceMap (J i) (h i)))) ≫ U))).obj
                A.𝒜) 0) = r + 1 →
          ∀ c : Fin n → ℂ,
            (Spec.map (CommRingCat.ofHom (ρ.comp (Realize.pieceMap (J i) (h i)))) ≫ U) ≫ A.p =
              evalPt c →
            ∀ [IsProper (curveOf X L (comb X L b c))] [Smooth (curveOf X L (comb X L b c))]
              [IsCurve ℂ (curveOf X L (comb X L b c))]
              [IsLocallyNoetherian
                (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme]
              (D K : ClosedPoint
                (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme →₀ ℤ),
              FibreIs X L n A.p A.𝒜 c
                (Spec.map (CommRingCat.ofHom (ρ.comp (Realize.pieceMap (J i) (h i)))) ≫ U) D →
              IsCanonicalDivisor (curveOf X L (comb X L b c)) K →
              (Function.Injective (petriMap (curveOf X L (comb X L b c)) D K) ↔
                Function.Injective ((M i).map ρ).mulVecLin)

/-- **Petri failure is locally a finite union of `V(I) ∩ D(g)` on the stratum** (proved from the
matrix model): `I_i = J_i + (maximal minors of M_i)ᶜ`, `g_i = h_i`. -/
theorem petriLocal_of_model (hM : PetriMatrixModel X L n) (b : Fin n → Γ(L, ⊤)) (r d : ℕ)
    (A : PicardAtlas X L n b d) :
    StratumLocal.OnStratumChartsLocal A r (PetriFailsAt X L n A.p A.𝒜) := by
  intro x
  obtain ⟨A', _, U, _, hx, κ, _, J, h, m, k, M, hcov, hmod⟩ := hM b r d A x
  refine ⟨A', inferInstance, U, inferInstance, hx, κ, inferInstance,
    fun i => J i ⊔ (_root_.minorIdeal (M i) (k i)).comap (Realize.pieceMap (J i) (h i)), h,
    fun φ hgood => ?_⟩
  obtain ⟨hφ', hh⟩ := hgood
  have hφ : Spec.map (CommRingCat.ofHom φ) ≫ U ≫ A.s = 𝟙 _ := by
    rw [← Category.assoc]; exact hφ'
  constructor
  · rintro ⟨c, hc, i1, i2, i3, i4, D, K, hF, hK, hni⟩
    obtain ⟨i, hi1, hi2⟩ := hcov φ hφ hh
    obtain ⟨ρ, rfl⟩ := Realize.pieceMap_lift (J i) (h i) φ hi1 hi2
    have hiff := hmod i ρ hφ hh c hc D K hF hK
    have hnM : ¬ Function.Injective ((M i).map ρ).mulVecLin := fun hinj => hni (hiff.2 hinj)
    have hkill := (PetriModel.not_injective_iff_minors (M i) ρ).1 hnM
    refine ⟨i, fun y hy => ?_, hi2⟩
    obtain ⟨y1, hy1, y2, hy2, rfl⟩ := Submodule.mem_sup.1 hy
    rw [map_add, hi1 y1 hy1, zero_add]
    exact (PetriModel.kills_iff_kills_comap (J i) (h i) _ ρ).1 hkill y2 hy2
  · rintro ⟨i, hi1, hi2⟩
    have hJ : ∀ y ∈ J i, φ y = 0 := fun y hy => hi1 y (Ideal.mem_sup_left hy)
    obtain ⟨ρ, rfl⟩ := Realize.pieceMap_lift (J i) (h i) φ hJ hi2
    have hkill : ∀ y ∈ _root_.minorIdeal (M i) (k i), ρ y = 0 :=
      (PetriModel.kills_iff_kills_comap (J i) (h i) _ ρ).2
        fun a ha => hi1 a (Ideal.mem_sup_right ha)
    have hnM := (PetriModel.not_injective_iff_minors (M i) ρ).2 hkill
    obtain ⟨c, hc⟩ := exists_evalPt
      (Spec.map (CommRingCat.ofHom (ρ.comp (Realize.pieceMap (J i) (h i)))) ≫ U ≫ A.p)
      (by rw [Category.assoc, Category.assoc, A.hover]; exact hφ)
    have hc' : (Spec.map (CommRingCat.ofHom (ρ.comp (Realize.pieceMap (J i) (h i)))) ≫ U) ≫
        A.p = evalPt c := by
      rw [Category.assoc]; exact hc
    obtain ⟨-, i1, i2, i3, i4, D, -, hF⟩ := A.fibre c _ hφ' hc'
    obtain ⟨K, hK⟩ := exists_isCanonicalDivisor (curveOf X L (comb X L b c))
    have hiff := hmod i ρ hφ hh c hc' D K hF hK
    exact ⟨c, hc', i1, i2, i3, i4, D, K, hF, hK, fun hinj => hnM (hiff.1 hinj)⟩

/-- **`PetriClosedOnStratum` from the matrix model** (proved; the patching is
`StratumLocal.onStratumCharts_of_local`). -/
theorem petriClosedOnStratum_of_model (hM : PetriMatrixModel X L n) :
    PetriClosedOnStratum X L n :=
  fun b r d A => StratumLocal.onStratumCharts_of_local (petriLocal_of_model hM b r d A)

/-! ### The canonical divisor matters only through its class -/

section CurveAlgebra

open TensorProduct

variable {C : Scheme.{0}} (g : C ⟶ Spec (.of ℂ)) [IsProper g] [Smooth g] [IsCurve ℂ g]
  [IsLocallyNoetherian C]

theorem divDeg_add' (D E : ClosedPoint C →₀ ℤ) : divDeg (D + E) = divDeg D + divDeg E := by
  unfold divDeg
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]

/-- A divisor of degree `0` with a non-zero section is principal: `E + div f = 0`. -/
theorem exists_add_divOf_eq_zero (E : ClosedPoint C →₀ ℤ) (hdeg : divDeg E = 0)
    (hh : h0 g E ≠ 0) : ∃ (f : C.functionField) (hf : f ≠ 0), E + divOf g hf = 0 := by
  letI := ffAlg g
  have : IsIntegral C := inferInstance
  have hne : rrSpace g E ≠ ⊥ := by
    intro hb
    apply hh
    unfold AbelianPetri.h0
    rw [hb]
    exact finrank_bot ℂ _
  obtain ⟨f, hfm, hf⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨f, hf, ?_⟩
  have hnn : ∀ x, 0 ≤ (E + divOf g hf) x := by
    intro x
    rcases (mem_rrSpace g).1 hfm with h | h
    · exact absurd h hf
    · have := h x
      simp only [Finsupp.coe_add, Pi.add_apply, divOf_apply]
      omega
  have hd : divDeg (E + divOf g hf) = 0 := by rw [divDeg_add_divOf, hdeg]
  unfold divDeg Finsupp.sum at hd
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hnn x)).1 hd
  ext x
  by_cases hx : x ∈ (E + divOf g hf).support
  · exact hz x hx
  · exact Finsupp.notMem_support_iff.1 hx

/-- Twisting `K` by a principal divisor does not change the injectivity of the Petri map. -/
theorem petriMap_canonical_add_divOf_injective_iff (D K : ClosedPoint C →₀ ℤ)
    {f : C.functionField} (hf : f ≠ 0) :
    Function.Injective (petriMap g D (K + divOf g hf)) ↔ Function.Injective (petriMap g D K) := by
  letI := ffAlg g
  have hK : ∀ a, a ∈ rrSpace g (K + divOf g hf - D) ↔ f * a ∈ rrSpace g (K - D) := by
    intro a
    have e : K + divOf g hf - D = K - D + divOf g hf := by abel
    rw [e]
    exact mem_rrSpace_add_divOf_iff g hf a
  let γ := mulRREquiv hf (rrSpace g (K + divOf g hf - D)) (rrSpace g (K - D)) hK
  have hcomp : LinearMap.mulLeft ℂ f ∘ₗ petriMap g D (K + divOf g hf) =
      petriMap g D K ∘ₗ (TensorProduct.congr (LinearEquiv.refl ℂ _) γ).toLinearMap := by
    apply TensorProduct.ext'
    intro a b
    simp only [petriMap, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      TensorProduct.congr_tmul, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
      Submodule.subtype_apply, LinearMap.mul_apply', LinearMap.mulLeft_apply,
      LinearEquiv.refl_apply]
    change f * ((a : C.functionField) * b) = a * (f * b)
    ring
  have hinj : Function.Injective (LinearMap.mulLeft ℂ f) := fun a b h => mul_left_cancel₀ hf h
  have h1 : Function.Injective (petriMap g D (K + divOf g hf)) ↔
      Function.Injective (LinearMap.mulLeft ℂ f ∘ₗ petriMap g D (K + divOf g hf)) := by
    rw [LinearMap.coe_comp]
    exact (Function.Injective.of_comp_iff hinj _).symm
  rw [h1, hcomp, LinearMap.coe_comp, LinearEquiv.coe_coe, EquivLike.injective_comp]

/-- A numerically canonical divisor is a dualizing divisor plus a principal one. -/
theorem exists_eq_add_divOf_of_isCanonicalDivisor {K Kω : ClosedPoint C →₀ ℤ}
    (hK : IsCanonicalDivisor g K) (hω : IsDualizingDivisor g Kω) :
    ∃ (f : C.functionField) (hf : f ≠ 0), Kω = K + divOf g hf := by
  have hωc := isCanonicalDivisor_of_isDualizingDivisor g hω
  have hrr := h0_sub_h0_canonical g hω K
  rw [hK.1, hK.2] at hrr
  have hh : h0 g (Kω - K) ≠ 0 := by omega
  have hdeg : divDeg (Kω - K) = 0 := by
    have h := divDeg_add' (Kω - K) K
    rw [sub_add_cancel, hωc.1, hK.1] at h
    omega
  obtain ⟨f, hf, he⟩ := exists_add_divOf_eq_zero g (Kω - K) hdeg hh
  have hf' : f⁻¹ ≠ 0 := inv_ne_zero hf
  refine ⟨f⁻¹, hf', ?_⟩
  have hinv : divOf g hf' + divOf g hf = 0 := by
    ext x
    simp only [Finsupp.coe_add, Pi.add_apply, divOf_apply, Finsupp.coe_zero, Pi.zero_apply]
    have : IsIntegral C := inferInstance
    have h := Scheme.ord_mul (x := x.1) hf' hf
    rw [inv_mul_cancel₀ hf] at h
    have h1 : C.ord (1 : C.functionField) x.1 = 0 := by
      have h2 := Scheme.ord_mul (x := x.1) (one_ne_zero (α := C.functionField)) one_ne_zero
      rw [one_mul] at h2
      omega
    omega
  have e1 : Kω = K - divOf g hf := by rw [← sub_eq_zero]; rw [← he]; abel
  rw [e1]
  have e2 : divOf g hf' = - divOf g hf := eq_neg_of_add_eq_zero_left hinv
  rw [e2]; abel

/-- **Petri injectivity does not depend on the canonical divisor** (proved): two numerically
canonical divisors are linearly equivalent (Riemann–Roch and duality: `h⁰(K_ω - K) = 1`,
`deg = 0`). -/
theorem petriMap_injective_iff_of_isCanonicalDivisor (D : ClosedPoint C →₀ ℤ)
    {K K' : ClosedPoint C →₀ ℤ} (hK : IsCanonicalDivisor g K) (hK' : IsCanonicalDivisor g K') :
    Function.Injective (petriMap g D K) ↔ Function.Injective (petriMap g D K') := by
  obtain ⟨Kω, hω⟩ := exists_isDualizingDivisor g
  obtain ⟨f, hf, e⟩ := exists_eq_add_divOf_of_isCanonicalDivisor g hK hω
  obtain ⟨f', hf', e'⟩ := exists_eq_add_divOf_of_isCanonicalDivisor g hK' hω
  rw [← petriMap_canonical_add_divOf_injective_iff g D K hf, ← e,
    ← petriMap_canonical_add_divOf_injective_iff g D K' hf', ← e']

end CurveAlgebra


end Sard
end AbelianPetri
