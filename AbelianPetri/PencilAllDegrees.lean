/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Petri.MainProof
import AbelianPetri.Sanity

/-!
# Pencils in the excluded degree `g - 1`, conditional on Claim T

The main theorem (`mainTheorem`) gives the Petri property on the generic curve of `|L|` in every
degree `d ≠ g - 1`. This file treats pencils (`r = 1`) in the excluded degree `d = g - 1`.

**`ClaimT` is a hypothesis. It is not proved in Lean.** It is proved only on paper, in
`paper/degree-g-1.pdf`. Everything else in this file is proved, and `petri_pencils_all_degrees`
is a theorem *conditional on* `ClaimT`: it takes `ClaimT` as an explicit argument.

## Content

* `petriMap_injective_of_basePointFree_pencil` (base-point-free pencil trick): if `|D|` is a
  base-point-free pencil and `L(K - 2D) = 0`, the Petri map of `D` is injective. An element of
  the kernel is `s₁ ⊗ a + s₂ ⊗ b` with `s₁ a + s₂ b = 0`; `h = a / s₂ = -b / s₁` multiplies
  `L(D)` into `L(K - D)`, and at each point some section of `D` has order exactly `-D`, so
  `h ∈ L(K - 2D)`.
* `rrSpace_eq_bot_of_petriMap_injective` (the converse, no base-point hypothesis): for
  `h⁰(D) = 2`, a nonzero `h ∈ L(K - 2D)` gives the nonzero kernel element
  `s₁ ⊗ h s₂ - s₂ ⊗ h s₁`.
* `NoThetaPencil f`: if `2 deg D = deg K` and `h⁰(K - 2D) ≠ 0` (that is, `K ∼ 2D`: `D` is a
  theta-characteristic), then `h⁰(D) ≤ 1`.
* `petriCondition_pencil_of_noThetaPencil`: on a curve, Petri for pencils in degree `g - 1`
  from Petri for pencils in lower degrees and `NoThetaPencil`. Base points are removed with
  `basePointRemoval` and `petri_of_removal` (the thesis's reduction, p. 8): the base-point-free
  part has degree `< g - 1`, where the lower degrees apply, or `D` is base-point free of degree
  `g - 1`, where the pencil trick and `NoThetaPencil` apply.
* `h0_eq_zero_of_petriCondition_pencil`: conversely Petri for pencils in degree `g - 1` gives
  `NoThetaPencil` for the divisors with `h⁰(D) = 2`, so the hypothesis is not stronger than
  what is needed for pencils.
* `ClaimT` (hypothesis): `NoThetaPencil` on the generic curve of `|L|`.
* `petri_pencils_all_degrees`: `ClaimT` implies the Petri property for pencils in every degree
  on the generic curve of `|L|`.
-/

open AlgebraicGeometry CategoryTheory TensorProduct Stacks.Zeta

universe u

namespace AbelianPetri

/-! ### Linear algebra -/

/-- Every tensor over a two-dimensional first factor is `b₀ ⊗ a + b₁ ⊗ c`. -/
theorem exists_eq_tmul_add_tmul {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (b : Module.Basis (Fin 2) k V) (z : V ⊗[k] W) :
    ∃ a c : W, z = b 0 ⊗ₜ[k] a + b 1 ⊗ₜ[k] c := by
  refine TensorProduct.inductionOn z (fun v w => ?_) (fun x y hx hy => ?_)
  · refine ⟨b.repr v 0 • w, b.repr v 1 • w, ?_⟩
    conv_lhs => rw [← b.sum_repr v]
    rw [Fin.sum_univ_two, TensorProduct.add_tmul, TensorProduct.smul_tmul,
      TensorProduct.smul_tmul]
  · obtain ⟨a, c, rfl⟩ := hx
    obtain ⟨a', c', rfl⟩ := hy
    exact ⟨a + a', c + c', by simp only [TensorProduct.tmul_add]; abel⟩

/-! ### The pencil trick -/

section Curve

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {C : Scheme.{u}} (f : C ⟶ Spec (.of Ω))
  [IsProper f] [Smooth f] [IsCurve Ω f] [IsLocallyNoetherian C]

omit [IsAlgClosed Ω] [IsProper f] in
/-- A function of `L(K - 2D)` multiplies `L(D)` into `L(K - D)`. -/
theorem mul_mem_rrSpace_of_mem_sub_two_nsmul {D K : ClosedPoint C →₀ ℤ} {h s : C.functionField}
    (hh : letI := ffAlg f; h ∈ rrSpace f (K - 2 • D))
    (hs : letI := ffAlg f; s ∈ rrSpace f D) :
    letI := ffAlg f
    h * s ∈ rrSpace f (K - D) := by
  let := ffAlg f
  have : IsIntegral C := inferInstance
  by_cases h0 : h = 0
  · rw [h0, zero_mul]; exact Submodule.zero_mem _
  by_cases s0 : s = 0
  · rw [s0, mul_zero]; exact Submodule.zero_mem _
  refine (mem_rrSpace f).2 (Or.inr fun x => ?_)
  have h1 := ((mem_rrSpace f).1 hh).resolve_left h0 x
  have h2 := ((mem_rrSpace f).1 hs).resolve_left s0 x
  have := dvr_closedPoint f x
  rw [Scheme.ord_mul h0 s0]
  have h3 : (K - D) x = K x - D x := rfl
  have h4 : (K - 2 • D) x = K x - 2 * D x := by simp
  omega

/-- **The base-point-free pencil trick.** If `|D|` is a base-point-free pencil and
`L(K - 2D) = 0`, the Petri map `L(D) ⊗ L(K - D) → Ω(C)` is injective. -/
theorem petriMap_injective_of_basePointFree_pencil {D K : ClosedPoint C →₀ ℤ}
    (hbpf : IsBasePointFree f D) (h2 : h0 f D = 2)
    (hzero : letI := ffAlg f; rrSpace f (K - 2 • D) = ⊥) :
    Function.Injective (petriMap f D K) := by
  let := ffAlg f
  have : IsIntegral C := inferInstance
  have hfin : FiniteDimensional Ω (rrSpace f D) :=
    Module.finite_of_finrank_pos (by change 0 < h0 f D; omega)
  let b : Module.Basis (Fin 2) Ω (rrSpace f D) := Module.finBasisOfFinrankEq Ω _ h2
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  obtain ⟨a, c, rfl⟩ := exists_eq_tmul_add_tmul b z
  rw [map_add, petriMap_tmul, petriMap_tmul] at hz
  have hb0 : ((b 0 : rrSpace f D) : C.functionField) ≠ 0 := fun h => b.ne_zero 0 (Subtype.ext h)
  have hb1 : ((b 1 : rrSpace f D) : C.functionField) ≠ 0 := fun h => b.ne_zero 1 (Subtype.ext h)
  by_cases ha : a = 0
  · have hc : c = 0 := by
      rw [ha, Submodule.coe_zero, mul_zero, zero_add] at hz
      exact Subtype.ext ((mul_eq_zero.1 hz).resolve_left hb1)
    rw [ha, hc, TensorProduct.tmul_zero, TensorProduct.tmul_zero, add_zero]
  · exfalso
    have ha' : (a : C.functionField) ≠ 0 := fun h => ha (Subtype.ext h)
    obtain ⟨h, hh⟩ : ∃ h : C.functionField, h = (a : C.functionField) / (b 1 : rrSpace f D) :=
      ⟨_, rfl⟩
    have hne : h ≠ 0 := by rw [hh]; exact div_ne_zero ha' hb1
    have e1 : h * (b 1 : rrSpace f D) = a := by rw [hh]; exact div_mul_cancel₀ _ hb1
    have e0 : h * (b 0 : rrSpace f D) = -(c : C.functionField) := by
      rw [hh]; field_simp; linear_combination hz
    have hmem : h ∈ rrSpace f (K - 2 • D) := by
      refine (mem_rrSpace f).2 (Or.inr fun x => ?_)
      obtain ⟨φ, hφ, hφ0, hx⟩ := hbpf x
      obtain ⟨r₀, r₁, hrep⟩ : ∃ r₀ r₁ : Ω, φ = r₀ • ((b 0 : rrSpace f D) : C.functionField) +
          r₁ • ((b 1 : rrSpace f D) : C.functionField) := by
        have h := congrArg Subtype.val (b.sum_repr ⟨φ, hφ⟩)
        rw [Fin.sum_univ_two] at h
        exact ⟨b.repr ⟨φ, hφ⟩ 0, b.repr ⟨φ, hφ⟩ 1, by simpa using h.symm⟩
      have hprod : h * φ ∈ rrSpace f (K - D) := by
        have e : h * φ = ((-(r₀ • c) + r₁ • a : rrSpace f (K - D)) : C.functionField) := by
          rw [hrep, mul_add, mul_smul_comm, mul_smul_comm, e0, e1]
          simp
        rw [e]; exact Subtype.property _
      have h1 := ((mem_rrSpace f).1 hprod).resolve_left (mul_ne_zero hne hφ0) x
      have := dvr_closedPoint f x
      rw [Scheme.ord_mul hne hφ0] at h1
      have h3 : (K - D) x = K x - D x := rfl
      have h4 : (K - 2 • D) x = K x - 2 * D x := by simp
      omega
    rw [hzero] at hmem
    exact hne ((Submodule.mem_bot Ω).1 hmem)

/-- **The pencil trick, conversely.** If `h⁰(D) = 2` and the Petri map of `D` is injective then
`L(K - 2D) = 0`. No base-point hypothesis. -/
theorem rrSpace_eq_bot_of_petriMap_injective {D K : ClosedPoint C →₀ ℤ} (h2 : h0 f D = 2)
    (hinj : Function.Injective (petriMap f D K)) :
    letI := ffAlg f
    rrSpace f (K - 2 • D) = ⊥ := by
  let := ffAlg f
  have : IsIntegral C := inferInstance
  have hfin : FiniteDimensional Ω (rrSpace f D) :=
    Module.finite_of_finrank_pos (by change 0 < h0 f D; omega)
  let b : Module.Basis (Fin 2) Ω (rrSpace f D) := Module.finBasisOfFinrankEq Ω _ h2
  by_contra hne
  obtain ⟨h, hmem, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let a : rrSpace f (K - D) := ⟨h * (b 0 : rrSpace f D),
    mul_mem_rrSpace_of_mem_sub_two_nsmul f hmem (b 0).2⟩
  let c : rrSpace f (K - D) := ⟨h * (b 1 : rrSpace f D),
    mul_mem_rrSpace_of_mem_sub_two_nsmul f hmem (b 1).2⟩
  have hz : b 0 ⊗ₜ[Ω] c - b 1 ⊗ₜ[Ω] a = 0 := by
    refine hinj (Eq.trans ?_ (map_zero (petriMap f D K)).symm)
    rw [map_sub, petriMap_tmul, petriMap_tmul]
    change ((b 0 : rrSpace f D) : C.functionField) * (h * (b 1 : rrSpace f D)) -
      (b 1 : rrSpace f D) * (h * (b 0 : rrSpace f D)) = 0
    ring
  have hc : c = 0 := by
    have h := congrArg (fun z => TensorProduct.lid Ω _ ((b.coord 0).rTensor _ z)) hz
    simpa using h
  have hb1 : ((b 1 : rrSpace f D) : C.functionField) ≠ 0 := fun h => b.ne_zero 1 (Subtype.ext h)
  exact mul_ne_zero h0 hb1 (congrArg Subtype.val hc)

/-! ### Theta-characteristics -/

/-- **No theta-characteristic with two independent sections**: if `K - 2D` has degree `0` and a
nonzero section (so `K ∼ 2D`, and `D` is a theta-characteristic) then `h⁰(D) ≤ 1`. -/
def NoThetaPencil : Prop :=
  ∀ D K : ClosedPoint C →₀ ℤ, IsCanonicalDivisor f K → 2 * divDeg D = divDeg K →
    h0 f (K - 2 • D) ≠ 0 → h0 f D ≤ 1

end Curve

/-- `NoThetaPencil` for a curve that is known to be smooth and projective by a proof. -/
def NoThetaPencil' {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {C : Scheme.{u}}
    (f : C ⟶ Spec (.of Ω)) : Prop :=
  ∀ [IsProper f] [Smooth f] [IsCurve Ω f] [IsLocallyNoetherian C], NoThetaPencil f

/-! ### Degree `g - 1` on a curve -/

section Complex

variable {C : Scheme.{0}} (f : C ⟶ Spec (.of ℂ)) [IsProper f] [Smooth f] [IsCurve ℂ f]
  [IsLocallyNoetherian C]

omit [IsProper f] [Smooth f] [IsCurve ℂ f] [IsLocallyNoetherian C] in
theorem divDeg_sub_two_nsmul (D K : ClosedPoint C →₀ ℤ) :
    divDeg (K - 2 • D) = divDeg K - 2 * divDeg D := by
  have e : K - 2 • D = K - D - D := by rw [two_nsmul]; abel
  rw [e, divDeg_sub, divDeg_sub]; ring

/-- `h⁰ = 0` means `L = 0`. -/
theorem rrSpace_eq_bot_of_h0_eq_zero {E : ClosedPoint C →₀ ℤ} (h : h0 f E = 0) :
    letI := ffAlg f
    rrSpace f E = ⊥ := by
  let := ffAlg f
  have : IsIntegral C := inferInstance
  have : FiniteDimensional ℂ (rrSpace f E) := rrSpaceFinite f E
  exact Submodule.finrank_eq_zero.1 h

/-- **Petri for pencils in degree `g - 1`** from Petri for pencils in lower degrees and
`NoThetaPencil`. -/
theorem petriCondition_pencil_of_noThetaPencil
    (hlow : ∀ d : ℕ, (d : ℤ) < genus f - 1 → PetriCondition f 1 d) (hT : NoThetaPencil f) :
    PetriCondition f 1 (genus f - 1) := by
  intro D K hK hdeg hh0
  obtain ⟨D', hle, hbpf, hh⟩ := basePointRemoval f D (by omega)
  refine petri_of_removal f hle hh (by omega) ?_
  have hd0 : 0 ≤ divDeg D' := Sanity.deg_nonneg_of_h0_pos f (by omega)
  have hd1 := divDeg_mono hle
  by_cases hlt : divDeg D' < genus f - 1
  · exact hlow (divDeg D').toNat (by omega) D' K hK (by omega) (by omega)
  · refine petriMap_injective_of_basePointFree_pencil f hbpf (by omega)
      (rrSpace_eq_bot_of_h0_eq_zero f ?_)
    have hKd := hK.1
    by_cases he : 2 * divDeg D' = divDeg K
    · by_contra hne
      have := hT D' K hK he hne
      omega
    · exact Sanity.h0_eq_zero_of_deg_neg f (by rw [divDeg_sub_two_nsmul]; omega)

/-- **`NoThetaPencil` is necessary for pencils**: Petri for pencils in degree `g - 1` gives
`h⁰(K - 2D) = 0` for every `D` with `2 deg D = deg K` and `h⁰(D) = 2`. -/
theorem h0_eq_zero_of_petriCondition_pencil (hP : PetriCondition f 1 (genus f - 1))
    (D K : ClosedPoint C →₀ ℤ) (hK : IsCanonicalDivisor f K) (hdeg : 2 * divDeg D = divDeg K)
    (h2 : h0 f D = 2) : h0 f (K - 2 • D) = 0 := by
  let := ffAlg f
  have : IsIntegral C := inferInstance
  have hd0 : 0 ≤ divDeg D := Sanity.deg_nonneg_of_h0_pos f (by omega)
  have hKd := hK.1
  have hbot := rrSpace_eq_bot_of_petriMap_injective f h2 (hP D K hK (by omega) h2)
  change Module.finrank ℂ (rrSpace f (K - 2 • D)) = 0
  rw [hbot]
  exact finrank_bot ℂ _

end Complex

/-! ### The generic curve of `|L|` -/

/-- **Claim T** (a hypothesis: proved on paper in `paper/degree-g-1.pdf`, not in Lean). On the
generic curve of `|L|`, under the hypotheses of `MainTheorem`, no theta-characteristic has two
independent sections. -/
def ClaimT : Prop :=
  ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
    topologicalKrullDim X.left = 2 →
  ∀ (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L],
    Scheme.Modules.IsAmple X.left L →
  ∀ n : ℕ, 2 ≤ n → Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n →
    (∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
      c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
        (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
        Faltings.picZero ℂ X) →
    Generically X L n (fun t =>
      IsSmoothCurveOfGenus X L t (n + 1) → NoThetaPencil' (curveOf X L t))

/-- **Petri for pencils in every degree on the generic curve of `|L|`, conditional on Claim T.**
For `d ≠ g - 1` this is `mainTheorem`; for `d = g - 1` it is
`petriCondition_pencil_of_noThetaPencil`. -/
theorem petri_pencils_all_degrees (hT : ClaimT) :
    ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
      topologicalKrullDim X.left = 2 →
    ∀ (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L],
      Scheme.Modules.IsAmple X.left L →
    ∀ n : ℕ, 2 ≤ n → Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n →
      (∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) →
      Generically X L n (fun t =>
        IsSmoothCurveOfGenus X L t (n + 1) ∧ ∀ d : ℕ, PetriCondition' (curveOf X L t) 1 d) := by
  intro X _ _ hdim L _ hamp n hn hh0 hNS
  refine Generically.mono ?_
    (Generically.and (mainTheorem X hdim L hamp n hn hh0 hNS).2 (hT X hdim L hamp n hn hh0 hNS))
  rintro t ⟨⟨hsm, hpet⟩, hTt⟩
  refine ⟨hsm, fun d _ _ _ _ => ?_⟩
  by_cases hd : d = n
  · have hg : genus (curveOf X L t) = n + 1 := hsm.2
    have h := petriCondition_pencil_of_noThetaPencil (curveOf X L t)
      (fun e he => hpet 1 e le_rfl (by omega)) (hTt hsm)
    rw [hg, Nat.add_sub_cancel] at h
    rw [hd]; exact h
  · exact hpet 1 d le_rfl hd

end AbelianPetri
