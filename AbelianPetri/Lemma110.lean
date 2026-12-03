/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.CanonicalSequenceProof
import StacksFrontier.AlgebraicGeometry.EulerCharAdditivity.Basic
import StacksFrontier.AlgebraicGeometry.EulerCharIso.Basic
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.PositivityZeroDim

/-!
# Lemma 1.10: `δ(C, A)` and the hom

On one smooth `C = C_t`, a `Costruzione` (p. 11: a short exact sequence on `C` with first term
`𝒪_C`, middle term of `h⁰ = hom(E, i_*(A^∨ ⊗ K_C))` (`homTwist`), and `H⁰` of the third
term `ker μ₀`, Oss. 1.7) gives `δ(C, A) : ker μ₀ → H¹(C, 𝒪_C)`, the connecting map
(`Costruzione.delta`). Lemma 1.10: `dim ker δ + h⁰(𝒪_C) = hom`
(`Costruzione.finrank_ker_delta_add`), so `δ` is injective iff `hom = 1`
(`Costruzione.delta_injective_iff`). `InfinitesimalCriterion` follows from `Corollary19`, the
family half stated with `δ` (`infinitesimalCriterion_of_corollary19`).
-/


open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AbelianPetri

/-- Linear algebra of Lemma 1.10: in an exact sequence `0 → U → V → W → H` with `U ≠ 0` and
`dim V = 1`, the last map is injective. -/
theorem injective_of_exact_of_finrank_eq_one {U V W H : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup H] [Module ℂ H]
    (f : U →ₗ[ℂ] V) (g : V →ₗ[ℂ] W) (d : W →ₗ[ℂ] H)
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hgd : Function.Exact g d)
    (hU : Nontrivial U) (hV : Module.finrank ℂ V = 1) : Function.Injective d := by
  have hVfin : FiniteDimensional ℂ V := Module.finite_of_finrank_eq_succ hV
  -- `f` is surjective: its range is a nonzero subspace of a line
  have hrange : LinearMap.range f = ⊤ := by
    have hUfin : FiniteDimensional ℂ U := Module.Finite.of_injective f hf
    apply Submodule.eq_top_of_finrank_eq
    have hpos : 0 < Module.finrank ℂ U := Module.finrank_pos
    have hle := Submodule.finrank_le (LinearMap.range f)
    rw [LinearMap.finrank_range_of_inj hf] at hle ⊢
    omega
  have hg : g = 0 := by
    ext v
    obtain ⟨u, rfl⟩ : v ∈ LinearMap.range f := hrange ▸ Submodule.mem_top
    exact (hfg (f u)).2 ⟨u, rfl⟩
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro w hw
  obtain ⟨v, rfl⟩ := (hgd w).1 hw
  simp [hg]

theorem finrank_ker_eq_zero_of_injective {M N : Type*} [AddCommMonoid M] [Module ℂ M]
    [AddCommMonoid N] [Module ℂ N] (f : M →ₗ[ℂ] N) (hf : Function.Injective f) :
    Module.finrank ℂ (LinearMap.ker f) = 0 := by
  have : Subsingleton (LinearMap.ker f) :=
    ⟨fun a b => Subtype.ext (hf (by rw [LinearMap.mem_ker.mp a.2, LinearMap.mem_ker.mp b.2]))⟩
  exact Module.finrank_zero_of_subsingleton

/-- Dimension count of Lemma 1.10: `dim ker d + dim U = dim V`. -/
theorem finrank_ker_add_of_exact {U V W H : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup H] [Module ℂ H]
    [FiniteDimensional ℂ V]
    (f : U →ₗ[ℂ] V) (g : V →ₗ[ℂ] W) (d : W →ₗ[ℂ] H)
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hgd : Function.Exact g d) :
    Module.finrank ℂ (LinearMap.ker d) + Module.finrank ℂ U = Module.finrank ℂ V := by
  have h1 : LinearMap.ker d = LinearMap.range g := hgd.linearMap_ker_eq
  have h2 : LinearMap.ker g = LinearMap.range f := hfg.linearMap_ker_eq
  rw [h1, ← LinearMap.finrank_range_add_finrank_ker g, h2, LinearMap.finrank_range_of_inj hf]

/-! ### Lemma 1.10 on one curve, for any short exact sequence `0 → ℱ₁ → ℱ₂ → ℱ₃ → 0` -/

section Sheaf

variable {C : Scheme.{0}} (g : C ⟶ Spec (.of ℂ))

/-- **Lemma 1.10, sheaf form** (`⇐`): in the long exact sequence of `0 → ℱ₁ → ℱ₂ → ℱ₃ → 0`,
if `H⁰(ℱ₁) ≠ 0` and `h⁰(ℱ₂) = 1`, every connecting map `H⁰(ℱ₃) → H¹(ℱ₁)` is injective. -/
theorem injective_connecting_of_finrank_eq_one {S : ShortComplex C.Modules} (hS : S.ShortExact)
    (hX₁ : Nontrivial (cohomologyOverField ℂ g S.X₁ 0))
    (hX₂ : Module.finrank ℂ (cohomologyOverField ℂ g S.X₂ 0) = 1)
    (d : cohomologyOverField ℂ g S.X₃ 0 ⟶ cohomologyOverField ℂ g S.X₁ 1)
    (hd : Function.Exact (cohomologyOverFieldMap ℂ g S.g 0) d) : Function.Injective d := by
  obtain ⟨_, hinj, hex, -, -⟩ := exists_cohomologyOverField_longExactSequence ℂ g hS
  exact injective_of_exact_of_finrank_eq_one (cohomologyOverFieldMap ℂ g S.f 0).hom
    (cohomologyOverFieldMap ℂ g S.g 0).hom d.hom hinj (hex 0) hd hX₁ hX₂

/-- **Lemma 1.10, sheaf form** (the dimension count): `dim ker d + h⁰(ℱ₁) = h⁰(ℱ₂)`. -/
theorem finrank_ker_connecting_add {S : ShortComplex C.Modules} (hS : S.ShortExact)
    [FiniteDimensional ℂ (cohomologyOverField ℂ g S.X₂ 0)]
    (d : cohomologyOverField ℂ g S.X₃ 0 ⟶ cohomologyOverField ℂ g S.X₁ 1)
    (hd : Function.Exact (cohomologyOverFieldMap ℂ g S.g 0) d) :
    Module.finrank ℂ (LinearMap.ker d.hom) + Module.finrank ℂ (cohomologyOverField ℂ g S.X₁ 0) =
      Module.finrank ℂ (cohomologyOverField ℂ g S.X₂ 0) := by
  obtain ⟨_, hinj, hex, -, -⟩ := exists_cohomologyOverField_longExactSequence ℂ g hS
  exact finrank_ker_add_of_exact (cohomologyOverFieldMap ℂ g S.f 0).hom
    (cohomologyOverFieldMap ℂ g S.g 0).hom d.hom hinj (hex 0) hd

/-- `H⁰(C, 𝒪_C) ≠ 0` on a nonempty proper scheme. -/
theorem nontrivial_h0_unit [IsProper g] [Nonempty C] :
    Nontrivial (cohomologyOverField ℂ g (structureModule C) 0) :=
  Module.nontrivial_of_finrank_pos (finrank_cohomologyOverField_unit_zero_pos ℂ g)

end Sheaf

theorem nonempty_of_topologicalKrullDim_eq_one {T : Type*} [TopologicalSpace T]
    (h : topologicalKrullDim T = 1) : Nonempty T := by
  by_contra hT
  rw [not_nonempty_iff] at hT
  have : IsEmpty (TopologicalSpace.IrreducibleCloseds T) :=
    ⟨fun Z => hT.elim' Z.isIrreducible.nonempty.some⟩
  rw [topologicalKrullDim, Order.krullDim_eq_bot] at h
  exact absurd h (by decide)

/-! ### On `C = C_t`: the Costruzione of p. 11 and `δ(C, A)` -/

section Curve

open Stacks.Zeta

variable {X : Over (Spec (.of ℂ))} (L : X.left.Modules) (t : Γ(L, ⊤))
  [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]

instance nonempty_curve :
    Nonempty (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme :=
  nonempty_of_topologicalKrullDim_eq_one (IsCurve.topologicalKrullDim_eq_one (f := curveOf X L t))

/-- `𝒪_C(K - D) ⊗ i^* E^∨_{C,A} = Hom(E_{C,A}|_C, A^∨ ⊗ K_C)`, the sheaf whose `h⁰` is
`homTwist`. -/
noncomputable def twistSheaf
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections) :
    (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules :=
  haveI : AlgebraicGeometry.SheafOfModules.IsInvertible
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.toRingedSpace.presheaf
      (structureSheafRing
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.toRingedSpace).property
      (lineBundle L t (K - D)) :=
    (Stacks.Picard.picardRepresentative _
      (divisorClass (curveOf X L t) (K - D))).property.toAlgebraicGeometry
  Scheme.Modules.tensorProductModule _ (lineBundle L t (K - D))
      ((Scheme.Modules.pullback (curveι L t)).obj (lmDual _ s))

theorem homTwist_eq_finrank
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections) :
    homTwist L t D K s =
      Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t) (twistSheaf L t D K s) 0) := rfl

/-- **The Costruzione of p. 11 on one curve** (Lemma 1.6 dualised and twisted by `A^∨ ⊗ K_C`,
with Osservazione 1.7): a short exact sequence
`0 → 𝒪_C → Hom(E|_C, A^∨ ⊗ K_C) → Hom((ker ev)^∨, A^∨ ⊗ K_C) → 0` on `C`, and the
identification `H⁰(C, ker ev ⊗ A^∨ ⊗ K_C) = ker μ₀(C, A)`. The maps are not pinned: Lemma 1.10
holds for every such datum and every connecting map, so the specific one of the thesis (from
`N_{C/X} = L|_C ≅ K_C`) is covered. -/
structure Costruzione
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections) where
  /-- The sequence. -/
  S : ShortComplex (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules
  hS : S.ShortExact
  /-- `A ⊗ N^∨ ⊗ A^∨ ⊗ K_C ≅ 𝒪_C` (`N_{C/X} ≅ K_C`). -/
  e₁ : S.X₁ ≅ structureModule _
  /-- `(E|_C)^∨ ⊗ A^∨ ⊗ K_C`. -/
  e₂ : S.X₂ ≅ twistSheaf L t D K s
  /-- Osservazione 1.7: `H⁰(C, ker ev ⊗ A^∨ ⊗ K_C) = ker μ₀(C, A)`. -/
  obs17 : letI := Stacks.Zeta.ffAlg (curveOf X L t)
    cohomologyOverField ℂ (curveOf X L t) S.X₃ 0 ≃ₗ[ℂ]
      LinearMap.ker (petriMap (curveOf X L t) D K)

variable {L t}

/-- **`δ(C, A) : ker μ₀(C, A) → H¹(C, 𝒪_C)`**, for a connecting map `d` of the sequence. -/
noncomputable def Costruzione.delta
    {D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ}
    {s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections}
    (c : Costruzione L t D K s)
    (d : cohomologyOverField ℂ (curveOf X L t) c.S.X₃ 0 ⟶
      cohomologyOverField ℂ (curveOf X L t) c.S.X₁ 1) :
    letI := Stacks.Zeta.ffAlg (curveOf X L t)
    LinearMap.ker (petriMap (curveOf X L t) D K) →ₗ[ℂ]
      cohomologyOverField ℂ (curveOf X L t) (structureModule _) 1 :=
  (cohomologyOverFieldIso ℂ (curveOf X L t) c.e₁ 1).hom.hom ∘ₗ d.hom ∘ₗ c.obs17.symm.toLinearMap

/-- **Lemma 1.10** (`hom = 1 ⇒ δ(C, A)` injective). -/
theorem Costruzione.delta_injective
    {D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ}
    {s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections}
    (c : Costruzione L t D K s)
    (d : cohomologyOverField ℂ (curveOf X L t) c.S.X₃ 0 ⟶
      cohomologyOverField ℂ (curveOf X L t) c.S.X₁ 1)
    (hd : Function.Exact (cohomologyOverFieldMap ℂ (curveOf X L t) c.S.g 0) d)
    (hom : homTwist L t D K s = 1) : Function.Injective (c.delta d) := by
  have h₁ : Nontrivial (cohomologyOverField ℂ (curveOf X L t) c.S.X₁ 0) :=
    have := nontrivial_h0_unit (curveOf X L t)
    (cohomologyOverFieldIso ℂ (curveOf X L t) c.e₁ 0).toLinearEquiv.toEquiv.nontrivial
  have h₂ : Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t) c.S.X₂ 0) = 1 := by
    rw [finrank_cohomologyOverField_eq_of_iso ℂ (curveOf X L t) c.e₂, ← homTwist_eq_finrank, hom]
  have hinj := injective_connecting_of_finrank_eq_one (curveOf X L t) c.hS h₁ h₂ d hd
  exact (cohomologyOverFieldIso ℂ (curveOf X L t) c.e₁ 1).toLinearEquiv.injective.comp
    (hinj.comp c.obs17.symm.injective)

/-- **Lemma 1.10** (the dimension count): `dim ker δ(C, A) + h⁰(𝒪_C) = hom(E|_C, A^∨ ⊗ K_C)`;
with `h⁰(𝒪_C) = 1` this is the thesis's `dim ker δ = hom - 1`. -/
theorem Costruzione.finrank_ker_delta_add
    {D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ}
    {s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections}
    (c : Costruzione L t D K s)
    [FiniteDimensional ℂ (cohomologyOverField ℂ (curveOf X L t) (twistSheaf L t D K s) 0)]
    (d : cohomologyOverField ℂ (curveOf X L t) c.S.X₃ 0 ⟶
      cohomologyOverField ℂ (curveOf X L t) c.S.X₁ 1)
    (hd : Function.Exact (cohomologyOverFieldMap ℂ (curveOf X L t) c.S.g 0) d) :
    Module.finrank ℂ (LinearMap.ker (c.delta d)) +
      Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t) (structureModule _) 0) =
      homTwist L t D K s := by
  have : FiniteDimensional ℂ (cohomologyOverField ℂ (curveOf X L t) c.S.X₂ 0) :=
    LinearEquiv.finiteDimensional
      (cohomologyOverFieldIso ℂ (curveOf X L t) c.e₂ 0).toLinearEquiv.symm
  have h := finrank_ker_connecting_add (curveOf X L t) c.hS d hd
  rw [finrank_cohomologyOverField_eq_of_iso ℂ (curveOf X L t) c.e₂,
    finrank_cohomologyOverField_eq_of_iso ℂ (curveOf X L t) c.e₁] at h
  rw [homTwist_eq_finrank, ← h]
  congr 1
  -- `ker (e ∘ d ∘ o⁻¹) ≃ ker d` (outer maps are isomorphisms)
  have hk : LinearMap.ker (c.delta d) = (LinearMap.ker d.hom).map c.obs17.toLinearMap := by
    have he : Function.Injective (cohomologyOverFieldIso ℂ (curveOf X L t) c.e₁ 1).hom.hom :=
      (cohomologyOverFieldIso ℂ (curveOf X L t) c.e₁ 1).toLinearEquiv.injective
    unfold Costruzione.delta
    rw [LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr he),
      LinearMap.ker_comp, Submodule.comap_equiv_eq_map_symm, LinearEquiv.symm_symm]
  rw [hk, LinearEquiv.finrank_map_eq]

/-- **Lemma 1.10** (`δ(C, A)` injective `⇒ hom = h⁰(𝒪_C)`, so `= 1` when `C` is connected). -/
theorem Costruzione.homTwist_eq_of_delta_injective
    {D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ}
    {s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections}
    (c : Costruzione L t D K s)
    [FiniteDimensional ℂ (cohomologyOverField ℂ (curveOf X L t) (twistSheaf L t D K s) 0)]
    (d : cohomologyOverField ℂ (curveOf X L t) c.S.X₃ 0 ⟶
      cohomologyOverField ℂ (curveOf X L t) c.S.X₁ 1)
    (hd : Function.Exact (cohomologyOverFieldMap ℂ (curveOf X L t) c.S.g 0) d)
    (hinj : Function.Injective (c.delta d)) :
    homTwist L t D K s =
      Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t) (structureModule _) 0) := by
  rw [← c.finrank_ker_delta_add d hd, finrank_ker_eq_zero_of_injective _ hinj, zero_add]

/-- **Lemma 1.10 as stated in the thesis**, for a connected curve (`h⁰(𝒪_C) = 1`):
`δ(C, A)` is injective iff `hom(E_{C,A}|_C, A^∨ ⊗ K_C) = 1`. -/
theorem Costruzione.delta_injective_iff
    {D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ}
    {s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections}
    (c : Costruzione L t D K s)
    [FiniteDimensional ℂ (cohomologyOverField ℂ (curveOf X L t) (twistSheaf L t D K s) 0)]
    (d : cohomologyOverField ℂ (curveOf X L t) c.S.X₃ 0 ⟶
      cohomologyOverField ℂ (curveOf X L t) c.S.X₁ 1)
    (hd : Function.Exact (cohomologyOverFieldMap ℂ (curveOf X L t) c.S.g 0) d)
    (h𝒪 : Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t) (structureModule _) 0) = 1) :
    Function.Injective (c.delta d) ↔ homTwist L t D K s = 1 :=
  ⟨fun h => (c.homTwist_eq_of_delta_injective d hd h).trans h𝒪, c.delta_injective d hd⟩

end Curve

/-! ### The interface with Proposizione 1.8 / Corollario 1.9 -/

open Stacks.Zeta

/-- `δ(C, A)` is injective for every base-point-free `A` with `h⁰(A) ≥ 2`, `deg A < n` on every
smooth `C ∈ |H|`: for every Costruzione datum and every connecting map. The hypothesis of
Corollario 1.9. -/
def DeltaInjectiveOnEverySmoothCurve (X : Over (Spec (.of ℂ))) (L : X.left.Modules) (n : ℕ) :
    Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ),
    IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
    2 ≤ h0 (curveOf X L t) D → divDeg D < n →
    ∀ s, IsLMData L t D s → ∀ (c : Costruzione L t D K s)
      (d : cohomologyOverField ℂ (curveOf X L t) c.S.X₃ 0 ⟶
        cohomologyOverField ℂ (curveOf X L t) c.S.X₁ 1),
      Function.Exact (cohomologyOverFieldMap ℂ (curveOf X L t) c.S.g 0) d →
      Function.Injective (c.delta d)

/-- **Corollario 1.9** (with Proposizione 1.8 [Pareschi] and Sard): if `δ(C, A)` is injective
on every smooth curve, the Petri map is injective on the generic one. The interface expected
from the families side (`infbn`). Proving it needs a Costruzione datum on each curve
(`CostruzioneExists`), whose `δ` Proposizione 1.8 relates to the differential of `π`. -/
def Corollary19 (X : Over (Spec (.of ℂ))) (L : X.left.Modules) (n : ℕ) : Prop :=
  DeltaInjectiveOnEverySmoothCurve X L n → GenericPetriBasePointFree X L n

/-- Lemma 1.6 + Osservazione 1.7 on every smooth curve: the Costruzione of p. 11 exists. Not
needed for `infinitesimalCriterion_of_corollary19`; it is what the families side consumes. -/
def CostruzioneExists (X : Over (Spec (.of ℂ))) (L : X.left.Modules) (n : ℕ) : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ),
    IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
    2 ≤ h0 (curveOf X L t) D → divDeg D < n →
    ∀ s, IsLMData L t D s → Nonempty (Costruzione L t D K s)

/-- **Lemma 1.10 on every smooth curve**: `hom = 1` everywhere gives `δ(C, A)` injective
everywhere. -/
theorem deltaInjective_of_homIsOne {X : Over (Spec (.of ℂ))} {L : X.left.Modules} {n : ℕ}
    (h : HomIsOneOnEverySmoothCurve X L n) : DeltaInjectiveOnEverySmoothCurve X L n := by
  intro t _ _ _ _ D K hK hD h2 hdeg s hs c d hd
  exact c.delta_injective d hd (h t D K hK hD h2 hdeg s hs)

/-- **`InfinitesimalCriterion` from Corollario 1.9**: the named statement reduced to the
families side, Lemma 1.10 being proved. -/
theorem infinitesimalCriterion_of_corollary19 {X : Over (Spec (.of ℂ))} {L : X.left.Modules}
    {n : ℕ} (h : Corollary19 X L n) : InfinitesimalCriterion X L n :=
  fun hom => h (deltaInjective_of_homIsOne hom)

end AbelianPetri
