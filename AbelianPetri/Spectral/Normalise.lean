/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.EigenFibreClass
import AbelianPetri.Spectral.PencilEndFibre
import AbelianPetri.Spectral.NotSquareLM
import AbelianPetri.Spectral.Count

/-!
# Normalising the configurations over a point: D4, G2, G3 and G1 (plan J v3)

## Definitions

* **Configuration.** The data of `PencilEnd.exists_normalForms_lmE`: a curve `C_t`, `D`, `K`
  with `h⁰(D) = 2`, the Lazarsfeld–Mukai bundle `E = lmE _ s`, a pencil
  `q, φ : E → Q = pushedLineBundle L t (K - D)` with `q ≠ 0`, `φ ∉ ℂ q`, every `φ - l q` epi,
  and a normal form `b₀ 0 = 1`, `b₀ 1 ^ 2 = f` of `End (ker (pencilFamily φ q))`; `Y = b₀ 1`.
* **`Z_x`** (`zSet L φ q`): the `ℂ`-points `(a, l)` with a nonzero `P_a → ker(φ - l q)`
  (`PencilIncidenceFibres.InZ`), `P_a = fibreBundle L a`, `[P_a] = φ_L(a)`, for a reference
  configuration over the point `x`.
* **Normalised configuration**: one with `zSet L φ q = Z_x` and `f` replaced by `monicOf f`
  (a normal form is unique up to `Y ↦ cY`, `f ↦ c² f`,
  `PencilEndAlgebra.exists_unit_smul_of_two_normalForms`, so `monicOf f` is the invariant).
* **`J_x`** (`jSet L Z_x n`): pairs `(m, g)` with `m ≤ n + 1`, `g` monic of degree `≤ 2m`, every
  root of `g` in `branchSet L Z_x` (the `l` over which `Z_x` has an `a` with `φ_L(a) ≠ 0`,
  `2 φ_L(a) = 0`).

## Proved

* **D4** `exists_hom_kernel_q_ne_zero_iff`: `Hom(P_a, ker q) ≠ 0 ↔ φ_L(a) = 0`; so the part of
  `Z` at `l = ∞` is `inZ_swap_zero_iff`, and `inZ_swap_iff` relates `Z_{(q, φ)}` and `Z_{(φ, q)}`
  by `l ↦ l⁻¹`.
* **G2** `jSet_zSet_finite`: `J_x` is finite. Every root of `f` is a branch value
  (`root_mem_branchSet`, via `exists_inZ_two_nsmul_of_root`), `branchSet` is finite
  (`branchSet_zSet_finite`, from `PencilEndFibre.finite_two_nsmul_phi_eq_zero`), and
  `mem_jSet`: `(m, monicOf f) ∈ J_x` given `deg f ≤ 2m` and **T7** `m ≤ n + 1` as hypotheses.
* **G3, pointwise** `cokernel_sign_dichotomy`, `fibre_chartQuot_sign_dichotomy`: two
  configurations with the same `f` and `Z_{φ'} ⊆ Z_φ`; over every `ℂ`-point of the chart
  `Spec B₀` the fibre of `eigenQuot` for `Y'` is that for `Y` or that for `-Y` (the hypothesis
  "the classes of the fibres are `±c(l)`", read from `Z_x`).
* **G3, global part** `exists_sign_cls_eq`: on a Jacobson irreducible base (the chart, when `f`
  is not a square: `jacobsonSpace_irreducibleSpace_chartBase`) one sign `ε` serves every fibre,
  and `[N'] = [N_ε] + pr₂^*[M]` (`eq_add_pullback_snd`, the seesaw of `SeesawReduced`).
  `sign_eq_of_overlap`: signs read on the two charts agree at an overlap point where the two
  candidate fibres differ.
* **G1, formal part** `zSet_affine`: `Z_{αφ + βq} = (l ↦ αl + β)(Z_φ)`; and
  `exists_affine_zSet_eq`: `∃ α β, α ≠ 0 ∧ Z_{αφ' + βq'} = Z_φ`, given `AffineRelated`.

## NOT proved (stated as hypotheses)

* `AffineRelated` (G1): the affine relation between the `l`-coordinates of `Z_φ` and `Z_{φ'}`.
  The referee's repair (A) (`l` as the scalar of `δ_φ δ_q⁻¹` on `𝒯`, `Γ' = supp 𝒯`) and "`A₂`
  finite" would prove it; neither `𝒯` nor the scalar is in a committed file.
* `SignLociClosed` (G3): the two sign loci are closed and cover the closed points. The covering
  is `fibre_chartQuot_sign_dichotomy` once closed points of `Spec B₀` are read as `ℂ`-points;
  the closedness is Stacks' `Cube.isClosed_setOf_isTrivial_fiber`, whose bridge from residue
  fields at primes to `ℂ`-points is not written.
* The overlap: that the two charts' eigen-quotients are identified on the overlap
  (`EigenQuotientChart.chartOverlapIso`) as one module, and that the overlap has a point where
  `Y` and `-Y` give non-isomorphic fibres. Only the pointwise `sign_eq_of_overlap` is proved.
* The chart at `∞`: the same statements for the swapped pencils, not restated here.
* T7 (`m ≤ n + 1`) is a hypothesis of `mem_jSet`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Stacks.Zeta
open scoped CategoryTheory.MonObj

namespace AbelianPetri.Spectral.Normalise

open Stacks.AlgebraicGeometry.ReflexiveModules
open KLVanish DegDiv ExceptionalCurveContraction PencilIncidenceFibres
open DegreeGMinusOne (dualCurve)
open AbelianPetri.PencilFamily

attribute [local instance] AlgebraicGeometry.modulesLinear

/-! ### Definitions -/

section Defs

variable {X : Over (Spec (.of ℂ))} [GrpObj X] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- **The incidence `Z_φ` on `ℂ`-points**: the pairs `(a, l)` with a nonzero map
`P_a → ker(φ - l q)` (`PencilIncidenceFibres.InZ`). -/
def zSet {E Q : X.left.Modules} (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
    (φ q : E ⟶ Q) : Set ((𝟙_ (Over (Spec (.of ℂ))) ⟶ X) × ℂ) :=
  {p | InZ L φ q p.1 p.2}

variable (L) in
/-- **The branch values allowed by `Z`**: the `l` over which `Z` has a point `a` with
`φ_L(a) ≠ 0` and `2 φ_L(a) = 0`. Every root of `f` is one (`root_mem_branchSet`). -/
def branchSet (Z : Set ((𝟙_ (Over (Spec (.of ℂ))) ⟶ X) × ℂ)) : Set ℂ :=
  {l | ∃ a, KL.phi X L a ≠ 0 ∧ 2 • KL.phi X L a = 0 ∧ (a, l) ∈ Z}

variable (L) in
/-- **`J_x`**: the pairs `(m, f)` with `m ≤ n + 1`, `f` monic of degree `≤ 2m`, every root of
`f` in `branchSet L Z`. For `Z = Z_x` this is the set `J_x` of plan J (v2 G2, v3 G2). -/
def jSet (Z : Set ((𝟙_ (Over (Spec (.of ℂ))) ⟶ X) × ℂ)) (n : ℕ) : Set (ℕ × Polynomial ℂ) :=
  {mf | mf.1 ≤ n + 1 ∧ mf.2.Monic ∧ mf.2.natDegree ≤ 2 * mf.1 ∧
    ∀ l ∈ mf.2.roots, l ∈ branchSet L Z}

/-- The monic polynomial with the roots of `f`: `f · lc(f)⁻¹`. A normal form `Y² = f` rescaled
by `c` has `c² f` (`PencilEndAlgebra.exists_unit_smul_of_two_normalForms`), so this is the
invariant of the configuration. -/
noncomputable def monicOf (f : Polynomial ℂ) : Polynomial ℂ :=
  f * Polynomial.C f.leadingCoeff⁻¹

end Defs

/-! ### Polynomials with roots in a finite set -/

section Poly

open Polynomial

theorem roots_monicOf {f : ℂ[X]} (hf : f ≠ 0) : (monicOf f).roots = f.roots := by
  rw [monicOf, mul_comm, roots_C_mul _ (inv_ne_zero (leadingCoeff_ne_zero.2 hf))]

theorem natDegree_monicOf {f : ℂ[X]} (hf : f ≠ 0) : (monicOf f).natDegree = f.natDegree := by
  rw [monicOf, natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.2 hf))]

/-- **Finitely many monic polynomials of bounded degree have their roots in a finite set.** -/
theorem finite_monic_roots_subset {S : Set ℂ} (hS : S.Finite) (d : ℕ) :
    {g : ℂ[X] | g.Monic ∧ g.natDegree ≤ d ∧ ∀ l ∈ g.roots, l ∈ S}.Finite := by
  classical
  let M : Multiset ℂ := d • hS.toFinset.val
  have hsub : (fun g : ℂ[X] => g.roots) ''
      {g : ℂ[X] | g.Monic ∧ g.natDegree ≤ d ∧ ∀ l ∈ g.roots, l ∈ S} ⊆
        (M.powerset.toFinset : Set (Multiset ℂ)) := by
    rintro _ ⟨g, ⟨-, hd, hS'⟩, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_powerset, Multiset.le_iff_count]
    intro l
    by_cases hl : l ∈ g.roots
    · have h1 : Multiset.count l g.roots ≤ d :=
        (Multiset.count_le_card _ _).trans ((card_roots' g).trans hd)
      have h2 : Multiset.count l hS.toFinset.val = 1 :=
        Multiset.count_eq_one_of_mem hS.toFinset.nodup (by simpa using hS' l hl)
      rw [Multiset.count_nsmul, h2, mul_one]
      exact h1
    · rw [Multiset.count_eq_zero_of_notMem hl]
      exact Nat.zero_le _
  refine Set.Finite.of_finite_image ((M.powerset.toFinset.finite_toSet).subset hsub) ?_
  rintro g ⟨hg, -, -⟩ g' ⟨hg', -, -⟩ h
  rw [(IsAlgClosed.splits g).eq_prod_roots_of_monic hg,
    (IsAlgClosed.splits g').eq_prod_roots_of_monic hg']
  change g.roots = g'.roots at h
  rw [h]

/-- `jSet` is finite as soon as the branch values are. -/
theorem jSet_finite {X : Over (Spec (.of ℂ))} [GrpObj X] (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (Z : Set ((𝟙_ (Over (Spec (.of ℂ))) ⟶ X) × ℂ))
    (n : ℕ) (hZ : (branchSet L Z).Finite) : (jSet L Z n).Finite := by
  have hF := finite_monic_roots_subset hZ (2 * (n + 1))
  refine ((Set.finite_Iic (n + 1)).prod hF).subset ?_
  rintro ⟨m, g⟩ ⟨hm, hg, hd, hr⟩
  exact ⟨hm, hg, hd.trans (by omega), hr⟩

end Poly

/-! ### G1, the formal part: `Z_{αφ + βq}` is the image of `Z_φ` under `l ↦ αl + β` -/

section Affine

variable {X : Over (Spec (.of ℂ))} [GrpObj X] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L] {E Q : X.left.Modules}

/-- The kernel does not change when the morphism is multiplied by a nonzero scalar. -/
noncomputable def kernelSmulIso (g : E ⟶ Q) {c : ℂ} (hc : c ≠ 0) :
    kernel (c • g) ≅ kernel g :=
  have : IsIso (c • 𝟙 Q) := ⟨⟨c⁻¹ • 𝟙 Q, by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, mul_inv_cancel₀ hc,
      one_smul], by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, inv_mul_cancel₀ hc,
      one_smul]⟩⟩
  kernelIsoOfEq (show c • g = g ≫ (c • 𝟙 Q) by rw [Linear.comp_smul, Category.comp_id]) ≪≫
    kernelCompMono g (c • 𝟙 Q)

omit [GrpObj X] in
/-- A nonzero map into `K` gives one into any `K' ≅ K`, and back. -/
theorem exists_ne_zero_iff_of_iso {P K K' : X.left.Modules} (e : K ≅ K') :
    (∃ u : P ⟶ K, u ≠ 0) ↔ ∃ u : P ⟶ K', u ≠ 0 := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u ≫ e.hom, fun h => hu ?_⟩
    rw [← Category.comp_id u, ← e.hom_inv_id, ← Category.assoc, h, zero_comp]
  · rintro ⟨u, hu⟩
    refine ⟨u ≫ e.inv, fun h => hu ?_⟩
    rw [← Category.comp_id u, ← e.inv_hom_id, ← Category.assoc, h, zero_comp]

/-- **`Z_{αφ + βq}` is the image of `Z_φ` under `l ↦ αl + β`**:
`ker(αφ + βq - l q) = ker(φ - ((l - β)/α) q)`. -/
theorem inZ_affine_iff (φ q : E ⟶ Q) (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) {α : ℂ} (hα : α ≠ 0)
    (β l : ℂ) : InZ L (α • φ + β • q) q a l ↔ InZ L φ q a ((l - β) / α) := by
  have h : α • φ + β • q - l • q = α • (φ - ((l - β) / α) • q) := by
    rw [smul_sub, smul_smul, mul_div_cancel₀ _ hα, sub_smul]
    abel
  exact (exists_ne_zero_iff_of_iso (kernelIsoOfEq h)).trans
    (exists_ne_zero_iff_of_iso (kernelSmulIso (φ - ((l - β) / α) • q) hα))

/-- The same, as sets: `Z_{αφ+βq} = (id × (l ↦ αl + β))(Z_φ)`. -/
theorem zSet_affine (φ q : E ⟶ Q) {α : ℂ} (hα : α ≠ 0) (β : ℂ) :
    zSet L (α • φ + β • q) q = (fun p => (p.1, α * p.2 + β)) '' zSet L φ q := by
  ext ⟨a, l⟩
  have h1 : α * ((l - β) / α) + β = l := by field_simp; ring
  refine ⟨fun h => ⟨(a, (l - β) / α), (inZ_affine_iff φ q a hα β l).1 h, by
    simp only [Prod.mk.injEq, true_and]; exact h1⟩, ?_⟩
  rintro ⟨⟨a', l'⟩, h, he⟩
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  change InZ L _ q a' (α * l' + β)
  rw [inZ_affine_iff φ q a' hα β]
  have h2 : (α * l' + β - β) / α = l' := by field_simp; ring
  rw [h2]
  exact h

/-- **The relation G1 still needs (not proved here).** `Z_φ` is the image of `Z_{φ'}` under an
affine change `l ↦ αl + β` of the pencil parameter. Plan J v3 G1, with the referee's repair (A):
`l` is read as the scalar of `δ_φ δ_q⁻¹` on `𝒯` and `Γ' := supp 𝒯`; "`A₂` finite" is needed to
make `Γ'` a curve. Neither the scalar nor `𝒯` is constructed in a committed file, so this is a
hypothesis. -/
def AffineRelated (Z Z' : Set ((𝟙_ (Over (Spec (.of ℂ))) ⟶ X) × ℂ)) : Prop :=
  ∃ α β : ℂ, α ≠ 0 ∧ Z = (fun p => (p.1, α * p.2 + β)) '' Z'

/-- **G1, conditional on `AffineRelated`.** If `Z_φ` is an affine image of `Z_{φ'}`, then one
affine change of the pencil `(φ', q')` gives `Z_{αφ' + βq'} = Z_φ` (`zSet_affine`). -/
theorem exists_affine_zSet_eq {E' Q' : X.left.Modules} (φ q : E ⟶ Q) (φ' q' : E' ⟶ Q')
    (hrel : AffineRelated (zSet L φ q) (zSet L φ' q')) :
    ∃ α β : ℂ, α ≠ 0 ∧ zSet L (α • φ' + β • q') q' = zSet L φ q := by
  obtain ⟨α, β, hα, h⟩ := hrel
  exact ⟨α, β, hα, by rw [zSet_affine φ' q' hα β, h]⟩

end Affine


/-! ### D4 and the chart at infinity -/

section LM

open PencilChart EigenQuotient EigenFibreClass

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

/-- **D4 at infinity: `Hom(P_a, ker q) ≠ 0` iff `a ∈ K(L)`.** In the setting of
`not_inZ_of_phi_eq_zero` (`0 → 𝒪_X^m → E → Q → 0` exact with quotient `q`, and
`φ ∉ ℂ q`): for `φ_L(a) ≠ 0`, `q_*` is injective on `Hom(P_a, E)`
(`KernelsEigen.bijective_rightComp_of_picZero`, from `Hⁱ(P_a) = 0`); for `φ_L(a) = 0`,
`P_a ≅ 𝒪_X` and `E` has a nonzero section, killed by `q` (`NoSections`). -/
theorem exists_hom_kernel_q_ne_zero_iff (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    (h2 : h0 (curveOf X L t) D = 2)
    {m : ℕ} (j : trivialSheaf X.left m ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact) (hq : q ≠ 0)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hφ : ∀ c : ℂ, φ ≠ c • q)
    (hdeg : divDeg D = n) (hg : IsSmoothCurveOfGenus X L t (n + 1))
    (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    (∃ u : fibreBundle L a ⟶ kernel q, u ≠ 0) ↔ KL.phi X L a = 0 := by
  have := isInvertibleModule_fibreBundle L a
  constructor
  · rintro ⟨u, hu⟩
    by_contra ha
    have hinj := (KernelsEigen.bijective_rightComp_of_picZero hdim hamp hNS (fibreBundle L a)
      (by rw [cls_fibreBundle]; exact phi_mem_picZero L a) (by rw [cls_fibreBundle]; exact ha)
      j q w hS).1
    have h0 : u ≫ kernel.ι q = 0 := hinj (by
      change (u ≫ kernel.ι q) ≫ q = (0 : fibreBundle L a ⟶ _) ≫ q
      rw [Category.assoc, kernel.condition, comp_zero, zero_comp])
    exact hu ((cancel_mono (kernel.ι q)).1 (h0.trans zero_comp.symm))
  · intro ha
    have hinf : (KL.phi X L '' dualCurve X L t D K).Infinite :=
      DualCurveInfinite.globalDualCurveInfinite L hdim hamp n hn hh0 hNS t hg D K hKc hD h2 hdeg
    obtain ⟨hq0, hfin, -⟩ := comp_eq_zero_and_finrank_hom_unit_lmE hdim hamp n hn hh0
      hNS t D K hKc s hD hs h2 hinf j q w hS hq φ hφ hdeg hg
    have : Nontrivial (structureModule X.left ⟶ lmE _ s) :=
      Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
    obtain ⟨u, hu⟩ := exists_ne (0 : structureModule X.left ⟶ lmE _ s)
    obtain ⟨e⟩ := KernelsDet.nonempty_iso_of_cls_eq (A := fibreBundle L a)
      (B := SheafOfModules.unit X.left.ringCatSheaf)
      (by rw [cls_fibreBundle, ha, KernelsDet.cls_unit])
    refine exists_ne_zero_of_iso e.symm ⟨kernel.lift q u (hq0 u), fun h0 => hu ?_⟩
    rw [← kernel.lift_ι q u (hq0 u), h0, zero_comp]

/-- **D4 at infinity, as the incidence of the swapped pencil**: `(a, 0) ∈ Z_{(q, φ)}` (the point
`l = ∞` of `Z_φ`) iff `a ∈ K(L)`. -/
theorem inZ_swap_zero_iff (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    (h2 : h0 (curveOf X L t) D = 2)
    {m : ℕ} (j : trivialSheaf X.left m ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact) (hq : q ≠ 0)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hφ : ∀ c : ℂ, φ ≠ c • q)
    (hdeg : divDeg D = n) (hg : IsSmoothCurveOfGenus X L t (n + 1))
    (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    InZ L q φ a 0 ↔ KL.phi X L a = 0 :=
  (exists_ne_zero_iff_of_iso (kernelIsoOfEq (by rw [zero_smul, sub_zero]))).trans
    (exists_hom_kernel_q_ne_zero_iff hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 j q w hS hq φ
      hφ hdeg hg a)

/-- **D4 at finite `l`** (`not_inZ_of_phi_eq_zero`, restated): a point of `Z_φ` is
not over `K(L)`. -/
theorem phi_ne_zero_of_inZ (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    (h2 : h0 (curveOf X L t) D = 2)
    {m : ℕ} (j : trivialSheaf X.left m ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact) (hq : q ≠ 0)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hφ : ∀ c : ℂ, φ ≠ c • q)
    (hdeg : divDeg D = n) (hg : IsSmoothCurveOfGenus X L t (n + 1))
    {a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X} {l : ℂ} (hz : InZ L φ q a l) : KL.phi X L a ≠ 0 :=
  fun ha => not_inZ_of_phi_eq_zero hdim hamp n hn hh0 hNS t D K hKc s hD hs h2
    (DualCurveInfinite.globalDualCurveInfinite L hdim hamp n hn hh0 hNS t hg D K hKc hD h2 hdeg)
    j q w hS hq φ hφ hdeg hg ha l hz

end LM

/-! ### The swapped pencil at `l ≠ 0` -/

section Swap

variable {X : Over (Spec (.of ℂ))} [GrpObj X] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L] {E Q : X.left.Modules}

/-- `ker(q - l φ) = ker(φ - l⁻¹ q)` for `l ≠ 0`. -/
theorem inZ_swap_iff (φ q : E ⟶ Q) (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) {l : ℂ} (hl : l ≠ 0) :
    InZ L q φ a l ↔ InZ L φ q a l⁻¹ := by
  have h : q - l • φ = (-l) • (φ - l⁻¹ • q) := by
    rw [smul_sub, smul_smul, neg_mul, mul_inv_cancel₀ hl]
    simp only [neg_smul, one_smul]
    abel
  exact (exists_ne_zero_iff_of_iso (kernelIsoOfEq h)).trans
    (exists_ne_zero_iff_of_iso (kernelSmulIso (φ - l⁻¹ • q) (neg_ne_zero.2 hl)))

end Swap


/-! ### G2: the branch values, and `J_x` finite -/

section G2

open PencilEndRestrict PencilEndFibre PencilEnd PencilChart SpectralLine EigenQuotient
open EigenFibreClass CartesianMonoidalCategory

attribute [local instance] PencilEnd.famLinear

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

/-- **The second eigen-class.** If `u : P → K_l` (`P ∈ Pic⁰`, `u ≠ 0`) is killed by
`W = Y - y₀` where `Y² = y₀²` and `W ≠ 0`, then a nonzero `v : P⁻¹ → K_l` is killed by
`Y + y₀`: `W` factors as `K_l ↠ P⁻¹ → K_l` (`KernelsDet.exists_shortExact_invL_of_pencil`) and
`W (Y + y₀) = Y² - y₀² = 0`. -/
theorem exists_inv_killed (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    (h2 : h0 (curveOf X L t) D = 2)
    (q φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hφ : ∀ c : ℂ, φ ≠ c • q) (l : ℂ)
    (P : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P]
    (hp : cls P ∈ Faltings.picZero ℂ X) (u : P ⟶ kernel (φ - l • q)) (hu : u ≠ 0)
    (Y : kernel (φ - l • q) ⟶ kernel (φ - l • q)) (y₀ : ℂ)
    (hY : Y ≫ Y = y₀ ^ 2 • 𝟙 (kernel (φ - l • q)))
    (hW : Y - y₀ • 𝟙 (kernel (φ - l • q)) ≠ 0)
    (huW : u ≫ (Y - y₀ • 𝟙 (kernel (φ - l • q))) = 0) :
    ∃ v : @invL X P inferInstance ⟶ kernel (φ - l • q), v ≠ 0 ∧
      v ≫ (Y - (-y₀) • 𝟙 (kernel (φ - l • q))) = 0 := by
  obtain ⟨π, w, hS⟩ := KernelsDet.exists_shortExact_invL_of_pencil hdim hamp n hn hh0 hNS t D K
    hKc s hD hs h2 q φ hφ l P hp u hu
  have : Epi π := hS.epi_g
  have hv : π ≫ hS.exact.desc _ huW = Y - y₀ • 𝟙 (kernel (φ - l • q)) := hS.exact.g_desc _ huW
  refine ⟨hS.exact.desc _ huW, fun h0 => hW (by rw [← hv, h0, comp_zero]), ?_⟩
  rw [← cancel_epi π, ← Category.assoc, hv, comp_zero]
  simp only [Preadditive.sub_comp, Preadditive.comp_sub, hY, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Category.comp_id]
  module

/-- **G2, over a root of `f`.** For a normal form `Y² = f` and `f(l) = 0`, the incidence has a
point `(a, l)` with `2 φ_L(a) = 0`. Proof: the eigen-class `P` of `Y(l)` (a nonzero `P → K_l`
killed by `Y(l)`, `coker Y(l) ≅ P`, `EigenFibreClass.exists_picZero_cokernel_fibreEnd`) and the
second one `P⁻¹` (`exists_inv_killed` with `y₀ = 0`) give `coker Y(l) ≅ P⁻¹` too
(`nonempty_cokernel_fibreEnd_iso`), so `P ≅ P⁻¹`; then `P ≅ P_a` (`exists_phi_eq`). -/
theorem exists_inZ_two_nsmul_of_root (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    (h2 : h0 (curveOf X L t) D = 2)
    (q φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hq : q ≠ 0) (hφ : ∀ c : ℂ, φ ≠ c • q)
    [(lmE _ s).IsQuasicoherent] [(pushedLineBundle L t (K - D)).IsQuasicoherent]
    (hQ : (pushedLineBundle L t (K - D)).IsFiniteType) (h : ∀ l : ℂ, Epi (φ - l • q))
    (b₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily φ q))))
    (f : Polynomial ℂ) (h₀ : b₀ 0 = 1) (hf : b₀ 1 * b₀ 1 = f • (1 : End _))
    {l : ℂ} (hl : f.eval l = 0) :
    ∃ a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X, InZ L φ q a l ∧ 2 • KL.phi X L a = 0 := by
  obtain ⟨P, hP, u, hp, hu, huW, ⟨e⟩⟩ := exists_picZero_cokernel_fibreEnd hdim hamp n hn hh0 hNS
    t D K hKc s hD hs h2 q φ hq hφ hQ h b₀ f h₀ hf l 0 (by rw [hl]; ring)
  have hF := SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree _ _
    (hM := (pencilChart_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs q φ hq hφ).1)
  have hW := sub_ne_zero.2 (fibreEnd_ne_smul hQ φ q h hF b₀ h₀ l 0)
  have hY : fibreEnd hQ φ q h (endLin (R := Polynomial ℂ) _ (b₀ 1)) l ≫
      fibreEnd hQ φ q h (endLin (R := Polynomial ℂ) _ (b₀ 1)) l =
        (0 : ℂ) ^ 2 • 𝟙 (kernel (φ - l • q)) := by
    rw [fibreEnd_comp_self hQ φ q h (b₀ 1) f hf l, hl, zero_pow two_ne_zero]
  obtain ⟨v, hv, hvW⟩ := exists_inv_killed hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 q φ hφ l
    P hp u hu _ 0 hY hW huW
  have := isInvertibleModule_invL P
  have hpi : cls (invL X P) ∈ Faltings.picZero ℂ X := by rw [cls_invL]; exact neg_mem hp
  rw [neg_zero] at hvW
  obtain ⟨e'⟩ := nonempty_cokernel_fibreEnd_iso hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 q φ
    hq hφ hQ h b₀ h₀ l 0 (invL X P) hpi v hv hvW
  have hcls : cls P = -cls P := (KernelsDet.cls_congr (e.symm ≪≫ e')).trans (cls_invL P)
  obtain ⟨a, ha⟩ := PicZeroFamily.exists_phi_eq hdim L hamp hNS P hp
  have := isInvertibleModule_fibreBundle L a
  obtain ⟨e₂⟩ := KernelsDet.nonempty_iso_of_cls_eq (A := P) (B := fibreBundle L a)
    (by rw [cls_fibreBundle, ha])
  refine ⟨a, exists_ne_zero_of_iso e₂ ⟨u, hu⟩, ?_⟩
  rw [ha, two_nsmul]
  nth_rewrite 2 [hcls]
  exact add_neg_cancel _

/-- **The branch values of `Z_φ` are finitely many**: the `a` with `2 φ_L(a) = 0` are finitely
many (`PencilEndFibre.finite_two_nsmul_phi_eq_zero`, `K(L)` finite by `openKLFinite`) and each
`a ∉ K(L)` lies over finitely many `l` (`PencilPointwise.finite_inZ_line`). -/
theorem branchSet_zSet_finite (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    {E Q : X.left.Modules} {r : ℕ} (j : trivialSheaf X.left r ⟶ E) (q : E ⟶ Q) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact) (hE : E.IsCoherent) (φ : E ⟶ Q) :
    (branchSet L (zSet L φ q)).Finite := by
  have hT := finite_two_nsmul_phi_eq_zero (L := L) (openKLFinite X hdim L hamp n hn hh0 hNS)
  have hT' : {a | 2 • KL.phi X L a = 0 ∧ KL.phi X L a ≠ 0}.Finite := hT.subset fun a ha => ha.1
  refine (hT'.biUnion fun a ha => (finite_inZ_line hdim hamp hNS j q w hS hE φ ha.2).1).subset ?_
  rintro l ⟨a, ha, h2a, hz⟩
  exact Set.mem_biUnion (x := a) ⟨h2a, ha⟩ hz

/-- **Every root of `f` is a branch value of `Z_φ`**: `exists_inZ_two_nsmul_of_root`, and
`φ_L(a) ≠ 0` by D4 (`phi_ne_zero_of_inZ`). -/
theorem root_mem_branchSet (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    (h2 : h0 (curveOf X L t) D = 2)
    {r : ℕ} (j : trivialSheaf X.left r ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact) (hq : q ≠ 0)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hφ : ∀ c : ℂ, φ ≠ c • q)
    (hdeg : divDeg D = n) (hg : IsSmoothCurveOfGenus X L t (n + 1))
    [(lmE _ s).IsQuasicoherent] [(pushedLineBundle L t (K - D)).IsQuasicoherent]
    (hQ : (pushedLineBundle L t (K - D)).IsFiniteType) (h : ∀ l : ℂ, Epi (φ - l • q))
    (b₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily φ q))))
    (f : Polynomial ℂ) (h₀ : b₀ 0 = 1) (hf : b₀ 1 * b₀ 1 = f • (1 : End _))
    {l : ℂ} (hl : f.eval l = 0) : l ∈ branchSet L (zSet L φ q) := by
  obtain ⟨a, hz, h2a⟩ := exists_inZ_two_nsmul_of_root hdim hamp n hn hh0 hNS t D K hKc s hD hs
    h2 q φ hq hφ hQ h b₀ f h₀ hf hl
  exact ⟨a, phi_ne_zero_of_inZ hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 j q w hS hq φ hφ hdeg
    hg hz, h2a, hz⟩

/-- **G2, membership.** A configuration whose normal form has degree `m` (`deg f ≤ 2m`), with
the bound `m ≤ n + 1` of T7 as hypothesis `hT7`, has `(m, monicOf f) ∈ jSet L Z_φ n`. -/
theorem mem_jSet (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    (h2 : h0 (curveOf X L t) D = 2)
    {r : ℕ} (j : trivialSheaf X.left r ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact) (hq : q ≠ 0)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hφ : ∀ c : ℂ, φ ≠ c • q)
    (hdeg : divDeg D = n) (hg : IsSmoothCurveOfGenus X L t (n + 1))
    [(lmE _ s).IsQuasicoherent] [(pushedLineBundle L t (K - D)).IsQuasicoherent]
    (hQ : (pushedLineBundle L t (K - D)).IsFiniteType) (h : ∀ l : ℂ, Epi (φ - l • q))
    (b₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily φ q))))
    (f : Polynomial ℂ) (h₀ : b₀ 0 = 1) (hf : b₀ 1 * b₀ 1 = f • (1 : End _))
    (m : ℕ) (hfd : f.natDegree ≤ 2 * m) (hT7 : m ≤ n + 1) :
    (m, monicOf f) ∈ jSet L (zSet L φ q) n := by
  have hf0 := (NotSquare.ne_zero_and_not_isSquare hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 j
    q w hS φ hq hφ hdeg hg b₀ f h₀ hf).1
  refine ⟨hT7, Polynomial.monic_mul_leadingCoeff_inv hf0, (natDegree_monicOf hf0).trans_le hfd,
    fun l hl => ?_⟩
  rw [roots_monicOf hf0, Polynomial.mem_roots hf0] at hl
  exact root_mem_branchSet hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 j q w hS hq φ hφ hdeg hg
    hQ h b₀ f h₀ hf hl

/-- **G2: `J_x` is finite.** For the incidence `Z_φ` of one configuration (in practice
`Z_x`), `jSet L Z_φ n` is finite; by `mem_jSet`, every configuration `c'` with
`zSet L φ' q' = Z_φ` and `m' ≤ n + 1` has `(m', monicOf f') ∈ jSet L Z_φ n`. -/
theorem jSet_zSet_finite (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    {r : ℕ} (j : trivialSheaf X.left r ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact) (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) :
    (jSet L (zSet L φ q) n).Finite :=
  jSet_finite L _ n (branchSet_zSet_finite hdim hamp n hn hh0 hNS j q w hS
    (KernelsEigen.isCoherent_lmE hdim hamp n hn hh0 hNS t D s hD hs) φ)

/-! ### G3, pointwise: the fibre of a second configuration is one of the two fibres -/

/-- `coker(c • g) ≅ coker g` for `c ≠ 0`. -/
noncomputable def cokernelSmulIso {A B : X.left.Modules} (g : A ⟶ B) {c : ℂ} (hc : c ≠ 0) :
    cokernel (c • g) ≅ cokernel g :=
  have : IsIso (c • 𝟙 A) := ⟨⟨c⁻¹ • 𝟙 A, by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, mul_inv_cancel₀ hc,
      one_smul], by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, inv_mul_cancel₀ hc,
      one_smul]⟩⟩
  cokernelIsoOfEq (show c • g = (c • 𝟙 A) ≫ g by rw [Linear.smul_comp, Category.id_comp]) ≪≫
    cokernelEpiComp (c • 𝟙 A) g

/-- **The eigen-class over `(l, y₀)` is `P_a` for a point `(a, l)` of `Z_φ`**:
`coker(Y(l) - y₀) ≅ P_a` with `(a, l) ∈ Z_φ` (`exists_picZero_cokernel_fibreEnd`,
`PicZeroFamily.exists_phi_eq`). -/
theorem exists_inZ_cokernel_iso (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    (h2 : h0 (curveOf X L t) D = 2)
    (q φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hq : q ≠ 0) (hφ : ∀ c : ℂ, φ ≠ c • q)
    [(lmE _ s).IsQuasicoherent] [(pushedLineBundle L t (K - D)).IsQuasicoherent]
    (hQ : (pushedLineBundle L t (K - D)).IsFiniteType) (h : ∀ l : ℂ, Epi (φ - l • q))
    (b₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily φ q))))
    (f : Polynomial ℂ) (h₀ : b₀ 0 = 1) (hf : b₀ 1 * b₀ 1 = f • (1 : End _))
    (l y₀ : ℂ) (hy : y₀ ^ 2 = f.eval l) :
    ∃ a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X, InZ L φ q a l ∧
      Nonempty (cokernel (fibreEnd hQ φ q h (endLin (R := Polynomial ℂ) _ (b₀ 1)) l -
        y₀ • 𝟙 (kernel (φ - l • q))) ≅ fibreBundle L a) := by
  obtain ⟨P, hP, u, hp, hu, -, ⟨e⟩⟩ := exists_picZero_cokernel_fibreEnd hdim hamp n hn hh0 hNS
    t D K hKc s hD hs h2 q φ hq hφ hQ h b₀ f h₀ hf l y₀ hy
  obtain ⟨a, ha⟩ := PicZeroFamily.exists_phi_eq hdim L hamp hNS P hp
  have := isInvertibleModule_fibreBundle L a
  have hcP : cls P = cls (fibreBundle L a) := by rw [cls_fibreBundle, ha]
  obtain ⟨e₂⟩ : Nonempty (P ≅ fibreBundle L a) := KernelsDet.nonempty_iso_of_cls_eq hcP
  exact ⟨a, exists_ne_zero_of_iso e₂ ⟨u, hu⟩, ⟨e ≪≫ e₂⟩⟩

/-- **A point `(a, l)` of `Z_φ` is one of the two eigen-classes over `l`**: for `y₀² = f(l)`,
`P_a ≅ coker(Y(l) - y₀)` or `P_a ≅ coker(Y(l) + y₀)`. The classes of `Pic⁰` mapping into `K_l`
are `±[P]` (`KernelsDet.cls_eq_neg_of_pencil`), with `P = coker(Y(l) - y₀)`, and
`P⁻¹ = coker(Y(l) + y₀)` (`exists_inv_killed`). -/
theorem cokernel_iso_or_of_inZ (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    (h2 : h0 (curveOf X L t) D = 2)
    (q φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hq : q ≠ 0) (hφ : ∀ c : ℂ, φ ≠ c • q)
    [(lmE _ s).IsQuasicoherent] [(pushedLineBundle L t (K - D)).IsQuasicoherent]
    (hQ : (pushedLineBundle L t (K - D)).IsFiniteType) (h : ∀ l : ℂ, Epi (φ - l • q))
    (b₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily φ q))))
    (f : Polynomial ℂ) (h₀ : b₀ 0 = 1) (hf : b₀ 1 * b₀ 1 = f • (1 : End _))
    (l y₀ : ℂ) (hy : y₀ ^ 2 = f.eval l) (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (hz : InZ L φ q a l) :
    Nonempty (fibreBundle L a ≅ cokernel (fibreEnd hQ φ q h
        (endLin (R := Polynomial ℂ) _ (b₀ 1)) l -
        y₀ • 𝟙 (kernel (φ - l • q)))) ∨
      Nonempty (fibreBundle L a ≅ cokernel (fibreEnd hQ φ q h
        (endLin (R := Polynomial ℂ) _ (b₀ 1)) l -
        (-y₀) • 𝟙 (kernel (φ - l • q)))) := by
  obtain ⟨P, hP, u, hp, hu, huW, ⟨e⟩⟩ := exists_picZero_cokernel_fibreEnd hdim hamp n hn hh0 hNS
    t D K hKc s hD hs h2 q φ hq hφ hQ h b₀ f h₀ hf l y₀ hy
  have := isInvertibleModule_fibreBundle L a
  have hpa : cls (fibreBundle L a) ∈ Faltings.picZero ℂ X := by
    rw [cls_fibreBundle]; exact phi_mem_picZero L a
  obtain ⟨u₁, hu₁⟩ := hz
  by_cases hc : cls (fibreBundle L a) = cls P
  · left
    obtain ⟨e₃⟩ : Nonempty (fibreBundle L a ≅ P) := KernelsDet.nonempty_iso_of_cls_eq hc
    exact ⟨e₃ ≪≫ e.symm⟩
  · right
    have hneg := KernelsDet.cls_eq_neg_of_pencil hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 q φ
      hφ l P (fibreBundle L a) hp hpa hc u u₁ hu hu₁
    have hF := SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree _ _
      (hM := (pencilChart_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs q φ hq hφ).1)
    have hW := sub_ne_zero.2 (fibreEnd_ne_smul hQ φ q h hF b₀ h₀ l y₀)
    have hY : fibreEnd hQ φ q h (endLin (R := Polynomial ℂ) _ (b₀ 1)) l ≫
        fibreEnd hQ φ q h (endLin (R := Polynomial ℂ) _ (b₀ 1)) l =
          y₀ ^ 2 • 𝟙 (kernel (φ - l • q)) := by
      rw [fibreEnd_comp_self hQ φ q h (b₀ 1) f hf l, hy]
    obtain ⟨v, hv, hvW⟩ := exists_inv_killed hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 q φ hφ l
      P hp u hu _ y₀ hY hW huW
    have := isInvertibleModule_invL P
    have hpi : cls (invL X P) ∈ Faltings.picZero ℂ X := by rw [cls_invL]; exact neg_mem hp
    obtain ⟨e₄⟩ := nonempty_cokernel_fibreEnd_iso hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 q φ
      hq hφ hQ h b₀ h₀ l (-y₀) (invL X P) hpi v hv hvW
    have hc' : cls (fibreBundle L a) = cls (invL X P) := by rw [cls_invL]; exact hneg
    obtain ⟨e₃⟩ : Nonempty (fibreBundle L a ≅ invL X P) := KernelsDet.nonempty_iso_of_cls_eq hc'
    exact ⟨e₃ ≪≫ e₄.symm⟩

/-- **G3 on the fibres, as cokernels.** Two configurations with the same `f` (on possibly
different curves `C_t`, `C_t'`), and with `Z_{φ'} ⊆ Z_φ`. For `y₀² = f(l)`:
`coker(Y'(l) - y₀)` is isomorphic to `coker(Y(l) - y₀)` or to `coker(Y(l) + y₀)`
(`exists_inZ_cokernel_iso` for the second configuration, `cokernel_iso_or_of_inZ` for the
first). -/
theorem cokernel_sign_dichotomy (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    (h2 : h0 (curveOf X L t) D = 2)
    (q φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hq : q ≠ 0) (hφ : ∀ c : ℂ, φ ≠ c • q)
    [(lmE _ s).IsQuasicoherent] [(pushedLineBundle L t (K - D)).IsQuasicoherent]
    (hQ : (pushedLineBundle L t (K - D)).IsFiniteType) (h : ∀ l : ℂ, Epi (φ - l • q))
    (b₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily φ q))))
    (f : Polynomial ℂ) (h₀ : b₀ 0 = 1) (hf : b₀ 1 * b₀ 1 = f • (1 : End _))
    (t' : Γ(L, ⊤)) [IsProper (curveOf X L t')] [Smooth (curveOf X L t')]
    [IsCurve ℂ (curveOf X L t')]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t').subscheme]
    (D' K' : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t').subscheme →₀ ℤ)
    (hKc' : IsCanonicalDivisor (curveOf X L t') K')
    (s' : Fin (h0 (curveOf X L t') D') → (pushedLineBundle L t' D').sections)
    (hD' : IsBasePointFree (curveOf X L t') D') (hs' : IsLMData L t' D' s')
    (h2' : h0 (curveOf X L t') D' = 2)
    (q' φ' : lmE _ s' ⟶ pushedLineBundle L t' (K' - D')) (hq' : q' ≠ 0)
    (hφ' : ∀ c : ℂ, φ' ≠ c • q')
    [(lmE _ s').IsQuasicoherent] [(pushedLineBundle L t' (K' - D')).IsQuasicoherent]
    (hQ' : (pushedLineBundle L t' (K' - D')).IsFiniteType) (h' : ∀ l : ℂ, Epi (φ' - l • q'))
    (b₀' : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily φ' q'))))
    (h₀' : b₀' 0 = 1) (hf' : b₀' 1 * b₀' 1 = f • (1 : End _))
    (hZ : ∀ a l, InZ L φ' q' a l → InZ L φ q a l) (l y₀ : ℂ) (hy : y₀ ^ 2 = f.eval l) :
    Nonempty (cokernel (fibreEnd hQ' φ' q' h' (endLin (R := Polynomial ℂ) _ (b₀' 1)) l -
        y₀ • 𝟙 (kernel (φ' - l • q'))) ≅
      cokernel (fibreEnd hQ φ q h (endLin (R := Polynomial ℂ) _ (b₀ 1)) l -
        y₀ • 𝟙 (kernel (φ - l • q)))) ∨
    Nonempty (cokernel (fibreEnd hQ' φ' q' h' (endLin (R := Polynomial ℂ) _ (b₀' 1)) l -
        y₀ • 𝟙 (kernel (φ' - l • q'))) ≅
      cokernel (fibreEnd hQ φ q h (endLin (R := Polynomial ℂ) _ (b₀ 1)) l -
        (-y₀) • 𝟙 (kernel (φ - l • q)))) := by
  obtain ⟨a, hz', ⟨e'⟩⟩ := exists_inZ_cokernel_iso hdim hamp n hn hh0 hNS t' D' K' hKc' s' hD'
    hs' h2' q' φ' hq' hφ' hQ' h' b₀' f h₀' hf' l y₀ hy
  rcases cokernel_iso_or_of_inZ hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 q φ hq hφ hQ h b₀ f
    h₀ hf l y₀ hy a (hZ a l hz') with he | he
  · exact Or.inl (he.map fun e => e' ≪≫ e)
  · exact Or.inr (he.map fun e => e' ≪≫ e)

/-- `Y ↦ Y(l)` commutes with `-`. -/
theorem fibreEnd_neg {E Q : X.left.Modules} [E.IsQuasicoherent] [Q.IsQuasicoherent]
    (hQ : Q.IsFiniteType) (φ q : E ⟶ Q) (h : ∀ l : ℂ, Epi (φ - l • q))
    (Y : kernel (pencilFamily φ q) ⟶ kernel (pencilFamily φ q)) (l : ℂ) :
    fibreEnd hQ φ q h (-Y) l = -fibreEnd hQ φ q h Y l := by
  simp only [fibreEnd, Functor.map_neg, Preadditive.neg_comp, Preadditive.comp_neg]

/-- **The fibre of the eigen-quotient of `-Y`** over `τ = (l, y₀)` is `coker(Y(l) + y₀)`. -/
noncomputable def fibreNegIso {E Q : X.left.Modules} [E.IsQuasicoherent] [Q.IsQuasicoherent]
    (hQ : Q.IsFiniteType) (φ q : E ⟶ Q) (h : ∀ l : ℂ, Epi (φ - l • q)) {f : Polynomial ℂ}
    (Y : kernel (pencilFamily φ q) ⟶ kernel (pencilFamily φ q))
    (τ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ chartBase f) :
    (Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj
        (chartQuot X f (kernel (pencilFamily φ q)) (-Y)) ≅
      cokernel (fibreEnd hQ φ q h Y (ptL τ) - (-ptY τ) • 𝟙 (kernel (φ - ptL τ • q))) :=
  pencilFibreIso hQ φ q h (-Y) τ ≪≫
    cokernelIsoOfEq (show fibreEnd hQ φ q h (-Y) (ptL τ) - ptY τ • 𝟙 _ =
        (-1 : ℂ) • (fibreEnd hQ φ q h Y (ptL τ) - (-ptY τ) • 𝟙 _) by
      rw [fibreEnd_neg, neg_smul, one_smul, neg_smul]; abel) ≪≫
    cokernelSmulIso _ (by norm_num)

/-- **G3 on the fibres of the chart at `0`.** Two configurations with the same `f` and
`Z_{φ'} ⊆ Z_φ`: over every `ℂ`-point `τ` of `Spec B₀`, the fibre of the eigen-quotient of `Y'`
is that of `Y` or that of `-Y` (`cokernel_sign_dichotomy`, `pencilFibreIso`). This is the
hypothesis "the classes of the fibres are `±c(l)`", read from `Z_x`. The chart at `∞` is the same
statement for the swapped pencils `(q, φ)`, `(q', φ')` (`inZ_swap_iff`, and `inZ_swap_zero_iff`
over `l = ∞`). -/
theorem fibre_chartQuot_sign_dichotomy (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    (h2 : h0 (curveOf X L t) D = 2)
    (q φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hq : q ≠ 0) (hφ : ∀ c : ℂ, φ ≠ c • q)
    [(lmE _ s).IsQuasicoherent] [(pushedLineBundle L t (K - D)).IsQuasicoherent]
    (hQ : (pushedLineBundle L t (K - D)).IsFiniteType) (h : ∀ l : ℂ, Epi (φ - l • q))
    (b₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily φ q))))
    (f : Polynomial ℂ) (h₀ : b₀ 0 = 1) (hf : b₀ 1 * b₀ 1 = f • (1 : End _))
    (t' : Γ(L, ⊤)) [IsProper (curveOf X L t')] [Smooth (curveOf X L t')]
    [IsCurve ℂ (curveOf X L t')]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t').subscheme]
    (D' K' : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t').subscheme →₀ ℤ)
    (hKc' : IsCanonicalDivisor (curveOf X L t') K')
    (s' : Fin (h0 (curveOf X L t') D') → (pushedLineBundle L t' D').sections)
    (hD' : IsBasePointFree (curveOf X L t') D') (hs' : IsLMData L t' D' s')
    (h2' : h0 (curveOf X L t') D' = 2)
    (q' φ' : lmE _ s' ⟶ pushedLineBundle L t' (K' - D')) (hq' : q' ≠ 0)
    (hφ' : ∀ c : ℂ, φ' ≠ c • q')
    [(lmE _ s').IsQuasicoherent] [(pushedLineBundle L t' (K' - D')).IsQuasicoherent]
    (hQ' : (pushedLineBundle L t' (K' - D')).IsFiniteType) (h' : ∀ l : ℂ, Epi (φ' - l • q'))
    (b₀' : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily φ' q'))))
    (h₀' : b₀' 0 = 1) (hf' : b₀' 1 * b₀' 1 = f • (1 : End _))
    (hZ : ∀ a l, InZ L φ' q' a l → InZ L φ q a l) (τ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ chartBase f) :
    Nonempty ((Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj
        (chartQuot X f (kernel (pencilFamily φ' q')) (endLin (R := Polynomial ℂ) _ (b₀' 1))) ≅
      (Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj
        (chartQuot X f (kernel (pencilFamily φ q)) (endLin (R := Polynomial ℂ) _ (b₀ 1)))) ∨
    Nonempty ((Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj
        (chartQuot X f (kernel (pencilFamily φ' q')) (endLin (R := Polynomial ℂ) _ (b₀' 1))) ≅
      (Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj
        (chartQuot X f (kernel (pencilFamily φ q)) (-endLin (R := Polynomial ℂ) _ (b₀ 1)))) := by
  rcases cokernel_sign_dichotomy hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 q φ hq hφ hQ h b₀ f
    h₀ hf t' D' K' hKc' s' hD' hs' h2' q' φ' hq' hφ' hQ' h' b₀' h₀' hf' hZ (ptL τ) (ptY τ)
    (by rw [pow_two, ptY_mul_self]) with he | he
  · exact Or.inl (he.map fun e => pencilFibreIso hQ' φ' q' h' _ τ ≪≫ e ≪≫
      (pencilFibreIso hQ φ q h _ τ).symm)
  · exact Or.inr (he.map fun e => pencilFibreIso hQ' φ' q' h' _ τ ≪≫ e ≪≫
      (fibreNegIso hQ φ q h _ τ).symm)

end G2

/-! ### G3 globally: one sign on an irreducible chart, then the seesaw -/

section G3Global

open CartesianMonoidalCategory EigenQuotient
open Stacks.SheafOfModules (pullbackPicardHom)

/-- **Jacobson and irreducible**: two closed sets that together contain every closed point
cannot both be proper. -/
theorem eq_univ_or_eq_univ {T : Type*} [TopologicalSpace T] [JacobsonSpace T]
    [IrreducibleSpace T] {A B : Set T} (hA : IsClosed A) (hB : IsClosed B)
    (h : closedPoints T ⊆ A ∪ B) : A = Set.univ ∨ B = Set.univ := by
  have hu : A ∪ B = Set.univ := by
    rw [← Set.univ_subset_iff, ← closure_closedPoints]
    exact closure_minimal h (hA.union hB)
  by_contra hne
  push Not at hne
  obtain ⟨x, hxA, hxB⟩ := nonempty_preirreducible_inter hA.isOpen_compl hB.isOpen_compl
    (Set.nonempty_compl.2 hne.1) (Set.nonempty_compl.2 hne.2)
  have hx : x ∈ A ∪ B := hu ▸ Set.mem_univ x
  rcases hx with hx | hx
  · exact hxA hx
  · exact hxB hx

/-- The chart `Spec B₀` is a Jacobson space (finite type over `ℂ`), and irreducible when `f` is
not a square (`B₀` is then a domain, `DoubleCover.isDomain_chart₀_iff`). -/
theorem jacobsonSpace_irreducibleSpace_chartBase {f : Polynomial ℂ} (hsq : ¬ IsSquare f) :
    JacobsonSpace (chartBase f).left ∧ IrreducibleSpace (chartBase f).left := by
  have : IsDomain (DoubleCover.Chart₀ f) := DoubleCover.isDomain_chart₀_iff.2 hsq
  exact ⟨LocallyOfFiniteType.jacobsonSpace (chartBase f).hom,
    inferInstanceAs (IrreducibleSpace (Spec (.of (DoubleCover.Chart₀ f))))⟩

/-- `Pic (Spec ℂ) = 0`. -/
theorem picardGroup_spec_eq_zero (c : (Spec (.of ℂ)).picardGroup) : c = 0 := by
  obtain ⟨M, hM, rfl⟩ := Stacks.SheafOfModules.exists_picardClass_eq (Spec (.of ℂ)).presheaf
    (Spec (.of ℂ)).ringCatIsSheaf c
  have := hM
  exact (Stacks.SheafOfModules.picardClass_eq_zero_iff _ _ _ _).2
    (Stacks.PicardUFD.isTrivial_of_isInvertible_spec ℂ _)

variable (X T : Over (Spec (.of ℂ))) [IsProper X.hom] [GeometricallyIntegral X.hom]
  [IsReduced T.left] [LocallyOfFiniteType T.hom]

/-- **The seesaw with a twist from the base.** Two classes on `X × T` with the same restriction
to `X × {t}` for every `ℂ`-point `t` differ by `pr₂^* M`, `M` their difference on `{o} × T`. -/
theorem eq_add_pullback_snd (o : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (c₁ c₂ : (X ⊗ T).left.picardGroup)
    (hfib : ∀ t : 𝟙_ (Over (Spec (.of ℂ))) ⟶ T,
      pullbackPicardHom (lift (𝟙 X) (toUnit X ≫ t)).left c₁ =
        pullbackPicardHom (lift (𝟙 X) (toUnit X ≫ t)).left c₂) :
    c₁ = c₂ + pullbackPicardHom (snd X T).left
      (pullbackPicardHom (lift (toUnit T ≫ o) (𝟙 T)).left (c₁ - c₂)) := by
  refine SeesawReduced.seesaw_point_eq X T o _ _ (fun t => ?_) ?_
  · rw [map_add, KL.pullbackPicardHom_comp_apply, ← Over.comp_left, lift_snd, Over.comp_left,
      ← KL.pullbackPicardHom_comp_apply, picardGroup_spec_eq_zero (pullbackPicardHom t.left _),
      map_zero, add_zero, hfib t]
  · rw [map_add, KL.pullbackPicardHom_comp_apply, ← Over.comp_left, lift_snd, Over.id_left,
      KL.pullbackPicardHom_id_apply, map_sub]
    abel

/-- **The closedness G3 needs (not proved here).** Closed sets `A`, `B` of the base, together
containing every closed point, with: `A` everything ⇒ the fibres of `N'` are those of `Np`, `B`
everything ⇒ they are those of `Nm`. On `T = Spec B₀` the pointwise half is
`fibre_chartQuot_sign_dichotomy` (closed points of `Spec B₀` are `ℂ`-points); the closedness of
the two loci is the Stacks statement `Cube.isClosed_setOf_isTrivial_fiber` for `N' ⊗ N_±⁻¹`
(primes of a Noetherian `ℂ`-algebra, fibres over residue fields), whose bridge to `ℂ`-points is
not written. -/
def SignLociClosed (N' Np Nm : (X ⊗ T).left.Modules) : Prop :=
  ∃ A B : Set T.left, IsClosed A ∧ IsClosed B ∧ closedPoints T.left ⊆ A ∪ B ∧
    (A = Set.univ → ∀ t : 𝟙_ (Over (Spec (.of ℂ))) ⟶ T,
      Nonempty ((Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ t)).left).obj N' ≅
        (Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ t)).left).obj Np)) ∧
    (B = Set.univ → ∀ t : 𝟙_ (Over (Spec (.of ℂ))) ⟶ T,
      Nonempty ((Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ t)).left).obj N' ≅
        (Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ t)).left).obj Nm))

/-- **G3, the sign, conditional on `SignLociClosed`.** On a Jacobson irreducible base (the chart
`Spec B₀` when `f` is not a square, `jacobsonSpace_irreducibleSpace_chartBase`), one sign `ε`
serves every fibre, and then `[N'] = [N_ε] + pr₂^*[M]` (`eq_add_pullback_snd`). -/
theorem exists_sign_cls_eq [JacobsonSpace T.left] [IrreducibleSpace T.left]
    (o : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (N' Np Nm : (X ⊗ T).left.Modules)
    (hN' : Stacks.SheafOfModules.IsInvertible (X ⊗ T).left.presheaf
      (X ⊗ T).left.ringCatIsSheaf N')
    (hNp : Stacks.SheafOfModules.IsInvertible (X ⊗ T).left.presheaf
      (X ⊗ T).left.ringCatIsSheaf Np)
    (hNm : Stacks.SheafOfModules.IsInvertible (X ⊗ T).left.presheaf
      (X ⊗ T).left.ringCatIsSheaf Nm)
    (hS : SignLociClosed X T N' Np Nm) :
    (∃ m : T.left.picardGroup,
      Stacks.SheafOfModules.picardClass (X ⊗ T).left.presheaf (X ⊗ T).left.ringCatIsSheaf N' hN' =
        Stacks.SheafOfModules.picardClass (X ⊗ T).left.presheaf (X ⊗ T).left.ringCatIsSheaf Np hNp +
          pullbackPicardHom (snd X T).left m) ∨
    (∃ m : T.left.picardGroup,
      Stacks.SheafOfModules.picardClass (X ⊗ T).left.presheaf (X ⊗ T).left.ringCatIsSheaf N' hN' =
        Stacks.SheafOfModules.picardClass (X ⊗ T).left.presheaf (X ⊗ T).left.ringCatIsSheaf Nm hNm +
          pullbackPicardHom (snd X T).left m) := by
  obtain ⟨A, B, hA, hB, hAB, hA', hB'⟩ := hS
  rcases eq_univ_or_eq_univ hA hB hAB with h | h
  · exact Or.inl ⟨_, eq_add_pullback_snd X T o _ _ fun t =>
      SeesawReduced.pullbackPicardHom_eq_of_iso _ N' Np hN' hNp (hA' h t)⟩
  · exact Or.inr ⟨_, eq_add_pullback_snd X T o _ _ fun t =>
      SeesawReduced.pullbackPicardHom_eq_of_iso _ N' Nm hN' hNm (hB' h t)⟩

/-- **Overlap compatibility, pointwise.** If over a point of the overlap of the charts the two
candidate fibres are not isomorphic (`Ap ≇ Am`), the signs `ε₀` (chart at `0`) and `ε₁` (chart at
`∞`) read there agree. What is NOT proved: that the overlap has such a point, and the
identification of the two charts' eigen-quotients on the overlap
(`EigenQuotientChart.chartOverlapIso`) as the same `A`. -/
theorem sign_eq_of_overlap {C : Type*} [Category C] {A Ap Am : C} (hpm : IsEmpty (Ap ≅ Am))
    (ε₀ ε₁ : Bool) (h₀ : Nonempty (A ≅ cond ε₀ Ap Am)) (h₁ : Nonempty (A ≅ cond ε₁ Ap Am)) :
    ε₀ = ε₁ := by
  cases ε₀ <;> cases ε₁
  · rfl
  · exact (hpm.false (h₁.some.symm ≪≫ h₀.some)).elim
  · exact (hpm.false (h₀.some.symm ≪≫ h₁.some)).elim
  · rfl

end G3Global

/-! ### The contract of `Count.SpectralTypes`: the normalisation half -/

section Contract

open TopologicalSpace PencilFamily DegreeGMinusOne IncidenceRational IncidenceScheme
open IncidenceAction PencilChiZero CountSplit InfBN Rigidity
open PencilChart PencilEnd CartesianMonoidalCategory EigenQuotient
open Stacks.SheafOfModules (pullbackPicardHom)

attribute [local instance] PencilEnd.famLinear

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

omit [GrpObj X] [IsAbelianVariety ℂ X] in
/-- `c • g` is epi for `g` epi and `c ≠ 0`. -/
theorem epi_smul {A B : X.left.Modules} (g : A ⟶ B) [Epi g] {c : ℂ} (hc : c ≠ 0) :
    Epi (c • g) := by
  have : IsIso (c • 𝟙 B) := ⟨⟨c⁻¹ • 𝟙 B, by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, mul_inv_cancel₀ hc,
      one_smul], by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, inv_mul_cancel₀ hc,
      one_smul]⟩⟩
  rw [show c • g = g ≫ (c • 𝟙 B) by rw [Linear.comp_smul, Category.comp_id]]
  infer_instance

variable (L) in
/-- **A pencil normalised of type `i`** (contract (i)). `i = (m, g) ∈ J_x = jSet L Z n`, the
incidence of `(φ', q)` is `Z` (`Z = Z_x`, the reference incidence of the point), and `(φ', q)`
has normal forms (`Count.NormalForms`) of order `m` at infinity with `monicOf f' = g`. -/
def IsNormalisedOfType (Z : Set ((𝟙_ (Over (Spec (.of ℂ))) ⟶ X) × ℂ)) (n : ℕ)
    (i : ℕ × Polynomial ℂ) {E Q : X.left.Modules} [E.IsQuasicoherent] [Q.IsQuasicoherent]
    (hQ : Q.IsFiniteType) (φ' q : E ⟶ Q) : Prop :=
  i ∈ jSet L Z n ∧ zSet L φ' q = Z ∧ ∃ (h₁ : ∀ l : ℂ, Epi (φ' - l • q))
    (h₁' : ∀ l : ℂ, Epi (q - l • φ'))
    (b₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily φ' q))))
    (f' : Polynomial ℂ)
    (b₁ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamilyInfty φ' q))))
    (f₁' : Polynomial ℂ), Count.NormalForms hQ φ' q h₁ h₁' b₀ f' b₁ f₁' i.1 ∧ monicOf f' = i.2

/-- **Contract (ii) for one pencil, given G1.** If `Z` is an affine image of `Z_φ`
(`AffineRelated`, G1), then `φ' = α φ + β q` is not in `ℂ q`, both `φ' - l q` and `q - l φ'`
are epi, and `(φ', q)` is normalised of some type `i ∈ jSet L Z n`: the normal forms are
`PencilEnd.exists_normalForms_lmE` for `(φ', q)`, the order bound `m ≤ n + 1` is
`Theta.le_succ_of_normalForms_lmE`, and `i = (m, monicOf f')` (`mem_jSet`). -/
theorem exists_isNormalisedOfType (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    (h2 : h0 (curveOf X L t) D = 2)
    {r : ℕ} (j : trivialSheaf X.left r ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact) (hq : q ≠ 0)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hφ : ∀ c : ℂ, φ ≠ c • q)
    (hdeg : divDeg D = n) (hg : IsSmoothCurveOfGenus X L t (n + 1))
    [(lmE _ s).IsQuasicoherent] [(pushedLineBundle L t (K - D)).IsQuasicoherent]
    (hQ : (pushedLineBundle L t (K - D)).IsFiniteType) (h : ∀ l : ℂ, Epi (φ - l • q))
    (h' : ∀ l : ℂ, Epi (q - l • φ)) (Z : Set ((𝟙_ (Over (Spec (.of ℂ))) ⟶ X) × ℂ))
    (hrel : AffineRelated Z (zSet L φ q)) :
    ∃ (i : ℕ × Polynomial ℂ) (φ' : lmE _ s ⟶ pushedLineBundle L t (K - D)),
      (∀ c : ℂ, φ' ≠ c • q) ∧ IsNormalisedOfType L Z n i hQ φ' q := by
  obtain ⟨α, β, hα, hZ⟩ := hrel
  have hφ' : ∀ c : ℂ, α • φ + β • q ≠ c • q := fun c hc => hφ ((c - β) / α) (by
    have e : α • φ = (c - β) • q := by rw [sub_smul, ← hc]; abel
    calc φ = α⁻¹ • (α • φ) := by rw [smul_smul, inv_mul_cancel₀ hα, one_smul]
      _ = ((c - β) / α) • q := by rw [e, smul_smul, div_eq_inv_mul])
  have h₁ : ∀ l : ℂ, Epi (α • φ + β • q - l • q) := fun l => by
    have e : α • φ + β • q - l • q = α • (φ - ((l - β) / α) • q) := by
      rw [smul_sub, smul_smul, mul_div_cancel₀ _ hα, sub_smul]
      abel
    have := h ((l - β) / α)
    rw [e]
    exact epi_smul _ hα
  have h₁' : ∀ l : ℂ, Epi (q - l • (α • φ + β • q)) := fun l => by
    by_cases hb : 1 - l * β = 0
    · have hl : l ≠ 0 := by rintro rfl; simp at hb
      have e : q - l • (α • φ + β • q) = (-(l * α)) • φ := by
        have e' : q - l • (α • φ + β • q) = (1 - l * β) • q + (-(l * α)) • φ := by module
        rw [e', hb, zero_smul, zero_add]
      have := h 0
      rw [zero_smul, sub_zero] at this
      rw [e]
      exact epi_smul _ (neg_ne_zero.2 (mul_ne_zero hl hα))
    · have e : q - l • (α • φ + β • q) = (1 - l * β) • (q - (l * α / (1 - l * β)) • φ) := by
        rw [smul_sub, smul_smul, mul_div_cancel₀ _ hb]
        module
      have := h' (l * α / (1 - l * β))
      rw [e]
      exact epi_smul _ hb
  obtain ⟨b₀, f, b₁, f₁, d, h₀, hf, h₁0, hf₁, hf0, hfd, hrefl, hglue⟩ :=
    PencilEnd.exists_normalForms_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 j q w hS
      (α • φ + β • q) hq hφ' hdeg hg hQ h₁ h₁'
  have hdn := Theta.le_succ_of_normalForms_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 j q w
    hS (α • φ + β • q) hq hφ' hdeg hg hQ h₁ h₁' b₀ f b₁ f₁ d h₀ hf h₁0 hf₁ hglue
  have hzs : zSet L (α • φ + β • q) q = Z := (zSet_affine φ q hα β).trans hZ.symm
  have hmem := mem_jSet hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 j q w hS hq (α • φ + β • q)
    hφ' hdeg hg hQ h₁ b₀ f h₀ hf d hfd hdn
  rw [hzs] at hmem
  exact ⟨(d, monicOf f), α • φ + β • q, hφ', hmem, hzs, h₁, h₁', b₀, f, b₁, f₁,
    ⟨h₀, hf, h₁0, hf₁, hf0, hfd, hrefl, hglue⟩, rfl⟩

variable (X L) in
/-- **G1 and B1 at the point `x`, as one hypothesis (not proved here).** Every pencil on a
smooth `C_t` of genus `n + 1` with a rational quotient datum over `x` (the hypotheses of
`Count.SpectralTypes`) and `φ ∉ ℂ q` has incidence `Z_φ` an affine image of the reference `Z`
chosen from `x` alone. The pencil is in general position (`φ - l q` and `q - l φ` epi, the
hypotheses of `Count.SpectralTypes`): the proof of G1 uses the finiteness of `A₂`, which route T
(`Theta`) proves from the normal forms of such a pencil. -/
def NormalisationAt (n : ℕ) (x : X.left) (Z : Set ((𝟙_ (Over (Spec (.of ℂ))) ⟶ X) × ℂ)) :
    Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ),
    IsCanonicalDivisor (curveOf X L t) K →
    ∀ (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections),
    IsBasePointFree (curveOf X L t) D → IsLMData L t D s → h0 (curveOf X L t) D = 2 →
    divDeg D = n → IsSmoothCurveOfGenus X L t (n + 1) →
    (∃ (Z₀ : Closeds (fam X)) (_ : IsIntegral (redSub Z₀)),
      RationalQuotientDatum X L t D K Z₀ ∧ genPt X Z₀ = x) →
    ∀ {m : ℕ} (j : trivialSheaf X.left m ⟶ lmE _ s) (q : lmE _ s ⟶ pushedLineBundle L t (K - D))
      (w : j ≫ q = 0), (ShortComplex.mk j q w).ShortExact →
    ∀ (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)), q ≠ 0 → (∀ c : ℂ, φ ≠ c • q) →
    ∀ [(lmE _ s).IsQuasicoherent] [(pushedLineBundle L t (K - D)).IsQuasicoherent]
      (_ : (pushedLineBundle L t (K - D)).IsFiniteType), (∀ l : ℂ, Epi (φ - l • q)) →
      (∀ l : ℂ, Epi (q - l • φ)) →
    AffineRelated Z (zSet L φ q)

variable (X L) in
/-- **The normalisation half of `Count.SpectralTypes` at `x`** (contract (i) + (ii)): a
countable index type `I`, chosen with `Z` before the curve, with orders `m i` and monic
polynomials `g i`, such that every pencil over `x` with `φ ∉ ℂ q` has some `φ' ∉ ℂ q` normalised
of type `(m i, g i)` (`IsNormalisedOfType`). The other half, `LocusRelation (C i) e (f i) t`
for reference configurations `C i` with `(C i).m = m i`, is `Reconstruct`'s. -/
def NormalisationTypes (n : ℕ) (x : X.left) (Z : Set ((𝟙_ (Over (Spec (.of ℂ))) ⟶ X) × ℂ)) :
    Prop :=
  ∃ (I : Type) (_ : Countable I) (m : I → ℕ) (g : I → Polynomial ℂ),
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ),
    IsCanonicalDivisor (curveOf X L t) K →
    ∀ (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections),
    IsBasePointFree (curveOf X L t) D → IsLMData L t D s → h0 (curveOf X L t) D = 2 →
    divDeg D = n → IsSmoothCurveOfGenus X L t (n + 1) →
    (∃ (Z₀ : Closeds (fam X)) (_ : IsIntegral (redSub Z₀)),
      RationalQuotientDatum X L t D K Z₀ ∧ genPt X Z₀ = x) →
    ∀ {r : ℕ} (j : trivialSheaf X.left r ⟶ lmE _ s) (q : lmE _ s ⟶ pushedLineBundle L t (K - D))
      (w : j ≫ q = 0), (ShortComplex.mk j q w).ShortExact →
    ∀ (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)), q ≠ 0 → (∀ c : ℂ, φ ≠ c • q) →
    ∀ [(lmE _ s).IsQuasicoherent] [(pushedLineBundle L t (K - D)).IsQuasicoherent]
      (hQ : (pushedLineBundle L t (K - D)).IsFiniteType), (∀ l : ℂ, Epi (φ - l • q)) →
      (∀ l : ℂ, Epi (q - l • φ)) →
    ∃ (i : I) (φ' : lmE _ s ⟶ pushedLineBundle L t (K - D)),
      (∀ c : ℂ, φ' ≠ c • q) ∧ IsNormalisedOfType L Z n (m i, g i) hQ φ' q

/-- **Contract (i) + (ii), conditional on `NormalisationAt` (G1 + B1).** With `I = J_x =
jSet L Z n` (countable: finite, `jSet_finite`, whenever `branchSet L Z` is finite, which holds
for `Z` the incidence of any configuration, `branchSet_zSet_finite`), every pencil over `x` is
normalised of a type in `I` (`exists_isNormalisedOfType`). -/
theorem normalisationTypes (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (x : X.left) (Z : Set ((𝟙_ (Over (Spec (.of ℂ))) ⟶ X) × ℂ)) (hZ : (branchSet L Z).Finite)
    (hx : NormalisationAt X L n x Z) : NormalisationTypes X L n x Z := by
  refine ⟨jSet L Z n, (jSet_finite L Z n hZ).countable.to_subtype, fun i => i.1.1,
    fun i => i.1.2, ?_⟩
  intro t _ _ _ _ D K hKc s hD hs h2 hdeg hg hZ₀ r j q w hS φ hq hφ _ _ hQ h h'
  obtain ⟨i, φ', hφ', hi⟩ := exists_isNormalisedOfType hdim hamp n hn hh0 hNS t D K hKc s hD hs
    h2 j q w hS hq φ hφ hdeg hg hQ h h' Z
    (hx t D K hKc s hD hs h2 hdeg hg hZ₀ j q w hS φ hq hφ hQ h h')
  exact ⟨⟨i, hi.1⟩, φ', hφ', hi⟩

end Contract

/-! ### Contract (iii): the hypothesis `hfib` of `Reconstruct.existsUnique_pairIso_chart` -/

section Hfib

open CartesianMonoidalCategory EigenQuotient

variable {X : Over (Spec (.of ℂ))}

/-- **Contract (iii).** On the chart `Spec B₀` (`f` not a square), `SignLociClosed` gives one
sign for every `ℂ`-point: with `N₊ = chartQuot X f G Y` and `N₋ = chartQuot X f G (-Y)` (the
reference) and `N' = chartQuot X f G' Y'` (the pencil), each disjunct is (up to `Iso.symm`)
the hypothesis `hfib` of `Reconstruct.existsUnique_pairIso_chart` for `(G', Y')` and `(G, ±Y)`;
`(-Y) ≫ (-Y) = Y ≫ Y`, so `-Y` is again a square root of `f`. The pointwise input is
`fibre_chartQuot_sign_dichotomy`; the instance `IsReduced` is `isReduced_chartBase`. -/
theorem hfib_of_signLociClosed {f : Polynomial ℂ} (hsq : ¬ IsSquare f)
    (N' Np Nm : (X ⊗ chartBase f).left.Modules)
    [IsReduced (chartBase f).left] (hS : SignLociClosed X (chartBase f) N' Np Nm) :
    (∀ τ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ chartBase f,
      Nonempty ((Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj N' ≅
        (Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj Np)) ∨
    (∀ τ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ chartBase f,
      Nonempty ((Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj N' ≅
        (Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj Nm)) := by
  obtain ⟨hJ, hI⟩ := jacobsonSpace_irreducibleSpace_chartBase hsq
  obtain ⟨A, B, hA, hB, hAB, hA', hB'⟩ := hS
  exact (eq_univ_or_eq_univ hA hB hAB).imp hA' hB'

end Hfib

end AbelianPetri.Spectral.Normalise
