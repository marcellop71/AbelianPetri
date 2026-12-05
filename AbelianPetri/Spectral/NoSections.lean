/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.PencilPointwise
import AbelianPetri.DualCurveInfinite

/-!
# The kernels of the pencil `φ - l q` have no sections

Lemma A6 of the spectral argument (plan J, version 2). Setting of `PencilPointwise.lean`: `X` an
abelian surface over `ℂ` with `NS(X) = ℤ[L]`, `C = Z(t) ∈ |L|` a smooth curve of genus `n + 1`,
`D` a base-point-free pencil of degree `n` on `C`, `E = E_{C,A}` its Lazarsfeld–Mukai bundle,
`Q = i_* 𝒪_C(K - D)`, the canonical sequence `0 → 𝒪_X^m → E → Q → 0` with quotient `q`, and a
second homomorphism `φ : E → Q`, `φ ∉ ℂ q`.

## Proved here

* `hom_unit_kernel_eq_zero`: **`Hom(𝒪_X, ker(φ - l q)) = 0` for every `l ∈ ℂ`**.
* `finrank_hom_unit_lmE`: **`h⁰(E) = 2`**, as `dim Hom(𝒪_X, E) = 2`.
* `comp_eq_zero_of_hom_unit_lmE`: every `u : 𝒪_X → E` is killed by `q` (the sections of `E` are
  those of `𝒪_X^m`).

The proof. `dim Hom(𝒪_X, Q) = h⁰(C, K - D) = 2` by Riemann–Roch on `C`
(`finrank_hom_unit_pushedLineBundle`, from `DualCurveInfinite.finrank_lineBundle_residual`).
`m = 2`, by ranks (`eq_two_of_shortExact`), so `𝒪_X^m` has two independent sections, killed by
`q`. The dual curve is not empty: there are `a` with `φ_L(a) ≠ 0` and `l₁` with a nonzero map
`P_a → ker(φ - l₁ q)` (`PencilIncidenceFibres.fst_image_inZ_eq_curve`); then
`0 → P_a → ker(φ - l₁ q) → P_a⁻¹ → 0` is exact (`KernelsDet.exists_shortExact_invL_of_pencil`),
and neither end receives a nonzero map from `𝒪_X`
(`KernelsPicZero.hom_eq_zero_of_cls_ne`), so `Hom(𝒪_X, ker(φ - l₁ q)) = 0`
(`hom_unit_kernel_eq_zero_of_inZ`). Hence `(φ - l₁ q)_* : Hom(𝒪_X, E) → Hom(𝒪_X, Q)` is
injective, `dim Hom(𝒪_X, E) ≤ 2`, every section of `E` comes from `𝒪_X^m` and is killed by `q`
(`comp_eq_zero_of_finrank_two`, which is linear algebra). A section of `E` killed by `φ - l q`
is then killed by `φ`, hence by `φ - l₁ q`, hence it is zero.

## Differences from the plan

* The plan takes a point `a` of the dual curve with `2 φ_L(a) ≠ 0` and the splitting
  `ker(φ - l₁ q) ≅ P_a ⊕ P_a⁻¹` (`KernelsSymmetry.exists_section_of_pencil`). The splitting is
  not needed: the extension `0 → P_a → ker → P_a⁻¹ → 0` is enough, and it holds for every
  `a` with `φ_L(a) ≠ 0`. So neither the finiteness of the `2`-torsion of `Pic⁰` nor the
  infinity of the dual curve is used: `hinf` enters only through "the dual curve is not empty".
* The plan uses `Hom(𝒪, 𝒪²) = ℂ²` in `Hom(𝒪, E)`. In the statement `m` is arbitrary, so
  `m = 2` is proved first; and only "two independent maps `𝒪 → 𝒪^m`" is used, not
  `H⁰(𝒪_X) = ℂ`.

## Not proved here

* Nothing about `l = ∞`, the kernel of `q` itself, which is `𝒪_X^m` and has sections.
* The consequence "the incidence `Z_φ` has no point over `K(L)`" is one line from
  `PencilIncidenceFibres.inZ_iff_of_phi_eq_zero` and is stated as `not_inZ_of_phi_eq_zero`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Stacks.Zeta
open scoped CategoryTheory.MonObj

namespace AbelianPetri.Spectral

open Stacks.AlgebraicGeometry.ReflexiveModules
open KLVanish DegDiv ExceptionalCurveContraction PencilIncidenceFibres
open DegreeGMinusOne (dualCurve)

attribute [local instance] AlgebraicGeometry.modulesLinear

/-! ### Linear algebra in a `ℂ`-linear category -/

section Category

variable {C : Type*} [Category C] [Preadditive C] [Linear ℂ C]

/-- **The count.** In a `ℂ`-linear category let `j : F → E` be a monomorphism killed by
`q : E → Q`, with `F` containing two independent copies of `O` (`i₀`, `i₁` with retractions
`p₀`, `p₁`), and let `ψ : E → Q` be such that `ψ_* : Hom(O, E) → Hom(O, Q)` is injective. If
`dim Hom(O, Q) = 2`, then every `u : O → E` is killed by `q`, and `dim Hom(O, E) = 2`. -/
theorem comp_eq_zero_of_finrank_two {O F E Q : C} (i₀ i₁ : O ⟶ F) (p₀ p₁ : F ⟶ O)
    (h00 : i₀ ≫ p₀ = 𝟙 O) (h01 : i₀ ≫ p₁ = 0) (h10 : i₁ ≫ p₀ = 0) (h11 : i₁ ≫ p₁ = 𝟙 O)
    (j : F ⟶ E) [Mono j] (q ψ : E ⟶ Q) (w : j ≫ q = 0)
    (hψ : ∀ u : O ⟶ E, u ≫ ψ = 0 → u = 0) (h2 : Module.finrank ℂ (O ⟶ Q) = 2) :
    (∀ u : O ⟶ E, u ≫ q = 0) ∧ Module.finrank ℂ (O ⟶ E) = 2 := by
  have hfin : Module.Finite ℂ (O ⟶ Q) := Module.finite_of_finrank_pos (by rw [h2]; norm_num)
  -- `𝟙 O` is not a torsion element
  have hone : ∀ c : ℂ, c • 𝟙 O = 0 → c = 0 := by
    intro c hc
    by_contra hne
    have h1 : 𝟙 O = 0 := by
      have := congrArg (fun f => c⁻¹ • f) hc
      simpa [smul_smul, inv_mul_cancel₀ hne] using this
    have hsub : Subsingleton (O ⟶ Q) :=
      ⟨fun f g => by rw [← Category.id_comp f, ← Category.id_comp g, h1, zero_comp, zero_comp]⟩
    have h0 : Module.finrank ℂ (O ⟶ Q) = 0 := Module.finrank_zero_of_subsingleton
    omega
  -- the injective map `ψ_*`
  let T : (O ⟶ E) →ₗ[ℂ] (O ⟶ Q) := Linear.rightComp ℂ O ψ
  have hT : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun u hu => hψ u hu
  have hfinE : Module.Finite ℂ (O ⟶ E) := Module.Finite.of_injective T hT
  have hle : Module.finrank ℂ (O ⟶ E) ≤ 2 := h2 ▸ LinearMap.finrank_le_finrank_of_injective hT
  -- two independent elements killed by `q`
  have hind : LinearIndependent ℂ ![i₀ ≫ j, i₁ ≫ j] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have hab' : a • i₀ + b • i₁ = 0 := by
      rw [← cancel_mono j, zero_comp, Preadditive.add_comp, Linear.smul_comp, Linear.smul_comp]
      exact hab
    have ha := congrArg (fun f => f ≫ p₀) hab'
    have hb := congrArg (fun f => f ≫ p₁) hab'
    simp only [Preadditive.add_comp, Linear.smul_comp, h00, h01, h10, h11, smul_zero, add_zero,
      zero_add, zero_comp] at ha hb
    exact ⟨hone a ha, hone b hb⟩
  have hspan : Module.finrank ℂ (Submodule.span ℂ (Set.range ![i₀ ≫ j, i₁ ≫ j])) = 2 := by
    rw [finrank_span_eq_card hind, Fintype.card_fin]
  have hge : 2 ≤ Module.finrank ℂ (O ⟶ E) := hspan ▸ Submodule.finrank_le _
  have hE : Module.finrank ℂ (O ⟶ E) = 2 := le_antisymm hle hge
  have htop : Submodule.span ℂ (Set.range ![i₀ ≫ j, i₁ ≫ j]) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (hspan.trans hE.symm)
  have hker : Submodule.span ℂ (Set.range ![i₀ ≫ j, i₁ ≫ j]) ≤
      LinearMap.ker (Linear.rightComp ℂ O q) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    change (![i₀ ≫ j, i₁ ≫ j] k) ≫ q = 0
    fin_cases k
    · exact (Category.assoc _ _ _).trans (by rw [w, comp_zero])
    · exact (Category.assoc _ _ _).trans (by rw [w, comp_zero])
  refine ⟨fun u => ?_, hE⟩
  have hu : u ∈ Submodule.span ℂ (Set.range ![i₀ ≫ j, i₁ ≫ j]) := htop ▸ Submodule.mem_top
  exact hker hu

end Category

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

/-! ### The sections of `Q` -/

omit [GrpObj X] [IsAbelianVariety ℂ X] [Stacks.Ample.IsInvertibleModule X.left L] in
/-- **`dim Hom(𝒪_X, i_* 𝒪_C(K - D)) = h⁰(C, K - D) = 2`** for a pencil `D` of degree `g - 1`
(`h0TwistLinearEquiv`, and Riemann–Roch as `DualCurveInfinite.finrank_lineBundle_residual`). -/
theorem finrank_hom_unit_pushedLineBundle (n : ℕ)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K) (h2 : h0 (curveOf X L t) D = 2)
    (hdeg : divDeg D = n) (hg : genus (curveOf X L t) = n + 1) :
    Module.finrank ℂ (structureModule X.left ⟶ pushedLineBundle L t (K - D)) =
      2 := by
  have hOf := DualCurveInfinite.isFiniteLocallyFree_of_invertible
    (structureModule X.left)
  have h : @Module.finrank ℂ
      (structureModule X.left ⟶ pushedLineBundle L t (K - D)) _ _
      (@Linear.homModule ℂ _ _ _ _ (Scheme.Modules.linearOverBase X.hom) _ _) =
      Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t)
      ((Stacks.Duality.LocallyFreeTwist.twist _
        (dualSheaf ((Scheme.Modules.pullback (curveι L t)).obj
          (structureModule X.left)))).obj (lineBundle L t (K - D))) 0) := by
    let := Scheme.Modules.linearOverBase X.hom
    exact (h0TwistLinearEquiv (curveι L t) X.hom _ hOf (lineBundle L t (K - D))).finrank_eq.symm
  rw [KernelsPicZero.finrank_hom_linearOverBase] at h
  rw [h]
  change Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t)
    (tens _ (lineBundle L t (K - D))
      (dualSheaf ((Scheme.Modules.pullback (curveι L t)).obj
        (structureModule X.left)))) 0) = 2
  have := DualCurveInfinite.isInvertibleModule_lineBundle L t (K - D)
  have := DualCurveInfinite.isInvertibleModule_dual_pullback (curveι L t)
    (structureModule X.left)
  have hc : cls (tens _ (lineBundle L t (K - D))
      (dualSheaf ((Scheme.Modules.pullback (curveι L t)).obj
        (structureModule X.left)))) = cls (lineBundle L t (K - D)) := by
    rw [KernelsDet.cls_tens, DualCurveInfinite.cls_dual_pullback, KernelsDet.cls_unit,
      map_zero, neg_zero, add_zero]
  obtain ⟨e⟩ := KernelsDet.nonempty_iso_of_cls_eq hc
  rw [finrank_cohomologyOverField_eq_of_iso ℂ _ e 0,
    (DualCurveInfinite.finrank_lineBundle_residual L t n hg D K hKc h2 hdeg).1]

/-! ### One kernel without sections -/

/-- **A kernel of the pencil that contains a nontrivial class of `Pic⁰` has no sections.** If
`φ_L(a) ≠ 0` and `P_a` maps nontrivially to `ker(φ - l q)`, then `Hom(𝒪_X, ker(φ - l q)) = 0`:
the kernel is an extension of `P_a⁻¹` by `P_a`. -/
theorem hom_unit_kernel_eq_zero_of_inZ (hdim : topologicalKrullDim X.left = 2)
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
    (q φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hφ : ∀ c : ℂ, φ ≠ c • q) {l : ℂ}
    {a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X} (ha : KL.phi X L a ≠ 0) (hz : InZ L φ q a l)
    (v : structureModule X.left ⟶ kernel (φ - l • q)) : v = 0 := by
  obtain ⟨u, hu⟩ := hz
  have := isInvertibleModule_fibreBundle L a
  have := isInvertibleModule_invL (fibreBundle L a)
  have hp : cls (fibreBundle L a) ∈ Faltings.picZero ℂ X := by
    rw [cls_fibreBundle]; exact phi_mem_picZero L a
  have hne : cls (fibreBundle L a) ≠ 0 := by rw [cls_fibreBundle]; exact ha
  have hO : cls (structureModule X.left) ∈ Faltings.picZero ℂ X := by
    rw [KernelsDet.cls_unit]; exact zero_mem _
  obtain ⟨π, w, hS⟩ := KernelsDet.exists_shortExact_invL_of_pencil hdim hamp n hn hh0 hNS t D K
    hKc s hD hs h2 q φ hφ l (fibreBundle L a) hp u hu
  have h1 : v ≫ π = 0 :=
    KernelsPicZero.hom_eq_zero_of_cls_ne hdim hamp hNS _ (invL X (fibreBundle L a)) hO
      (by rw [cls_invL]; exact neg_mem hp)
      (by rw [KernelsDet.cls_unit, cls_invL]; exact fun h => hne (neg_eq_zero.1 h.symm)) _
  have := hS.mono_f
  have h0 : hS.exact.lift v h1 = 0 :=
    KernelsPicZero.hom_eq_zero_of_cls_ne hdim hamp hNS _ (fibreBundle L a) hO hp
      (by rw [KernelsDet.cls_unit]; exact fun h => hne h.symm) _
  have hl : hS.exact.lift v h1 ≫ u = v := hS.exact.lift_f v h1
  rw [← hl, h0, zero_comp]

/-! ### The trivial subsheaf has rank two -/

/-- **`m = 2`** in a sequence `0 → 𝒪_X^m → E → Q → 0` for a pencil: `E` has a quotient map to
`Q` whose kernel has rank `h⁰(A) = 2` (`KernelsChiZero.pencil_kernel`), and ranks are
additive. -/
theorem eq_two_of_shortExact (hdim : topologicalKrullDim X.left = 2)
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
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hφ : ∀ c : ℂ, φ ≠ c • q) : m = 2 := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hE := KernelsEigen.isCoherent_lmE hdim hamp n hn hh0 hNS t D s hD hs
  have hQ : (pushedLineBundle L t (K - D)).IsCoherent := pushedCoherent X L t (K - D)
  have hO := trivialSheaf_isCoherent X.left m
  obtain ⟨hepi, -, hrk, -, -⟩ := KernelsChiZero.pencil_kernel hdim hamp n hn hh0 hNS t D K hKc s
    hD hs q φ hq hφ 1 0 (Or.inl one_ne_zero)
  have hK : (kernel ((1 : ℂ) • φ + (0 : ℂ) • q)).IsCoherent :=
    @SheafOfModules.kernel_isCoherent _ _ _ _ _ hE hQ _
  have hS' : (ShortComplex.mk (kernel.ι ((1 : ℂ) • φ + (0 : ℂ) • q)) _
      (kernel.condition _)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel _) inferInstance hepi
  have h1 := rankAdditive X _ hS hO hE hQ
  have h3 := rankAdditive X _ hS' hK hE hQ
  have h4 : rk X (lmE _ s) = m + rk X (pushedLineBundle L t (K - D)) :=
    h1.trans (by rw [rk_trivialSheaf])
  have hrk2 : rk X (kernel ((1 : ℂ) • φ + (0 : ℂ) • q)) = 2 := hrk.trans h2
  have h5 : rk X (lmE _ s) = 2 + rk X (pushedLineBundle L t (K - D)) :=
    h3.trans (congrArg (· + rk X (pushedLineBundle L t (K - D))) hrk2)
  omega

/-! ### The main statements -/

/-- **The sections of `E` are those of `𝒪_X^m`, and `h⁰(E) = 2`.** In the setting of the file,
every `u : 𝒪_X → E` is killed by `q`, and `dim Hom(𝒪_X, E) = 2`. -/
theorem comp_eq_zero_and_finrank_hom_unit_lmE (hdim : topologicalKrullDim X.left = 2)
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
    (h2 : h0 (curveOf X L t) D = 2) (hinf : (KL.phi X L '' dualCurve X L t D K).Infinite)
    {m : ℕ} (j : trivialSheaf X.left m ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact) (hq : q ≠ 0)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hφ : ∀ c : ℂ, φ ≠ c • q)
    (hdeg : divDeg D = n) (hg : IsSmoothCurveOfGenus X L t (n + 1)) :
    (∀ u : structureModule X.left ⟶ lmE _ s, u ≫ q = 0) ∧
      Module.finrank ℂ (structureModule X.left ⟶ lmE _ s) = 2 ∧
      ∃ l₁ : ℂ, ∀ u : structureModule X.left ⟶ lmE _ s,
        u ≫ (φ - l₁ • q) = 0 → u = 0 := by
  -- a point of the dual curve and its eigenvalue
  obtain ⟨-, a, ha, -⟩ := hinf.nonempty
  have hmem : a ∈ Prod.fst '' {p : (𝟙_ (Over (Spec (.of ℂ))) ⟶ X) × ℂ |
      KL.phi X L p.1 ≠ 0 ∧ InZ L φ q p.1 p.2} := by
    rw [fst_image_inZ_eq_curve hdim hamp n hn hh0 hNS t D K hKc s hD hs j q w hS φ]
    exact ha
  obtain ⟨p, ⟨ha', hz⟩, -⟩ := hmem
  obtain ⟨a', l₁⟩ := p
  change KL.phi X L a' ≠ 0 at ha'
  change InZ L φ q a' l₁ at hz
  have hψ : ∀ u : structureModule X.left ⟶ lmE _ s,
      u ≫ (φ - l₁ • q) = 0 → u = 0 := by
    intro u hu
    have h0 := hom_unit_kernel_eq_zero_of_inZ hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 q φ hφ
      ha' hz (kernel.lift _ u hu)
    rw [← kernel.lift_ι (φ - l₁ • q) u hu, h0, zero_comp]
  -- `m = 2`, and the two coordinate sections of `𝒪_X²`
  obtain rfl : m = 2 := eq_two_of_shortExact hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 j q w hS
    hq φ hφ
  have := hS.mono_f
  have hj : Mono j := this
  let e₁ := trivialSheafSuccIso X.left 1
  let e₀ := trivialSheafSuccIso X.left 0
  have hQ2 := finrank_hom_unit_pushedLineBundle n t D K hKc h2 hdeg hg.2
  obtain ⟨h1, h3⟩ := comp_eq_zero_of_finrank_two
    (biprod.inl ≫ e₁.inv) (biprod.inl ≫ e₀.inv ≫ biprod.inr ≫ e₁.inv)
    (e₁.hom ≫ biprod.fst) (e₁.hom ≫ biprod.snd ≫ e₀.hom ≫ biprod.fst)
    (by simp) (by simp) (by simp) (by simp) j q (φ - l₁ • q) w hψ hQ2
  exact ⟨h1, h3, l₁, hψ⟩

/-- **A6: the kernels of the pencil have no sections.** For the Lazarsfeld–Mukai bundle `E` of a
base-point-free pencil of degree `n` on a smooth curve of genus `n + 1` in `|L|`, with quotient
`q : E → Q` and a second homomorphism `φ ∉ ℂ q`: `Hom(𝒪_X, ker(φ - l q)) = 0` for every
`l ∈ ℂ`. -/
theorem hom_unit_kernel_eq_zero (hdim : topologicalKrullDim X.left = 2)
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
    (h2 : h0 (curveOf X L t) D = 2) (hinf : (KL.phi X L '' dualCurve X L t D K).Infinite)
    {m : ℕ} (j : trivialSheaf X.left m ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact) (hq : q ≠ 0)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hφ : ∀ c : ℂ, φ ≠ c • q)
    (hdeg : divDeg D = n) (hg : IsSmoothCurveOfGenus X L t (n + 1)) :
    ∀ (l : ℂ) (u : SheafOfModules.unit X.left.ringCatSheaf ⟶ kernel (φ - l • q)), u = 0 := by
  intro l u
  change structureModule X.left ⟶ kernel (φ - l • q) at u
  change u = 0
  obtain ⟨hq0, -, l₁, hψ⟩ := comp_eq_zero_and_finrank_hom_unit_lmE hdim hamp n hn hh0 hNS t D K
    hKc s hD hs h2 hinf j q w hS hq φ hφ hdeg hg
  have hu : (u ≫ kernel.ι (φ - l • q)) ≫ (φ - l • q) = 0 := by
    rw [Category.assoc, kernel.condition, comp_zero]
  have hφ0 : (u ≫ kernel.ι (φ - l • q)) ≫ φ = 0 := by
    rw [Preadditive.comp_sub, Linear.comp_smul, hq0, smul_zero, sub_zero] at hu
    exact hu
  have h0 : u ≫ kernel.ι (φ - l • q) = 0 :=
    hψ _ (by rw [Preadditive.comp_sub, Linear.comp_smul, hq0, smul_zero, sub_zero, hφ0])
  rw [← cancel_mono (kernel.ι (φ - l • q)), h0, zero_comp]

/-- **`h⁰(E) = 2`**: `dim Hom(𝒪_X, E) = 2`, in the setting of `hom_unit_kernel_eq_zero`. -/
theorem finrank_hom_unit_lmE (hdim : topologicalKrullDim X.left = 2)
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
    (h2 : h0 (curveOf X L t) D = 2) (hinf : (KL.phi X L '' dualCurve X L t D K).Infinite)
    {m : ℕ} (j : trivialSheaf X.left m ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact) (hq : q ≠ 0)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hφ : ∀ c : ℂ, φ ≠ c • q)
    (hdeg : divDeg D = n) (hg : IsSmoothCurveOfGenus X L t (n + 1)) :
    Module.finrank ℂ (structureModule X.left ⟶ lmE _ s) = 2 :=
  (comp_eq_zero_and_finrank_hom_unit_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 hinf j q w
    hS hq φ hφ hdeg hg).2.1

/-- **Every section of `E` is killed by `q`**, in the setting of `hom_unit_kernel_eq_zero`. -/
theorem comp_eq_zero_of_hom_unit_lmE (hdim : topologicalKrullDim X.left = 2)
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
    (h2 : h0 (curveOf X L t) D = 2) (hinf : (KL.phi X L '' dualCurve X L t D K).Infinite)
    {m : ℕ} (j : trivialSheaf X.left m ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact) (hq : q ≠ 0)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hφ : ∀ c : ℂ, φ ≠ c • q)
    (hdeg : divDeg D = n) (hg : IsSmoothCurveOfGenus X L t (n + 1))
    (u : structureModule X.left ⟶ lmE _ s) : u ≫ q = 0 :=
  (comp_eq_zero_and_finrank_hom_unit_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 hinf j q w
    hS hq φ hφ hdeg hg).1 u

/-- **The incidence has no point over `K(L)`**: if `φ_L(x) = 0`, no `(x, l)` lies in
`Z = {(x, l) : Hom(P_x, ker(φ - l q)) ≠ 0}`. -/
theorem not_inZ_of_phi_eq_zero (hdim : topologicalKrullDim X.left = 2)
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
    (h2 : h0 (curveOf X L t) D = 2) (hinf : (KL.phi X L '' dualCurve X L t D K).Infinite)
    {m : ℕ} (j : trivialSheaf X.left m ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact) (hq : q ≠ 0)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hφ : ∀ c : ℂ, φ ≠ c • q)
    (hdeg : divDeg D = n) (hg : IsSmoothCurveOfGenus X L t (n + 1))
    {x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X} (hx : KL.phi X L x = 0) (l : ℂ) : ¬ InZ L φ q x l := by
  rw [inZ_iff_of_phi_eq_zero L φ q l hx]
  rintro ⟨u, hu⟩
  exact hu (hom_unit_kernel_eq_zero hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 hinf j q w hS hq
    φ hφ hdeg hg l u)

end AbelianPetri.Spectral
