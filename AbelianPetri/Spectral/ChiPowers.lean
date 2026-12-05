/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.PicZeroFamily
import AbelianPetri.KernelsDet
import AbelianPetri.CurveGenus

/-!
# `χ` and `c₁ · H` of an invertible sheaf with class `k [L]` modulo `Pic⁰`

`X` an abelian surface over `ℂ`, `L` ample, `Pic X = ℤ [L] + Pic⁰ X` (`hNS`): the hypotheses of
`PicZeroFamily.chi_pos`. Used in Part F (F4) of the spectral argument, for the divisor `Γ′`.

## Proved here

For an invertible `M` with `[M] - k [L] ∈ Pic⁰(X)`:

* `chi_eq_of_cls`: `χ(M) = χ(L) k²`;
* `degH_eq_of_cls`: `c₁(M) · H = 2 χ(L) k`;

and, for a section `s ≠ 0` of `M` with zero scheme `i : D = Z(s) → X`
(`structureSheafZero M s = i_* 𝒪_D`):

* `chi_structureSheafZero`: `χ(i_* 𝒪_D) = -χ(L) k²` (`chiOn_zeroScheme`: the same for
  `χ(D, 𝒪_D)`);
* `degH_structureSheafZero`: `c₁(i_* 𝒪_D) · H = 2 χ(L) k`.

`CurveGenus.chi_unit_curve` is the case `M = L`, `k = 1` of the third.

The proof: the intersection form `β` on `Pic X` is bilinear, `β([A], [A]) = 2 χ(A)` for every
invertible `A` (`β_cls_self_eq`: `(A · A⁻¹) = χ(𝒪) - χ(A) - χ(A⁻¹) + χ(𝒪)`, `χ(𝒪) = 0`,
`χ(A⁻¹) = χ(A)`; no section of `A` is needed), `β([L], Pic⁰) = 0` and `β(Pic⁰, Pic⁰) = 0`; so
`β([M], [N]) = 2 χ(L) k j` (`β_cls_of_cls`). `c₁(M) · H = β([L], [M])` (`KernelsDet.degH_eq_β`).
For `D`: `0 → M⁻¹ → 𝒪_X → i_* 𝒪_D → 0` (`exists_shortExact_structureSheafZero`), and `χ`, `c₁ · H`
are additive.

## Not proved here

* Nothing about `D` itself: it may be empty (then `[M] = 0`, and `k = 0` because `χ(L) > 0`),
  non-reduced or reducible. That `k ≥ 1` when `D` is nonempty is
  `KLFinite.β_cls_pos_of_section` with `β_cls_of_cls`, and is not restated here.
* The integer `k` is a hypothesis; that it exists is `hNS`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.SheafOfModules.Invertible

namespace AbelianPetri.Spectral

open KLVanish DegDiv ExceptionalCurveContraction

section

/-! ### The intersection form on classes `k [L] + Pic⁰` -/

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  (hdim : topologicalKrullDim X.left = ((2 : ℕ) : WithBot ℕ∞))
  (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
  (hamp : Scheme.Modules.IsAmple X.left L)
  (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)

include hdim hamp in
/-- `β([M], [M]) = 2 χ(M)` for every invertible `M`. -/
theorem β_cls_self_eq (M : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left M] :
    β X hdim.le (cls M) (cls M) = 2 * chi X M := by
  have hdim2 : topologicalKrullDim X.left = 2 := hdim
  have := isInvertibleModule_invL M
  have hχ : chi X (SheafOfModules.unit X.left.ringCatSheaf) = 0 :=
    chiStructureZero X hdim2 L hamp
  have hβ : β X hdim.le (cls M) (cls (invL X M)) = -β X hdim.le (cls M) (cls M) := by
    rw [cls_invL, β_neg_right]
  rw [β_cls, intersectionNumber_two_eq_eulerCharacteristic ℂ X.hom hdim.le] at hβ
  change chi X (tens X.left M (invL X M)) - chi X M - chi X (invL X M) +
    chi X (SheafOfModules.unit X.left.ringCatSheaf) = _ at hβ
  have e : tens X.left M (invL X M) ≅ tens X.left (invL X M) M :=
    Stacks.SheafOfModules.TensorPresentations.tensorSheafSwap X.left.toRingedSpace M (invL X M)
  rw [chi_congr X (e ≪≫ invLTensorIso X M), chi_invL' hdim L hamp M, hχ] at hβ
  linarith

include hdim hamp hNS in
/-- `β([M], [N]) = 2 χ(L) k j` for `[M] ≡ k [L]`, `[N] ≡ j [L]` modulo `Pic⁰`. -/
theorem β_cls_of_cls (M N : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left M]
    [Stacks.Ample.IsInvertibleModule X.left N] (k j : ℤ)
    (h : cls M - k • cls L ∈ Faltings.picZero ℂ X)
    (h' : cls N - j • cls L ∈ Faltings.picZero ℂ X) :
    β X hdim.le (cls M) (cls N) = 2 * chi X L * k * j := by
  have hM : cls M = k • cls L + (cls M - k • cls L) := by abel
  have hN : cls N = j • cls L + (cls N - j • cls L) := by abel
  have h1 := β_cls_picZero hdim L hamp hNS h
  have h2 := β_cls_picZero hdim L hamp hNS h'
  have h3 := β_picZero_picZero hdim.le (hasCube X) hdim h h'
  have h4 := β_cls_self_eq hdim L hamp L
  rw [hM, hN]
  simp only [β_add_left, β_add_right, β_zsmul_left, β_zsmul_right]
  rw [β_comm hdim.le (cls M - k • cls L) (cls L), h1, h2, h3, h4]
  ring

include hdim hamp hNS in
/-- **`χ(M) = χ(L) k²`** for an invertible `M` with `[M] ≡ k [L]` modulo `Pic⁰`. -/
theorem chi_eq_of_cls (M : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left M] (k : ℤ)
    (h : cls M - k • cls L ∈ Faltings.picZero ℂ X) : chi X M = chi X L * k ^ 2 := by
  have h1 := β_cls_self_eq hdim L hamp M
  have h2 := β_cls_of_cls hdim L hamp hNS M M k k h h
  linarith

include hdim hamp hNS in
/-- **`c₁(M) · H = 2 χ(L) k`** for an invertible `M` with `[M] ≡ k [L]` modulo `Pic⁰`. -/
theorem degH_eq_of_cls (M : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left M] (k : ℤ)
    (h : cls M - k • cls L ∈ Faltings.picZero ℂ X) : degH X L M = 2 * chi X L * k := by
  have hL : cls L - (1 : ℤ) • cls L ∈ Faltings.picZero ℂ X := by
    rw [one_zsmul, sub_self]; exact zero_mem _
  rw [KernelsDet.degH_eq_β hdim hamp M, β_cls_of_cls hdim L hamp hNS L M 1 k hL h]
  ring

/-! ### The zero scheme of a section -/

/-- `i_* 𝒪_D` for `D = Z(s)`, the zero scheme of a section `s` of `M`. -/
noncomputable abbrev structureSheafZero (M : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left M] (s : Γ(M, ⊤)) : X.left.Modules :=
  (Scheme.Modules.pushforward (zeroScheme X.left M s).subschemeι).obj
    (SheafOfModules.unit (zeroScheme X.left M s).subscheme.ringCatSheaf)

omit [GrpObj X] [IsAbelianVariety ℂ X] in
/-- `0 → M⁻¹ → 𝒪_X → i_* 𝒪_D → 0` for `D = Z(s)`, `s ≠ 0`, and `i_* 𝒪_D` is coherent. -/
theorem exists_shortExact_structureSheafZero [IsIntegral X.left] [IsLocallyNoetherian X.left]
    (M : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left M] (s : Γ(M, ⊤)) (hs : s ≠ 0) :
    (structureSheafZero M s).IsCoherent ∧
    ∃ (f : invL X M ⟶ SheafOfModules.unit X.left.ringCatSheaf)
      (g : SheafOfModules.unit X.left.ringCatSheaf ⟶ structureSheafZero M s) (w : f ≫ g = 0),
      (ShortComplex.mk f g w).ShortExact := by
  have hev := Stacks.SheafOfModules.sectionsOfTop_eval_top M s
  have hs' := AlgebraicGeometry.isRegularSection_of_eval_top_ne_zero M
    (Stacks.SheafOfModules.sectionsOfTop M s) (by rw [hev]; exact hs)
  let : MonoidalCategory X.left.Modules :=
    Stacks.SheafOfModules.sheafTensorMonoidal X.left.sheaf.obj X.left.ringCatSheaf.property
  have hex :=
      AlgebraicGeometry.exists_shortExact_zeroScheme_unit_of_isRegularSection
    X.left M (Stacks.SheafOfModules.sectionsOfTop M s) hs' (invL X M)
    (tensorPowerSuccIso X.left.presheaf X.left.ringCatSheaf.2 M (-1) ≪≫
      tensorPowerReindex X.left.presheaf X.left.ringCatSheaf.2 M (by norm_num : (-1 : ℤ) + 1 = 0))
  rw [hev] at hex
  obtain ⟨f, g, w, hS⟩ := hex
  have hOCc : (SheafOfModules.unit (zeroScheme X.left M s).subscheme.ringCatSheaf).IsCoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent _
  exact ⟨@ProperCoherenceWitness.isCoherent_pushforward _ _
    (zeroScheme X.left M s).subschemeι _ _ _ hOCc, f, g, w, hS⟩

include hdim hamp hNS in
/-- **`χ(i_* 𝒪_D) = -χ(L) k²`** for `D` the zero scheme of a nonzero section of `M`,
`[M] ≡ k [L]` modulo `Pic⁰`. -/
theorem chi_structureSheafZero (M : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left M]
    (k : ℤ) (h : cls M - k • cls L ∈ Faltings.picZero ℂ X) (s : Γ(M, ⊤)) (hs : s ≠ 0) :
    chi X (structureSheafZero M s) = -chi X L * k ^ 2 := by
  have hdim2 : topologicalKrullDim X.left = 2 := hdim
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  obtain ⟨hDc, f, g, w, hS⟩ := exists_shortExact_structureSheafZero M s hs
  have hOc : (SheafOfModules.unit X.left.ringCatSheaf).IsCoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent X.left
  have c := chi_add_of_shortExact hS (invL_isCoherent X M) hOc hDc
  dsimp only at c
  rw [chi_invL' hdim L hamp M, chi_eq_of_cls hdim L hamp hNS M k h,
    show chi X (SheafOfModules.unit X.left.ringCatSheaf) = 0 from
      chiStructureZero X hdim2 L hamp] at c
  linarith

include hdim hamp hNS in
/-- **`c₁(i_* 𝒪_D) · H = 2 χ(L) k`** for `D` the zero scheme of a nonzero section of `M`,
`[M] ≡ k [L]` modulo `Pic⁰`. -/
theorem degH_structureSheafZero (M : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left M]
    (k : ℤ) (h : cls M - k • cls L ∈ Faltings.picZero ℂ X) (s : Γ(M, ⊤)) (hs : s ≠ 0) :
    degH X L (structureSheafZero M s) = 2 * chi X L * k := by
  have hdim2 : topologicalKrullDim X.left = 2 := hdim
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have := isInvertibleModule_invL M
  obtain ⟨hDc, f, g, w, hS⟩ := exists_shortExact_structureSheafZero M s hs
  have hOc : (SheafOfModules.unit X.left.ringCatSheaf).IsCoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent X.left
  have hIc := invL_isCoherent X M
  have c := degH_add_of_shortExact L hS hIc hOc hDc (rankAdditive X _ hS hIc hOc hDc)
  dsimp only at c
  have hinv : cls (invL X M) - (-k) • cls L ∈ Faltings.picZero ℂ X := by
    rw [cls_invL, neg_zsmul, ← neg_sub']
    exact neg_mem h
  rw [degH_unit, show chi X (SheafOfModules.unit X.left.ringCatSheaf) = 0 from
      chiStructureZero X hdim2 L hamp, degH_eq_of_cls hdim L hamp hNS (invL X M) (-k) hinv] at c
  linarith

include hdim hamp hNS in
/-- `χ(D, 𝒪_D) = -χ(L) k²`, on `D` itself (the form of `CurveGenus.chi_unit_curve`). -/
theorem chiOn_zeroScheme (M : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left M]
    (k : ℤ) (h : cls M - k • cls L ∈ Faltings.picZero ℂ X) (s : Γ(M, ⊤)) (hs : s ≠ 0) :
    chiOn ((zeroScheme X.left M s).subschemeι ≫ X.hom)
      (SheafOfModules.unit (zeroScheme X.left M s).subscheme.ringCatSheaf) =
      -chi X L * k ^ 2 := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hOCc : (SheafOfModules.unit (zeroScheme X.left M s).subscheme.ringCatSheaf).IsCoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent _
  rw [← chi_structureSheafZero hdim L hamp hNS M k h s hs]
  exact (eulerCharacteristic_pushforward_of_isClosedImmersion ℂ _ X.hom _ hOCc
    (exists_shortExact_structureSheafZero M s hs).1).symm

end

end AbelianPetri.Spectral
