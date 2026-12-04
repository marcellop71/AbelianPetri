/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.DegreeDivisibleProof
import StacksFrontier.AlgebraicGeometry.TorsionQuasicoherent.Quotient
import StacksFrontier.AlgebraicGeometry.Modules.SectionsLeftExact
import StacksFrontier.AlgebraicGeometry.TorsionQuasicoherent.Basic
import StacksFrontier.AlgebraicGeometry.Divisors.TorsionFree.Submodule
import StacksFrontier.AlgebraicGeometry.LocalCohomology.ImprovingCoherentModules.KernelCokernel
import StacksFrontier.AlgebraicGeometry.CoherentOfFiniteType
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkwiseExactness

/-!
# A minimal extension of `E` by trivial sheaves is μ_H-stable

`minimalExtensionStable`: on the abelian surface with `L` ample, `χ(L) > 0` and
`DegreeDivisible`, if `E` is μ_H-stable with `c₁(E)·H = 2χ(L)`, a minimal extension
`0 → 𝒪^m → F → E → 0` (no nonzero quotient `𝒪^m → 𝒪^j` extends to `F`) has `F` μ_H-stable.
For a saturated `G ⊆ F`, `G₁ = G ∩ 𝒪^m` and the image `G₂ ⊆ E` leave one case by the slope
arithmetic (`extension_slope_cases`): `c₁(G₁)·H = 0`, `c₁(G₂)·H = H²`, `rk G₂ = rk E`; then
`G₁` lies in a trivial summand `𝒪^k` of `𝒪^m ≅ 𝒪^k ⊞ 𝒪^j` (`flatInTrivial_split`), `𝒪^j → F/G` is an
isomorphism (`trivialSaturated_holds`, a Hartogs extension), and `F → 𝒪^j` contradicts minimality.
Without ampleness it fails (`L = 𝒪`, a non-split extension of `𝒪` by `𝒪`).
-/




open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.AlgebraicGeometry.ReflexiveModules

namespace AbelianPetri
namespace ExtMin


/-- The arithmetic of the `ExtensionStable` sketch (copied from triage `Proved.lean`). -/
theorem extension_slope_cases {h d1 d2 : ℤ} {r r1 r2 m : ℕ} (hh : 0 < h) (hd1 : h ∣ d1)
    (hd2 : h ∣ d2) (hd1n : d1 ≤ 0) (hr2 : r2 ≤ r)
    (hstab : 0 < r2 → r2 < r → d2 * r < h * r2) (hzero : r2 = 0 → d2 ≤ 0)
    (htop : r2 = r → d2 ≤ h) (_hlt : r1 + r2 < r + m) (hpos : 0 < r1 + r2) :
    (d1 + d2) * ((r + m : ℕ) : ℤ) < h * ((r1 + r2 : ℕ) : ℤ) ∨ (d1 = 0 ∧ d2 = h ∧ r2 = r) := by
  obtain ⟨a, rfl⟩ := hd1
  obtain ⟨b, rfl⟩ := hd2
  have hpos' : (0 : ℤ) < ((r1 + r2 : ℕ) : ℤ) := by exact_mod_cast hpos
  have hrm : (0 : ℤ) ≤ ((r + m : ℕ) : ℤ) := by positivity
  have ha : a ≤ 0 := by
    by_contra hc; nlinarith [not_le.mp hc]
  by_cases hb : b ≤ 0
  · left
    have : h * a + h * b ≤ 0 := by nlinarith
    nlinarith
  · replace hb := not_le.mp hb
    rcases Nat.lt_or_ge r2 r with h2 | h2
    · rcases Nat.eq_zero_or_pos r2 with h0 | h0
      · have := hzero h0; nlinarith
      · have hs := hstab h0 h2
        have : (r2 : ℤ) < r := by exact_mod_cast h2
        have : h * b * r < h * r2 := hs
        have : (1 : ℤ) * r ≤ b * r := by
          apply mul_le_mul_of_nonneg_right (by omega) (by positivity)
        nlinarith
    · have he : r2 = r := le_antisymm hr2 h2
      have hb1 : h * b ≤ h := htop he
      have hb1' : b ≤ 1 := by nlinarith
      have hb1 : b = 1 := by omega
      subst hb1
      rcases lt_or_eq_of_le ha with ha' | ha'
      · left
        have : a ≤ -1 := by omega
        have : h * a + h * 1 ≤ 0 := by nlinarith
        nlinarith
      · right; subst ha'; exact ⟨by ring, by ring, he⟩

section Defs

variable (X : Over (Spec (.of ℂ))) [IsIntegral X.left] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- (as in triage `Plan.lean`) -/
def IsMinimalExtension {F : X.left.Modules} {m : ℕ} (f : trivialSheaf X.left m ⟶ F) : Prop :=
  ∀ j : ℕ, 0 < j → ∀ p : trivialSheaf X.left m ⟶ trivialSheaf X.left j, Epi p →
    ¬ ∃ r : F ⟶ trivialSheaf X.left j, f ≫ r = p

/-- (as in triage `Plan.lean`) -/
def MinimalExtensionStable : Prop :=
  ∀ (E : X.left.Modules), IsMuStable X L E → degH X L E = 2 * chi X L →
    ∀ (m : ℕ), 0 < m → ∀ (F : X.left.Modules) (f : trivialSheaf X.left m ⟶ F) (g : F ⟶ E)
      (w : f ≫ g = 0), (ShortComplex.mk f g w).ShortExact → IsMinimalExtension X f →
      IsMuStable X L F

/-- (as in triage `Plan.lean`) -/
def TrivialSaturated : Prop :=
  ∀ (j : ℕ) (T : X.left.Modules) (ι : trivialSheaf X.left j ⟶ T), Mono ι → T.IsCoherent →
    Stacks.AlgebraicGeometry.ReflexiveModules.IsTorsionFree T →
    rk X (cokernel ι) = 0 → degH X L (cokernel ι) = 0 → IsIso ι

/-- `FlatInTrivial` with a trivial complement: a degree-0 `G ⊆ 𝒪^m` lies in the first summand of
`𝒪^m ≅ 𝒪^k ⊞ 𝒪^j`, `k = rk G`. -/
def FlatSplit : Prop :=
  ∀ (m : ℕ) (G : X.left.Modules) (ι : G ⟶ trivialSheaf X.left m), Mono ι → G.IsCoherent →
    degH X L G = 0 →
    ∃ (k j : ℕ) (e : trivialSheaf X.left m ≅ trivialSheaf X.left k ⊞ trivialSheaf X.left j),
      k + j = m ∧ ι ≫ e.hom ≫ biprod.snd = 0 ∧ k = rk X G

/-- Saturation, in the form used: `G ⊆ G' ⊆ F`, `F/G'` torsion free, same rank, larger degree. -/
def Saturation : Prop :=
  ∀ (F G : X.left.Modules) (ι : G ⟶ F), Mono ι → F.IsCoherent → G.IsCoherent →
    ∃ (G' Q : X.left.Modules) (ι' : G' ⟶ F) (π : F ⟶ Q) (w : ι' ≫ π = 0) (u : G ⟶ G'),
      (ShortComplex.mk ι' π w).ShortExact ∧ u ≫ ι' = ι ∧ G'.IsCoherent ∧ Q.IsCoherent ∧
      IsTorsionFree Q ∧ rk X G' = rk X G ∧ degH X L G ≤ degH X L G'

end Defs

section Helpers

variable {X : Over (Spec (.of ℂ))} [IsIntegral X.left] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L] [IsProper X.hom] [IsLocallyNoetherian X.left]

theorem ses_mono {A B : X.left.Modules} (i : A ⟶ B) [Mono i] (hA : A.IsCoherent)
    (hB : B.IsCoherent) :
    (cokernel i).IsCoherent ∧ rk X B = rk X A + rk X (cokernel i) ∧
      degH X L B = degH X L A + degH X L (cokernel i) := by
  have hC : (cokernel i).IsCoherent := @SheafOfModules.cokernel_isCoherent _ _ _ _ _ hA hB i
  let S : ShortComplex X.left.Modules := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel i }
  have hrk := rankAdditive X S hS hA hB hC
  have hdeg := degH_add_of_shortExact (S := S) L hS hA hB hC hrk
  exact ⟨hC, hrk, hdeg⟩

theorem ses_epi {B C : X.left.Modules} (p : B ⟶ C) [Epi p] (hB : B.IsCoherent)
    (hC : C.IsCoherent) :
    (kernel p).IsCoherent ∧ rk X B = rk X (kernel p) + rk X C ∧
      degH X L B = degH X L (kernel p) + degH X L C := by
  have hK : (kernel p).IsCoherent := @SheafOfModules.kernel_isCoherent _ _ _ _ _ hB hC p
  let S : ShortComplex X.left.Modules := ShortComplex.mk (kernel.ι p) p (kernel.condition p)
  have hS : S.ShortExact := { exact := ShortComplex.exact_kernel p }
  have hrk := rankAdditive X S hS hK hB hC
  have hdeg := degH_add_of_shortExact (S := S) L hS hK hB hC hrk
  exact ⟨hK, hrk, hdeg⟩

theorem ses_map {A B : X.left.Modules} (φ : A ⟶ B) (hA : A.IsCoherent) (hB : B.IsCoherent) :
    (kernel φ).IsCoherent ∧ (Abelian.coimage φ).IsCoherent ∧
      rk X A = rk X (kernel φ) + rk X (Abelian.coimage φ) ∧
      degH X L A = degH X L (kernel φ) + degH X L (Abelian.coimage φ) := by
  have hK : (kernel φ).IsCoherent := @SheafOfModules.kernel_isCoherent _ _ _ _ _ hA hB φ
  have hI : (Abelian.coimage φ).IsCoherent :=
    @SheafOfModules.cokernel_isCoherent _ _ _ _ _ hK hA (kernel.ι φ)
  obtain ⟨-, h1, h2⟩ := ses_mono L (kernel.ι φ) hK hA
  exact ⟨hK, hI, h1, h2⟩

theorem ses_given {S : ShortComplex X.left.Modules} (hS : S.ShortExact) (h1 : S.X₁.IsCoherent)
    (h2 : S.X₂.IsCoherent) (h3 : S.X₃.IsCoherent) :
    rk X S.X₂ = rk X S.X₁ + rk X S.X₃ ∧ degH X L S.X₂ = degH X L S.X₁ + degH X L S.X₃ := by
  have hrk := rankAdditive X S hS h1 h2 h3
  exact ⟨hrk, degH_add_of_shortExact (S := S) L hS h1 h2 h3 hrk⟩

omit [IsProper X.hom] [IsLocallyNoetherian X.left] in
/-- A coherent rank-0 subsheaf of a coherent torsion-free sheaf is zero. -/
theorem isZero_of_mono_of_rk_zero {I B : X.left.Modules} (j : I ⟶ B) [Mono j]
    (hBc : B.IsCoherent) (hB : IsTorsionFree B) (hI : I.IsCoherent) (h0 : rk X I = 0) :
    IsZero I := by
  refine IsZero.of_mono_eq_zero j ?_
  have hq := (@Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent
    _ I hI).1
  have hqB := (@Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent
    _ B hBc).1
  have hlt := rank_lt_aleph0_of_isCoherent I hI
  have hr : Scheme.Modules.rank I = 0 := by
    unfold rk at h0
    rcases Cardinal.toNat_eq_zero.1 h0 with h | h
    · exact h
    · exact absurd h (not_le.2 hlt)
  have happ : ∀ U : X.left.affineOpens, j.app U.1 = (0 : I ⟶ B).app U.1 := by
    intro U
    ext x
    change j.app U.1 x = 0
    by_cases hne : Nonempty U.1
    · have hrU := Scheme.Modules.rank_eq_rank_sections I U.2 (hne := hne)
      rw [hr] at hrU
      have : IsDomain Γ(X.left, U.1) := IsIntegral.component_integral U.1
      obtain ⟨a, ha, hax⟩ := rank_eq_zero_iff.1 hrU.symm x
      have h1 : a • j.app U.1 x = 0 := by
        rw [← Scheme.Modules.Hom.app_smul, hax, map_zero]
      exact hB U.1 _
        (Stacks.AlgebraicGeometry.TorsionQuasicoherent.isTorsionSection_of_smul_eq_zero B ha h1)
    · have hbot : U.1 = ⊥ := by
        ext y
        simp only [TopologicalSpace.Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
        exact fun hy => hne ⟨⟨y, hy⟩⟩
      exact eq_zero_of_eq_bot B hbot _
  apply (Scheme.Modules.toPresheaf X.left).map_injective
  let N' : TopCat.Sheaf AddCommGrpCat X.left := ⟨B.presheaf, B.isSheaf⟩
  exact TopCat.Sheaf.hom_ext I.presheaf N' (B := fun U : X.left.affineOpens => U.1)
    (by simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using X.left.isBasis_affineOpens)
    happ

omit [IsProper X.hom] [IsLocallyNoetherian X.left] in
/-- A map from a coherent rank-0 sheaf to a coherent torsion-free sheaf is zero. -/
theorem eq_zero_of_rk_zero {A B : X.left.Modules} (φ : A ⟶ B) (hA : A.IsCoherent)
    (h0 : rk X A = 0) (hB : B.IsCoherent) (hBtf : IsTorsionFree B) : φ = 0 := by
  have hK : (kernel φ).IsCoherent := @SheafOfModules.kernel_isCoherent _ _ _ _ _ hA hB φ
  have hI : (Abelian.coimage φ).IsCoherent :=
    @SheafOfModules.cokernel_isCoherent _ _ _ _ _ hK hA (kernel.ι φ)
  let S : ShortComplex X.left.Modules :=
    ShortComplex.mk (kernel.ι φ) (Abelian.coimage.π φ) (cokernel.condition _)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel (kernel.ι φ) }
  have hrk := rankAdditive X S hS hK hA hI
  change rk X A = rk X (kernel φ) + rk X (Abelian.coimage φ) at hrk
  have hz := isZero_of_mono_of_rk_zero (Abelian.factorThruCoimage φ) hB hBtf hI (by omega)
  rw [← Abelian.coimage.fac φ, hz.eq_of_src (Abelian.factorThruCoimage φ) 0, comp_zero]

omit [IsIntegral X.left] [IsProper X.hom] [IsLocallyNoetherian X.left] in
/-- An extension of torsion-free sheaves is torsion free. -/
theorem isTorsionFree_of_shortExact {S : ShortComplex X.left.Modules} (hS : S.ShortExact)
    (h1 : IsTorsionFree S.X₁) (h3 : IsTorsionFree S.X₃) : IsTorsionFree S.X₂ := by
  have := hS.mono_f
  intro U s hs
  have h3s : S.g.app U s = 0 := h3 U _ (isTorsionSection_app S.g hs)
  obtain ⟨t, rfl⟩ := Stacks.AlgebraicGeometry.Modules.exists_app_eq_of_exact S.f S.g S.zero
    hS.exact U s h3s
  have ht : IsTorsionSection S.X₁ t := by
    intro x hx
    obtain ⟨W, hWU, hxW, a, ha, has⟩ := exists_annihilator_of_isTorsionSection hx (hs x hx)
    refine ⟨X.left.presheaf.germ W x hxW a, ha, ?_⟩
    have hnat : S.X₂.presheaf.map (homOfLE hWU).op (S.f.app U t) =
        S.f.app W (S.X₁.presheaf.map (homOfLE hWU).op t) :=
      (PresheafOfModules.naturality_apply S.f.val (homOfLE hWU).op t).symm
    rw [hnat, ← Scheme.Modules.Hom.app_smul] at has
    have h0 : a • S.X₁.presheaf.map (homOfLE hWU).op t = 0 :=
      Stacks.AlgebraicGeometry.ReflexiveModules.injective_app_of_mono S.f W
        (has.trans (map_zero _).symm)
    have hg : S.X₁.presheaf.germ U x hx t =
        S.X₁.presheaf.germ W x hxW (S.X₁.presheaf.map (homOfLE hWU).op t) := by
      rw [S.X₁.presheaf.germ_res_apply]
    have hsmul : S.X₁.presheaf.germ W x hxW (a • S.X₁.presheaf.map (homOfLE hWU).op t) =
        X.left.presheaf.germ W x hxW a •
          S.X₁.presheaf.germ W x hxW (S.X₁.presheaf.map (homOfLE hWU).op t) :=
      S.X₁.val.germ_smul x W hxW _ _
    rw [hg, ← hsmul, h0, map_zero]
  rw [h1 U t ht, map_zero]

omit [IsIntegral X.left] [IsProper X.hom] [IsLocallyNoetherian X.left] in
theorem isCoherent_of_shortExact {S : ShortComplex X.left.Modules} (hS : S.ShortExact)
    (h1 : S.X₁.IsCoherent) (h3 : S.X₃.IsCoherent) : S.X₂.IsCoherent := by
  have := @SheafOfModules.coherentModules_isWeakSerreClass _ _ X.left.ringCatSheaf
  exact ObjectProperty.prop_X₂_of_shortExact (fun M : X.left.Modules => M.IsCoherent) hS h1 h3

omit [IsProper X.hom] [IsLocallyNoetherian X.left] in
theorem isTorsionFree_trivialSheaf (k : ℕ) : IsTorsionFree (trivialSheaf X.left k) :=
  isTorsionFree_of_isReflexive _ (isReflexive_of_isFiniteLocallyFree _)

end Helpers


section Core

variable {X : Over (Spec (.of ℂ))} [IsIntegral X.left] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L] [IsProper X.hom] [IsLocallyNoetherian X.left]

set_option synthInstance.maxHeartbeats 200000 in
-- instance search in the module category of `X` is long in this proof
/-- **The core**: for `G ⊆ F` with torsion-free quotient, `μ(G) < μ(F)`. -/
theorem slope_lt_of_saturated (hpos : 0 < chi X L) (hdiv : DegreeDivisible X L)
    (hTs : TrivialSemistable X L) (hT : TorsionDegreeNonneg X L) (hO : ChiStructureZero X)
    (hsplit : FlatSplit X L) (hTsat : TrivialSaturated X L)
    {E F : X.left.Modules} (hE : IsMuStable X L E) (hEd : degH X L E = 2 * chi X L) {m : ℕ}
    (f : trivialSheaf X.left m ⟶ F) (g : F ⟶ E) (w : f ≫ g = 0)
    (hS : (ShortComplex.mk f g w).ShortExact) (hmin : IsMinimalExtension X f)
    (hFc : F.IsCoherent)
    {G Q : X.left.Modules} (ι : G ⟶ F) (π : F ⟶ Q) (wq : ι ≫ π = 0)
    (hSQ : (ShortComplex.mk ι π wq).ShortExact) (hGc : G.IsCoherent) (hQc : Q.IsCoherent)
    (hQtf : IsTorsionFree Q) (hGpos : 0 < rk X G) (hGlt : rk X G < rk X F) :
    slope X L G < slope X L F := by
  obtain ⟨hEc, hEtf, hEr, hEst⟩ := hE
  have hOc := trivialSheaf_isCoherent X.left m
  have := hS.mono_f
  have := hS.epi_g
  have := hSQ.mono_f
  have := hSQ.epi_g
  obtain ⟨hrkF, hdegF⟩ := ses_given L hS hOc hFc hEc
  change rk X F = rk X (trivialSheaf X.left m) + rk X E at hrkF
  change degH X L F = degH X L (trivialSheaf X.left m) + degH X L E at hdegF
  have hTD := trivialDegreeZero_of L hO
  rw [rk_trivialSheaf] at hrkF
  rw [hTD m] at hdegF
  obtain ⟨hrkQ, hdegQ⟩ := ses_given L hSQ hGc hFc hQc
  change rk X F = rk X G + rk X Q at hrkQ
  change degH X L F = degH X L G + degH X L Q at hdegQ
  -- `G₁ = ker(G → E)`, `G₂ = coim(G → E)`
  let φ : G ⟶ E := ι ≫ g
  obtain ⟨hKc, hIc, hrkφ, hdegφ⟩ := ses_map L φ hGc hEc
  let b : Abelian.coimage φ ⟶ E := Abelian.factorThruCoimage φ
  obtain ⟨hCbc, hrkb, hdegb⟩ := ses_mono L b hIc hEc
  let a : kernel φ ⟶ trivialSheaf X.left m := hS.exact.lift (kernel.ι φ ≫ ι) (by simp [φ])
  have ha : a ≫ f = kernel.ι φ ≫ ι := hS.exact.lift_f _ _
  have : Mono a := by
    have : Mono (a ≫ f) := by rw [ha]; infer_instance
    exact mono_of_mono a f
  have hd1 := hTs m (kernel φ) a inferInstance hKc
  have hh : 0 < 2 * chi X L := by omega
  have hr2 : rk X (Abelian.coimage φ) ≤ rk X E := by omega
  have hstab : 0 < rk X (Abelian.coimage φ) → rk X (Abelian.coimage φ) < rk X E →
      degH X L (Abelian.coimage φ) * rk X E < 2 * chi X L * rk X (Abelian.coimage φ) := by
    intro h0 h1
    have hlt := hEst _ b ⟨inferInstance, hIc, h0, h1⟩
    unfold slope at hlt
    rw [hEd] at hlt
    have ha' : (0 : ℚ) < rk X (Abelian.coimage φ) := by exact_mod_cast h0
    have hb' : (0 : ℚ) < rk X E := by exact_mod_cast hEr
    rw [div_lt_div_iff₀ ha' hb'] at hlt
    exact_mod_cast hlt
  have hzero : rk X (Abelian.coimage φ) = 0 → degH X L (Abelian.coimage φ) ≤ 0 := by
    intro h0
    have hz := isZero_of_mono_of_rk_zero b hEc hEtf hIc h0
    rw [degH_eq_zero_of_isZero L hz hIc]
  have htop : rk X (Abelian.coimage φ) = rk X E →
      degH X L (Abelian.coimage φ) ≤ 2 * chi X L := by
    intro h0
    have := hT _ hCbc (by omega)
    omega
  have hlt : rk X (kernel φ) + rk X (Abelian.coimage φ) < rk X E + m := by omega
  have key := extension_slope_cases hh (hdiv _ hKc) (hdiv _ hIc) hd1 hr2 hstab hzero htop hlt
    (by omega)
  rcases key with hgood | ⟨hd10, hd2h, hr2r⟩
  · unfold slope
    have ha' : (0 : ℚ) < rk X G := by exact_mod_cast hGpos
    have hb' : (0 : ℚ) < rk X F := by exact_mod_cast (hGpos.trans hGlt)
    rw [div_lt_div_iff₀ ha' hb', hdegF, hEd, hdegφ, hrkφ, hrkF]
    have : ((degH X L (kernel φ) + degH X L (Abelian.coimage φ)) * ((rk X E + m : ℕ) : ℤ) : ℚ)
        < ((2 * chi X L * ((rk X (kernel φ) + rk X (Abelian.coimage φ) : ℕ) : ℤ) : ℤ) : ℚ) := by
      exact_mod_cast hgood
    push_cast at this ⊢
    linarith
  · exfalso
    obtain ⟨k, j, e, hkj, hsnd, hk⟩ := hsplit m (kernel φ) a inferInstance hKc hd10
    have hj : 0 < j := by omega
    let p : trivialSheaf X.left m ⟶ trivialSheaf X.left j := e.hom ≫ biprod.snd
    have : Epi p := epi_comp _ _
    let g1 : kernel φ ⟶ trivialSheaf X.left k := a ≫ e.hom ≫ biprod.fst
    have hg1 : a ≫ e.hom = g1 ≫ biprod.inl := by
      apply biprod.hom_ext
      · simp [g1]
      · simpa [g1] using hsnd
    have : Mono g1 := by
      have : Mono (g1 ≫ (biprod.inl : _ ⟶ trivialSheaf X.left k ⊞ trivialSheaf X.left j)) := by
        rw [← hg1]; infer_instance
      exact mono_of_mono g1 (biprod.inl : _ ⟶ trivialSheaf X.left k ⊞ trivialSheaf X.left j)
    let u : trivialSheaf X.left k ⟶ Q := biprod.inl ≫ e.inv ≫ f ≫ π
    have hgu : g1 ≫ u = 0 := by
      have : g1 ≫ u = (g1 ≫ biprod.inl) ≫ e.inv ≫ f ≫ π := by simp [u]
      rw [this, ← hg1]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [reassoc_of% ha]
      simp [φ, wq]
    obtain ⟨hCg, hrkg, -⟩ := ses_mono L g1 hKc (trivialSheaf_isCoherent _ k)
    rw [rk_trivialSheaf] at hrkg
    have hu0 : u = 0 := by
      have : cokernel.desc g1 u hgu = 0 :=
        eq_zero_of_rk_zero (cokernel.desc g1 u hgu) hCg (by omega) hQc hQtf
      rw [← cokernel.π_desc g1 u hgu, this, comp_zero]
    let v : trivialSheaf X.left j ⟶ Q := biprod.inr ≫ e.inv ≫ f ≫ π
    have hfp : f ≫ π = p ≫ v := by
      have h1 : f ≫ π = e.hom ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫
          e.inv ≫ f ≫ π := by
        rw [biprod.total]; simp
      have h2 : biprod.inl ≫ e.inv ≫ f ≫ π = 0 := hu0
      rw [h1]
      simp only [Preadditive.add_comp, Category.assoc, h2, comp_zero,
        zero_add]
      rfl
    -- a quotient of `Q` killing `𝒪^m` has rank `0`
    have hquot : ∀ (C : X.left.Modules) (c : Q ⟶ C), Epi c → C.IsCoherent →
        f ≫ π ≫ c = 0 → rk X C = 0 := by
      intro C c hc hCc hfc
      let t : E ⟶ C := hS.gIsCokernel.desc (CokernelCofork.ofπ (π ≫ c) (by simpa using hfc))
      have ht : g ≫ t = π ≫ c := hS.gIsCokernel.fac _ WalkingParallelPair.one
      have hbt : b ≫ t = 0 := by
        rw [← cancel_epi (Abelian.coimage.π φ), comp_zero, ← Category.assoc,
          Abelian.coimage.fac]
        simp only [φ, Category.assoc, ht]
        rw [reassoc_of% wq, zero_comp]
      have : Epi t := by
        have : Epi (g ≫ t) := by rw [ht]; exact epi_comp _ _
        exact epi_of_epi g t
      have : Epi (cokernel.desc b t hbt) := epi_of_epi_fac (cokernel.π_desc b t hbt)
      obtain ⟨-, hrkt, -⟩ := ses_epi L (cokernel.desc b t hbt) hCbc hCc
      omega
    -- `v` is mono
    let mv := Abelian.factorThruCoimage v
    obtain ⟨hKv, hIv, hrkv, -⟩ := ses_map L v (trivialSheaf_isCoherent _ j) hQc
    obtain ⟨hCmv, hrkmv, -⟩ := ses_mono L mv hIv hQc
    have hv0 : v ≫ cokernel.π mv = 0 := by
      refine (congrArg (· ≫ cokernel.π mv) (Abelian.coimage.fac v).symm).trans ?_
      change (Abelian.coimage.π v ≫ mv) ≫ cokernel.π mv = 0
      rw [Category.assoc, cokernel.condition, comp_zero]
    have h0 := hquot _ (cokernel.π mv) inferInstance hCmv (by
      rw [reassoc_of% hfp, hv0, comp_zero])
    rw [rk_trivialSheaf] at hrkv
    have : Mono v := by
      have hz := isZero_of_mono_of_rk_zero (kernel.ι v) (trivialSheaf_isCoherent _ j)
        (isTorsionFree_trivialSheaf j) hKv (by omega)
      refine Preadditive.mono_of_cancel_zero _ fun {T} y hy => ?_
      rw [← kernel.lift_ι v y hy, hz.eq_of_tgt (kernel.lift v y hy) 0, zero_comp]
    obtain ⟨hCv, hrkcv, hdegcv⟩ := ses_mono L v (trivialSheaf_isCoherent _ j) hQc
    rw [rk_trivialSheaf, hTD j] at *
    have hiso := hTsat j Q v inferInstance hQc hQtf (by omega) (by omega)
    exact hmin j hj p inferInstance ⟨π ≫ inv v, by
      rw [← Category.assoc, hfp, Category.assoc, IsIso.hom_inv_id, Category.comp_id]⟩

/-- **`MinimalExtensionStable` from `FlatSplit`, `TrivialSaturated`, `Saturation`.** -/
theorem minimalExtensionStable_of (hpos : 0 < chi X L) (hdiv : DegreeDivisible X L)
    (hTs : TrivialSemistable X L) (hT : TorsionDegreeNonneg X L) (hO : ChiStructureZero X)
    (hsplit : FlatSplit X L) (hTsat : TrivialSaturated X L) (hsat : Saturation X L) :
    MinimalExtensionStable X L := by
  intro E hE hEd m _ F f g w hS hmin
  have hOc := trivialSheaf_isCoherent X.left m
  have hFc : F.IsCoherent := isCoherent_of_shortExact hS hOc hE.1
  have hFtf : IsTorsionFree F :=
    isTorsionFree_of_shortExact hS (isTorsionFree_trivialSheaf m) hE.2.1
  obtain ⟨hrkF, -⟩ := ses_given L hS hOc hFc hE.1
  change rk X F = rk X (trivialSheaf X.left m) + rk X E at hrkF
  refine ⟨hFc, hFtf, by have := hE.2.2.1; omega, fun G ι hG => ?_⟩
  obtain ⟨hι, hGc, hGpos, hGlt⟩ := hG
  obtain ⟨G', Q, ι', π, wq, u, hSQ, hu, hG'c, hQc, hQtf, hrk', hdeg'⟩ :=
    hsat F G ι hι hFc hGc
  have hlt := slope_lt_of_saturated hpos hdiv hTs hT hO hsplit hTsat hE hEd f g w hS hmin hFc
    ι' π wq hSQ hG'c hQc hQtf (hrk' ▸ hGpos) (hrk' ▸ hGlt)
  refine lt_of_le_of_lt ?_ hlt
  unfold slope
  rw [hrk']
  exact div_le_div_of_nonneg_right (by exact_mod_cast hdeg') (Nat.cast_nonneg _)

end Core


section Split


variable {X : Over (Spec (.of ℂ))} [IsIntegral X.left] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- `flatInTrivial_strong` with the complement trivial: `𝒪^m ≅ 𝒪^k ⊞ 𝒪^j`. -/
theorem flatInTrivial_split [IsProper X.hom] [IsLocallyNoetherian X.left]
    (hA : HartogsUnit X L) (hTs : TrivialSemistable X L) (hT : TorsionDegreeNonneg X L)
    (hO : ChiStructureZero X) (hU : UnitTorsionFree X) :
    ∀ (m : ℕ) (G : X.left.Modules) (ι : G ⟶ trivialSheaf X.left m), Mono ι → G.IsCoherent →
      degH X L G = 0 →
      ∃ (k j : ℕ) (e : trivialSheaf X.left m ≅ trivialSheaf X.left k ⊞ trivialSheaf X.left j),
        k + j = m ∧ ι ≫ e.hom ≫ biprod.snd = 0 ∧ k = rk X G := by
  have hOc := Stacks.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent X.left
  intro m
  induction m with
  | zero =>
    intro G ι hι hG _
    have hz : IsZero G := IsZero.of_mono ι (isZero_trivialSheaf_zero X.left)
    exact ⟨0, 0, isoBiprodZero (isZero_trivialSheaf_zero X.left), rfl,
      (isZero_trivialSheaf_zero X.left).eq_of_tgt _ _, (rk_eq_zero_of_isZero hz).symm⟩
  | succ m ih =>
    intro G ι hι hG hG0
    let e₀ := trivialSheafSuccIso X.left m
    obtain ⟨p, hp⟩ : ∃ p : G ⟶ structureModule X.left, p = ι ≫ e₀.hom ≫ biprod.fst := ⟨_, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s : G ⟶ trivialSheaf X.left m, s = ι ≫ e₀.hom ≫ biprod.snd := ⟨_, rfl⟩
    have hιe : ι ≫ e₀.hom = biprod.lift p s := by
      apply biprod.hom_ext <;> simp [hp, hs]
    let q : kernel p ⟶ trivialSheaf X.left m := kernel.ι p ≫ s
    have hq : Mono q := by
      refine Preadditive.mono_of_cancel_zero _ fun {T} u hu => ?_
      have h1 : u ≫ kernel.ι p ≫ ι ≫ e₀.hom = 0 := by
        rw [hιe]
        apply biprod.hom_ext
        · simp
        · simpa [q] using hu
      have : Mono (kernel.ι p ≫ ι ≫ e₀.hom) := inferInstance
      exact (cancel_mono (kernel.ι p ≫ ι ≫ e₀.hom)).1 (by simpa using h1)
    have hK : (kernel p).IsCoherent := @SheafOfModules.kernel_isCoherent _ _ _ _ _ hG hOc p
    have hKdeg := hTs _ (kernel p) q hq hK
    let S : ShortComplex X.left.Modules :=
      ShortComplex.mk (kernel.ι p) (Abelian.coimage.π p) (cokernel.condition _)
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel (kernel.ι p) }
    have hIc : (Abelian.coimage p).IsCoherent :=
      @SheafOfModules.cokernel_isCoherent _ _ _ _ _ hK hG (kernel.ι p)
    let j := Abelian.coimageImageComparison p ≫ Abelian.image.ι p
    have hIdeg := degH_le_zero_of_mono_unit L hT hO hU j hIc
    have hrkS := rankAdditive X S hS hK hG hIc
    have hdeg := degH_add_of_shortExact L hS hK hG hIc hrkS
    change degH X L G = degH X L (kernel p) + degH X L (Abelian.coimage p) at hdeg
    change rk X G = rk X (kernel p) + rk X (Abelian.coimage p) at hrkS
    have hK0 : degH X L (kernel p) = 0 := by omega
    have hI0 : degH X L (Abelian.coimage p) = 0 := by omega
    by_cases hp0 : p = 0
    · have hsm : Mono s := by
        have : Mono (ι ≫ e₀.hom) := inferInstance
        rw [hιe] at this
        refine Preadditive.mono_of_cancel_zero _ fun {T} u hu => ?_
        refine (cancel_mono (biprod.lift p s)).1 ?_
        apply biprod.hom_ext
        · simp [hp0]
        · simpa using hu
      obtain ⟨k, j', e₁, hkj, he₁, hk⟩ := ih G s hsm hG hG0
      let E' := e₀ ≪≫ biprod.mapIso (Iso.refl _) e₁ ≪≫ (biprod.associator _ _ _).symm ≪≫
          biprod.mapIso (biprod.braiding _ _) (Iso.refl _) ≪≫ biprod.associator _ _ _
      have hE' : ι ≫ E'.hom ≫ biprod.snd = 0 := by
        simp only [E', Iso.trans_hom, Category.assoc]
        rw [reassoc_of% hιe]
        apply biprod.hom_ext
        · simp [hp0]
        · simpa using he₁
      refine ⟨k, j' + 1,
        E' ≪≫ biprod.mapIso (Iso.refl _) (trivialSheafSuccIso X.left j').symm, by omega, ?_, hk⟩
      simp only [Iso.trans_hom, biprod.mapIso_hom, Category.assoc, biprod.map_snd]
      simp only [← Category.assoc] at hE' ⊢
      rw [hE', zero_comp]
    · obtain ⟨k, j', e₁, hkj, he₁, hk⟩ := ih (kernel p) q hq hK hK0
      have hk0 : kernel.ι p ≫ s ≫ e₁.hom ≫ biprod.snd = 0 := by simpa [q] using he₁
      obtain ⟨ψ', hψ'⟩ := factor_through_of_hartogs hA hU hG p hp0 hI0 m
        (s ≫ e₁.hom ≫ biprod.snd ≫ biprod.inr ≫ e₁.inv) (by simp [reassoc_of% hk0])
      have hψ : p ≫ (ψ' ≫ e₁.hom ≫ biprod.snd) = s ≫ e₁.hom ≫ biprod.snd := by
        simp [reassoc_of% hψ']
      have hr1 := rk_coimage_eq_one hU hG p hp0
      refine ⟨k + 1, j',
        e₀ ≪≫ biprod.mapIso (Iso.refl _) e₁ ≪≫ (biprod.associator _ _ _).symm ≪≫
          Biprod.unipotentUpper (-(biprod.fst ≫ ψ' ≫ e₁.hom ≫ biprod.snd)) ≪≫
          biprod.mapIso (trivialSheafSuccIso X.left k).symm (Iso.refl _), by omega, ?_, by omega⟩
      simp only [Iso.trans_hom, Category.assoc]
      rw [reassoc_of% hιe]
      simp only [biprod.mapIso_hom, Iso.refl_hom, Iso.symm_hom, biprod.associator_inv,
        Biprod.unipotentUpper_hom, biprod.map_snd, Category.comp_id, Biprod.ofComponents_snd,
        Preadditive.comp_neg, Preadditive.comp_add, biprod.lift_fst_assoc, biprod.lift_snd,
        biprod.map_fst_assoc, Category.id_comp, biprod.map_snd_assoc, biprod.lift_snd_assoc]
      rw [hψ, neg_add_cancel]


end Split

section TrivSat


theorem exists_comp_eq_of_adjunction' {C D : Type*} [Category C] [Category D] {F : C ⥤ D}
    {G : D ⥤ C} (adj : F ⊣ G) {I O P : C} (i : I ⟶ O) [IsIso (F.map i)]
    [IsIso (adj.unit.app P)] (φ : I ⟶ P) : ∃ ψ : O ⟶ P, i ≫ ψ = φ := by
  refine ⟨adj.unit.app O ≫ G.map (inv (F.map i) ≫ F.map φ) ≫ inv (adj.unit.app P), ?_⟩
  rw [← cancel_mono (adj.unit.app P)]
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  calc i ≫ adj.unit.app O ≫ G.map (inv (F.map i) ≫ F.map φ)
      = adj.unit.app I ≫ G.map (F.map i) ≫ G.map (inv (F.map i) ≫ F.map φ) := by
        rw [← Category.assoc, ← Category.assoc]
        congr 1
        exact adj.unit.naturality i
    _ = adj.unit.app I ≫ G.map (F.map φ) := by rw [← G.map_comp, IsIso.hom_inv_id_assoc]
    _ = φ ≫ adj.unit.app P := adj.unit_naturality φ

/-- Hartogs for maps into `𝒪` along any mono whose cokernel lives in codimension `≥ 2`. -/
theorem exists_extend_of_codim_two' {Y : Scheme.{0}} [IsLocallyNoetherian Y] [IsNormal Y]
    {I O : Y.Modules} (i : I ⟶ O) [Mono i]
    (hcl : IsClosed (SheafOfModules.supp (cokernel i)))
    (h2 : ∀ x ∈ SheafOfModules.supp (cokernel i),
      (2 : WithBot ℕ∞) ≤ ringKrullDim (Y.presheaf.stalk x))
    (φ : I ⟶ structureModule Y) : ∃ ψ : O ⟶ structureModule Y, i ≫ ψ = φ := by
  let U : Y.Opens := ⟨(SheafOfModules.supp (cokernel i))ᶜ, hcl.isOpen_compl⟩
  have hOc : (structureModule Y).IsCoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent Y
  have hunit : IsIso ((Scheme.Modules.pullbackPushforwardAdjunction U.ι).unit.app
      (structureModule Y)) := by
    refine AlgebraicGeometry.isIso_unit_restrict_pushforward_of_depth_ge_two Y _ U ?_
    intro x hx
    have hx' : x ∈ SheafOfModules.supp (cokernel i) := by
      by_contra h; exact hx h
    have hd := AlgebraicGeometry.VectorBundleCodimensionOne.two_le_depth_stalk_of_isNormal x (by
      have := h2 x hx'
      exact_mod_cast this)
    have he := Stacks.AmpleSectionConnected.depth_stalk_unit_eq Y x
    intro M
    exact he ▸ hd
  have hres := isIso_restrict_of_notMem_supp i U (fun x hx => hx)
  have hpb : IsIso ((Scheme.Modules.pullback U.ι).map i) := by
    have hn := (Scheme.Modules.restrictFunctorIsoPullback U.ι).hom.naturality i
    have : IsIso ((Scheme.Modules.restrictFunctor U.ι).map i ≫
        (Scheme.Modules.restrictFunctorIsoPullback U.ι).hom.app _) := inferInstance
    rw [hn] at this
    exact IsIso.of_isIso_comp_left ((Scheme.Modules.restrictFunctorIsoPullback U.ι).hom.app _) _
  exact exists_comp_eq_of_adjunction' (Scheme.Modules.pullbackPushforwardAdjunction U.ι) i φ

theorem exists_extend_trivial {Y : Scheme.{0}} {I O : Y.Modules} (i : I ⟶ O)
    (h : ∀ φ : I ⟶ structureModule Y, ∃ ψ : O ⟶ structureModule Y, i ≫ ψ = φ) :
    ∀ (N : ℕ) (φ : I ⟶ trivialSheaf Y N), ∃ ψ : O ⟶ trivialSheaf Y N, i ≫ ψ = φ
  | 0, φ => ⟨0, (isZero_trivialSheaf_zero Y).eq_of_tgt _ _⟩
  | N + 1, φ => by
    let e := trivialSheafSuccIso Y N
    obtain ⟨ψ₁, h₁⟩ := h (φ ≫ e.hom ≫ biprod.fst)
    obtain ⟨ψ₂, h₂⟩ := exists_extend_trivial i h N (φ ≫ e.hom ≫ biprod.snd)
    refine ⟨biprod.lift ψ₁ ψ₂ ≫ e.inv, ?_⟩
    rw [← cancel_mono e.hom]
    apply biprod.hom_ext
    · simp [h₁]
    · simp [h₂]

variable {X : Over (Spec (.of ℂ))} [IsIntegral X.left] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- **`TrivialSaturated`** (triage `Plan.lean`) on a normal surface proper over `ℂ`, `L` ample:
`𝒪^j ⊆ T`, `T` torsion free, cokernel of rank 0 and degree 0 ⇒ iso. -/
theorem trivialSaturated_holds [IsProper X.hom] [IsLocallyNoetherian X.left] [IsNormal X.left]
    (hdimX : topologicalKrullDim X.left = 2) (hamp : Scheme.Modules.IsAmple X.left L) :
    ∀ (j : ℕ) (T : X.left.Modules) (v : trivialSheaf X.left j ⟶ T), Mono v → T.IsCoherent →
      Stacks.AlgebraicGeometry.ReflexiveModules.IsTorsionFree T →
      rk X (cokernel v) = 0 → degH X L (cokernel v) = 0 → IsIso v := by
  intro j T v hv hTc hTtf hr0 hd0
  have hOj := trivialSheaf_isCoherent X.left j
  have hQ : (cokernel v).IsCoherent := @SheafOfModules.cokernel_isCoherent _ _ _ _ _ hOj hTc v
  have hdim := topologicalKrullDim_supp_le_zero L hdimX hamp hQ hr0 hd0
  have hcl := Stacks.AlgebraicGeometry.DevissageNoetherian.isClosed_supp_of_isCoherent _ hQ
  have hext := exists_extend_trivial v (exists_extend_of_codim_two' v hcl
    (fun x hx => two_le_ringKrullDim_of_mem hdimX hcl hdim hx))
  obtain ⟨r, hr⟩ := hext j (𝟙 _)
  have : Epi r := ⟨fun {Z} a b hab => by
    have := congrArg (v ≫ ·) hab
    simpa [reassoc_of% hr] using this⟩
  -- ranks
  have hK : (kernel r).IsCoherent := @SheafOfModules.kernel_isCoherent _ _ _ _ _ hTc hOj r
  let S1 : ShortComplex X.left.Modules := ShortComplex.mk (kernel.ι r) r (kernel.condition r)
  have hS1 : S1.ShortExact := { exact := ShortComplex.exact_kernel r }
  have h1 := rankAdditive X S1 hS1 hK hTc hOj
  let S2 : ShortComplex X.left.Modules := ShortComplex.mk v (cokernel.π v) (cokernel.condition v)
  have hS2 : S2.ShortExact := { exact := ShortComplex.exact_cokernel v }
  have h2 := rankAdditive X S2 hS2 hOj hTc hQ
  change rk X T = rk X (kernel r) + rk X (trivialSheaf X.left j) at h1
  change rk X T = rk X (trivialSheaf X.left j) + rk X (cokernel v) at h2
  have hz : IsZero (kernel r) := by
    exact isZero_of_mono_of_rk_zero (kernel.ι r) hTc hTtf hK (by omega)
  have : Mono r := Preadditive.mono_of_cancel_zero _ fun {Z} y hy => by
    rw [← kernel.lift_ι r y hy, hz.eq_of_tgt (kernel.lift r y hy) 0, zero_comp]
  have : IsIso r := isIso_of_mono_of_epi r
  have : IsIso (v ≫ r) := by rw [hr]; infer_instance
  exact IsIso.of_isIso_comp_right v r


end TrivSat

section Saturation

open Stacks.AlgebraicGeometry.TorsionQuasicoherent Stacks.AlgebraicGeometry.TorsionSubsheaf

variable {X : Over (Spec (.of ℂ))} [IsIntegral X.left] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L]

omit [Stacks.Ample.IsInvertibleModule X.left L] in
/-- The torsion subsheaf of a coherent sheaf has rank `0`. -/
theorem rk_torsionModule (Q : X.left.Modules) [Q.IsQuasicoherent] :
    rk X (torsionModule Q) = 0 := by
  obtain ⟨U, hU, hx, -⟩ :=
    exists_isAffineOpen_mem_and_subset (show genericPoint X.left ∈ (⊤ : X.left.Opens) from trivial)
  have : Nonempty U := ⟨⟨_, hx⟩⟩
  have : (torsionModule Q).IsQuasicoherent := torsionSubsheaf_isQuasicoherent Q
  have : IsDomain Γ(X.left, U) := IsIntegral.component_integral U
  unfold rk
  rw [Scheme.Modules.rank_eq_rank_sections _ hU]
  have h0 : Module.rank Γ(X.left, U) Γ(torsionModule Q, U) = 0 := by
    rw [rank_eq_zero_iff]
    intro z
    obtain ⟨b, hb, hbz⟩ := (isTorsionSection_iff_exists_ne_zero Q hU (val Q z)).1
      (isTorsionSection_val Q z)
    refine ⟨b, hb, val_inj Q ?_⟩
    rw [val_smul, val_zero]
    exact hbz
  rw [h0]
  simp

/-- **Saturation**: `G ⊆ G' ⊆ F` with `F/G'` torsion free, `rk G' = rk G`, `c₁(G)·H ≤ c₁(G')·H`
(`G'/G` is the torsion of `F/G`). -/
theorem saturation_holds [IsProper X.hom] [IsLocallyNoetherian X.left]
    (hT : TorsionDegreeNonneg X L) : Saturation X L := by
  intro F G ι hι hFc hGc
  have hQ0c : (cokernel ι).IsCoherent := @SheafOfModules.cokernel_isCoherent _ _ _ _ _ hGc hFc ι
  have : (cokernel ι).IsQuasicoherent :=
    (@Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent
      _ _ hQ0c).1
  have : (torsionModule (cokernel ι)).IsQuasicoherent :=
    torsionSubsheaf_isQuasicoherent (cokernel ι)
  let t := torsionIncl (cokernel ι)
  have : Mono t := by
    dsimp only [t, torsionIncl]
    exact (inferInstance : Mono (C := SheafOfModules.{0} X.left.ringCatSheaf)
      (torsionSubsheaf (cokernel ι)).ι)
  have hTc : (torsionModule (cokernel ι)).IsCoherent :=
    Stacks.AlgebraicGeometry.CoherentOfFiniteType.isCoherent_of_mono_of_isQuasicoherent hQ0c t
  have hTr := rk_torsionModule (X := X) (cokernel ι)
  have hTd := hT _ hTc hTr
  obtain ⟨hQc, hrk1, hdeg1⟩ := ses_mono L t hTc hQ0c
  have hQtf : IsTorsionFree (cokernel t) := isTorsionFree_torsionQuotient (cokernel ι)
  let π : F ⟶ cokernel t := cokernel.π ι ≫ cokernel.π t
  have : Epi π := epi_comp _ _
  obtain ⟨hG'c, hrk2, hdeg2⟩ := ses_epi L π hFc hQc
  obtain ⟨-, hrk0, hdeg0⟩ := ses_mono L ι hGc hFc
  refine ⟨kernel π, cokernel t, kernel.ι π, π, kernel.condition π,
    kernel.lift π ι (by simp [π]), { exact := ShortComplex.exact_kernel π }, kernel.lift_ι _ _ _,
    hG'c, hQc, hQtf, by omega, by omega⟩

end Saturation

section Final

variable {X : Over (Spec (.of ℂ))} [IsIntegral X.left] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- **`MinimalExtensionStable` (triage `Plan.lean`, same definition) holds** on an abelian surface
with `L` ample, `χ(L) > 0` and `NS = ℤH` (`DegreeDivisible`). -/
theorem minimalExtensionStable [GrpObj X] [IsAbelianVariety ℂ X]
    (hdim : topologicalKrullDim X.left = 2) (hamp : Scheme.Modules.IsAmple X.left L)
    (hpos : 0 < chi X L) (hdiv : DegreeDivisible X L) : MinimalExtensionStable X L := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsProper X.hom := inferInstance
  have : Smooth X.hom := smooth_hom X
  have : IsNormal X.left := isNormal_of_smooth_over_field X.hom
  have hO := chiStructureZero X hdim L hamp
  have hT := torsionDegreeNonneg L hdim hamp
  have hTs := trivialSemistable_of L hT hO (unitTorsionFree X)
  exact minimalExtensionStable_of hpos hdiv hTs hT hO
    (flatInTrivial_split (hartogsUnit hdim hamp hO) hTs hT hO (unitTorsionFree X))
    (trivialSaturated_holds hdim hamp) (saturation_holds hT)

end Final

end ExtMin
end AbelianPetri
