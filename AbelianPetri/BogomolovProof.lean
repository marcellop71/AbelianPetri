/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Prop315Proof
import StacksFrontier.AlgebraicGeometry.Cohomology.ZeroDimensionalSupport.Vanishing
import StacksFrontier.AlgebraicGeometry.ReflexiveTorsionFree.Converse
import StacksFrontier.AlgebraicGeometry.Divisors.ReflexiveEquivalence.StalkDescent
import StacksFrontier.AlgebraicGeometry.Properties.RegularCharacterization
import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.SectionMultiplicationExtension
import StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.TorsionFree
import StacksFrontier.AlgebraicGeometry.StalkFiniteType.Basic
import StacksFrontier.AlgebraicGeometry.Modules.DualFiniteLocallyFreeReflexive
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LeftDualRingedSite
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LeftDualLocalDualBasis
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.DualBasisRetract
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.BoxProductRightOperator
import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionFullyFaithful.PullbackSheafHom

/-!
# Bogomolov on the abelian surface, up to `χ(End F)`

1. `semistableDevissage` (`SemistableDevissage` of the triage) and
   `bogomolovSemistable_of_bogomolov`: **`BogomolovSemistable` follows from `Bogomolov`** on an
   abelian surface with `L` ample and `χ(L) > 0`. Key: `saturation` (a subsheaf has a saturation
   of the same rank and no smaller `c₁·H`, with torsion-free quotient, built as
   `ker(F → F/G → (F/G)^∨∨)`).
2. `supp_cokernel_toDoubleDual_le_zero`: `F^∨∨/F` is supported in dimension `≤ 0` for a
   torsion-free coherent `F` on a smooth surface (regular local rings of dimension `≤ 1` are PIDs).
3. `stableReflexiveReduction` (`StableReflexiveReduction` of the triage): for `F` μ_H-stable,
   `F^∨∨` is locally free, μ_H-stable, of the rank and degree of `F`, with `λ(F^∨∨) ≤ λ(F)`.
4. `bogomolovSemistable_of_end`: `BogomolovSemistable` from `ChiEndFormula` and `EndCohomology`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Order

namespace AbelianPetri
namespace Bogo

open Stacks.AlgebraicGeometry.ReflexiveModules

section Dev

open Stacks.AlgebraicGeometry.ReflexiveModules

section General

variable {X : Over (Spec (.of ℂ))} [IsIntegral X.left] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- Rank and `c₁ · H` are additive on `0 → ker p → A → B → 0` for an epi `p`. -/
theorem rk_deg_of_epi [IsProper X.hom] [IsLocallyNoetherian X.left] {A B : X.left.Modules}
    (p : A ⟶ B) [Epi p] (hA : A.IsCoherent) (hB : B.IsCoherent) :
    (kernel p).IsCoherent ∧ rk X A = rk X (kernel p) + rk X B ∧
      degH X L A = degH X L (kernel p) + degH X L B := by
  have hK : (kernel p).IsCoherent := @SheafOfModules.kernel_isCoherent _ _ _ _ _ hA hB p
  let S : ShortComplex X.left.Modules := ShortComplex.mk (kernel.ι p) p (kernel.condition p)
  have hS : S.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel p)
    inferInstance inferInstance
  have hrk := rankAdditive X S hS hK hA hB
  have hdeg := degH_add_of_shortExact (S := S) L hS hK hA hB hrk
  exact ⟨hK, hrk, hdeg⟩

/-- Rank and `c₁ · H` are additive on `0 → G → F → coker ι → 0` for a mono `ι`. -/
theorem rk_deg_of_mono [IsProper X.hom] [IsLocallyNoetherian X.left] {G F : X.left.Modules}
    (ι : G ⟶ F) [Mono ι] (hG : G.IsCoherent) (hF : F.IsCoherent) :
    (cokernel ι).IsCoherent ∧ rk X F = rk X G + rk X (cokernel ι) ∧
      degH X L F = degH X L G + degH X L (cokernel ι) := by
  have hQ : (cokernel ι).IsCoherent := @SheafOfModules.cokernel_isCoherent _ _ _ _ _ hG hF ι
  let S : ShortComplex X.left.Modules := ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel ι }
  have hrk := rankAdditive X S hS hG hF hQ
  have hdeg := degH_add_of_shortExact (S := S) L hS hG hF hQ hrk
  exact ⟨hQ, hrk, hdeg⟩

omit [IsIntegral X.left] in
theorem isCoherent_dualSheaf [Smooth X.hom] [IsIntegral X.left]
    (hdim : topologicalKrullDim X.left = 2) (F : X.left.Modules) (hF : F.IsCoherent) :
    (dualSheaf F).IsCoherent :=
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  @Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFiniteLocallyFree X.left _ _
    (isFiniteLocallyFree_dualSheaf X hdim F hF)

set_option maxHeartbeats 1000000 in
-- the elaboration of this proof is long
/-- **Saturation of a subsheaf** on a smooth proper surface with `L` ample. -/
theorem saturation [IsProper X.hom] [Smooth X.hom] (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) {F G : X.left.Modules} (ι : G ⟶ F) [Mono ι]
    (hF : F.IsCoherent) (hG : G.IsCoherent) :
    ∃ (G' Q' : X.left.Modules) (ι' : G' ⟶ F) (p : F ⟶ Q') (w : ι' ≫ p = 0) (u : G ⟶ G'),
      (ShortComplex.mk ι' p w).ShortExact ∧ u ≫ ι' = ι ∧ G'.IsCoherent ∧ Q'.IsCoherent ∧
      IsTorsionFree Q' ∧ rk X G' = rk X G ∧ degH X L G ≤ degH X L G' ∧
      rk X F = rk X G + rk X Q' := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  obtain ⟨hQ, hrkQ, hdegQ⟩ := rk_deg_of_mono L ι hG hF
  let π := cokernel.π ι
  let η := toDoubleDual (cokernel ι)
  let φ : F ⟶ dualSheaf (dualSheaf (cokernel ι)) := π ≫ η
  have hQv := isCoherent_dualSheaf hdim _ hQ
  have hQvv := isCoherent_dualSheaf hdim _ hQv
  have hG'c : (kernel φ).IsCoherent := @SheafOfModules.kernel_isCoherent _ _ _ _ _ hF hQvv φ
  have hQ'c : (Abelian.coimage φ).IsCoherent :=
    @SheafOfModules.cokernel_isCoherent _ _ _ _ _ hG'c hF (kernel.ι φ)
  let S : ShortComplex X.left.Modules :=
    ShortComplex.mk (kernel.ι φ) (Abelian.coimage.π φ) (cokernel.condition _)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel (kernel.ι φ) }
  have hrkS := rankAdditive X S hS hG'c hF hQ'c
  have hdegS := degH_add_of_shortExact (S := S) L hS hG'c hF hQ'c hrkS
  change rk X F = rk X (kernel φ) + rk X (Abelian.coimage φ) at hrkS
  change degH X L F = degH X L (kernel φ) + degH X L (Abelian.coimage φ) at hdegS
  let m : Abelian.coimage φ ⟶ dualSheaf (dualSheaf (cokernel ι)) := Abelian.factorThruCoimage φ
  have hm : Mono m := inferInstance
  have hem : Abelian.coimage.π φ ≫ m = φ := Abelian.coimage.fac φ
  have htf : IsTorsionFree (Abelian.coimage φ) :=
    isTorsionFree_of_injective_toDual m (fun U => Scheme.Modules.injective_app_of_mono m U)
  have hιφ : ι ≫ φ = 0 := by
    change ι ≫ cokernel.π ι ≫ η = 0
    rw [cokernel.condition_assoc, zero_comp]
  let u : G ⟶ kernel φ := kernel.lift φ ι hιφ
  have hu : u ≫ kernel.ι φ = ι := kernel.lift_ι φ ι hιφ
  have hιe : ι ≫ Abelian.coimage.π φ = 0 := by
    have h0 : (u ≫ kernel.ι φ) ≫ Abelian.coimage.π φ = 0 := by
      rw [Category.assoc]
      change u ≫ (kernel.ι φ ≫ cokernel.π (kernel.ι φ)) = 0
      rw [cokernel.condition, comp_zero]
    rw [hu] at h0
    exact h0
  let e : cokernel ι ⟶ Abelian.coimage φ := cokernel.desc ι (Abelian.coimage.π φ) hιe
  have he : π ≫ e = Abelian.coimage.π φ := cokernel.π_desc ι _ hιe
  have heE : Epi e := by
    have : Epi (π ≫ e) := by rw [he]; infer_instance
    exact epi_of_epi π e
  have hem' : e ≫ m = η := by
    rw [← cancel_epi π, ← Category.assoc, he, hem]
  -- `rk (F/G') ≤ rk (F/G)` and the kernel of `e`
  obtain ⟨hKe, hrke, hdege⟩ := rk_deg_of_epi L e hQ hQ'c
  -- `(F/G)^∨` is a retract of `(F/G')^∨`
  have hQ'v := isCoherent_dualSheaf hdim _ hQ'c
  have hret : (toDoubleDual (dualSheaf (cokernel ι)) ≫ dualMap m) ≫ dualMap e = 𝟙 _ := by
    rw [Category.assoc, ← dualMap_comp, hem']
    exact toDoubleDual_dualMap_comp _
  have hde : Epi (dualMap e) := by
    have : Epi ((toDoubleDual (dualSheaf (cokernel ι)) ≫ dualMap m) ≫ dualMap e) := by
      rw [hret]; infer_instance
    exact epi_of_epi (toDoubleDual (dualSheaf (cokernel ι)) ≫ dualMap m) (dualMap e)
  obtain ⟨-, hrkd, -⟩ := rk_deg_of_epi L (dualMap e) hQ'v hQv
  have h1 := rk_dualSheaf_of_isCoherent _ hQ
  have h2 := rk_dualSheaf_of_isCoherent _ hQ'c
  have hK0 : rk X (kernel e) = 0 := by omega
  have hKd := torsionDegreeNonneg L hdim hamp _ hKe hK0
  refine ⟨kernel φ, Abelian.coimage φ, kernel.ι φ, Abelian.coimage.π φ, cokernel.condition _, u,
    hS, hu, hG'c, hQ'c, htf, by omega, by omega, by omega⟩

end General

/-- **Jordan–Hölder dévissage** (as in the triage's `SemistableDevissage`). -/
def SemistableDevissage (X : Over (Spec (.of ℂ))) [IsIntegral X.left] (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] : Prop :=
  ∀ F : X.left.Modules, IsMuSemistable X L F → ¬ IsMuStable X L F →
    ∃ (G Q : X.left.Modules) (f : G ⟶ F) (g : F ⟶ Q) (w : f ≫ g = 0),
      (ShortComplex.mk f g w).ShortExact ∧ IsMuSemistable X L G ∧ IsMuSemistable X L Q ∧
      slope X L G = slope X L F

/-- The slope arithmetic for the quotient. -/
theorem quotient_slope_arith {dF dG dQ dP dK dC : ℤ} {rF rG rQ rP rK rC : ℕ}
    (hdF : dF = dG + dQ) (hrF : rF = rG + rQ) (hdF2 : dF = dP + dC) (hrF2 : rF = rP + rC)
    (hdQ : dQ = dK + dC) (hrQ : rQ = rK + rC) (hG0 : 0 < rG) (hQ0 : 0 < rQ)
    (hsl : (dG : ℚ) / rG = (dF : ℚ) / rF) (hP : (dP : ℚ) / rP ≤ (dF : ℚ) / rF) (hK0 : 0 < rK) :
    (dK : ℚ) / rK ≤ (dQ : ℚ) / rQ := by
  have hrF0 : (0 : ℚ) < rF := by exact_mod_cast (show 0 < rF by omega)
  have hrG0 : (0 : ℚ) < rG := by exact_mod_cast hG0
  have hrQ0 : (0 : ℚ) < rQ := by exact_mod_cast hQ0
  have hrK0 : (0 : ℚ) < rK := by exact_mod_cast hK0
  have hrP0 : (0 : ℚ) < rP := by exact_mod_cast (show 0 < rP by omega)
  rw [div_eq_div_iff hrG0.ne' hrF0.ne'] at hsl
  rw [div_le_div_iff₀ hrP0 hrF0] at hP
  rw [div_le_div_iff₀ hrK0 hrQ0]
  have edF : (dF : ℚ) = dG + dQ := by exact_mod_cast hdF
  have erF : (rF : ℚ) = rG + rQ := by exact_mod_cast hrF
  have edP : (dP : ℚ) = dG + dK := by
    have : dP = dG + dK := by omega
    exact_mod_cast this
  have erP : (rP : ℚ) = rG + rK := by
    have : rP = rG + rK := by omega
    exact_mod_cast this
  rw [edP, erP] at hP
  -- `dK rF ≤ dF rK`
  have h1 : (dK : ℚ) * rF ≤ dF * rK := by nlinarith
  -- `dQ rF = dF rQ`
  have h2 : (dQ : ℚ) * rF = dF * rQ := by rw [edF, erF] at hsl ⊢; nlinarith
  have h3 : (dK : ℚ) * rQ * rF ≤ dQ * rK * rF := by
    have := mul_le_mul_of_nonneg_left h1 hrQ0.le
    calc (dK : ℚ) * rQ * rF = rQ * (dK * rF) := by ring
      _ ≤ rQ * (dF * rK) := this
      _ = dQ * rK * rF := by rw [show (dQ : ℚ) * rK * rF = rK * (dQ * rF) by ring, h2]; ring
  exact le_of_mul_le_mul_right h3 hrF0

/-- **`SemistableDevissage` holds** on an abelian surface (`L` ample): a semistable `F` that
is not stable has a destabilising `G` of equal slope; its saturation `G'` has the same rank,
`c₁(G')·H ≥ c₁(G)·H`, so the same slope, and `G'`, `F/G'` are semistable. -/
theorem semistableDevissage (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]
    [IsIntegral X.left] (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L) :
    SemistableDevissage X L := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : Smooth X.hom := smooth_hom X
  intro F hF hns
  obtain ⟨hFc, hFtf, hFr, hFss⟩ := hF
  have hex : ∃ (G : X.left.Modules) (ι : G ⟶ F), IsProperSubsheaf X F G ι ∧
      slope X L F ≤ slope X L G := by
    by_contra hc
    push Not at hc
    exact hns ⟨hFc, hFtf, hFr, fun G ι h => hc G ι h⟩
  obtain ⟨G, ι, ⟨hι, hGc, hG0, hGF⟩, hsl⟩ := hex
  obtain ⟨G', Q', ι', p, w, u, hS, -, hG'c, hQ'c, hQ'tf, hrk, hdeg, hrkF⟩ :=
    saturation L hdim hamp ι hFc hGc
  have hι' : Mono ι' := hS.mono_f
  have hp : Epi p := hS.epi_g
  have hrkS := rankAdditive X _ hS hG'c hFc hQ'c
  have hdegS := degH_add_of_shortExact (S := ShortComplex.mk ι' p w) L hS hG'c hFc hQ'c hrkS
  change rk X F = rk X G' + rk X Q' at hrkS
  change degH X L F = degH X L G' + degH X L Q' at hdegS
  have hGG' : slope X L G ≤ slope X L G' := by
    unfold slope
    rw [hrk]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hdeg) (by positivity)
  have hG'F : slope X L G' ≤ slope X L F :=
    hFss G' ι' ⟨hι', hG'c, by omega, by omega⟩
  have hslG' : slope X L G' = slope X L F := le_antisymm hG'F (hsl.trans hGG')
  have hG'tf : IsTorsionFree G' :=
    Stacks.AlgebraicGeometry.ReflexiveModules.isTorsionFree_of_injective_app
      ι' (fun U => Scheme.Modules.injective_app_of_mono _ U) hFtf
  refine ⟨G', Q', ι', p, w, hS, ⟨hG'c, hG'tf, by omega, fun K j hK => ?_⟩,
    ⟨hQ'c, hQ'tf, by omega, fun K j hK => ?_⟩, hslG'⟩
  · obtain ⟨hj, hKc, hK0, hKG⟩ := hK
    rw [hslG']
    exact hFss K (j ≫ ι') ⟨mono_comp j ι', hKc, hK0, by omega⟩
  · obtain ⟨hj, hKc, hK0, hKQ⟩ := hK
    obtain ⟨hCc, hrkC, hdegC⟩ := rk_deg_of_mono L j hKc hQ'c
    have : Epi (p ≫ cokernel.π j) := epi_comp p _
    obtain ⟨hPc, hrkP, hdegP⟩ := rk_deg_of_epi L (p ≫ cokernel.π j) hFc hCc
    have hP := hFss (kernel (p ≫ cokernel.π j)) (kernel.ι _)
        ⟨inferInstance, hPc, by omega, by omega⟩
    unfold slope at hP hslG' ⊢
    exact quotient_slope_arith hdegS hrkS hdegP hrkP hdegC hrkC (by omega) (by omega) hslG' hP hK0

/-- Pure algebra: λ/r is additive on an extension of equal slopes (copied from the triage). -/
theorem lam_nonneg_of_split {χL r1 r2 d1 d2 c1 c2 : ℚ} (hχ : 0 < χL) (h1 : 0 < r1)
    (h2 : 0 < r2) (hs : d1 / r1 = (d1 + d2) / (r1 + r2))
    (l1 : 0 ≤ d1 ^ 2 / (4 * χL) - r1 * c1) (l2 : 0 ≤ d2 ^ 2 / (4 * χL) - r2 * c2) :
    0 ≤ (d1 + d2) ^ 2 / (4 * χL) - (r1 + r2) * (c1 + c2) := by
  have h12 : 0 < r1 + r2 := add_pos h1 h2
  have hd2 : d2 = d1 * r2 / r1 := by
    rw [div_eq_div_iff h1.ne' h12.ne'] at hs
    field_simp
    linarith
  subst hd2
  have key : (d1 + d1 * r2 / r1) ^ 2 / (4 * χL) - (r1 + r2) * (c1 + c2) =
      (r1 + r2) * ((d1 ^ 2 / (4 * χL) - r1 * c1) / r1 +
        ((d1 * r2 / r1) ^ 2 / (4 * χL) - r2 * c2) / r2) := by
    field_simp
    ring
  rw [key]
  exact mul_nonneg h12.le (add_nonneg (div_nonneg l1 h1.le) (div_nonneg l2 h2.le))

/-- `BogomolovSemistable` from `Bogomolov` and the dévissage, by induction on the rank
(the triage's `bogomolovSemistable_of`). -/
theorem bogomolovSemistable_of {X : Over (Spec (.of ℂ))} [IsIntegral X.left]
    {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]
    [IsProper X.hom] [IsLocallyNoetherian X.left]
    (hχ : 0 < chi X L) (hB : Bogomolov X L) (hD : SemistableDevissage X L) :
    BogomolovSemistable X L := by
  intro F hF
  obtain ⟨r, hr⟩ : ∃ r, rk X F = r := ⟨_, rfl⟩
  induction r using Nat.strong_induction_on generalizing F with
  | _ r ih =>
    by_cases hs : IsMuStable X L F
    · exact hB F hs
    obtain ⟨G, Q, f, g, w, hS, hG, hQ, hsl⟩ := hD F hF hs
    let S : ShortComplex X.left.Modules := ShortComplex.mk f g w
    have hrk := rankAdditive X S hS hG.1 hF.1 hQ.1
    change rk X F = rk X G + rk X Q at hrk
    have hdeg := degH_add_of_shortExact (S := S) L hS hG.1 hF.1 hQ.1 hrk
    change degH X L F = degH X L G + degH X L Q at hdeg
    have hchi := chi_add_of_shortExact (S := S) hS hG.1 hF.1 hQ.1
    change chi X F = chi X G + chi X Q at hchi
    have hG0 := hG.2.2.1
    have hQ0 := hQ.2.2.1
    have lG := ih (rk X G) (by omega) G hG rfl
    have lQ := ih (rk X Q) (by omega) Q hQ rfl
    unfold lam at lG lQ ⊢
    unfold slope at hsl
    rw [hdeg, hrk] at hsl
    rw [hdeg, hchi, hrk]
    push_cast at hsl ⊢
    have hχ' : (0 : ℚ) < chi X L := by exact_mod_cast hχ
    exact lam_nonneg_of_split hχ' (by exact_mod_cast hG0) (by exact_mod_cast hQ0) hsl lG lQ

/-- **`BogomolovSemistable` from `Bogomolov` alone** on an abelian surface with `L` ample,
`χ(L) > 0`. -/
theorem bogomolovSemistable_of_bogomolov (X : Over (Spec (.of ℂ))) [GrpObj X]
    [IsAbelianVariety ℂ X] [IsIntegral X.left] (hdim : topologicalKrullDim X.left = 2)
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
    (hamp : Scheme.Modules.IsAmple X.left L) (hχ : 0 < chi X L) (hB : Bogomolov X L) :
    BogomolovSemistable X L := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  exact bogomolovSemistable_of hχ hB (semistableDevissage X hdim L hamp)

end Dev

section Cod

open Stacks.AlgebraicGeometry.ReflexiveModules

/-- Copied from `StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.ClosedSubsetCodimensionBound`
(not built): a closed subset whose points have local rings of dimension `≥ q` has dimension
`≤ d - q`. -/
theorem topologicalKrullDim_le_sub_of_le_ringKrullDim_stalk' {X : Scheme.{0}} {d : ℕ}
    (hd : topologicalKrullDim X = d) {Z : Set X} (hZ : IsClosed Z) {q : ℕ}
    (hq : ∀ z ∈ Z, (q : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk z)) :
    topologicalKrullDim Z ≤ ((d - q : ℕ) : WithBot ℕ∞) := by
  rw [topologicalKrullDim, Order.krullDim_eq_iSup_height]
  refine iSup_le fun C => ?_
  let g : TopologicalSpace.IrreducibleCloseds Z → TopologicalSpace.IrreducibleCloseds X :=
    fun A =>
    ⟨Subtype.val '' (A : Set Z), A.isIrreducible.image _ continuous_subtype_val.continuousOn,
      hZ.isClosedMap_subtype_val _ A.isClosed⟩
  have hg : StrictMono g := by
    intro A B hAB
    rw [← SetLike.coe_ssubset_coe] at hAB ⊢
    exact Subtype.val_injective.image_strictMono hAB
  let η : X := irreducibleSetEquivPoints (g C)
  have : Nonempty X := ⟨η⟩
  have hηZ : η ∈ Z := by
    obtain ⟨z, -, hz⟩ : η ∈ (g C : Set X) :=
      ((g C).isIrreducible.isGenericPoint_genericPoint (g C).isClosed).mem
    exact hz ▸ z.2
  have hc : (q : ℕ∞) ≤ coheight η :=
    WithBot.coe_le_coe.1 (by rw [← ringKrullDim_stalk_eq_coheight]; exact hq η hηZ)
  have hsum : ((height η + coheight η : ℕ∞) : WithBot ℕ∞) ≤ d := by
    rw [← hd, topologicalKrullDim, Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints,
      Order.krullDim_eq_iSup_height_add_coheight_of_nonempty]
    exact WithBot.coe_le_coe.2 (le_iSup (fun a : X => height a + coheight a) η)
  have hsum' : height η + coheight η ≤ d := WithBot.coe_le_coe.1 hsum
  have hfin : height η ≠ ⊤ := fun h => by simp [h] at hsum'
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hfin
  have hle : (m : ℕ∞) + q ≤ d := by
    rw [hm]
    exact (add_le_add le_rfl hc).trans hsum'
  have hle' : m + q ≤ d := mod_cast hle
  refine WithBot.coe_le_coe.2 ?_
  calc height C ≤ height (g C) := height_le_height_apply_of_strictMono g hg C
    _ = m := (height_orderIso irreducibleSetEquivPoints (g C)).symm.trans hm.symm
    _ ≤ (d - q : ℕ) := mod_cast (by omega : m ≤ d - q)

/-- A regular local domain of dimension `≤ 1` is a PID. -/
theorem isPrincipalIdealRing_of_regular (R : Type) [CommRing R] [IsDomain R]
    [IsRegularLocalRing R] (h : ringKrullDim R ≤ 1) : IsPrincipalIdealRing R := by
  have h1 := (IsRegularLocalRing.iff_finrank_cotangentSpace R).1 inferInstance
  have h2 : Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.CotangentSpace R) ≤ 1 := by
    have : ((Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.CotangentSpace R) : ℕ) :
        WithBot ℕ∞) ≤ 1 := h1 ▸ h
    exact_mod_cast this
  exact ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain R).out 1 6).2 h2

variable {X : Over (Spec (.of ℂ))} [IsIntegral X.left]

/-- **At a point of codimension `≤ 1` the stalk of a torsion-free coherent sheaf is reflexive.** -/
theorem isReflexive_stalk_of_le_one [Smooth X.hom] (F : X.left.Modules) [F.IsCoherent]
    (htf : IsTorsionFree F) (z : X.left)
    (hz : ringKrullDim (X.left.presheaf.stalk z) ≤ 1) :
    Module.IsReflexive (X.left.presheaf.stalk z) (F.presheaf.stalk z) := by
  have : F.IsQuasicoherent := isQuasicoherent_of_isCoherent F
  have : F.IsFiniteType := SheafOfModules.IsCoherent.isFiniteType (M := F)
  have hreg : IsRegularLocalRing (X.left.presheaf.stalk z) := by
    have h := ((isRegular_tfae X.left).out 1 2 rfl rfl).mp (isRegular_of_smooth_over_field X.hom)
    exact h.2 z
  have : IsPrincipalIdealRing (X.left.presheaf.stalk z) :=
    isPrincipalIdealRing_of_regular _ hz
  have : Module.Finite (X.left.presheaf.stalk z) (F.presheaf.stalk z) :=
    Stacks.StalkFiniteType.finite_stalk F z
  have : Module.IsTorsionFree (X.left.presheaf.stalk z) (F.presheaf.stalk z) :=
    (AlgebraicGeometry.isTorsionFree_iff_forall_stalk F).1 htf z
  infer_instance

theorem le_one_of_not_two_le (r : WithBot ℕ∞) (hr : ¬ (2 : WithBot ℕ∞) ≤ r) : r ≤ 1 := by
  induction r using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe n =>
    induction n using ENat.recTopCoe with
    | top => exact absurd (WithBot.coe_le_coe.2 le_top) hr
    | coe m =>
      have : ¬ 2 ≤ m := fun h => hr (by
        have h' : ((2 : ℕ∞) : WithBot ℕ∞) ≤ ((m : ℕ∞) : WithBot ℕ∞) :=
          WithBot.coe_le_coe.2 (by exact_mod_cast h)
        exact h')
      exact_mod_cast (by omega : m ≤ 1)

/-- **`F^∨∨/F` is supported in dimension `≤ 0`** for a torsion-free coherent `F` on a smooth
surface. -/
theorem supp_cokernel_toDoubleDual_le_zero [Smooth X.hom] (hdim : topologicalKrullDim X.left = 2)
    (F : X.left.Modules) (hF : F.IsCoherent) (htf : IsTorsionFree F) :
    topologicalKrullDim (SheafOfModules.supp (cokernel (toDoubleDual F))) ≤ 0 := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have := hF
  have : F.IsFinitePresentation :=
    Stacks.AlgebraicGeometry.CoherentTFAE.isFinitePresentation_of_isCoherent' F
  have hFv : (dualSheaf F).IsCoherent :=
    @Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFiniteLocallyFree X.left _ _
      (isFiniteLocallyFree_dualSheaf X hdim F hF)
  have : (dualSheaf F).IsFinitePresentation :=
    @Stacks.AlgebraicGeometry.CoherentTFAE.isFinitePresentation_of_isCoherent' _ _ hFv
  have hFvv : (dualSheaf (dualSheaf F)).IsCoherent :=
    @Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFiniteLocallyFree X.left _ _
      (isFiniteLocallyFree_dualSheaf X hdim _ hFv)
  have hTc : (cokernel (toDoubleDual F)).IsCoherent :=
    @SheafOfModules.cokernel_isCoherent _ _ _ _ _ hF hFvv _
  have hcl := Stacks.AlgebraicGeometry.DevissageNoetherian.isClosed_supp_of_isCoherent _ hTc
  have h := topologicalKrullDim_le_sub_of_le_ringKrullDim_stalk' (d := 2) (q := 2)
    (by rw [hdim]; rfl) hcl ?_
  · exact h.trans (by simp)
  intro z hz
  by_contra hlt
  have hle := le_one_of_not_two_le _ hlt
  have hrefl := isReflexive_stalk_of_le_one F htf z hle
  have hb := Stacks.AlgebraicGeometry.ReflexiveEquivalence.bijective_stalkMapOfHom_toDoubleDual
    F z hrefl
  exact notMem_supp_cokernel_of_surjective_mapFun (toDoubleDual F) z hb.2 hz

end Cod

section Ref

open Stacks.AlgebraicGeometry.ReflexiveModules

section

variable (X : Over (Spec (.of ℂ))) [IsIntegral X.left] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- **The open input**: for a torsion-free coherent `F` on the surface, `F^∨∨/F` is supported
in dimension `≤ 0` (`F` is free at the codimension-one points, whose local rings are DVRs). -/
def DoubleDualCodimTwo : Prop :=
  ∀ F : X.left.Modules, F.IsCoherent → IsTorsionFree F →
    topologicalKrullDim (SheafOfModules.supp (cokernel (toDoubleDual F))) ≤ 0

/-- **Reduction to vector bundles**: for `F` μ_H-stable, the double dual `F^∨∨` is locally free
and μ_H-stable, has the rank and the degree of `F`, and `λ(F^∨∨) ≤ λ(F)`. -/
def StableReflexiveReduction : Prop :=
  ∀ F : X.left.Modules, IsMuStable X L F →
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} (dualSheaf (dualSheaf F)) ∧
      IsMuStable X L (dualSheaf (dualSheaf F)) ∧
      rk X (dualSheaf (dualSheaf F)) = rk X F ∧
      degH X L (dualSheaf (dualSheaf F)) = degH X L F ∧
      lam X L (dualSheaf (dualSheaf F)) ≤ lam X L F

end

variable {X : Over (Spec (.of ℂ))} [IsIntegral X.left] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]

omit [IsIntegral X.left] in
/-- `χ ≥ 0` for a coherent sheaf supported in dimension `≤ 0` (Stacks 0AYT (3), (4)). -/
theorem chi_nonneg_of_supp [IsProper X.hom] {T : X.left.Modules} (hT : T.IsCoherent)
    (hd : topologicalKrullDim (SheafOfModules.supp T) ≤ 0) : 0 ≤ chi X T := by
  have := hT
  have h := finsum_alternating_finrank_cohomologyOverField_eq_finrank_zero ℂ X.hom T
    (fun i hi => isZero_cohomologyOverField_of_topologicalKrullDim_supp_le_zero ℂ X.hom T hd i hi)
  unfold chi hi
  rw [h]
  positivity

omit [IsIntegral X.left] in
theorem supp_subset_of_mono {A B : X.left.Modules} (m : A ⟶ B) [hm : Mono m] :
    SheafOfModules.supp A ⊆ SheafOfModules.supp B := by
  rintro x ⟨a, ha⟩
  exact ⟨stalkLinearMap A B m x a, fun h =>
    ha (Scheme.Modules.injective_stalkLinearMap_of_mono m hm x (h.trans (map_zero _).symm))⟩

theorem slope_lt_of_eq {dG dG' dC dF dF' : ℤ} {rG rG' rF rF' : ℕ} (h1 : dG = dG' + dC)
    (h2 : rG = rG') (h3 : dC = 0) (h4 : dF' = dF) (h5 : rF' = rF)
    (h : (dG' : ℚ) / rG' < (dF : ℚ) / rF) : (dG : ℚ) / rG < (dF' : ℚ) / rF' := by
  subst h2 h3 h4 h5; simp only [add_zero] at h1; subst h1; exact h

/-- **`StableReflexiveReduction` from `DoubleDualCodimTwo`** on a smooth proper surface. -/
theorem stableReflexiveReduction_of [IsProper X.hom] [Smooth X.hom]
    (hdim : topologicalKrullDim X.left = 2)
    (hC2 : DoubleDualCodimTwo X) : StableReflexiveReduction X L := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  intro F hF
  obtain ⟨hFc, hFtf, hFr, hFst⟩ := hF
  have := hFc
  have hFv := isCoherent_dualSheaf hdim F hFc
  have hFvv := isCoherent_dualSheaf hdim _ hFv
  let η := toDoubleDual F
  have hη : Mono η := mono_toDoubleDual_of_isTorsionFree F hFtf
  obtain ⟨hTc, hrkT, hdegT⟩ := Bogo.rk_deg_of_mono L η hFc hFvv
  have hrk : rk X (dualSheaf (dualSheaf F)) = rk X F := by
    rw [rk_dualSheaf_of_isCoherent _ hFv, rk_dualSheaf_of_isCoherent _ hFc]
  have hT0 : rk X (cokernel η) = 0 := by omega
  have hTd := hC2 F hFc hFtf
  have hdT : degH X L (cokernel η) = 0 := degH_eq_zero_of_supp L hTc hT0 hTd
  have hχT := chi_nonneg_of_supp hTc hTd
  -- χ additivity
  let S : ShortComplex X.left.Modules := ShortComplex.mk η (cokernel.π η) (cokernel.condition η)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel η }
  have hchi := chi_add_of_shortExact (S := S) hS hFc hFvv hTc
  change chi X (dualSheaf (dualSheaf F)) = chi X F + chi X (cokernel η) at hchi
  have hdeg : degH X L (dualSheaf (dualSheaf F)) = degH X L F := by omega
  refine ⟨isFiniteLocallyFree_dualSheaf X hdim _ hFv,
    ⟨hFvv, isTorsionFree_of_injective_toDual (𝟙 _)
        (fun U => Scheme.Modules.injective_app_of_mono (𝟙 _) U), by omega,
      fun G j hG => ?_⟩, hrk, hdeg, ?_⟩
  · -- stability of `F^∨∨`
    obtain ⟨hj, hGc, hG0, hGF⟩ := hG
    let c := cokernel.π η
    let ψ : G ⟶ cokernel η := j ≫ c
    have hKc : (kernel ψ).IsCoherent := @SheafOfModules.kernel_isCoherent _ _ _ _ _ hGc hTc ψ
    have hCc : (Abelian.coimage ψ).IsCoherent :=
      @SheafOfModules.cokernel_isCoherent _ _ _ _ _ hKc hGc (kernel.ι ψ)
    let S1 : ShortComplex X.left.Modules :=
      ShortComplex.mk (kernel.ι ψ) (Abelian.coimage.π ψ) (cokernel.condition _)
    have hS1 : S1.ShortExact := { exact := ShortComplex.exact_cokernel (kernel.ι ψ) }
    have hrk1 := rankAdditive X S1 hS1 hKc hGc hCc
    have hdeg1 := degH_add_of_shortExact (S := S1) L hS1 hKc hGc hCc hrk1
    change rk X G = rk X (kernel ψ) + rk X (Abelian.coimage ψ) at hrk1
    change degH X L G = degH X L (kernel ψ) + degH X L (Abelian.coimage ψ) at hdeg1
    let m : Abelian.coimage ψ ⟶ cokernel η := Abelian.factorThruCoimage ψ
    have hm : Mono m := inferInstance
    obtain ⟨-, hrk2, -⟩ := Bogo.rk_deg_of_mono L m hCc hTc
    have hC0 : rk X (Abelian.coimage ψ) = 0 := by omega
    have hCd : topologicalKrullDim (SheafOfModules.supp (Abelian.coimage ψ)) ≤ 0 :=
      (topologicalKrullDim_mono_subset (supp_subset_of_mono m)).trans hTd
    have hdC := degH_eq_zero_of_supp L hCc hC0 hCd
    -- `ker ψ ⊆ F`
    have hw : (kernel.ι ψ ≫ j) ≫ c = 0 := by
      rw [Category.assoc]; exact kernel.condition ψ
    let k : kernel ψ ⟶ F := hS.exact.lift (kernel.ι ψ ≫ j) hw
    have hk : k ≫ η = kernel.ι ψ ≫ j := hS.exact.lift_f _ hw
    have hkm : Mono k := by
      have : Mono (k ≫ η) := by rw [hk]; exact mono_comp _ _
      exact mono_of_mono k η
    have hlt := hFst (kernel ψ) k ⟨hkm, hKc, by omega, by omega⟩
    unfold slope at hlt ⊢
    exact slope_lt_of_eq hdeg1 (by omega) hdC hdeg hrk hlt
  · -- `λ(F^∨∨) ≤ λ(F)`
    unfold lam
    rw [hdeg, hrk, hchi]
    push_cast
    have : (0 : ℚ) ≤ (rk X F : ℚ) * (chi X (cokernel η) : ℚ) := by
      have : (0 : ℚ) ≤ (chi X (cokernel η) : ℚ) := by exact_mod_cast hχT
      positivity
    linarith

end Ref

/-- **`DoubleDualCodimTwo` holds** on a smooth surface. -/
theorem doubleDualCodimTwo {X : Over (Spec (.of ℂ))} [IsIntegral X.left] [Smooth X.hom]
    (hdim : topologicalKrullDim X.left = 2) : DoubleDualCodimTwo X :=
  fun F hF htf => supp_cokernel_toDoubleDual_le_zero hdim F hF htf

/-- **`StableReflexiveReduction` holds** on a smooth proper surface. -/
theorem stableReflexiveReduction {X : Over (Spec (.of ℂ))} [IsIntegral X.left] [IsProper X.hom]
    [Smooth X.hom] (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
    (hdim : topologicalKrullDim X.left = 2) : StableReflexiveReduction X L :=
  stableReflexiveReduction_of L hdim (doubleDualCodimTwo hdim)

section EndRoute

variable (X : Over (Spec (.of ℂ))) [IsIntegral X.left] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- `End F = F^∨ ⊗ F` . -/
noncomputable abbrev endSheaf (F : X.left.Modules) : X.left.Modules :=
  tens X.left (Stacks.Duality.dualModule F) F

/-- `χ(End F) = 2rχ(F) - c₁(F)²` for μ_H-stable vector bundles
(Riemann–Roch with `ch₂`, `NS = ℤH`). -/
def ChiEndFormula : Prop :=
  ∀ F : X.left.Modules, AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} F →
    IsMuStable X L F →
    (chi X (endSheaf X F) : ℚ) =
      2 * (rk X F : ℚ) * (chi X F : ℚ) - (degH X L F : ℚ) ^ 2 / (2 * (chi X L : ℚ))

/-- `h⁰(End F) = h²(End F) = 1`, `h¹(End F) ≥ 2` (proved: `EndCoh.endCohomology`). -/
def EndCohomology : Prop :=
  ∀ F : X.left.Modules, AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} F →
    IsMuStable X L F →
    hi X (endSheaf X F) 0 = 1 ∧ hi X (endSheaf X F) 2 = 1 ∧ 2 ≤ hi X (endSheaf X F) 1 ∧
      chi X (endSheaf X F) =
        (hi X (endSheaf X F) 0 : ℤ) - hi X (endSheaf X F) 1 + hi X (endSheaf X F) 2

variable {X L}

/-- `Bogomolov` from `χ(End F)` and the cohomology of `End F`: `λ = (h¹(End F) - 2)/2`. -/
theorem bogomolov_of_end (hχ : 0 < chi X L) (hR : StableReflexiveReduction X L)
    (hC : ChiEndFormula X L) (hE : EndCohomology X L) : Bogomolov X L := by
  intro F hF
  obtain ⟨hlf, hst, -, -, hle⟩ := hR F hF
  set F' := dualSheaf (dualSheaf F)
  refine le_trans ?_ hle
  have h1 := hC F' hlf hst
  obtain ⟨h0, h2, hh1, hchi⟩ := hE F' hlf hst
  rw [hchi, h0, h2] at h1
  have hχ' : (0 : ℚ) < chi X L := by exact_mod_cast hχ
  have hh1' : (2 : ℚ) ≤ (hi X (endSheaf X F') 1 : ℚ) := by exact_mod_cast hh1
  unfold lam
  have e : (degH X L F' : ℚ) ^ 2 / (4 * (chi X L : ℚ)) =
      (degH X L F' : ℚ) ^ 2 / (2 * (chi X L : ℚ)) / 2 := by
    field_simp; ring
  rw [e]
  push_cast at h1
  linarith

/-- **`BogomolovSemistable` from `ChiEndFormula` and `EndCohomology` alone** on an abelian
surface with `L` ample and `χ(L) > 0`. -/
theorem bogomolovSemistable_of_end (X : Over (Spec (.of ℂ))) [GrpObj X]
    [IsAbelianVariety ℂ X] [IsIntegral X.left] (hdim : topologicalKrullDim X.left = 2)
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
    (hamp : Scheme.Modules.IsAmple X.left L) (hχ : 0 < chi X L)
    (hC : ChiEndFormula X L) (hE : EndCohomology X L) : BogomolovSemistable X L := by
  have : Smooth X.hom := smooth_hom X
  exact bogomolovSemistable_of_bogomolov X hdim L hamp hχ
    (bogomolov_of_end hχ (stableReflexiveReduction L hdim) hC hE)

end EndRoute

end Bogo
end AbelianPetri


/-!
# `EndCohomology` on the abelian surface

For `F` finite locally free and μ_H-stable on an abelian surface with `L` ample, `End F = F^∨ ⊗ F`:
* `h⁰(End F) = 1`: `H⁰(B ⊗ F^∨) ≃ₗ Hom(F, B)` (`h0TwistEquiv`, the twist adjunction of
  `Stacks.Duality.LocallyFreeTwist`), and `Hom(F, F) = ℂ` (`stableIsSimple_of`, `monoEndIsIso`,
  `finrank_hom_eq_one`);
* `h²(End F) = h⁰((End F)^∨) = dim Hom(F, F^∨∨) = 1` (Serre duality `finrank_dual_eq`,
  `dualTensorIso`, `F ≅ F^∨∨`);
* `hⁱ = 0` for `i ≥ 3`, so `χ = h⁰ - h¹ + h²`;
* `h¹(End F) ≥ h¹(𝒪) = 2`: `𝒪` is a retract of `F^∨ ⊗ F` (`traceSplitting`). The composite
  `𝒪 → F ⊗ F^∨ → F^∨ ⊗ F → 𝒪` (Stacks' canonical coevaluation, the swap, the evaluation) is
  computed on a finite dual basis `(eᵢ, λᵢ)` over a member `U` of the cover as `∑ λᵢ(eᵢ)`
  (`sum_dualEval_eq_zero`); if it vanished, `(λᵢ(eⱼ))` would be an idempotent matrix of trace `0`
  over the domain `Γ(U, 𝒪)` of characteristic `0`, hence `0`, so `F|_U = 0` and `rk F = 0`
  (`rk_eq_zero_of_traceMap`). A nonzero endomorphism of `𝒪` is a nonzero scalar (`h⁰(𝒪) = 1`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace AbelianPetri
namespace EndCoh

open Stacks.AlgebraicGeometry.ReflexiveModules

section Generic

variable {Y : Scheme.{0}} (p : Y ⟶ Spec (.of ℂ))

/-- **`H⁰(Y, B ⊗ F^∨) ≃ₗ[ℂ] Hom(F, B)`** for `F` finite locally free. -/
noncomputable def h0TwistEquiv (F : Y.Modules)
    (hF : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} F) (B : Y.Modules) :
    letI := Scheme.Modules.linearOverBase p
    cohomologyOverField ℂ p (tens Y B (dualSheaf F)) 0 ≃ₗ[ℂ] (F ⟶ B) := by
  letI := Scheme.Modules.linearOverBase p
  letI : Linear ℂ (Stacks.Duality.LocallyFreeTwist.Mod Y) := Scheme.Modules.linearOverBase p
  haveI hG : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0}
      (show Stacks.Duality.LocallyFreeTwist.Mod Y from F) := hF
  let adj := @Stacks.Duality.LocallyFreeTwist.twistAdjunction Y F hG
  haveI hadd : (Stacks.Duality.LocallyFreeTwist.twist Y
      (Stacks.Duality.LocallyFreeTwist.dual F)).Additive :=
    have := adj.isRightAdjoint
    Functor.additive_of_preserves_binary_products _
  letI hlin : (Stacks.Duality.LocallyFreeTwist.twist Y
      (Stacks.Duality.LocallyFreeTwist.dual F)).Linear ℂ :=
    Stacks.Duality.LocallyFreeTwist.twist_linear p _
  let T : Y.Modules := (Stacks.Duality.LocallyFreeTwist.twist Y (dualSheaf F)).obj B
  let TG : Y.Modules := (Stacks.Duality.LocallyFreeTwist.twist Y F).obj (Stacks.Ample.unitModule Y)
  let e1 : cohomologyOverField ℂ p T 0 ≃ₗ[ℂ] (Stacks.Ample.unitModule Y ⟶ T) :=
    (unitHomLinearEquivCohomologyOverFieldZero p T).symm
  let e2 : (Stacks.Ample.unitModule Y ⟶ T) ≃ₗ[ℂ] (TG ⟶ B) :=
    (@adjHomLinearEquiv ℂ _ Y.Modules Y.Modules _ _ _ _ (Scheme.Modules.linearOverBase p)
      (Scheme.Modules.linearOverBase p) _ _ adj hadd hlin (Stacks.Ample.unitModule Y) B).symm
  let e3 : (TG ⟶ B) ≃ₗ[ℂ] (F ⟶ B) :=
    Linear.homCongr ℂ (twistUnitIso' F : TG ≅ F) (Iso.refl B)
  exact e1.trans (e2.trans e3)

end Generic


section Trace

variable {Y : Scheme.{0}} (E : Y.Modules)
  (hE : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} E)

noncomputable def cover : Stacks.SheafOfModules.LocalFiniteFreeSummandCover Y.presheaf
    Y.ringCatSheaf.property E :=
  Stacks.SheafOfModules.localFiniteFreeSummandCover _ _ E
    (Stacks.Algebraization.isLocallyDirectSummandOfFiniteFree_of_isFiniteLocallyFree E hE)

noncomputable def coev : structureModule Y ⟶ tens Y E (Stacks.Duality.dualModule E) :=
  letI := (cover E hE).fintypeI
  letI := (cover E hE).decEqI
  Stacks.SheafOfModules.coevaluation Y.presheaf Y.ringCatSheaf.property E (cover E hE).coversTop
    (fun k => Stacks.SheafOfModules.FiniteDualBasis.ofRetract Y.presheaf
        Y.ringCatSheaf.property ((cover E hE).retract k))

noncomputable def ev : tens Y (Stacks.Duality.dualModule E) E ⟶ structureModule Y :=
  Stacks.SheafOfModules.evaluation Y.presheaf Y.ringCatSheaf.property E

noncomputable def swap : tens Y E (Stacks.Duality.dualModule E)
    ⟶ tens Y (Stacks.Duality.dualModule E) E :=
  (Stacks.SheafOfModules.TensorPresentations.tensorSheafSwap Y.toRingedSpace E _).hom


set_option linter.unusedDecidableInType false in
omit hE in
theorem matrix_eq_zero_of_idem_trace {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {I : Type*} [Fintype I] [DecidableEq I] (P : Matrix I I R) (h : P * P = P)
    (ht : P.trace = 0) : P = 0 := by
  let K := FractionRing R
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have : CharZero K := charZero_of_injective_algebraMap hinj
  let P' : Matrix I I K := P.map (algebraMap R K)
  have h' : P' * P' = P' := by
    simp only [P']
    rw [← Matrix.map_mul, h]
  have ht' : P'.trace = 0 := by
    simp only [P', Matrix.trace, Matrix.diag, Matrix.map_apply]
    rw [← map_sum]
    have : ∑ i, P i i = 0 := ht
    rw [this, map_zero]
  let e := Matrix.toLin' P'
  have he : IsIdempotentElem e := by
    unfold IsIdempotentElem
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, h']
  have htr : LinearMap.trace K _ e = 0 := by
    rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K I), LinearMap.toMatrix_eq_toMatrix',
      LinearMap.toMatrix'_toLin']
    exact ht'
  have he0 : e = 0 := (LinearMap.IsIdempotentElem.trace_eq_zero_iff he).1 htr
  have hP' : P' = 0 := Matrix.toLin'.injective (he0.trans (map_zero _).symm)
  ext i j
  have := congrFun (congrFun hP' i) j
  simp only [P', Matrix.map_apply, Matrix.zero_apply] at this
  exact hinj (this.trans (map_zero _).symm)

/-- `𝒪 → E ⊗ E^∨ → E^∨ ⊗ E → 𝒪`. -/
noncomputable def traceMap : structureModule Y ⟶ structureModule Y :=
  coev E hE ≫ swap E ≫ ev E

local instance commRingSecs (U : Y.Opensᵒᵖ) :
    CommRing ((Stacks.SheafOfModules.TensorSheafification.structureSheaf Y.presheaf
      Y.ringCatSheaf.property).obj.obj U) :=
  (Y.presheaf.obj U).commRing

/-- The trace map on a local pure tensor. -/
theorem summand (U : Y.Opens) (a : E.val.obj (op U))
    (l : (Stacks.Duality.dualModule E).val.obj (op U)) :
    (ConcreteCategory.hom ((ev E).val.app (op U)))
        ((ConcreteCategory.hom ((swap E).val.app (op U)))
          (Stacks.SheafOfModules.tensorPt Y.presheaf Y.ringCatSheaf.property E
            (Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatSheaf.property E) (op U) a l)) =
      Stacks.SheafOfModules.evalSection Y.presheaf E.val
        (SheafOfModules.unit (Stacks.SheafOfModules.TensorSheafification.structureSheaf Y.presheaf
          Y.ringCatSheaf.property)).val (op U) l a := by
  have hs := Stacks.SheafOfModules.TensorPresentations.tensorSheafSwap_app_toTensorSheafSection
    Y.toRingedSpace E (Stacks.Duality.dualModule E) U a l
  have ht : Stacks.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection Y.toRingedSpace
      (Stacks.Duality.dualModule E) E (op U) (l ⊗ₜ a) =
      Stacks.SheafOfModules.tensorPt Y.presheaf Y.ringCatSheaf.property
        (Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatSheaf.property E) E (op U) l a := rfl
  refine (congrArg (ConcreteCategory.hom ((ev E).val.app _)) (hs.trans ht)).trans ?_
  exact Stacks.SheafOfModules.evaluation_tensorPt Y.presheaf Y.ringCatSheaf.property E (op U) l a

/-- If the trace map vanishes, `∑ λᵢ(eᵢ) = 0` over every member of the cover. -/
theorem sum_dualEval_eq_zero (h : traceMap E hE = 0) (k : (cover E hE).K) :
    letI := (cover E hE).fintypeI
    letI := (cover E hE).decEqI
    ∑ i, Stacks.SheafOfModules.dualEval
        ((Stacks.SheafOfModules.FiniteDualBasis.ofRetract Y.presheaf
            Y.ringCatSheaf.property ((cover E hE).retract k)).lam i)
        ((Stacks.SheafOfModules.FiniteDualBasis.ofRetract Y.presheaf
            Y.ringCatSheaf.property ((cover E hE).retract k)).e i) = 0 := by
  let := (cover E hE).fintypeI
  let := (cover E hE).decEqI
  set b := fun k => Stacks.SheafOfModules.FiniteDualBasis.ofRetract Y.presheaf
      Y.ringCatSheaf.property ((cover E hE).retract k)
  have hc := Stacks.SheafOfModules.coevaluation_app_eq_sum Y.presheaf Y.ringCatSheaf.property E
    (cover E hE).coversTop b ((cover E hE).X k) (b k)
  have h3 := fun r => congrArg (fun z => (ConcreteCategory.hom ((ev E).val.app _))
    ((ConcreteCategory.hom ((swap E).val.app _)) z)) (hc r)
  have h2 : ∀ r : ↑((Stacks.SheafOfModules.TensorSheafification.structureSheaf Y.presheaf
      Y.ringCatSheaf.property).obj.obj (op ((cover E hE).X k))),
      (ConcreteCategory.hom ((ev E).val.app (op ((cover E hE).X k))))
        ((ConcreteCategory.hom ((swap E).val.app (op ((cover E hE).X k))))
          ((ConcreteCategory.hom ((Stacks.SheafOfModules.coevaluation Y.presheaf
            Y.ringCatSheaf.property E (cover E hE).coversTop b).val.app
              (op ((cover E hE).X k)))) r)) = 0 := by
    intro r
    have := congrArg (fun φ : structureModule Y ⟶ structureModule Y =>
      (ConcreteCategory.hom (φ.val.app (op ((cover E hE).X k)))) r) h
    exact this
  have h4 := (h3 1).symm.trans (h2 1)
  simp only [map_sum] at h4
  simp only [summand, one_smul] at h4
  exact h4

local instance moduleSecs (M : Y.Modules) (U : Y.Opensᵒᵖ) :
    Module ((Stacks.SheafOfModules.TensorSheafification.structureSheaf Y.presheaf
      Y.ringCatSheaf.property).obj.obj U) (M.val.obj U) :=
  (M.val.obj U).isModule

set_option linter.unusedDecidableInType false in
omit hE in
/-- **A finite dual basis with `∑ λᵢ(eᵢ) = 0` is zero** when the ring of sections is a domain of
characteristic zero: `(λᵢ(eⱼ))` is an idempotent matrix of trace `0`. -/
theorem e_eq_zero_of_sum {U : Y.Opens} {I : Type} [Fintype I] [DecidableEq I]
    (b : Stacks.SheafOfModules.FiniteDualBasis Y.presheaf Y.ringCatSheaf.property E U I)
    [IsDomain Γ(Y, U)] [CharZero Γ(Y, U)]
    (h : ∑ i, Stacks.SheafOfModules.dualEval (b.lam i) (b.e i) = 0) (j : I) : b.e j = 0 := by
  let cr : CommRing ((Stacks.SheafOfModules.TensorSheafification.structureSheaf Y.presheaf
      Y.ringCatSheaf.property).obj.obj (op U)) := commRingSecs (op U)
  have : IsDomain ((Stacks.SheafOfModules.TensorSheafification.structureSheaf Y.presheaf
      Y.ringCatSheaf.property).obj.obj (op U)) := inferInstanceAs (IsDomain Γ(Y, U))
  have : CharZero ((Stacks.SheafOfModules.TensorSheafification.structureSheaf Y.presheaf
      Y.ringCatSheaf.property).obj.obj (op U)) := inferInstanceAs (CharZero Γ(Y, U))
  let P : Matrix I I ((Stacks.SheafOfModules.TensorSheafification.structureSheaf Y.presheaf
      Y.ringCatSheaf.property).obj.obj (op U)) :=
    fun i j => Stacks.SheafOfModules.dualEval (b.lam i) (b.e j)
  have hlin : ∀ (l : (Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatSheaf.property E).val.obj
      (op U)) (c : I → (Stacks.SheafOfModules.TensorSheafification.structureSheaf Y.presheaf
      Y.ringCatSheaf.property).obj.obj (op U)),
      Stacks.SheafOfModules.dualEval l (∑ m, c m • b.e m) =
        ∑ m, c m * Stacks.SheafOfModules.dualEval l (b.e m) := by
    intro l c
    change ((l.app (op (Over.mk (𝟙 U)))).hom (∑ m, c m • b.e m)) = _
    refine (map_sum (l.app (op (Over.mk (𝟙 U)))).hom (fun m => c m • b.e m) Finset.univ).trans ?_
    refine Finset.sum_congr rfl fun m _ => ?_
    exact Stacks.SheafOfModules.dualApp_smul l (op (Over.mk (𝟙 U))) (c m) (b.e m)
  have hP : P * P = P := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [P]
    conv_rhs => rw [← Stacks.SheafOfModules.FiniteDualBasis.coord_smul Y.presheaf
        Y.ringCatSheaf.property b (b.e j)]
    rw [hlin]
    exact Finset.sum_congr rfl fun m _ => mul_comm _ _
  have hP0 : P = 0 := @matrix_eq_zero_of_idem_trace _ cr inferInstance this _ _ _ P hP h
  rw [← Stacks.SheafOfModules.FiniteDualBasis.coord_smul Y.presheaf
      Y.ringCatSheaf.property b (b.e j)]
  refine Finset.sum_eq_zero fun i _ => ?_
  have : Stacks.SheafOfModules.dualEval (b.lam i) (b.e j) = 0 :=
    congrFun (congrFun hP0 i) j
  rw [this, zero_smul]

set_option linter.unusedDecidableInType false in
omit hE in
/-- Under the same hypotheses every section of `E` over an open inside `U` vanishes. -/
theorem section_eq_zero_of_sum {U : Y.Opens} {I : Type} [Fintype I] [DecidableEq I]
    (b : Stacks.SheafOfModules.FiniteDualBasis Y.presheaf Y.ringCatSheaf.property E U I)
    [IsDomain Γ(Y, U)] [CharZero Γ(Y, U)]
    (h : ∑ i, Stacks.SheafOfModules.dualEval (b.lam i) (b.e i) = 0) {W : Y.Opens} (k : W ⟶ U)
    (x : E.val.obj (op W)) : x = 0 := by
  rw [← Stacks.SheafOfModules.FiniteDualBasis.coord_smul Y.presheaf Y.ringCatSheaf.property
    (b.restrict Y.presheaf Y.ringCatSheaf.property k) x]
  refine Finset.sum_eq_zero fun i _ => ?_
  have : (b.restrict Y.presheaf Y.ringCatSheaf.property k).e i = 0 := by
    change (E.val.map k.op).hom (b.e i) = 0
    rw [e_eq_zero_of_sum E b h i, map_zero]
  rw [this, smul_zero]

/-- `Γ(Y, U)` has characteristic zero for `Y` over `ℂ` and `U` nonempty in `Y` integral. -/
theorem charZero_sections [IsIntegral Y] (p : Y ⟶ Spec (.of ℂ)) (U : Y.Opens) [Nonempty U] :
    CharZero Γ(Y, U) := by
  let f : CommRingCat.of ℂ ⟶ Γ(Y, U) :=
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ p.appTop ≫ Y.presheaf.map (homOfLE le_top).op
  exact charZero_of_injective_ringHom (f := f.hom) f.hom.injective

/-- **If the trace map vanishes, `rk E = 0`.** -/
theorem rk_eq_zero_of_traceMap {X : Over (Spec (.of ℂ))} [IsIntegral X.left] (E : X.left.Modules)
    (hE : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} E)
    (h : traceMap E hE = 0) : rk X E = 0 := by
  let := (cover E hE).fintypeI
  let := (cover E hE).decEqI
  obtain ⟨V, i, ⟨k, ⟨g⟩⟩, hx⟩ := (cover E hE).coversTop ⊤ (genericPoint X.left) trivial
  have hη : genericPoint X.left ∈ (cover E hE).X k := g.le hx
  have : Nonempty ((cover E hE).X k) := ⟨⟨_, hη⟩⟩
  have := charZero_sections X.hom ((cover E hE).X k)
  have hs := sum_dualEval_eq_zero E hE h k
  have hz : ∀ (W : X.left.Opens) (hW : genericPoint X.left ∈ W) (a : E.presheaf.obj (op W)),
      E.presheaf.germ W (genericPoint X.left) hW a = 0 := by
    intro W hW a
    rw [← TopCat.Presheaf.germ_res_apply E.presheaf
        (homOfLE (inf_le_left : W ⊓ (cover E hE).X k ≤ W))
      (genericPoint X.left) ⟨hW, hη⟩ a]
    have := section_eq_zero_of_sum E _ hs (homOfLE (inf_le_right : W ⊓ (cover E hE).X k ≤ _))
      (E.presheaf.map (homOfLE (inf_le_left : W ⊓ (cover E hE).X k ≤ W)).op a)
    rw [this]
    exact map_zero _
  have : Subsingleton (E.presheaf.stalk (genericPoint X.left)) := by
    constructor; intro a b
    obtain ⟨U, hU, x, rfl⟩ := TopCat.Presheaf.exists_germ_eq E.presheaf a
    obtain ⟨W, hW, y, rfl⟩ := TopCat.Presheaf.exists_germ_eq E.presheaf b
    rw [hz _ hU x, hz _ hW y]
  unfold rk Scheme.Modules.rank
  rw [rank_subsingleton']
  simp

end Trace

section Integral

variable {X : Over (Spec (.of ℂ))} [IsIntegral X.left]

theorem isFiniteLocallyFree_tens (A B : X.left.Modules)
    (hA : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} A)
    (hB : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} B) :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} (tens X.left A B) := by
  have hAr : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} A (rk X A) :=
    @Scheme.Modules.isFiniteLocallyFreeOfRank_of_fiberRank_eq _ _ A hA (rk X A)
      (genericPoint X.left) (rk_eq_fiberRank X A).symm
  have hBr : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} B (rk X B) :=
    @Scheme.Modules.isFiniteLocallyFreeOfRank_of_fiberRank_eq _ _ B hB (rk X B)
      (genericPoint X.left) (rk_eq_fiberRank X B).symm
  have : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} (tens X.left A B) (rk X A * rk X B) :=
    SheafOfModules.isFiniteLocallyFreeOfRank_tensorSheaf X.left A B (rk X A) (rk X B)
  exact AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree.{0, 0, 0} _
    (rk X A * rk X B)

/-- `End F = F^∨ ⊗ F`. -/
noncomputable abbrev endSheaf (F : X.left.Modules) : X.left.Modules :=
  tens X.left (Stacks.Duality.dualModule F) F

theorem isFiniteLocallyFree_endSheaf (F : X.left.Modules)
    (hF : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} F) :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} (endSheaf F) :=
  isFiniteLocallyFree_tens _ _
      (Stacks.AlgebraicGeometry.ReflexiveModules.isFiniteLocallyFree_dualSheaf F hF) hF

omit [IsIntegral X.left] in
/-- `h⁰(F^∨ ⊗ B) = dim Hom(F, B)`. -/
theorem hi_zero_tens_eq (F B : X.left.Modules)
    (hF : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} F) :
    letI := Scheme.Modules.linearOverBase X.hom
    hi X (tens X.left (dualSheaf F) B) 0 = Module.finrank ℂ (F ⟶ B) := by
  let := Scheme.Modules.linearOverBase X.hom
  unfold hi
  exact (finrank_cohomologyOverField_eq_of_iso ℂ X.hom
    (Stacks.SheafOfModules.TensorPresentations.tensorSheafSwap X.left.toRingedSpace
      (dualSheaf F) B) 0).trans (h0TwistEquiv X.hom F hF B).finrank_eq

/-- `dim Hom(F, F) = 1` for `F` μ-stable on a surface where injective endomorphisms of coherent
sheaves are isomorphisms. -/
theorem finrank_end_eq_one [IsProper X.hom] [IsLocallyNoetherian X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] (hM : MonoEndIsIso X)
    (F : X.left.Modules)
    (hF : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} F)
    (hst : IsMuStable X L F) :
    letI := Scheme.Modules.linearOverBase X.hom
    Module.finrank ℂ (F ⟶ F) = 1 := by
  let := Scheme.Modules.linearOverBase X.hom
  have hT := isFiniteLocallyFree_tens _ _ hF
      (Stacks.AlgebraicGeometry.ReflexiveModules.isFiniteLocallyFree_dualSheaf F hF)
  have : (tens X.left F (dualSheaf F)).IsCoherent :=
    @Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFiniteLocallyFree X.left _ _ hT
  have := finiteDimensional_cohomologyOverField_of_isProper ℂ X.hom
    (tens X.left F (dualSheaf F)) 0
  have : FiniteDimensional ℂ (F ⟶ F) := (h0TwistEquiv X.hom F hF F).finiteDimensional
  have hcan : (𝟙 F : F ⟶ F) ≠ 0 := by
    intro h
    have := rk_eq_zero_of_isZero ((IsZero.iff_id_eq_zero F).2 h)
    have := hst.2.2.1
    omega
  exact finrank_hom_eq_one (𝟙 F) hcan (fun φ _ => ⟨φ, (Category.comp_id φ).symm⟩)
    (stableIsSimple_of L hM F hst)


omit [IsIntegral X.left] in
/-- `h^n(A) ≤ h^n(B)` when `A` is a retract of a coherent `B` on a proper scheme. -/
theorem hi_le_of_retract [IsProper X.hom] {A B : X.left.Modules} [B.IsCoherent]
    (s : A ⟶ B) (t : B ⟶ A) (hst : s ≫ t = 𝟙 A) (n : ℕ) : hi X A n ≤ hi X B n := by
  have := finiteDimensional_cohomologyOverField_of_isProper ℂ X.hom B n
  have hinj : Function.Injective (cohomologyOverFieldMap ℂ X.hom s n).hom := by
    intro a b hab
    have h := congrArg (cohomologyOverFieldMap ℂ X.hom t n).hom hab
    have e : cohomologyOverFieldMap ℂ X.hom s n ≫ cohomologyOverFieldMap ℂ X.hom t n = 𝟙 _ := by
      rw [← cohomologyOverFieldMap_comp, hst, cohomologyOverFieldMap_id]
    have ea := congrArg (fun φ => φ.hom a) e
    have eb := congrArg (fun φ => φ.hom b) e
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
        LinearMap.id_apply] at ea eb
    rw [← ea, ← eb]
    exact h
  exact LinearMap.finrank_le_finrank_of_injective hinj

section Surface

variable (X) [GrpObj X] [IsAbelianVariety ℂ X] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- As bogo's `Bogo.endSheaf`. -/
noncomputable abbrev endSheaf' (F : X.left.Modules) : X.left.Modules :=
  tens X.left (Stacks.Duality.dualModule F) F

/-- The trace splitting `𝒪 → F^∨ ⊗ F → 𝒪` (`coev / rk` then `ev`), the one input not proved. -/
def TraceSplitting : Prop :=
  ∀ F : X.left.Modules, AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} F →
    0 < rk X F → ∃ (s : structureModule X.left ⟶ endSheaf' X F)
      (t : endSheaf' X F ⟶ structureModule X.left), s ≫ t = 𝟙 _

/-- As bogo's `Bogo.EndCohomology`. -/
def EndCohomology' : Prop :=
  ∀ F : X.left.Modules, AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} F →
    IsMuStable X L F →
    hi X (endSheaf' X F) 0 = 1 ∧ hi X (endSheaf' X F) 2 = 1 ∧ 2 ≤ hi X (endSheaf' X F) 1 ∧
      chi X (endSheaf' X F) =
        (hi X (endSheaf' X F) 0 : ℤ) - hi X (endSheaf' X F) 1 + hi X (endSheaf' X F) 2

variable {X L}

theorem endCohomology_of_traceSplitting (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (hT : TraceSplitting X) : EndCohomology' X L := by
  intro F hF hst
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  let := Scheme.Modules.linearOverBase X.hom
  have hD := Stacks.AlgebraicGeometry.ReflexiveModules.isFiniteLocallyFree_dualSheaf F hF
  have hE : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} (endSheaf' X F) :=
    isFiniteLocallyFree_tens _ _ hD hF
  have h1F := finrank_end_eq_one L (monoEndIsIso hdim L hamp) F hF hst
  have S := finrank_dual_eq X L hamp hdim (endSheaf' X F) hE
  -- `h⁰`
  have h0 : hi X (endSheaf' X F) 0 = 1 := by
    exact (hi_zero_tens_eq F F hF).trans h1F
  -- `h²`
  have h2 : hi X (endSheaf' X F) 2 = 1 := by
    have S2 := S 2
    rw [ite_eq_left (by norm_num), ite_eq_left (by norm_num)] at S2
    change hi X (endSheaf' X F) 2 = hi X (Stacks.Duality.dualModule (endSheaf' X F)) 0 at S2
    rw [S2]
    have e := dualTensorIso X.left (Stacks.Duality.dualModule F) F hD hF hE
    unfold hi
    rw [finrank_cohomologyOverField_eq_of_iso ℂ X.hom e]
    change hi X (tens X.left (dualSheaf F) (dualSheaf (dualSheaf F))) 0 = 1
    rw [hi_zero_tens_eq F _ hF]
    have := hF
    have := isIso_toDoubleDual_of_isFiniteLocallyFree F
    rw [← (Linear.homCongr ℂ (Iso.refl F) (asIso (toDoubleDual F))).finrank_eq]
    exact h1F
  -- vanishing from degree 3
  have hvan : ∀ n, 3 ≤ n → hi X (endSheaf' X F) n = 0 := by
    intro n hn
    have Sn := S n
    rw [ite_eq_left (by omega), ite_eq_right (by omega), Int.toNat_natCast] at Sn
    exact Sn
  have hchi := chi_eq_of_hi_eq_zero X (endSheaf' X F) hvan
  -- `h¹`
  have hpos : 0 < rk X F := hst.2.2.1
  obtain ⟨s, t, hst'⟩ := hT F hF hpos
  have : (endSheaf' X F).IsCoherent :=
    @Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFiniteLocallyFree X.left _ _ hE
  have h1 := hi_le_of_retract s t hst' 1
  rw [hi_unit_one_eq_two X hdim L hamp] at h1
  exact ⟨h0, h2, h1, hchi⟩

omit [GrpObj X] [IsAbelianVariety ℂ X] in
/-- **The trace splitting**: for `F` finite locally free of positive rank, `𝒪` is a retract of
`F^∨ ⊗ F` (`coev`, the swap, then `ev`, whose composite is a nonzero scalar), given
`h⁰(𝒪) = 1`. -/
theorem traceSplitting (h0 : hi X (structureModule X.left) 0 = 1) : TraceSplitting X := by
  intro F hF hpos
  let := Scheme.Modules.linearOverBase X.hom
  let c := traceMap F hF
  have hc : c ≠ 0 := fun h => by
    have := rk_eq_zero_of_traceMap F hF h
    omega
  have hfr : Module.finrank ℂ (structureModule X.left ⟶ structureModule X.left) = 1 :=
    (unitHomLinearEquivCohomologyOverFieldZero X.hom (structureModule X.left)).finrank_eq.trans h0
  have h1 : (𝟙 (structureModule X.left)) ≠ 0 := by
    intro h
    have := rk_eq_zero_of_isZero ((IsZero.iff_id_eq_zero _).2 h)
    rw [rk_unit] at this
    exact one_ne_zero this
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' (𝟙 (structureModule X.left)) h1).1 hfr c
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hc (by rw [← ha, zero_smul])
  have hiso : IsIso c := ⟨⟨a⁻¹ • 𝟙 _, by
    rw [← ha, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul,
      mul_inv_cancel₀ ha0, one_smul], by
    rw [← ha, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul,
      inv_mul_cancel₀ ha0, one_smul]⟩⟩
  refine ⟨inv c ≫ coev F hF ≫ swap F, ev F, ?_⟩
  have : coev F hF ≫ swap F ≫ ev F = c := rfl
  rw [Category.assoc, Category.assoc, this, IsIso.inv_hom_id]

/-- **`EndCohomology` holds on an abelian surface** with `L` ample. -/
theorem endCohomology (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) : EndCohomology' X L :=
  endCohomology_of_traceSplitting hdim hamp (traceSplitting (hi_unit_zero X))

end Surface

end Integral

end EndCoh
end AbelianPetri


namespace AbelianPetri

/-- **`BogomolovSemistable` from `ChiEndFormula` alone** on an abelian surface with `L` ample and
`χ(L) > 0`: bogo's reduction with `EndCohomology` proved (`EndCoh.endCohomology`). -/
theorem bogomolovSemistable_of_chiEndFormula (X : Over (Spec (.of ℂ))) [GrpObj X]
    [IsAbelianVariety ℂ X] [IsIntegral X.left] (hdim : topologicalKrullDim X.left = 2)
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
    (hamp : Scheme.Modules.IsAmple X.left L) (hχ : 0 < chi X L)
    (hC : Bogo.ChiEndFormula X L) : BogomolovSemistable X L :=
  Bogo.bogomolovSemistable_of_end X hdim L hamp hχ hC (EndCoh.endCohomology hdim hamp)

/-- bogo's `EndCohomology` holds on an abelian surface with `L` ample. -/
theorem bogo_endCohomology (X : Over (Spec (.of ℂ))) [GrpObj X]
    [IsAbelianVariety ℂ X] [IsIntegral X.left] (hdim : topologicalKrullDim X.left = 2)
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
    (hamp : Scheme.Modules.IsAmple X.left L) : Bogo.EndCohomology X L :=
  EndCoh.endCohomology hdim hamp

end AbelianPetri

namespace AbelianPetri

/-- The 3 named statements left: `ChiEndFormula` (Riemann–Roch for `End F`) in place of
`BogomolovSemistable`, the canonical sequence, chapter 1. -/
def SurfaceBackground49 (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ) : Prop :=
  Bogo.ChiEndFormula X L ∧ P315.CanonicalSequence X L ∧ InfinitesimalCriterion X L n

/-- **The thesis's theorem from 3 named statements**, Bogomolov reduced to `χ(End F)`. -/
theorem mainTheorem_of_49
    (hX : ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
      topologicalKrullDim X.left = 2 →
      ∀ (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L],
      Scheme.Modules.IsAmple X.left L →
      ∀ n : ℕ, 2 ≤ n → Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n →
      (∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) →
      SurfaceBackground49 X L n) :
    MainTheorem :=
  mainTheorem_of_48 fun X _ _ hdim L _ hamp n hn hh0 hNS => by
    obtain ⟨hC, hcs, h1⟩ := hX X hdim L hamp n hn hh0 hNS
    have hpos : 0 < chi X L := by
      rw [chi_eq_h0 X hdim L hamp, hh0]
      exact_mod_cast (by omega : 0 < n)
    exact ⟨bogomolovSemistable_of_chiEndFormula X hdim L hamp hpos hC, hcs, h1⟩

end AbelianPetri
