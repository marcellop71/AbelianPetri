/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.InfinitesimalProof
import StacksFrontier.AlgebraicGeometry.CurveDegreeDeterminant
import StacksFrontier.AlgebraicGeometry.Variety.Curve.RiemannRochFull
import StacksFrontier.AlgebraicGeometry.CurveTensorEulerUnit.Unconditional
import StacksFrontier.AlgebraicGeometry.DeRham.ExteriorPowerPullback
import StacksFrontier.AlgebraicGeometry.TensorEulerZeroDim.FiniteRank
import StacksFrontier.AlgebraicGeometry.CoherentDevissage.IrreducibleSupportCriterion
import StacksFrontier.AlgebraicGeometry.CoherentDevissageGlue.Basic
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorUnitSections

/-!
# Riemann–Roch for `End F`, without `ch₂`

`T(E, G) = χ(E ⊗ G) - rk E χ(G) - rk G χ(E) + rk E rk G χ(𝒪)` (`ChiEndCore.defect`).
`ChiEndCore.detCore`: `T(F, G) = T(⋀ʳF, G)` for `F` locally free of rank `r` and every coherent
`G` on an integral proper surface over `ℂ` (`c₁(F) = c₁(det F)` tested on `G`), by dévissage on
`G` (Stacks 01YH): additive on extensions, zero on `𝒪_X`, and on `i_*I` for `Z ⊊ X` integral the
projection formula moves it to `Z`, where Riemann–Roch on the curve (0AYV, 0DJ5) gives
`deg i^*F = deg ⋀ʳ i^*F`. Then `T(F^∨, F) = T(det F, det F^∨) = β(det F, det F^∨)`, and with
`NS = ℤH`, `Pic⁰` numerically trivial, `(H·H) = 2χ(L)` and `c₁(F^∨)·H = -c₁(F)·H`:
`χ(End F) = 2rχ(F) - (c₁(F)·H)²/(2χ(L))` (`chiEndFormula_of_detCore`, `chiEndFormula`).
So `BogomolovSemistable` is proved. `SurfaceBackground52`, `mainTheorem_of_52`.
-/


open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AbelianPetri
namespace ChiEndCore

/-- `⋀ʳ F`. -/
noncomputable abbrev det {X : Scheme.{0}} (F : X.Modules) (r : ℕ) : X.Modules :=
  Scheme.Modules.exteriorPower F (r : ℤ)

/-- **On a proper integral scheme of dimension `≤ 1`**: `χ(E ⊗ I) - r χ(I) = χ(⋀ʳE ⊗ I) - χ(I)`
(Stacks 0AYV and 0DJ5 on a curve, 0AYT(5) on a point). -/
theorem curve_step {Z : Scheme.{0}} (g : Z ⟶ Spec (.of ℂ)) [IsProper g] [IsIntegral Z]
    (hZ : topologicalKrullDim Z ≤ 1) (E : Z.Modules) (r : ℕ)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} E r] (I : Z.Modules) [I.IsCoherent] :
    chiOn g (tens Z E I) - (r : ℤ) * chiOn g I = chiOn g (tens Z (det E r) I) - chiOn g I := by
  have := Scheme.Modules.isFiniteLocallyFreeOfRank_exteriorPower_self E r
  by_cases h1 : topologicalKrullDim Z = 1
  · have : IsCurve ℂ g := isCurve_of_topologicalKrullDim_eq_one ℂ g h1
    obtain ⟨_, e1⟩ :=
      exists_eulerCharacteristic_tensorSheaf_eq_fiberRank_mul_curveDegree_add_of_isCurve ℂ g E r I
    obtain ⟨_, e2⟩ :=
      exists_eulerCharacteristic_tensorSheaf_eq_fiberRank_mul_curveDegree_add_of_isCurve ℂ g
        (det E r) 1 I
    have e3 := curveDegree_eq_curveDegree_exteriorPower_of_isProper ℂ g
      (le_of_eq (IsCurve.topologicalKrullDim_eq_one (f := g))) r E
    change chiOn g (tens Z E I) = _ at e1
    change chiOn g (tens Z (det E r) I) = _ at e2
    rw [e1, e2, e3]
    change _ + (r : ℤ) * chiOn g I - (r : ℤ) * chiOn g I = _ + ((1 : ℕ) : ℤ) * chiOn g I - chiOn g I
    push_cast; ring
  · have h0 : topologicalKrullDim Z ≤ 0 :=
      StacksTag09NX.le_zero_of_lt_one (lt_of_le_of_ne hZ h1)
    have hsupp : topologicalKrullDim (_root_.SheafOfModules.supp I) ≤ 0 :=
      le_trans Topology.IsInducing.subtypeVal.topologicalKrullDim_le h0
    obtain ⟨_, e1⟩ := exists_eulerCharacteristic_tensorSheaf_eq_mul_of_isFiniteLocallyFreeOfRank ℂ g
      E I r hsupp
    obtain ⟨_, e2⟩ := exists_eulerCharacteristic_tensorSheaf_eq_mul_of_isFiniteLocallyFreeOfRank ℂ g
      (det E r) I 1 hsupp
    change chiOn g (tens Z E I) = _ at e1
    change chiOn g (tens Z (det E r) I) = _ at e2
    rw [e1, e2]
    change (r : ℤ) * chiOn g I - (r : ℤ) * chiOn g I = ((1 : ℕ) : ℤ) * chiOn g I - chiOn g I
    push_cast; ring


theorem le_one_of_lt_two {x : WithBot ℕ∞} (h : x < ((2 : ℕ) : WithBot ℕ∞)) : x ≤ 1 := by
  induction x using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe d =>
    induction d using ENat.recTopCoe with
    | top => exact absurd h (by decide)
    | coe n =>
      have h' : ((n : ℕ∞)) < ((2 : ℕ) : ℕ∞) := WithBot.coe_lt_coe.1 h
      have : n < 2 := by exact_mod_cast h'
      have h1 : ((n : ℕ∞)) ≤ ((1 : ℕ) : ℕ∞) := by exact_mod_cast (by omega : n ≤ 1)
      exact WithBot.coe_le_coe.2 h1

/-- `dim Z ≤ 1` for an integral closed subscheme `Z ⊊ X` of a surface. -/
theorem dim_le_one_of_range_ne {Y Z : Scheme.{0}} [IsIntegral Y] (hdim : topologicalKrullDim Y = 2)
    (i : Z ⟶ Y) [IsClosedImmersion i] (hne : Set.range i.base ≠ Set.univ) :
    topologicalKrullDim Z ≤ 1 := by
  have hcl : IsClosed (Set.range i.base) := (IsClosedImmersion.isClosedEmbedding i).isClosed_range
  have hlt := AlgebraicGeometry.topologicalKrullDim_lt_of_isClosed_ne_univ hcl hne
    (by rw [hdim]; decide)
  rw [hdim] at hlt
  have hind : Topology.IsInducing (Set.rangeFactorization i.base) :=
    (Topology.IsInducing.subtypeVal.of_comp_iff).1
        (IsClosedImmersion.isClosedEmbedding i).isInducing
  have hle := hind.topologicalKrullDim_le
  have h2 : topologicalKrullDim (Set.range i.base) ≤ 1 := le_one_of_lt_two hlt
  exact hle.trans h2

variable (X : Over (Spec (.of ℂ))) [IsIntegral X.left]

/-- The defect of `χ(E ⊗ -)` from bilinearity at `G`. -/
noncomputable def defect (E : X.left.Modules) (e : ℕ) (G : X.left.Modules) : ℤ :=
  chi X (tens X.left E G) - (e : ℤ) * chi X G - (rk X G : ℤ) * chi X E +
    (e : ℤ) * (rk X G : ℤ) * chi X (SheafOfModules.unit X.left.ringCatSheaf)

theorem defect_add [IsProper X.hom] [IsLocallyNoetherian X.left] (E : X.left.Modules) (e : ℕ)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} E e]
    (S : ShortComplex X.left.Modules) (hS : S.ShortExact) (h₁ : S.X₁.IsCoherent)
    (h₂ : S.X₂.IsCoherent) (h₃ : S.X₃.IsCoherent) :
    defect X E e S.X₂ = defect X E e S.X₁ + defect X E e S.X₃ := by
  have hE : E.IsCoherent :=
    Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_of_isFiniteLocallyFreeOfRank ℂ X.hom E e
  have tc : ∀ N : X.left.Modules, N.IsCoherent → (tens X.left E N).IsCoherent :=
    fun N hN => @SheafOfModules.tensorSheaf_isCoherent X.left.toRingedSpace E N hE hN
  have t : chiOn X.hom (tens X.left E S.X₂) =
      chiOn X.hom (tens X.left E S.X₁) + chiOn X.hom (tens X.left E S.X₃) :=
    eulerCharacteristic_tensorSheaf_add_of_shortExact_of_isProper ℂ X.hom E e S hS h₁ h₂ h₃
      (tc _ h₁) (tc _ h₂) (tc _ h₃)
  have u := chi_add_of_shortExact hS h₁ h₂ h₃
  have hr := rankAdditive X S hS h₁ h₂ h₃
  change chi X (tens X.left E S.X₂) = chi X (tens X.left E S.X₁) + chi X (tens X.left E S.X₃) at t
  unfold defect
  rw [t, u, hr]
  push_cast
  ring

/-- The rank of a coherent module supported in a proper closed subset is `0`. -/
theorem rk_eq_zero_of_supp (G : X.left.Modules) (Z : Set X.left) (hZ : IsClosed Z)
    (hne : Z ≠ Set.univ) (hsub : _root_.SheafOfModules.supp G ⊆ Z) : rk X G = 0 := by
  have hgen : genericPoint X.left ∉ _root_.SheafOfModules.supp G := fun hm => hne
    (Set.eq_univ_of_univ_subset (by
      rw [← (genericPoint_spec X.left).def]
      exact closure_minimal (Set.singleton_subset_iff.2 (hsub hm)) hZ))
  have hs : Subsingleton (G.presheaf.stalk (genericPoint X.left)) := by
    refine ⟨fun a b => ?_⟩
    have ha : a = 0 := by by_contra h; exact hgen ⟨a, h⟩
    have hb : b = 0 := by by_contra h; exact hgen ⟨b, h⟩
    rw [ha, hb]
  have hr0 : Scheme.Modules.rank G = 0 := rank_subsingleton' _ _
  unfold rk; rw [hr0]; simp

/-- **The test objects on curves and points**: for `Z ⊊ X` integral closed and `I` coherent on
`Z`, `χ(F ⊗ i_*I) - r χ(i_*I) = χ(⋀ʳF ⊗ i_*I) - χ(i_*I)`. -/
theorem push_step [IsProper X.hom] (hdim : topologicalKrullDim X.left = 2)
    (F : X.left.Modules) (r : ℕ)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} F r] {Z : Scheme.{0}} (i : Z ⟶ X.left)
    [IsClosedImmersion i] [IsIntegral Z] (hne : Set.range i.base ≠ Set.univ)
    (I : Z.Modules) (hI : I.IsCoherent) :
    chi X (tens X.left F ((Scheme.Modules.pushforward i).obj I)) -
        (r : ℤ) * chi X ((Scheme.Modules.pushforward i).obj I) =
      chi X (tens X.left (det F r) ((Scheme.Modules.pushforward i).obj I)) -
        chi X ((Scheme.Modules.pushforward i).obj I) := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have := Scheme.Modules.isFiniteLocallyFreeOfRank_exteriorPower_self F r
  have hZ := dim_le_one_of_range_ne hdim i hne
  have hpI : ((Scheme.Modules.pushforward i).obj I).IsCoherent :=
    @ProperCoherenceWitness.isCoherent_pushforward _ _ i _ _ _ hI
  have p1 := chiOn_tensor_pushforward X.hom i F r I hI
  have p2 := chiOn_tensor_pushforward X.hom i (det F r) 1 I hI
  have p0 : chiOn X.hom ((Scheme.Modules.pushforward i).obj I) = chiOn (i ≫ X.hom) I :=
    eulerCharacteristic_pushforward_of_isClosedImmersion ℂ i X.hom I hI hpI
  have : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0}
      ((Scheme.Modules.pullback i).obj F) r := isFiniteLocallyFreeOfRank_pullback i F r
  have cs := curve_step (i ≫ X.hom) hZ ((Scheme.Modules.pullback i).obj F) r I
  have s1 : chiOn (i ≫ X.hom) (tens Z I ((Scheme.Modules.pullback i).obj F)) =
      chiOn (i ≫ X.hom) (tens Z ((Scheme.Modules.pullback i).obj F) I) :=
    chiOn_congr _ (Stacks.SheafOfModules.TensorPresentations.tensorSheafSwap Z.toRingedSpace _ _)
  have s2 : chiOn (i ≫ X.hom) (tens Z I ((Scheme.Modules.pullback i).obj (det F r))) =
      chiOn (i ≫ X.hom) (tens Z (det ((Scheme.Modules.pullback i).obj F) r) I) :=
    chiOn_congr _ (Stacks.SheafOfModules.TensorPresentations.tensorSheafSwap Z.toRingedSpace _ _ ≪≫
      ((Stacks.SheafOfModules.Tensor.sheafTensor ⟨Z.toRingedSpace.presheaf,
        Z.toRingedSpace.IsSheaf⟩).mapIso
          (Scheme.Modules.exteriorPowerPullbackIso i F (r : ℤ))).app I)
  change chiOn X.hom _ - (r : ℤ) * chiOn X.hom _ = chiOn X.hom _ - chiOn X.hom _
  rw [p1, p2, p0, s1, s2]
  exact cs


omit [IsIntegral X.left] in
private theorem maximalIdeal_stalk_eq_bot' {Y : Scheme.{0}} [IsIntegral Y] (ξ : Y)
    (hξ : IsGenericPoint ξ (Set.univ : Set Y)) :
    IsLocalRing.maximalIdeal (Y.presheaf.stalk ξ) = ⊥ := by
  have hfield : IsField (Y.presheaf.stalk ξ) := by
    have hξ' : ξ = genericPoint Y := hξ.eq (genericPoint_spec Y)
    rw [hξ']
    exact Field.toIsField Y.functionField
  exact IsLocalRing.isField_iff_maximalIdeal_eq.mp hfield

omit [IsIntegral X.left] in
private theorem isSimpleModule_self_of_maximalIdeal_eq_bot' (R : Type) [CommRing R]
    [IsLocalRing R] (h : IsLocalRing.maximalIdeal R = ⊥) : IsSimpleModule R R := by
  have hnt : (⊥ : Submodule R R) ≠ (⊤ : Submodule R R) := fun hbt =>
    one_ne_zero ((Submodule.mem_bot R).mp (hbt ▸ Submodule.mem_top (x := (1 : R))))
  have : Nontrivial (Submodule R R) := ⟨⊥, ⊤, hnt⟩
  refine (isSimpleModule_iff R R).mpr (IsSimpleOrder.of_forall_eq_top fun I hI => ?_)
  by_contra htop
  exact hI (le_bot_iff.mp (h ▸ IsLocalRing.le_maximalIdeal htop))

/-- **`c₁(F) = c₁(⋀ʳ F)` against every coherent `G`** on an integral proper surface over `ℂ`:
dévissage (Stacks 01YH with `Z₀ = X`) to `𝒪_X` and to direct images from integral curves and
points (`push_step`). -/
theorem detCore [IsProper X.hom] (hdim : topologicalKrullDim X.left = 2) (F : X.left.Modules)
    (r : ℕ) [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} F r] (G : X.left.Modules)
    (hG : G.IsCoherent) : defect X F r G = defect X (det F r) 1 G := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsNoetherian X.left :=
    Stacks.AlgebraicGeometry.ComponentDegrees.isNoetherian_of_isProper_over_field ℂ X.hom
  have := Scheme.Modules.isFiniteLocallyFreeOfRank_exteriorPower_self F r
  have hξ : IsGenericPoint (genericPoint X.left) (Set.univ : Set X.left) := by
    simpa using genericPoint_spec X.left
  refine Stacks.AlgebraicGeometry.IrreducibleSupportDevissage.property_of_irreducible_support
    X.left Set.univ isClosed_univ (IrreducibleSpace.isIrreducible_univ _) (genericPoint X.left) hξ
    (fun G => defect X F r G = defect X (det F r) 1 G) ?_ ?_ ?_ G hG (Set.subset_univ _)
  · intro S hS h1 h2 h3
    have a := defect_add X F r S hS h1 h2 h3
    have b := defect_add X (det F r) 1 S hS h1 h2 h3
    refine ⟨fun ⟨p, q⟩ => ?_, fun ⟨p, q⟩ => ?_, fun ⟨p, q⟩ => ?_⟩ <;> linarith
  · intro Z i _ _ hss I _
    have hne : Set.range i.base ≠ Set.univ := hss.ne
    have : IsLocallyNoetherian Z := isLocallyNoetherian_of_isClosedImmersion i
    have hI : I.toSheafOfModules.IsCoherent :=
      Stacks.AlgebraicGeometry.CoherentDevissageGlue.isCoherent_of_isQuasicoherent_submodule_unit I
    have hcl : IsClosed (Set.range i.base) :=
      (IsClosedImmersion.isClosedEmbedding i).isClosed_range
    have hrk := rk_eq_zero_of_supp X ((Scheme.Modules.pushforward i).obj I.toSheafOfModules)
      _ hcl hne
      (Stacks.AlgebraicGeometry.HigherRankIrreducibleDevissage.supp_pushforward_subset_range i _)
    have ps := push_step X hdim F r i hne I.toSheafOfModules hI
    simp only [defect, hrk]
    push_cast
    linarith
  · refine ⟨SheafOfModules.unit X.left.ringCatSheaf,
      Stacks.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent X.left,
      Set.eq_univ_of_forall (AlgebraicGeometry.mem_supp_structureSheaf X.left), ?_, ?_, ?_⟩
    · intro a ha s
      have ha0 : a = 0 := (Submodule.mem_bot _).mp (maximalIdeal_stalk_eq_bot' _ hξ ▸ ha)
      rw [ha0, zero_smul]
    · let : Module (X.left.presheaf.stalk (genericPoint X.left))
          ((Scheme.Modules.presheaf (SheafOfModules.unit X.left.ringCatSheaf)).stalk
              (genericPoint X.left)) :=
        PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
          (R := X.left.presheaf) (SheafOfModules.unit X.left.ringCatSheaf).val (genericPoint X.left)
      have : IsSimpleModule (X.left.presheaf.stalk (genericPoint X.left))
          (X.left.presheaf.stalk (genericPoint X.left)) :=
        isSimpleModule_self_of_maximalIdeal_eq_bot' _ (maximalIdeal_stalk_eq_bot' _ hξ)
      exact (AlgebraicGeometry.structureSheafStalkLinearEquiv X.left _).length_eq.trans
        (Module.length_eq_one _ _)
    · have u : ∀ E : X.left.Modules,
          chi X (tens X.left E (SheafOfModules.unit X.left.ringCatSheaf)) = chi X E := fun E =>
        chi_congr X (AlgebraicGeometry.SheafOfModules.tensorSheafUnitRightIso
            X.left.toRingedSpace E)
      simp only [defect, u, rk_unit]
      push_cast
      ring

end ChiEndCore
end AbelianPetri

namespace AbelianPetri
namespace ChiEnd

open ExceptionalCurveContraction ChiEndCore

/-- `𝒪_X`. -/
noncomputable abbrev O (Y : Scheme.{0}) : Y.Modules := SheafOfModules.unit Y.ringCatSheaf


/-- **`c₁(F) = c₁(⋀ʳ F)` tested against every coherent `G`**: the defect of `χ(F ⊗ G)` from
bilinearity is the same for `F` and for `⋀ʳ F`. -/
def DetCore (X : Over (Spec (.of ℂ))) [IsIntegral X.left] : Prop :=
  ∀ (F : X.left.Modules) (r : ℕ) [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} F r]
    (G : X.left.Modules), G.IsCoherent →
    chi X (tens X.left F G) - (r : ℤ) * chi X G - (rk X G : ℤ) * chi X F +
        (r : ℤ) * (rk X G : ℤ) * chi X (O X.left) =
      chi X (tens X.left (det F r) G) - chi X G - (rk X G : ℤ) * chi X (det F r) +
        (rk X G : ℤ) * chi X (O X.left)

variable {X : Over (Spec (.of ℂ))} [IsIntegral X.left]

theorem rk_of_rank (F : X.left.Modules) (r : ℕ)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} F r] : rk X F = r := by
  rw [rk_eq_fiberRank]
  exact Scheme.Modules.fiberRank_eq_of_isFiniteLocallyFreeOfRank F r _

omit [IsIntegral X.left] in
theorem chi_swap (A B : X.left.Modules) : chi X (tens X.left A B) = chi X (tens X.left B A) :=
  chi_congr X (Stacks.SheafOfModules.TensorPresentations.tensorSheafSwap X.left.toRingedSpace A B)


section Main

variable (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]

open DegDiv in
/-- **`ChiEndFormula` from `DetCore`** on the setting of the main theorem. -/
theorem chiEndFormula_of_detCore [IsIntegral X.left] (hdim : topologicalKrullDim X.left = 2)
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
      c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
        (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
        Faltings.picZero ℂ X)
    (hC : DetCore X) : Bogo.ChiEndFormula X L := by
  intro F hF hst
  have hdim' : topologicalKrullDim X.left = ((2 : ℕ) : WithBot ℕ∞) := hdim
  have hd : topologicalKrullDim X.left ≤ ((2 : ℕ) : WithBot ℕ∞) := hdim'.le
  have hO : chi X (O X.left) = 0 := chiStructureZero X hdim L hamp
  obtain ⟨t, ht⟩ := exists_section_ne_zero X L n hn hh0
  set r := rk X F with hrdef
  have hFr : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} F r :=
    @Scheme.Modules.isFiniteLocallyFreeOfRank_of_fiberRank_eq _ _ F hF r
      (genericPoint X.left) (rk_eq_fiberRank X F).symm
  set F' := Stacks.Duality.dualModule F with hF'def
  have hDr : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} F' r :=
    Stacks.AlgebraicGeometry.ReflexiveModules.isFiniteLocallyFreeOfRank_dualSheaf F _ hFr
  -- the two determinants
  set N := det F r with hNdef
  set N' := det F' r with hN'def
  have hN1 : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} N 1 :=
    Scheme.Modules.isFiniteLocallyFreeOfRank_exteriorPower_self F r
  have hN'1 : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} N' 1 :=
    Scheme.Modules.isFiniteLocallyFreeOfRank_exteriorPower_self F' r
  have hNi : Stacks.Ample.IsInvertibleModule X.left N :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ N).1
      ((Stacks.SheafOfModules.Scheme.isInvertible_iff_isFiniteLocallyFreeOfRank_one X.left N).2 hN1)
  have hN'i : Stacks.Ample.IsInvertibleModule X.left N' :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ N').1
      ((Stacks.SheafOfModules.Scheme.isInvertible_iff_isFiniteLocallyFreeOfRank_one X.left N').2
        hN'1)
  have hLag : SheafOfModules.IsInvertible X.left.presheaf X.left.ringCatSheaf.2 L := inferInstance
  have hLst : Stacks.SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).2 hLag
  have hL1 : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} L 1 :=
    (Stacks.SheafOfModules.Scheme.isInvertible_iff_isFiniteLocallyFreeOfRank_one X.left L).1 hLst
  have rkN : rk X N = 1 := rk_of_rank N 1
  have rkN' : rk X N' = 1 := rk_of_rank N' 1
  have rkL : rk X L = 1 := rk_of_rank L 1
  have rkF' : rk X F' = r := rk_of_rank F' r
  have hFc : F.IsCoherent := hst.1
  have isCoh1 : ∀ (A : X.left.Modules) [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} A 1],
      A.IsCoherent := fun A _ =>
    Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_of_isFiniteLocallyFreeOfRank ℂ X.hom A 1
  -- β on line bundles
  have hβ : ∀ (A B : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left A]
      [Stacks.Ample.IsInvertibleModule X.left B],
      β X hd (cls A) (cls B) = chi X (tens X.left A B) - chi X A - chi X B := by
    intro A B _ _
    rw [β_cls, intersectionNumber_two_eq_eulerCharacteristic ℂ X.hom hd]
    change chi X (tens X.left A B) - chi X A - chi X B + chi X (O X.left) = _
    rw [hO]; ring
  -- DetCore instances
  have c1 := hC F' r F hFc
  have c2 := hC F r N' (isCoh1 N')
  have c3 := hC F r L (isCoh1 L)
  have c4 := hC F' r L (isCoh1 L)
  change chi X (tens X.left F' F) - _ - _ + _ = chi X (tens X.left N' F) - _ - _ + _ at c1
  change chi X (tens X.left F N') - _ - _ + _ = chi X (tens X.left N N') - _ - _ + _ at c2
  change chi X (tens X.left F L) - _ - _ + _ = chi X (tens X.left N L) - _ - _ + _ at c3
  change chi X (tens X.left F' L) - _ - _ + _ = chi X (tens X.left N' L) - _ - _ + _ at c4
  rw [rk_of_rank F r] at c1
  rw [rkN'] at c2
  rw [rkL] at c3 c4
  rw [hO] at c1 c2 c3 c4
  rw [← hNdef] at c2 c3
  rw [← hN'def] at c1 c4
  push_cast at c1 c2 c3 c4
  have sw1 := chi_swap (X := X) N' F
  have sw2 := chi_swap (X := X) F N'
  have dF : chi X F' = chi X F := chi_dual_eq X L hamp hdim F hF
  -- degH
  have dg : degH X L F = β X hd (cls N) (cls L) := by
    rw [hβ]
    unfold degH
    change chi X (tens X.left L F) - chi X F - (r : ℤ) * chi X L = _
    rw [chi_swap L F]; linarith
  have dg' : degH X L F' = β X hd (cls N') (cls L) := by
    rw [hβ]
    unfold degH
    change chi X (tens X.left L F') - chi X F' - (rk X F' : ℤ) * chi X L = _
    rw [chi_swap L F', rkF']; linarith
  have hdual : degH X L F' = - degH X L F :=
    degH_dual X hdim L hamp (chiStructureZero X hdim L hamp) t ht F hF
  have hend : chi X (Bogo.endSheaf X F) = β X hd (cls N) (cls N') + 2 * (r : ℤ) * chi X F := by
    rw [hβ]
    change chi X (tens X.left F' F) = _
    rw [dF] at c1
    linarith
  -- the Néron–Severi computation
  obtain ⟨m, hm⟩ := hNS (cls N)
  obtain ⟨m', hm'⟩ := hNS (cls N')
  obtain ⟨m0, hm0⟩ := hNS (Stacks.Picard.schemePullbackClassHom (invX (X := X)).left (cls L))
  have hp : ∀ {p}, p ∈ Faltings.picZero ℂ X → β X hd (cls L) p = 0 := fun hp' =>
    β_picZero_right hd (hasCube X) hdim' (cls L) (β_cls_pos hdim' L L hamp hamp)
      (β_inv_pos hdim' L hamp) m0 hm0 hp'
  have hpp : ∀ {p q}, p ∈ Faltings.picZero ℂ X → q ∈ Faltings.picZero ℂ X → β X hd p q = 0 :=
    fun hp' hq' => β_picZero_picZero hd (hasCube X) hdim' hp' hq'
  have hLL : β X hd (cls L) (cls L) = 2 * chi X L := β_cls_self hd hdim' L hamp t ht
  have eN : cls N = m • cls L + (cls N - m • cls L) := by abel
  have eN' : cls N' = m' • cls L + (cls N' - m' • cls L) := by abel
  have bNL : β X hd (cls N) (cls L) = m * (2 * chi X L) := by
    rw [eN, β_add_left, β_zsmul_left, hLL, β_comm hd, hp hm]; ring
  have bN'L : β X hd (cls N') (cls L) = m' * (2 * chi X L) := by
    rw [eN', β_add_left, β_zsmul_left, hLL, β_comm hd, hp hm']; ring
  have bNN' : β X hd (cls N) (cls N') = m * m' * (2 * chi X L) := by
    rw [eN, eN', β_add_left, β_add_right, β_add_right, β_zsmul_left, β_zsmul_left,
      β_zsmul_right, β_zsmul_right, hLL, hp hm', β_comm hd _ (cls L), hp hm, hpp hm hm']
    ring
  have hχL : (0 : ℚ) < chi X L := by
    rw [chi_eq_h0 X hdim L hamp, hh0]; exact_mod_cast (by omega : 0 < n)
  have hmm : m' = -m := by
    have h1 : m' * (2 * chi X L) = -(m * (2 * chi X L)) := by
      rw [← bN'L, ← bNL, ← dg, ← dg', hdual]
    have h2 : (2 * chi X L) ≠ 0 := by
      have : (0 : ℤ) < chi X L := by exact_mod_cast hχL
      omega
    have : (m' + m) * (2 * chi X L) = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_right h2
    linarith
  rw [hend, bNN', dg, bNL, hmm]
  push_cast
  field_simp
  ring

end Main

end ChiEnd
end AbelianPetri

namespace AbelianPetri
namespace ChiEnd

open ChiEndCore

/-- **`DetCore` holds** on an integral proper surface over `ℂ` (`ChiEndCore.detCore`). -/
theorem detCore_holds (X : Over (Spec (.of ℂ))) [IsIntegral X.left] [IsProper X.hom]
    (hdim : topologicalKrullDim X.left = 2) : DetCore X := by
  intro F r _ G hG
  have h := ChiEndCore.detCore X hdim F r G hG
  unfold ChiEndCore.defect at h
  push_cast at h
  linarith

end ChiEnd
end AbelianPetri

namespace AbelianPetri

/-- **`ChiEndFormula` on the abelian surface** with `Pic X = ℤ[L] + Pic⁰ X`. -/
theorem chiEndFormula (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]
    (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L)
    (n : ℕ) (hn : 2 ≤ n) (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) :
    Bogo.ChiEndFormula X L :=
  ChiEnd.chiEndFormula_of_detCore X hdim L hamp n hn hh0 hNS (ChiEnd.detCore_holds X hdim)

/-- The 4 named statements left: the cokernel on the curve and chapter 1's three ingredients. -/
def SurfaceBackground52 (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ) : Prop :=
  CanSeq.CokernelOnCurve X L ∧ InfBN.SmoothGenerically X L n ∧ InfBN.SardStep X L n ∧
    InfBN.Pareschi18 X L n

/-- **The thesis's theorem from 4 named statements.** -/
theorem mainTheorem_of_52
    (hX : ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
      topologicalKrullDim X.left = 2 →
      ∀ (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L],
      Scheme.Modules.IsAmple X.left L →
      ∀ n : ℕ, 2 ≤ n → Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n →
      (∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) →
      SurfaceBackground52 X L n) :
    MainTheorem :=
  mainTheorem_of_51 fun X _ _ hdim L _ hamp n hn hh0 hNS => by
    obtain ⟨hq, hsm, hsard, hp⟩ := hX X hdim L hamp n hn hh0 hNS
    exact ⟨chiEndFormula X hdim L hamp n hn hh0 hNS, hq, hsm, hsard, hp⟩

end AbelianPetri
