/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.LMDualFree
import StacksFrontier.AlgebraicGeometry.Divisors.Reflexive.ConstantRank
import StacksFrontier.AlgebraicGeometry.Modules.DualFiniteLocallyFree
import StacksFrontier.AlgebraicGeometry.CurveDegreeTensor.Devissage
import StacksFrontier.CategoryTheory.Monoidal.RigidAdjunction
import StacksFrontier.AlgebraicGeometry.Duality.KoszulRegularNormalRank
import StacksFrontier.AlgebraicGeometry.Variety.Curve.PullbackDegree

/-!
# `c₁(F^∨)·H = -c₁(F)·H` for vector bundles

For `F` finite locally free on the abelian surface: `rk F^∨ = rk F` (`rk_dual`) and
`c₁(F^∨)·H = -c₁(F)·H` (`degH_dual`). With `χ(F^∨) = χ(F)` (Serre duality) the second is
`χ(W ⊗ L) + χ(W ⊗ L⁻¹) - 2χ(W) = 2 rk(W) χ(L)` (`chi_secondDiff`), obtained by tensoring
`0 → 𝒪 → L → L|_C → 0` and `0 → L⁻¹ → 𝒪 → 𝒪_C → 0` (`C = Z(t)`, `t ≠ 0`) with `W` and using
Stacks 0AYX on `C` (`chiOn_tensor_sub_on_curve`) and the projection formula. It needs
`χ(𝒪_X) = 0` (for `F = 𝒪_X` it is that statement). `lmE_invariants`, `degH_lmE`: the case
`F = E^∨_{C,A}`.
-/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AbelianPetri

/-- `rk F` is the fibre rank at the generic point. -/
theorem rk_eq_fiberRank (X : Over (Spec (.of ℂ))) [IsIntegral X.left] (F : X.left.Modules) :
    rk X F = F.fiberRank (genericPoint X.left) := by
  rw [fiberRank_eq_finrank_stalk_of_isField F _ (Field.toIsField X.left.functionField)]
  rfl

/-- **`rk F^∨ = rk F`** for `F` finite locally free. -/
theorem rk_dual (X : Over (Spec (.of ℂ))) [IsIntegral X.left] (F : X.left.Modules)
    (hF : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} F) :
    rk X (Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf F) = rk X F := by
  rw [rk_eq_fiberRank, rk_eq_fiberRank, Scheme.Modules.fiberRank_dualSheaf F hF]

/-- On a proper scheme of dimension `≤ 1`: `χ(A ⊗ V) - χ(𝒪 ⊗ V) = r (χ(A) - χ(𝒪))` for `A`
invertible and `V` locally free of rank `r` (Stacks 0AYX). -/
theorem chiOn_tensor_sub_on_curve {Z : Scheme.{0}} (g : Z ⟶ Spec (.of ℂ)) [IsProper g]
    (hdim : topologicalKrullDim Z ≤ 1) (A V : Z.Modules) (r : ℕ)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} A 1]
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} V r] :
    chiOn g (((Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨Z.toRingedSpace.presheaf, Z.toRingedSpace.IsSheaf⟩).obj A).obj V) -
      chiOn g V = (r : ℤ) * (chiOn g A - chiOn g (SheafOfModules.unit Z.ringCatSheaf)) := by
  have s4 := curveDegree_tensorSheaf_eq_add_of_topologicalKrullDim_le_one ℂ g hdim A V 1 r
  unfold curveDegree at s4
  change chiOn g (((Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨Z.toRingedSpace.presheaf, Z.toRingedSpace.IsSheaf⟩).obj A).obj V) -
      ((1 * r : ℕ) : ℤ) * chiOn g (SheafOfModules.unit Z.ringCatSheaf) =
    (r : ℤ) * (chiOn g A - ((1 : ℕ) : ℤ) * chiOn g (SheafOfModules.unit Z.ringCatSheaf)) +
    ((1 : ℕ) : ℤ) * (chiOn g V - (r : ℤ) * chiOn g (SheafOfModules.unit Z.ringCatSheaf)) at s4
  push_cast at s4
  linarith


/-- `A ⊗ B`. -/
noncomputable abbrev tens (Y : Scheme.{0}) (A B : Y.Modules) : Y.Modules :=
  ((Stacks.SheafOfModules.Tensor.sheafTensor
      ⟨Y.toRingedSpace.presheaf, Y.toRingedSpace.IsSheaf⟩).obj A).obj B

/-- `χ(W ⊗ i_* G) = χ(Z, G ⊗ i^* W)` (projection formula), in `chiOn` form. -/
theorem chiOn_tensor_pushforward {Y Z : Scheme.{0}} (f : Y ⟶ Spec (.of ℂ)) [IsProper f]
    [IsLocallyNoetherian Y] (i : Z ⟶ Y) [IsClosedImmersion i] [IsProper (i ≫ f)]
    (W : Y.Modules) (r : ℕ) [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} W r]
    (G : Z.Modules) (hG : G.IsCoherent) :
    chiOn f (tens Y W ((Scheme.Modules.pushforward i).obj G)) =
      chiOn (i ≫ f) (tens Z G ((Scheme.Modules.pullback i).obj W)) := by
  have hW : W.IsCoherent :=
    Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_of_isFiniteLocallyFreeOfRank ℂ f W r
  have : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0}
      ((Scheme.Modules.pullback i).obj W) r := isFiniteLocallyFreeOfRank_pullback i W r
  have hpW : ((Scheme.Modules.pullback i).obj W).IsCoherent :=
    Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_of_isFiniteLocallyFreeOfRank ℂ
      (i ≫ f) _ r
  have hpG : ((Scheme.Modules.pushforward i).obj G).IsCoherent :=
    @ProperCoherenceWitness.isCoherent_pushforward _ _ i _ _ _ hG
  have e := Stacks.SheafOfModules.TensorPresentations.tensorSheafSwap Y.toRingedSpace W
    ((Scheme.Modules.pushforward i).obj G)
  refine (chiOn_congr f e).trans ?_
  exact eulerCharacteristic_tensorSheaf_pushforward_of_isClosedImmersion ℂ i f G W hG hW hpG hpW

/-- **The second difference of `n ↦ χ(W ⊗ L^n)` is `rk W` times that of `𝒪`**, given a
curve `i : Z → Y` and the sequences `0 → 𝒪 → L → i_*(i^*L) → 0`, `0 → M → 𝒪 → i_*𝒪_Z → 0`. -/
theorem chiOn_secondDiff {Y Z : Scheme.{0}} (f : Y ⟶ Spec (.of ℂ)) [IsProper f]
    [IsLocallyNoetherian Y] (i : Z ⟶ Y) [IsClosedImmersion i] [IsProper (i ≫ f)]
    (hdim : topologicalKrullDim Z ≤ 1) (L M : Y.Modules)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} L 1]
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} M 1]
    (S1 : ShortComplex Y.Modules) (hS1 : S1.ShortExact)
    (e11 : S1.X₁ = SheafOfModules.unit Y.ringCatSheaf) (e12 : S1.X₂ = L)
    (e13 : S1.X₃ = (Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj L))
    (S2 : ShortComplex Y.Modules) (hS2 : S2.ShortExact) (e21 : S2.X₁ = M)
    (e22 : S2.X₂ = SheafOfModules.unit Y.ringCatSheaf)
    (e23 : S2.X₃ = (Scheme.Modules.pushforward i).obj (SheafOfModules.unit Z.ringCatSheaf))
    (W : Y.Modules) (r : ℕ) [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} W r] :
    chiOn f (tens Y W L) + chiOn f (tens Y W M) - 2 * chiOn f W =
      (r : ℤ) * (chiOn f L + chiOn f M - 2 * chiOn f (SheafOfModules.unit Y.ringCatSheaf)) := by
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian (i ≫ f)
  have hW : W.IsCoherent :=
    Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_of_isFiniteLocallyFreeOfRank ℂ f W r
  have hL : L.IsCoherent :=
    Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_of_isFiniteLocallyFreeOfRank ℂ f L 1
  have hM : M.IsCoherent :=
    Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_of_isFiniteLocallyFreeOfRank ℂ f M 1
  have hO : (SheafOfModules.unit Y.ringCatSheaf).IsCoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent Y
  have : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0}
      ((Scheme.Modules.pullback i).obj L) 1 := isFiniteLocallyFreeOfRank_pullback i L 1
  have : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0}
      ((Scheme.Modules.pullback i).obj W) r := isFiniteLocallyFreeOfRank_pullback i W r
  have hA : ((Scheme.Modules.pullback i).obj L).IsCoherent :=
    Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_of_isFiniteLocallyFreeOfRank ℂ
      (i ≫ f) _ 1
  have hOZ : (SheafOfModules.unit Z.ringCatSheaf).IsCoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent Z
  have hpA : ((Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj L)).IsCoherent :=
    @ProperCoherenceWitness.isCoherent_pushforward _ _ i _ _ _ hA
  have hpO : ((Scheme.Modules.pushforward i).obj (SheafOfModules.unit Z.ringCatSheaf)).IsCoherent :=
    @ProperCoherenceWitness.isCoherent_pushforward _ _ i _ _ _ hOZ
  have tc : ∀ N : Y.Modules, N.IsCoherent → (tens Y W N).IsCoherent :=
    fun N hN => @SheafOfModules.tensorSheaf_isCoherent Y.toRingedSpace W N hW hN
  -- tensored sequences
  have t1 : chiOn f (tens Y W S1.X₂) = chiOn f (tens Y W S1.X₁) + chiOn f (tens Y W S1.X₃) :=
    eulerCharacteristic_tensorSheaf_add_of_shortExact_of_isProper ℂ f W r _ hS1 (e11 ▸ hO)
      (e12 ▸ hL) (e13 ▸ hpA) (tc _ (e11 ▸ hO)) (tc _ (e12 ▸ hL)) (tc _ (e13 ▸ hpA))
  have t2 : chiOn f (tens Y W S2.X₂) = chiOn f (tens Y W S2.X₁) + chiOn f (tens Y W S2.X₃) :=
    eulerCharacteristic_tensorSheaf_add_of_shortExact_of_isProper ℂ f W r _ hS2 (e21 ▸ hM)
      (e22 ▸ hO) (e23 ▸ hpO) (tc _ (e21 ▸ hM)) (tc _ (e22 ▸ hO)) (tc _ (e23 ▸ hpO))
  -- untensored sequences
  have u1 : chiOn f S1.X₂ = chiOn f S1.X₁ + chiOn f S1.X₃ :=
    @eulerCharacteristic_add_of_shortExact ℂ _ Y f _ _ hS1 (e11 ▸ hO) (e12 ▸ hL) (e13 ▸ hpA)
  have u2 : chiOn f S2.X₂ = chiOn f S2.X₁ + chiOn f S2.X₃ :=
    @eulerCharacteristic_add_of_shortExact ℂ _ Y f _ _ hS2 (e21 ▸ hM) (e22 ▸ hO) (e23 ▸ hpO)
  rw [e11, e12, e13] at t1 u1
  rw [e21, e22, e23] at t2 u2
  have p1 := chiOn_tensor_pushforward f i W r _ hA
  have p2 := chiOn_tensor_pushforward f i W r _ hOZ
  have q1 : chiOn f ((Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj L)) =
      chiOn (i ≫ f) ((Scheme.Modules.pullback i).obj L) :=
    eulerCharacteristic_pushforward_of_isClosedImmersion ℂ i f _ hA hpA
  have q2 : chiOn f ((Scheme.Modules.pushforward i).obj (SheafOfModules.unit Z.ringCatSheaf)) =
      chiOn (i ≫ f) (SheafOfModules.unit Z.ringCatSheaf) :=
    eulerCharacteristic_pushforward_of_isClosedImmersion ℂ i f _ hOZ hpO
  -- unitors
  have v1 : chiOn f (tens Y W (SheafOfModules.unit Y.ringCatSheaf)) = chiOn f W :=
    chiOn_congr f (Stacks.SheafOfModules.TensorPresentations.tensorSheafSwap Y.toRingedSpace _ _ ≪≫
      Stacks.SheafOfModules.Invertible.tensorProductLeftUnitor Y.presheaf Y.ringCatSheaf.property W)
  have v2 : chiOn (i ≫ f) (tens Z (SheafOfModules.unit Z.ringCatSheaf)
      ((Scheme.Modules.pullback i).obj W)) = chiOn (i ≫ f) ((Scheme.Modules.pullback i).obj W) :=
    chiOn_congr _ (Stacks.SheafOfModules.Invertible.tensorProductLeftUnitor Z.presheaf
      Z.ringCatSheaf.property _)
  have k := chiOn_tensor_sub_on_curve (i ≫ f) hdim ((Scheme.Modules.pullback i).obj L)
    ((Scheme.Modules.pullback i).obj W) r
  rw [p1] at t1
  rw [p2, v1] at t2
  rw [v1] at t1
  rw [v2] at t2
  rw [q1] at u1
  rw [q2] at u2
  linear_combination t1 - t2 + k - (r : ℤ) * u1 + (r : ℤ) * u2


/-- The monoidal structure whose right duals are the `dualModule`s. -/
noncomputable abbrev monY (Y : Scheme.{0}) :
    MonoidalCategory (Stacks.SheafOfModules.DerivedMonoidal.Mod Y.sheaf) :=
  SheafOfModules.monoidalCategorySheafTensor Y.sheaf

/-- The exact pairing `(A, A^∨)` of a finite locally free `A`. -/
noncomputable abbrev pairY (Y : Scheme.{0}) (A : Y.Modules)
    (hA : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} A) :
    @ExactPairing (Stacks.SheafOfModules.DerivedMonoidal.Mod Y.sheaf) _ (monY Y) A
      (Stacks.Duality.dualModule A) :=
  @HasRightDual.exact _ _ (monY Y) A (Stacks.Duality.hasRightDualOfFiniteLocallyFree A hA)

/-- `(A ⊗ B)^∨ ≅ B^∨ ⊗ A^∨` for finite locally free `A`, `B` (uniqueness of right duals). -/
noncomputable def dualTensorIso (Y : Scheme.{0}) (A B : Y.Modules)
    (hA : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} A)
    (hB : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} B)
    (hAB : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} (tens Y A B)) :
    Stacks.Duality.dualModule (tens Y A B) ≅
      tens Y (Stacks.Duality.dualModule B) (Stacks.Duality.dualModule A) :=
  @rightDualIso _ _ (monY Y) (tens Y A B) _ _ (pairY Y _ hAB)
    (@ExactPairing.tensor _ _ (monY Y) A B (Stacks.Duality.dualModule A)
      (Stacks.Duality.dualModule B) (pairY Y A hA) (pairY Y B hB))

/-- `L^∨ ⊗ L ≅ 𝒪` for invertible `L`. -/
noncomputable def dualTensorSelfIso (Y : Scheme.{0}) (L : Y.Modules)
    [Stacks.Ample.IsInvertibleModule Y L]
    (hL : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} L) :
    tens Y (Stacks.Duality.dualModule L) L ≅ SheafOfModules.unit Y.ringCatSheaf := by
  have : (@MonoidalCategory.tensorRight _ _ (monY Y) L).IsEquivalence :=
    Stacks.SheafOfModules.Invertible.tensorRightFunctor_isEquivalence Y.presheaf
      Y.ringCatSheaf.property L
  have := @ExactPairing.isIso_evaluation _ _ (monY Y) L (Stacks.Duality.dualModule L)
    (pairY Y L hL) this
  exact @asIso _ _ _ _ (@ExactPairing.evaluation _ _ (monY Y) L (Stacks.Duality.dualModule L)
    (pairY Y L hL)) this


section Surface

variable (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]

/-- **`χ(W ⊗ L) + χ(W ⊗ L⁻¹) - 2χ(W) = 2 r χ(L)`** for `W` locally free of rank `r`, on the
abelian surface with `χ(𝒪_X) = 0`, given a nonzero section of `L`. -/
theorem chi_secondDiff (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L)
    (hχ : ChiStructureZero X) (t : Γ(L, ⊤)) (ht : t ≠ 0)
    (W : X.left.Modules) (r : ℕ) [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} W r] :
    chi X (tens X.left W L) + chi X (tens X.left W (invL X L)) - 2 * chi X W =
      2 * (r : ℤ) * chi X L := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hdual := chi_invL X hdim L hamp
  obtain ⟨s, rfl⟩ : ∃ s : L.sections, s.eval (Opposite.op ⊤) = t :=
    ⟨_, Stacks.Divisors.sectionsOfTop_eval_top L t⟩
  have hs := AlgebraicGeometry.isRegularSection_of_eval_top_ne_zero L s ht
  have hLag : SheafOfModules.IsInvertible X.left.presheaf X.left.ringCatSheaf.2 L := inferInstance
  have hLst : Stacks.SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).2 hLag
  have : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} L 1 :=
    (Stacks.SheafOfModules.Scheme.isInvertible_iff_isFiniteLocallyFreeOfRank_one X.left L).1 hLst
  have hIst : Stacks.SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property
      (invL X L) :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 inferInstance
  have : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} (invL X L) 1 :=
    (Stacks.SheafOfModules.Scheme.isInvertible_iff_isFiniteLocallyFreeOfRank_one X.left _).1 hIst
  have hdimZ : topologicalKrullDim
      (AlgebraicGeometry.zeroScheme X.left L (s.eval (Opposite.op ⊤))).subscheme ≤ 1 := by
    rcases isEmpty_or_nonempty
      (AlgebraicGeometry.zeroScheme X.left L (s.eval (Opposite.op ⊤))).subscheme with h | h
    · have : IsEmpty (TopologicalSpace.IrreducibleCloseds
          (AlgebraicGeometry.zeroScheme X.left L (s.eval (Opposite.op ⊤))).subscheme) :=
        ⟨fun c => h.elim c.isIrreducible.nonempty.some⟩
      rw [topologicalKrullDim, Order.krullDim_eq_bot]; exact bot_le
    · exact (Stacks.Chow.topologicalKrullDim_zeroScheme_eq_of_ne_zero (k := ℂ) X.hom L _ ht
        (d := 1) (by rw [hdim]; rfl)).le
  obtain ⟨_, hS1⟩ := AlgebraicGeometry.shortExact_zeroScheme_of_isRegularSection X.left L s hs
  let : MonoidalCategory X.left.Modules :=
    Stacks.SheafOfModules.sheafTensorMonoidal X.left.sheaf.obj X.left.ringCatSheaf.property
  obtain ⟨f2, g2, w2, hS2⟩ :=
      AlgebraicGeometry.exists_shortExact_zeroScheme_unit_of_isRegularSection
    X.left L s hs (invL X L)
    (Stacks.SheafOfModules.Invertible.tensorPowerSuccIso X.left.presheaf X.left.ringCatSheaf.2 L
        (-1) ≪≫
      Stacks.SheafOfModules.Invertible.tensorPowerReindex X.left.presheaf X.left.ringCatSheaf.2 L
        (by norm_num : (-1 : ℤ) + 1 = 0))
  have key := chiOn_secondDiff X.hom
    (AlgebraicGeometry.zeroScheme X.left L (s.eval (Opposite.op ⊤))).subschemeι hdimZ L (invL X L)
    _ hS1 rfl rfl rfl _ hS2 rfl rfl rfl W r
  have h0 : chi X (SheafOfModules.unit X.left.ringCatSheaf) = 0 := hχ
  change chiOn X.hom (tens X.left W L) + chiOn X.hom (tens X.left W (invL X L)) -
    2 * chiOn X.hom W = 2 * (r : ℤ) * chiOn X.hom L
  change chiOn X.hom (SheafOfModules.unit X.left.ringCatSheaf) = 0 at h0
  change chiOn X.hom (invL X L) = chiOn X.hom L at hdual
  rw [key, hdual, h0]
  ring

/-- `L⁻¹ ⊗ L ≅ 𝒪`. -/
noncomputable def invLTensorIso (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] :
    tens X.left (invL X L) L ≅ SheafOfModules.unit X.left.ringCatSheaf :=
  Stacks.SheafOfModules.Invertible.tensorPowerSuccIso X.left.presheaf X.left.ringCatSheaf.2 L
      (-1) ≪≫
    Stacks.SheafOfModules.Invertible.tensorPowerReindex X.left.presheaf X.left.ringCatSheaf.2 L
      (by norm_num : (-1 : ℤ) + 1 = 0)

/-- `L⁻¹ ≅ L^∨`. -/
noncomputable def invLIsoDual (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
    (hL : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} L) :
    invL X L ≅ Stacks.Duality.dualModule L := by
  have : ((Stacks.SheafOfModules.Tensor.sheafTensor.{0, 0, 0, 0, 0}
      ⟨X.left.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ X.left.presheaf
        (forget₂ CommRingCat RingCat) X.left.ringCatSheaf.property⟩).flip.obj L).IsEquivalence :=
    Stacks.SheafOfModules.Invertible.tensorRightFunctor_isEquivalence X.left.presheaf
      X.left.ringCatSheaf.property L
  exact ((Stacks.SheafOfModules.Tensor.sheafTensor.{0, 0, 0, 0, 0}
      ⟨X.left.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ X.left.presheaf
        (forget₂ CommRingCat RingCat) X.left.ringCatSheaf.property⟩).flip.obj L).preimageIso
    (invLTensorIso X L ≪≫ (dualTensorSelfIso X.left L hL).symm)

/-- **`c₁(F^∨)·H = -c₁(F)·H`** for a finite locally free `F` on the abelian surface, given
`χ(𝒪_X) = 0` and a nonzero section of `L`. -/
theorem degH_dual (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L)
    (hχ : ChiStructureZero X) (t : Γ(L, ⊤)) (ht : t ≠ 0) (F : X.left.Modules)
    (hF : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} F) :
    degH X L (Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf F) = - degH X L F := by
  have hLag : SheafOfModules.IsInvertible X.left.presheaf X.left.ringCatSheaf.2 L := inferInstance
  have hLst : Stacks.SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).2 hLag
  have hL1 : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} L 1 :=
    (Stacks.SheafOfModules.Scheme.isInvertible_iff_isFiniteLocallyFreeOfRank_one X.left L).1 hLst
  have hLf : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} L :=
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree.{0, 0, 0} L 1
  have hFr : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} F (rk X F) :=
    @Scheme.Modules.isFiniteLocallyFreeOfRank_of_fiberRank_eq _ _ F hF (rk X F)
      (genericPoint X.left) (rk_eq_fiberRank X F).symm
  have hDr : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0}
      (Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf F) (rk X F) :=
    Stacks.AlgebraicGeometry.ReflexiveModules.isFiniteLocallyFreeOfRank_dualSheaf F _ hFr
  have hLFr : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} (tens X.left L F) (1 * rk X F) :=
    SheafOfModules.isFiniteLocallyFreeOfRank_tensorSheaf X.left L F 1 (rk X F)
  have hLFf : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} (tens X.left L F) :=
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree.{0, 0, 0} _
      (1 * rk X F)
  have sd := chi_secondDiff X hdim L hamp hχ t ht
    (Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf F) (rk X F)
  have c1 : chi X (Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf F) = chi X F :=
    chi_dual_eq X L hamp hdim F hF
  have c2 : chi X (Scheme.Modules.tensorProductModule X.left L
      (Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf F)) =
      chi X (tens X.left (Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf F) L) :=
    chi_congr X (Stacks.SheafOfModules.TensorPresentations.tensorSheafSwap X.left.toRingedSpace
      L _)
  have c3 : chi X (tens X.left (Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf F)
      (invL X L)) = chi X (Scheme.Modules.tensorProductModule X.left L F) := by
    have e := Stacks.SheafOfModules.Invertible.tensorProductIso X.left.presheaf
      X.left.ringCatSheaf.property
      (Iso.refl (Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf F)) (invLIsoDual X L hLf) ≪≫
      (dualTensorIso X.left L F hLf hF hLFf).symm
    exact (chi_congr X e).trans (chi_dual_eq X L hamp hdim _ hLFf)
  have hr := rk_dual X F hF
  unfold degH
  rw [hr, c1, c2]
  rw [c3] at sd
  linarith

/-- **The invariants of `E_{C,A} = (E^∨_{C,A})^∨`**: `rk E = rk E^∨`, `c₁(E)·H = -c₁(E^∨)·H`,
`χ(E) = χ(E^∨)`, for `E^∨` locally free (`isFiniteLocallyFree_lmDual_of_isLMData`). The nonzero
section is the one cutting out the curve. -/
theorem lmE_invariants (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L)
    (hχ : ChiStructureZero X) (t : Γ(L, ⊤)) [IsCurve ℂ (curveOf X L t)]
    {M : X.left.Modules} {h : ℕ} (s : Fin h → M.sections)
    (hF : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} (lmDual M s)) :
    rk X (lmE M s) = rk X (lmDual M s) ∧ degH X L (lmE M s) = - degH X L (lmDual M s) ∧
      chi X (lmE M s) = chi X (lmDual M s) :=
  ⟨rk_dual X _ hF, degH_dual X hdim L hamp hχ t (ne_zero_of_curve X hdim L t) _ hF,
    chi_dual_eq X L hamp hdim _ hF⟩

/-- `c₁(E_{C,A})·H = 2n` when `c₁(E^∨_{C,A})·H = -2n` (as in `LMConstruction`). -/
theorem degH_lmE (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L)
    (hχ : ChiStructureZero X) (t : Γ(L, ⊤)) [IsCurve ℂ (curveOf X L t)]
    {M : X.left.Modules} {h : ℕ} (s : Fin h → M.sections)
    (hF : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} (lmDual M s)) (n : ℕ)
    (hd : degH X L (lmDual M s) = -(2 * n : ℤ)) : degH X L (lmE M s) = 2 * n := by
  rw [(lmE_invariants X hdim L hamp hχ t s hF).2.1, hd, neg_neg]

end Surface

end AbelianPetri
