/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.LMStabilityProof
import StacksFrontier.AlgebraicGeometry.Modules.StalkMono
import StacksFrontier.AlgebraicGeometry.AffineBaseChange.Basic
import StacksFrontier.AlgebraicGeometry.Divisors.HartogsExtension.Basic
import StacksFrontier.AlgebraicGeometry.Descent.VectorBundleCodimensionOne
import StacksFrontier.AlgebraicGeometry.AmpleSectionConnected.StructureSheafDepth
import StacksFrontier.AlgebraicGeometry.IrreducibleDevissage.IntegralSupport
import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.CohenMacaulayDualizingComplex
import StacksFrontier.Topology.Dimension.DimensionLEOne
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.ClosedPoint
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.AmpleSmoothIrreducible

/-!
# `FlatInTrivial` is proved

A coherent subsheaf `G ⊆ 𝒪_X^m` with `c₁(G)·H = 0` lies in `W ⊗ 𝒪_X` for a constant `W` of
dimension `rk G` (`flatInTrivial_strong`: after an automorphism of `𝒪^m`, by induction on `m`
along the first coordinate; the kernel and coimage both have degree 0 by `TrivialSemistable`).
The base case is a Hartogs statement (`hartogsUnit`): an ideal `I ⊆ 𝒪_X` of degree 0 has
`𝒪/I` supported in dimension ≤ 0, hence at points of depth 2 (X normal of dimension 2), so every
map `I → 𝒪` extends to `𝒪` (Stacks 0E9I). `flatInTrivial`: X normal, proper over ℂ, of
dimension 2, L ample, χ(𝒪) = 0. `SurfaceBackground44`, `mainTheorem_of_44`: the theorem from 8
named statements.
-/


open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AbelianPetri


/-- Extension through a map that becomes iso after a left adjoint whose unit is iso at the
target. -/
theorem exists_comp_eq_of_adjunction {C D : Type*} [Category C] [Category D] {F : C ⥤ D}
    {G : D ⥤ C} (adj : F ⊣ G) {I O : C} (i : I ⟶ O) [IsIso (F.map i)] [IsIso (adj.unit.app O)]
    (φ : I ⟶ O) : ∃ ψ : O ⟶ O, i ≫ ψ = φ := by
  refine ⟨adj.unit.app O ≫ G.map (inv (F.map i) ≫ F.map φ) ≫ inv (adj.unit.app O), ?_⟩
  rw [← cancel_mono (adj.unit.app O)]
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  calc i ≫ adj.unit.app O ≫ G.map (inv (F.map i) ≫ F.map φ)
      = adj.unit.app I ≫ G.map (F.map i) ≫ G.map (inv (F.map i) ≫ F.map φ) := by
        rw [← Category.assoc, ← Category.assoc]
        congr 1
        exact adj.unit.naturality i
    _ = adj.unit.app I ≫ G.map (F.map φ) := by rw [← G.map_comp, IsIso.hom_inv_id_assoc]
    _ = φ ≫ adj.unit.app O := adj.unit_naturality φ


/-- The restriction of a mono to an open missing the support of its cokernel is iso. -/
theorem isIso_restrict_of_notMem_supp {Y : Scheme.{0}} {A B : Y.Modules} (f : A ⟶ B) [Mono f]
    (U : Y.Opens) (hU : ∀ x ∈ U, x ∉ SheafOfModules.supp (cokernel f)) :
    IsIso ((Scheme.Modules.restrictFunctor U.ι).map f) := by
  apply Stacks.AlgebraicGeometry.AffineBaseChange.isIso_of_isIso_stalk
  intro xU
  have hb := Scheme.Modules.bijective_stalkLinearMap_of_notMem_supp_cokernel f inferInstance
    (U.ι xU) (hU _ xU.2)
  have h1 : IsIso ((Scheme.Modules.toPresheaf Y ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (U.ι xU)).map f) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact hb
  let κ := Scheme.Modules.restrictStalkNatIso U.ι xU
  have hnat := κ.hom.naturality f
  have h2 : IsIso (κ.hom.app A ≫ (Scheme.Modules.toPresheaf Y ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (U.ι xU)).map f) := inferInstance
  rw [← hnat] at h2
  have : IsIso (κ.hom.app B) := ⟨⟨κ.inv.app B, κ.hom_inv_id_app B, κ.inv_hom_id_app B⟩⟩
  have h3 := IsIso.of_isIso_comp_right ((Scheme.Modules.restrictFunctor U.ι ⋙
    Scheme.Modules.toPresheaf _ ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} xU).map f)
    (κ.hom.app B)
  exact h3


/-- **Hartogs for maps into `𝒪`**: on a normal locally Noetherian scheme, if `i : I → 𝒪` is mono
and its cokernel is supported at points of codimension `≥ 2`, every `I → 𝒪` extends along `i`. -/
theorem exists_extend_of_codim_two {Y : Scheme.{0}} [IsLocallyNoetherian Y] [IsNormal Y]
    {I : Y.Modules} (i : I ⟶ structureModule Y) [Mono i]
    (h2 : ∀ x ∈ SheafOfModules.supp (cokernel i),
      (2 : WithBot ℕ∞) ≤ ringKrullDim (Y.presheaf.stalk x))
    (φ : I ⟶ structureModule Y) : ∃ ψ : structureModule Y ⟶ structureModule Y, i ≫ ψ = φ := by
  have hft : (structureModule Y).IsFiniteType := inferInstance
  have hcl := Scheme.Modules.isClosed_supp_cokernel i hft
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
  exact exists_comp_eq_of_adjunction (Scheme.Modules.pullbackPushforwardAdjunction U.ι) i φ




theorem topologicalKrullDim_mono_subset {α : Type*} [TopologicalSpace α] {S T : Set α}
    (h : S ⊆ T) : topologicalKrullDim S ≤ topologicalKrullDim T :=
  have hc : Topology.IsInducing (fun x : S => (x : α)) := Topology.IsInducing.subtypeVal
  ((Topology.IsInducing.of_comp_iff (Topology.IsInducing.subtypeVal (t := T))).1
    hc : Topology.IsInducing (Set.inclusion h)).topologicalKrullDim_le

/-- A support of dimension `1` has a top-dimensional integral component. -/
theorem nonempty_topDimIntegralSubscheme {Y : Scheme.{0}} (F : Y.Modules)
    (hcl : IsClosed (SheafOfModules.supp F))
    (h1 : topologicalKrullDim (SheafOfModules.supp F) = 1) :
    Nonempty (TopDimIntegralSubscheme F) := by
  obtain ⟨W, hW, hW1⟩ := Stacks.Duality.exists_mem_irreducibleComponents_one_le_topologicalKrullDim
    (T := SheafOfModules.supp F) (by rw [h1])
  let Z : Set Y := Subtype.val '' W
  have hWcl : IsClosed W := isClosed_of_mem_irreducibleComponents W hW
  have hZcl : IsClosed Z := hcl.isClosedMap_subtype_val W hWcl
  have hZirr : IsIrreducible Z := hW.1.image _ continuous_subtype_val.continuousOn
  have hZsub : Z ⊆ SheafOfModules.supp F := Subtype.coe_image_subset _ _
  have hle : topologicalKrullDim Z ≤ 1 := h1 ▸ topologicalKrullDim_mono_subset hZsub
  have hge : topologicalKrullDim W ≤ topologicalKrullDim Z := by
    let g : W → Z := fun w => ⟨w.1.1, w.1, w.2, rfl⟩
    have hg : Topology.IsInducing g := by
      refine (Topology.IsInducing.of_comp_iff Topology.IsInducing.subtypeVal).1 ?_
      have hc : Topology.IsInducing (fun w : W => (w.1.1 : Y)) :=
        Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
      exact hc
    exact hg.topologicalKrullDim_le
  have hZ1 : topologicalKrullDim Z = 1 := le_antisymm hle (hW1.trans hge)
  let Zc : TopologicalSpace.Closeds Y := ⟨Z, hZcl⟩
  let I := Scheme.IdealSheafData.vanishingIdeal Zc
  have hsupp : (I.support : Set Y) = Z := Scheme.IdealSheafData.coe_support_vanishingIdeal Zc
  open Stacks.AlgebraicGeometry.IrreducibleDevissage in
  refine ⟨⟨I, isIntegral_subscheme_vanishingIdeal_of_isIrreducible Zc hZirr, hsupp ▸ hZsub, ?_⟩⟩
  rw [← AlgebraicGeometry.topologicalKrullDim_support_eq I, hsupp, hZ1, h1]


section Torsion

variable {X : Over (Spec (.of ℂ))} [IsIntegral X.left] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]

omit [IsIntegral X.left] in
theorem chi_twist_sub_pos_of_supp_one [IsProper X.hom]
    (hamp : Scheme.Modules.IsAmple X.left L) {F : X.left.Modules} (hF : F.IsCoherent)
    (hd : topologicalKrullDim (SheafOfModules.supp F) = 1) :
    0 < chi X (Scheme.Modules.tensorProductModule X.left L F) - chi X F := by
  have := hF
  have hA : AlgebraicGeometry.SheafOfModules.IsInvertible X.left.presheaf
      X.left.ringCatSheaf.2 L := inferInstance
  let Lf : Fin 1 → X.left.Modules := fun _ => L
  have : ∀ j, AlgebraicGeometry.SheafOfModules.IsInvertible X.left.presheaf
      X.left.ringCatSheaf.2 (Lf j) := fun _ => hA
  obtain ⟨P, hP, hev⟩ :=
    exists_eulerPolynomial_sub_topDimComponents_totalDegree_lt ℂ X.hom Lf F
  have hconst : ∀ x y : Fin 1 → ℚ, MvPolynomial.eval x P = MvPolynomial.eval y P := by
    rcases hP with h | h
    · simp [h]
    · rw [hd] at h
      have h0 : P.totalDegree = 0 := by
        have h' : (P.totalDegree : WithBot ℕ∞) < ((1 : ℕ) : WithBot ℕ∞) := by exact_mod_cast h
        have := WithBot.coe_lt_coe.1 h'
        exact Nat.lt_one_iff.1 (by exact_mod_cast this)
      intro x y
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 h0]
      simp
  let n1 : Fin 1 → ℤ := Function.update 0 0 ((0 : Fin 1 → ℤ) 0 + 1)
  have e1 := hev n1
  have e0 := hev 0
  rw [hconst (fun j => (n1 j : ℚ)) (fun j => ((0 : Fin 1 → ℤ) j : ℚ)), e0] at e1
  have : IsNoetherian X.left :=
    Stacks.AlgebraicGeometry.ComponentDegrees.isNoetherian_of_isProper_over_field ℂ X.hom
  have hfin := finite_topDimIntegralSubscheme ℂ X.hom F
  let := Fintype.ofFinite (TopDimIntegralSubscheme F)
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype] at e1
  have hcomp : ∀ Z : TopDimIntegralSubscheme F,
      (0 : ℚ) < (componentTwistEulerCharacteristic ℂ X.hom Lf Z n1 : ℚ) -
        componentTwistEulerCharacteristic ℂ X.hom Lf Z 0 := by
    intro Z
    have hdimZ : topologicalKrullDim Z.1.subscheme = ((1 : ℕ) : WithBot ℕ∞) := by
      rw [Z.2.2.2, hd]; rfl
    have hpos := intersectionNumber_pos ℂ X.hom Z.1.subschemeι 1 hdimZ Lf (fun _ => hamp)
    have hsum : intersectionNumber ℂ X.hom Z.1.subschemeι 1 hdimZ.le Lf =
        ∑ T : Finset (Fin 1), (-1 : ℤ) ^ (1 - T.card) *
          componentTwistEulerCharacteristic ℂ X.hom Lf Z (fun j => if j ∈ T then 1 else 0) := by
      rw [intersectionNumber_eq_sum_eulerCharacteristic]
      exact Finset.sum_congr rfl fun T _ => rfl
    have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
    have hmem : (∅ : Finset (Fin 1)) ∉ ({{0}} : Finset (Finset (Fin 1))) := by decide
    have hz : (fun j : Fin 1 => if j ∈ (∅ : Finset (Fin 1)) then (1 : ℤ) else 0) = 0 := by
      funext j; simp
    have ho : (fun j : Fin 1 => if j ∈ ({0} : Finset (Fin 1)) then (1 : ℤ) else 0) = n1 := by
      funext j; fin_cases j; simp [n1]
    rw [huniv, Finset.sum_insert hmem, Finset.sum_singleton, hz, ho] at hsum
    simp only [Finset.card_empty, Finset.card_singleton] at hsum
    rw [hsum] at hpos
    norm_num at hpos
    have : (0 : ℤ) < componentTwistEulerCharacteristic ℂ X.hom Lf Z n1 -
        componentTwistEulerCharacteristic ℂ X.hom Lf Z 0 := by linarith
    exact_mod_cast this
  have hne : Nonempty (TopDimIntegralSubscheme F) := nonempty_topDimIntegralSubscheme F
    (Stacks.AlgebraicGeometry.DevissageNoetherian.isClosed_supp_of_isCoherent F hF) hd
  have hS : 0 < ∑ Z : TopDimIntegralSubscheme F,
      (Stacks.Chow.sheafMultiplicity F Z.genericPt : ℚ) *
        ((componentTwistEulerCharacteristic ℂ X.hom Lf Z n1 : ℚ) -
          componentTwistEulerCharacteristic ℂ X.hom Lf Z 0) :=
    Finset.sum_pos (fun Z _ => mul_pos
      (by exact_mod_cast (sheafMultiplicity_genericPt_pos ℂ X.hom F Z)) (hcomp Z))
      Finset.univ_nonempty
  simp only [mul_sub, Finset.sum_sub_distrib] at hS
  have iso1 : twistedSheaf F Lf n1 ≅ Scheme.Modules.tensorProductModule X.left L F :=
    twistedSheafUpdateIso F Lf 0 0 ≪≫
      ((Stacks.SheafOfModules.Tensor.sheafTensor _).mapIso (twistedSheafZeroIso F Lf)).app L ≪≫
      Stacks.SheafOfModules.TensorPresentations.tensorSheafSwap X.left.toRingedSpace F L
  have h1 : chi X (twistedSheaf F Lf n1) = chi X (Scheme.Modules.tensorProductModule X.left L F) :=
    chi_congr X iso1
  have h0 : chi X (twistedSheaf F Lf 0) = chi X F := chi_congr X (twistedSheafZeroIso F Lf)
  have q : ∀ (G : X.left.Modules) [G.IsCoherent],
      (eulerCharacteristic ℂ X.hom G : ℤ) = chi X G := fun _ _ => rfl
  rw [q, q, h1, h0] at e1
  have : (0 : ℚ) < (chi X (Scheme.Modules.tensorProductModule X.left L F) : ℚ) - chi X F := by
    linarith
  exact_mod_cast this


/-- A coherent rank-`0` sheaf with `c₁ · H = 0` is supported in dimension `≤ 0`. -/
theorem topologicalKrullDim_supp_le_zero [IsProper X.hom] [IsLocallyNoetherian X.left]
    (hdimX : topologicalKrullDim X.left = 2) (hamp : Scheme.Modules.IsAmple X.left L)
    {Q : X.left.Modules} (hQ : Q.IsCoherent) (hr : rk X Q = 0) (h0 : degH X L Q = 0) :
    topologicalKrullDim (SheafOfModules.supp Q) ≤ 0 := by
  have hlt := rank_lt_aleph0_of_isCoherent Q hQ
  have hr0 : Scheme.Modules.rank Q = 0 := by
    unfold rk at hr
    rcases Cardinal.toNat_eq_zero.1 hr with h | h
    · exact h
    · exact absurd h (not_le.2 hlt)
  have hgen : genericPoint X.left ∉ SheafOfModules.supp Q := by
    intro hm
    obtain ⟨a, ha⟩ := hm
    have hs : Subsingleton (Q.presheaf.stalk (genericPoint X.left)) := rank_zero_iff.1 hr0
    exact ha (@Subsingleton.elim _ hs _ _)
  have hcl := Stacks.AlgebraicGeometry.DevissageNoetherian.isClosed_supp_of_isCoherent Q hQ
  have hne : SheafOfModules.supp Q ≠ Set.univ := fun h => hgen (h ▸ Set.mem_univ _)
  have hdlt := topologicalKrullDim_lt_of_isClosed_ne_univ hcl hne (by rw [hdimX]; decide)
  rw [hdimX] at hdlt
  by_cases h1 : topologicalKrullDim (SheafOfModules.supp Q) = 1
  · have := chi_twist_sub_pos_of_supp_one L hamp hQ h1
    unfold degH at h0
    rw [hr] at h0
    simp at h0
    omega
  · exact le_zero_of_lt_two_of_ne_one _ hdlt h1

/-- A point of a closed set of dimension `≤ 0` on a surface has a local ring of dimension `2`. -/
theorem two_le_ringKrullDim_of_mem [IsProper X.hom]
    (hdimX : topologicalKrullDim X.left = 2) {S : Set X.left} (hS : IsClosed S)
    (h0 : topologicalKrullDim S ≤ 0) {x : X.left} (hx : x ∈ S) :
    (2 : WithBot ℕ∞) ≤ ringKrullDim (X.left.presheaf.stalk x) := by
  have hcS : IsClosed ({(⟨x, hx⟩ : S)} : Set S) :=
    Stacks.Topology.Dimension.isClosed_singleton_of_topologicalKrullDim_le_zero h0 _
  have hc : IsClosed ({x} : Set X.left) := by
    have := hS.isClosedMap_subtype_val _ hcS
    simpa using this
  rw [← AlgebraicGeometry.topologicalKrullDimAt_eq_krullDimOfRing_stalk ℂ X.left X.hom x hc,
    ← AlgebraicGeometry.topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible ℂ X.left
      X.hom x, hdimX]

end Torsion


/-- Hartogs-type factorization: a nonzero coherent `I ⊆ 𝒪_X` with `c₁(I)·H = 0` has every map
`I → 𝒪_X` extending to `𝒪_X`. -/
def HartogsUnit (X : Over (Spec (.of ℂ))) [IsIntegral X.left] (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] : Prop :=
  ∀ (I : X.left.Modules) (i : I ⟶ structureModule X.left), Mono i → I.IsCoherent →
    degH X L I = 0 → rk X I = 1 →
    ∀ φ : I ⟶ structureModule X.left, ∃ ψ : structureModule X.left ⟶ structureModule X.left,
      i ≫ ψ = φ

variable {X : Over (Spec (.of ℂ))} [IsIntegral X.left] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L]

theorem hartogs_trivial (hA : HartogsUnit X L) {I : X.left.Modules}
    (i : I ⟶ structureModule X.left) [Mono i] (hI : I.IsCoherent) (h0 : degH X L I = 0)
    (h1 : rk X I = 1) : ∀ (N : ℕ) (φ : I ⟶ trivialSheaf X.left N),
      ∃ ψ : structureModule X.left ⟶ trivialSheaf X.left N, i ≫ ψ = φ
  | 0, φ => ⟨0, (isZero_trivialSheaf_zero X.left).eq_of_tgt _ _⟩
  | N + 1, φ => by
    let e := trivialSheafSuccIso X.left N
    obtain ⟨ψ₁, h₁⟩ := hA I i inferInstance hI h0 h1 (φ ≫ e.hom ≫ biprod.fst)
    obtain ⟨ψ₂, h₂⟩ := hartogs_trivial hA i hI h0 h1 N (φ ≫ e.hom ≫ biprod.snd)
    refine ⟨biprod.lift ψ₁ ψ₂ ≫ e.inv, ?_⟩
    rw [← cancel_mono e.hom]
    apply biprod.hom_ext
    · simp [h₁]
    · simp [h₂]

/-- The coimage of a nonzero `p : G → 𝒪` has rank `1`. -/
theorem rk_coimage_eq_one [IsLocallyNoetherian X.left] (hU : UnitTorsionFree X) {G : X.left.Modules}
    (hG : G.IsCoherent)
    (p : G ⟶ structureModule X.left) (hp : p ≠ 0) : rk X (Abelian.coimage p) = 1 := by
  have hOc := Stacks.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent X.left
  have hK : (kernel p).IsCoherent := @SheafOfModules.kernel_isCoherent _ _ _ _ _ hG hOc p
  have hIc : (Abelian.coimage p).IsCoherent :=
    @SheafOfModules.cokernel_isCoherent _ _ _ _ _ hK hG (kernel.ι p)
  let i := Abelian.coimageImageComparison p ≫ Abelian.image.ι p
  have hpi : Abelian.coimage.π p ≫ i = p := Abelian.coimage_image_factorisation p
  have hQ : (cokernel i).IsCoherent := @SheafOfModules.cokernel_isCoherent _ _ _ _ _ hIc hOc i
  let S : ShortComplex X.left.Modules := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel i }
  have hrk := rankAdditive X S hS hIc hOc hQ
  change rk X (structureModule X.left) = rk X (Abelian.coimage p) + rk X (cokernel i) at hrk
  have h1 : rk X (structureModule X.left) = 1 := rk_unit
  by_contra hne
  have h0 : rk X (Abelian.coimage p) = 0 := by omega
  have hz := hU _ i inferInstance hIc h0
  exact hp (by rw [← hpi, hz.eq_of_src i 0, comp_zero])

/-- A map from `G` vanishing on the kernel of a nonzero `p : G → 𝒪` whose coimage has
degree `0` factors through `p`. -/
theorem factor_through_of_hartogs [IsProper X.hom] [IsLocallyNoetherian X.left]
    (hA : HartogsUnit X L) (hU : UnitTorsionFree X) {G : X.left.Modules} (hG : G.IsCoherent)
    (p : G ⟶ structureModule X.left) (hp : p ≠ 0) (hdeg : degH X L (Abelian.coimage p) = 0)
    (N : ℕ) (h : G ⟶ trivialSheaf X.left N) (hk : kernel.ι p ≫ h = 0) :
    ∃ ψ : structureModule X.left ⟶ trivialSheaf X.left N, p ≫ ψ = h := by
  have hOc := Stacks.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent X.left
  have hK : (kernel p).IsCoherent := @SheafOfModules.kernel_isCoherent _ _ _ _ _ hG hOc p
  have hIc : (Abelian.coimage p).IsCoherent :=
    @SheafOfModules.cokernel_isCoherent _ _ _ _ _ hK hG (kernel.ι p)
  let i := Abelian.coimageImageComparison p ≫ Abelian.image.ι p
  have hpi : Abelian.coimage.π p ≫ i = p := Abelian.coimage_image_factorisation p
  have hQ : (cokernel i).IsCoherent := @SheafOfModules.cokernel_isCoherent _ _ _ _ _ hIc hOc i
  let S : ShortComplex X.left.Modules := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel i }
  have hrk := rankAdditive X S hS hIc hOc hQ
  change rk X (structureModule X.left) = rk X (Abelian.coimage p) + rk X (cokernel i) at hrk
  have h1 : rk X (structureModule X.left) = 1 := rk_unit
  have hr1 : rk X (Abelian.coimage p) = 1 := by
    by_contra hne
    have h0 : rk X (Abelian.coimage p) = 0 := by omega
    have hz := hU _ i inferInstance hIc h0
    exact hp (by rw [← hpi, hz.eq_of_src i 0, comp_zero])
  let hbar : Abelian.coimage p ⟶ trivialSheaf X.left N := cokernel.desc _ h hk
  obtain ⟨ψ, hψ⟩ := hartogs_trivial hA i hIc hdeg hr1 N hbar
  refine ⟨ψ, ?_⟩
  rw [← hpi, Category.assoc, hψ]
  exact cokernel.π_desc _ _ _

/-- The strong form: a degree-`0` subsheaf of `𝒪^m` lies in the first summand of a
decomposition `𝒪^m ≅ 𝒪^k ⊞ T`, `k` its rank. -/
theorem flatInTrivial_strong [IsProper X.hom] [IsLocallyNoetherian X.left]
    (hA : HartogsUnit X L) (hTs : TrivialSemistable X L) (hT : TorsionDegreeNonneg X L)
    (hO : ChiStructureZero X) (hU : UnitTorsionFree X) :
    ∀ (m : ℕ) (G : X.left.Modules) (ι : G ⟶ trivialSheaf X.left m), Mono ι → G.IsCoherent →
      degH X L G = 0 →
      ∃ (k : ℕ) (T : X.left.Modules) (e : trivialSheaf X.left m ≅ trivialSheaf X.left k ⊞ T),
        ι ≫ e.hom ≫ biprod.snd = 0 ∧ k = rk X G := by
  have hOc := Stacks.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent X.left
  intro m
  induction m with
  | zero =>
    intro G ι hι hG _
    have hz : IsZero G := IsZero.of_mono ι (isZero_trivialSheaf_zero X.left)
    exact ⟨0, trivialSheaf X.left 0, isoBiprodZero (isZero_trivialSheaf_zero X.left),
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
    · -- `G ⊆ 𝒪^m`
      have hsm : Mono s := by
        have : Mono (ι ≫ e₀.hom) := inferInstance
        rw [hιe] at this
        refine Preadditive.mono_of_cancel_zero _ fun {T} u hu => ?_
        refine (cancel_mono (biprod.lift p s)).1 ?_
        apply biprod.hom_ext
        · simp [hp0]
        · simpa using hu
      obtain ⟨k, T, e₁, he₁, hk⟩ := ih G s hsm hG hG0
      refine ⟨k, structureModule X.left ⊞ T,
        e₀ ≪≫ biprod.mapIso (Iso.refl _) e₁ ≪≫ (biprod.associator _ _ _).symm ≪≫
          biprod.mapIso (biprod.braiding _ _) (Iso.refl T) ≪≫ biprod.associator _ _ _, ?_, hk⟩
      simp only [Iso.trans_hom, Category.assoc]
      rw [reassoc_of% hιe]
      apply biprod.hom_ext
      · simp [hp0]
      · simpa using he₁
    · obtain ⟨k, T, e₁, he₁, hk⟩ := ih (kernel p) q hq hK hK0
      have hk0 : kernel.ι p ≫ s ≫ e₁.hom ≫ biprod.snd = 0 := by simpa [q] using he₁
      obtain ⟨ψ', hψ'⟩ := factor_through_of_hartogs hA hU hG p hp0 hI0 m
        (s ≫ e₁.hom ≫ biprod.snd ≫ biprod.inr ≫ e₁.inv) (by simp [reassoc_of% hk0])
      have hψ : p ≫ (ψ' ≫ e₁.hom ≫ biprod.snd) = s ≫ e₁.hom ≫ biprod.snd := by
        simp [reassoc_of% hψ']
      have hr1 := rk_coimage_eq_one hU hG p hp0
      refine ⟨k + 1, T,
        e₀ ≪≫ biprod.mapIso (Iso.refl _) e₁ ≪≫ (biprod.associator _ _ _).symm ≪≫
          Biprod.unipotentUpper (-(biprod.fst ≫ ψ' ≫ e₁.hom ≫ biprod.snd)) ≪≫
          biprod.mapIso (trivialSheafSuccIso X.left k).symm (Iso.refl T), ?_, by omega⟩
      simp only [Iso.trans_hom, Category.assoc]
      rw [reassoc_of% hιe]
      simp only [biprod.mapIso_hom, Iso.refl_hom, Iso.symm_hom, biprod.associator_inv,
        Biprod.unipotentUpper_hom, biprod.map_snd, Category.comp_id, Biprod.ofComponents_snd,
        Preadditive.comp_neg, Preadditive.comp_add, biprod.lift_fst_assoc, biprod.lift_snd,
        biprod.map_fst_assoc, Category.id_comp, biprod.map_snd_assoc, biprod.lift_snd_assoc]
      rw [hψ, neg_add_cancel]


section Final

variable {X : Over (Spec (.of ℂ))} [IsIntegral X.left] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- **`HartogsUnit` holds** on a normal surface proper over `ℂ` with `L` ample and
`χ(𝒪_X) = 0`. -/
theorem hartogsUnit [IsProper X.hom] [IsLocallyNoetherian X.left] [IsNormal X.left]
    (hdimX : topologicalKrullDim X.left = 2) (hamp : Scheme.Modules.IsAmple X.left L)
    (hO : ChiStructureZero X) : HartogsUnit X L := by
  intro I i hi hI h0 h1 φ
  have hOc := Stacks.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent X.left
  have hQ : (cokernel i).IsCoherent := @SheafOfModules.cokernel_isCoherent _ _ _ _ _ hI hOc i
  let S : ShortComplex X.left.Modules := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel i }
  have hrk := rankAdditive X S hS hI hOc hQ
  have hdeg := degH_add_of_shortExact L hS hI hOc hQ hrk
  change rk X (structureModule X.left) = rk X I + rk X (cokernel i) at hrk
  change degH X L (structureModule X.left) = degH X L I + degH X L (cokernel i) at hdeg
  have hr1 : rk X (structureModule X.left) = 1 := rk_unit
  have hd0 : degH X L (structureModule X.left) = 0 := by
    rw [degH_unit, show chi X (SheafOfModules.unit X.left.ringCatSheaf) = 0 from hO]; rfl
  have hQr : rk X (cokernel i) = 0 := by omega
  have hQd : degH X L (cokernel i) = 0 := by omega
  have hdim := topologicalKrullDim_supp_le_zero L hdimX hamp hQ hQr hQd
  have hcl := Stacks.AlgebraicGeometry.DevissageNoetherian.isClosed_supp_of_isCoherent _ hQ
  exact exists_extend_of_codim_two i (fun x hx => two_le_ringKrullDim_of_mem hdimX hcl hdim hx) φ

/-- **`FlatInTrivial` from `HartogsUnit`.** -/
theorem flatInTrivial_of [IsProper X.hom] [IsLocallyNoetherian X.left]
    (hA : HartogsUnit X L) (hTs : TrivialSemistable X L) (hT : TorsionDegreeNonneg X L)
    (hO : ChiStructureZero X) (hU : UnitTorsionFree X) : FlatInTrivial X L := by
  intro m G ι hι hG h0
  obtain ⟨k, T, e, he, hk⟩ := flatInTrivial_strong hA hTs hT hO hU m G ι hι hG h0
  refine ⟨k, biprod.inl ≫ e.inv, ι ≫ e.hom ≫ biprod.fst, ?_, hk⟩
  rw [← cancel_mono e.hom]
  apply biprod.hom_ext
  · simp
  · simpa using he.symm

/-- **`FlatInTrivial` holds** on a normal surface proper over `ℂ`, `L` ample, `χ(𝒪_X) = 0`. -/
theorem flatInTrivial [IsProper X.hom] [IsLocallyNoetherian X.left] [IsNormal X.left]
    (hdimX : topologicalKrullDim X.left = 2) (hamp : Scheme.Modules.IsAmple X.left L)
    (hO : ChiStructureZero X) : FlatInTrivial X L :=
  flatInTrivial_of (hartogsUnit hdimX hamp hO)
    (trivialSemistable_of L (torsionDegreeNonneg L hdimX hamp) hO (unitTorsionFree X))
    (torsionDegreeNonneg L hdimX hamp) hO (unitTorsionFree X)

end Final


/-- The 8 named statements left: `SurfaceBackground43` without `FlatInTrivial`. -/
def SurfaceBackground44 (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ) : Prop :=
  DegreeDivisible X L ∧ BogomolovSemistable X L ∧ MukaiKernelHomogeneous X L ∧
    CanonicalMap X L ∧ Prop314 X L ∧ ExtensionStable X L ∧ Prop315 X L ∧
    InfinitesimalCriterion X L n

/-- **The thesis's theorem from 8 named statements.** -/
theorem mainTheorem_of_44
    (hX : ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
      topologicalKrullDim X.left = 2 →
      ∀ (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L],
      Scheme.Modules.IsAmple X.left L →
      ∀ n : ℕ, 2 ≤ n → Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n →
      (∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) →
      SurfaceBackground44 X L n) :
    MainTheorem :=
  mainTheorem_of_43 fun X _ _ hdim L _ hamp n hn hh0 hNS => by
    obtain ⟨hdiv, hBog, hM, hcan, h314, hext, h315, h1⟩ := hX X hdim L hamp n hn hh0 hNS
    have : IsProper X.hom := inferInstance
    have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
    have : Smooth X.hom := smooth_hom X
    have : IsNormal X.left := isNormal_of_smooth_over_field X.hom
    exact ⟨hdiv, hBog, flatInTrivial hdim hamp (chiStructureZero X hdim L hamp), hM, hcan,
      h314, hext, h315, h1⟩

end AbelianPetri
