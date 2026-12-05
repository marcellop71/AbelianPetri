/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.PencilFamily
import AbelianPetri.KLBaseChange
import AbelianPetri.HomCountProof
import StacksFrontier.AlgebraicGeometry.Perfect.FibreBettiNumbersCohomologyBaseChange
import StacksFrontier.AlgebraicGeometry.Perfect.ProperFlatDegreeZeroFibres
import StacksFrontier.AlgebraicGeometry.Modules.FiniteLocallyFreeTFAE
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
import StacksFrontier.AlgebraicGeometry.Modules.DualFiniteLocallyFree
import StacksFrontier.AlgebraicGeometry.TensorCoherence.Basic
import StacksFrontier.AlgebraicGeometry.CoherenceCriteria.Basic

/-!
# The incidence `{(x, l) : Hom(P_x, ker(φ - l q)) ≠ 0}` is closed

Part of the second proof for pencils in degree `g - 1` and of its higher-rank version
(`paper/degree-g-1.pdf`, Remark `rem:eigen` and Lemma `lem:gonal`: the eigenvalue `l` is read off
the closed incidence `Z ⊂ X × 𝔸¹`). Continues `PencilFamily.lean`, where `Ψ = p^*φ - T p^*q` on
`X × 𝔸¹` is onto, `ker Ψ` is flat over `𝔸¹`, of finite presentation, and restricts to
`ker(φ - l q)` over `l`.

## Proved here

`X : Over (Spec ℂ)` is an abelian variety (`[GrpObj X] [IsAbelianVariety ℂ X]`), `L` is
invertible, `E, Q` coherent, `φ, q : E → Q` with every `φ - l q` onto.

* `isFlatOver_tens`: tensoring with a finite locally free module keeps flatness over a base
  (stalkwise: `(A ⊗ G)_w ≅ A_w ⊗ G_w`, Stacks 01CB, `G_w` free, `flat_tensor_free`).
* The family: `W = (X × 𝔸¹) ×_{𝔸¹} (X × 𝔸¹) = X × X × 𝔸¹` (`incW`), the parameter projection
  `incP : W → X × 𝔸¹`, `(x, y, l) ↦ (x, l)`, the second projection `incQ`, `incM : W → X × X`,
  and `𝒢 = incQ^*(ker Ψ) ⊗ (incM^* M)^∨` (`incFamily`), `M` the Mumford bundle
  `μ^*L ⊗ pr₂^*L^∨`. `𝒢` is flat over `X × 𝔸¹` (`isFlatOver_incFamily`), coherent and of finite
  presentation (`isCoherent_incFamily`, `isFinitePresentation_incFamily`); `incP` is proper and
  of finite presentation (`finitePresentation_incP`), so `(incP, 𝒢)` satisfies the hypotheses of
  Stacks 0BDN (`isFlatFamily_incFamily`).
* The fibre over the `ℂ`-point `(a, l)` (`incPt`) is `X`, through `incSec` (`isPullback_incSec`),
  and `𝒢` restricts there to `ker(φ - l q) ⊗ P_a^∨` (`incFibreIso`, from `kerFibreIso`,
  `pullbackDualSheafIso`; `P_a = t_a^*L ⊗ L⁻¹` by `mumfordFibreIso`). Its global sections are
  `Hom(P_a, ker(φ - l q))` (`nontrivial_fibre_iff`, through `h0TwistLinearEquiv`).
* `one_le_fibreBetti_iff`: the degree-`0` fibre Betti number of `𝒢` at `(a, l)` is `≥ 1` iff
  there is a nonzero map `P_a → ker(φ - l q)` (base change of fibre Betti numbers along the
  `ℂ`-point, Stacks 0BDN (1), and `H⁰` of the fibre over `κ = ℂ`).
* `isClosed_incidence`: **the incidence is closed**: `Z = {s : β₀(s) ≥ 1}` is closed by upper
  semicontinuity (Stacks 0BDN (2)), and its `ℂ`-points `(a, l)` are exactly those with
  `Hom(P_a, ker(φ - l q)) ≠ 0`. `isClosed_incidence_lmE`: the same for the Lazarsfeld–Mukai pencil
  `E = E_{C,A}`, `Q = i_*(A^∨ ⊗ K_C)`, `q ≠ 0`, `φ ∉ ℂ q`.

Only the inequality `β₀ ≥ 1 ↔ Hom ≠ 0` is proved, not `β₀ = dim Hom(P_a, ker(φ - l q))` (the
two `ℂ`-structures are not compared; closedness needs only the inequality).

## Not proved here

* That the eigenvalue `l` is a regular function on the dual curve (Remark `rem:eigen`, step 3):
  the projection of `Z` to `X`, its fibres, and the morphism `D̃ → ℙ¹` of Lemma `lem:gonal`.
* Statements about non-closed points of `X × 𝔸¹` (only `ℂ`-points are identified).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory

namespace AbelianPetri.PencilIncidence

open PencilFamily

attribute [local instance] AlgebraicGeometry.modulesLinear

/-- A tensor product `M ⊗_B N` with `N` free over `B` is flat over `R` (through `φ : R → B`)
when `M` is. -/
theorem flat_tensor_free {R B M N : Type*} [CommRing R] [CommRing B] (φ : R →+* B)
    [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N] (hN : Module.Free B N)
    (h : @Module.Flat R M _ _ (Module.compHom M φ)) :
    @Module.Flat R (TensorProduct B M N) _ _ (Module.compHom _ φ) := by
  let _ : Module R M := Module.compHom M φ
  let _ : Module R (TensorProduct B M N) := Module.compHom _ φ
  let ι := Module.Free.ChooseBasisIndex B N
  let b := Module.Free.chooseBasis B N
  let e : TensorProduct B M N ≃ₗ[B] (ι →₀ M) :=
    (TensorProduct.congr (LinearEquiv.refl B M) b.repr).trans
      (TensorProduct.finsuppScalarRight B B M ι)
  let e' : TensorProduct B M N ≃ₗ[R] (ι →₀ M) :=
    { e.toAddEquiv with map_smul' := fun r x => e.map_smul (φ r) x }
  have : Module.Flat R (ι →₀ M) := by
    classical
    exact Module.Flat.of_linearEquiv (finsuppLEquivDirectSum R M ι)
  exact Module.Flat.of_linearEquiv e'

open Stacks.SheafOfModules.TensorStalkRingedSpace in
/-- **Tensoring with a finite locally free module keeps flatness over the base**, stalkwise:
`(A ⊗ G)_w ≅ A_w ⊗ G_w` (Stacks 01CB) and `G_w` is free. -/
theorem isFlatOver_tens {W S : Scheme.{0}} (f : W ⟶ S) (A G : W.Modules) [G.IsQuasicoherent]
    (hG : SheafOfModules.IsFiniteLocallyFree G) (hA : IsFlatOver f.toLRSHom.toShHom A) :
    IsFlatOver f.toLRSHom.toShHom (tens W A G) := by
  intro w
  have h42 := (Stacks.FiniteLocallyFree.ModuleTFAE.finiteLocallyFree_tfae G).out 4 2
  have hfree := (h42.1 hG).2 w
  let φ := (f.stalkMap w).hom
  have hA' : @Module.Flat _ (A.presheaf.stalk w) _ _ (Module.compHom _ φ) := hA w
  have hT := flat_tensor_free φ (M := grpStalk W.toRingedSpace A.val w)
    (N := grpStalk W.toRingedSpace G.val w) hfree hA'
  let e := tensorStalkIso W.toRingedSpace w A G
  let _ : Module (S.presheaf.stalk (f w)) (grpStalk W.toRingedSpace (tens W A G).val w) :=
    Module.compHom _ φ
  let _ : Module (S.presheaf.stalk (f w)) (TensorProduct (ringStalk W.toRingedSpace w)
    (grpStalk W.toRingedSpace A.val w) (grpStalk W.toRingedSpace G.val w)) := Module.compHom _ φ
  let e' : grpStalk W.toRingedSpace (tens W A G).val w ≃ₗ[S.presheaf.stalk (f w)]
      TensorProduct (ringStalk W.toRingedSpace w)
        (grpStalk W.toRingedSpace A.val w) (grpStalk W.toRingedSpace G.val w) :=
    { e.toAddEquiv with map_smul' := fun r x => e.map_smul (φ r) x }
  change @Module.Flat (S.presheaf.stalk (f w)) (grpStalk W.toRingedSpace (tens W A G).val w) _ _
    (Module.compHom _ φ)
  exact Module.Flat.of_linearEquiv e'


variable (X : Over (Spec (.of ℂ)))

/-- `X × X × 𝔸¹`, as `(X × 𝔸¹) ×_{𝔸¹} (X × 𝔸¹)`. -/
noncomputable abbrev incW : Scheme.{0} := pullback (famA X) (famA X)

/-- The parameter projection `W → X × 𝔸¹`, `(x, y, l) ↦ (x, l)`. -/
noncomputable abbrev incP : incW X ⟶ fam X := pullback.fst (famA X) (famA X)

/-- The second projection `W → X × 𝔸¹`, `(x, y, l) ↦ (y, l)`. -/
noncomputable abbrev incQ : incW X ⟶ fam X := pullback.snd (famA X) (famA X)

theorem incW_cond : incP X ≫ famX X ≫ X.hom = incQ X ≫ famX X ≫ X.hom := by
  have h := pullback.condition (f := famA X) (g := famA X)
  rw [pullback.condition (f := X.hom), ← Category.assoc, h, Category.assoc]

/-- `W → X × X`, `(x, y, l) ↦ (x, y)`. -/
noncomputable def incM : incW X ⟶ (X ⊗ X).left :=
  (lift (Over.homMk (U := Over.mk (incP X ≫ famX X ≫ X.hom)) (incP X ≫ famX X))
    (Over.homMk (U := Over.mk (incP X ≫ famX X ≫ X.hom)) (incQ X ≫ famX X)
      (by simpa using (incW_cond X).symm))).left

@[reassoc (attr := simp)]
theorem incM_fst : incM X ≫ (fst X X).left = incP X ≫ famX X := by
  rw [incM, ← Over.comp_left, lift_fst]
  rfl

@[reassoc (attr := simp)]
theorem incM_snd : incM X ≫ (snd X X).left = incQ X ≫ famX X := by
  rw [incM, ← Over.comp_left, lift_snd]
  rfl

section Family

open Stacks.AlgebraicGeometry.ReflexiveModules

variable {X} [GrpObj X] (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
  {E Q : X.left.Modules}

/-- `𝒫 = m^* M` on `W`, `M` the Mumford bundle: its fibre over `(x, l)` is `P_x`. -/
noncomputable abbrev mumfordPull : (incW X).Modules :=
  (Scheme.Modules.pullback (incM X)).obj (KL.mumfordBundle X L)

/-- **The incidence family** `𝒢 = q^*(ker Ψ) ⊗ 𝒫^∨` on `W`. -/
noncomputable def incFamily (φ q : E ⟶ Q) : (incW X).Modules :=
  tens (incW X) ((Scheme.Modules.pullback (incQ X)).obj (kernel (pencilFamily φ q)))
    (dualSheaf (mumfordPull L))

theorem isFiniteLocallyFree_mumfordPull :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} (mumfordPull L) :=
  have := KL.mumfordBundle_rank_one X L
  have := isFiniteLocallyFreeOfRank_pullback (incM X) (KL.mumfordBundle X L) 1
  AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree.{0, 0, 0}
    _ 1

theorem isFinitePresentation_dual_mumfordPull :
    (dualSheaf (mumfordPull L)).IsFinitePresentation :=
  Stacks.Chow.isFinitePresentation_of_isFiniteLocallyFree _
    (Stacks.AlgebraicGeometry.ReflexiveModules.isFiniteLocallyFree_dualSheaf _
      (isFiniteLocallyFree_mumfordPull L))

variable [LocallyOfFiniteType X.hom] [E.IsCoherent] [Q.IsCoherent]

omit [GrpObj X] [LocallyOfFiniteType X.hom] [E.IsCoherent] [Q.IsCoherent] in
theorem isLocallyNoetherian_incW [LocallyOfFiniteType X.hom] : IsLocallyNoetherian (incW X) :=
  LocallyOfFiniteType.isLocallyNoetherian (incP X ≫ famX X ≫ X.hom)

/-- **`𝒢` is flat over `X × 𝔸¹`** (through the parameter projection). -/
theorem isFlatOver_incFamily (φ q : E ⟶ Q) (h : ∀ l : ℂ, Epi (φ - l • q)) :
    IsFlatOver (incP X).toLRSHom.toShHom (incFamily L φ q) := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hE := Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent E
  have hQ := Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent Q
  have := hE.1
  have := hQ.1
  have hK := isFlatOver_kernel_pencilFamily hQ.2 φ q h
  have := isFinitePresentation_kernel_pencilFamily φ q
  have hKq : (kernel (pencilFamily φ q)).IsQuasicoherent :=
    isQuasicoherent_of_isFinitePresentation _
  have hA := @modulePullback_isFlatOver _ _ _ _ _ _ _ _
    (IsPullback.of_hasPullback (famA X) (famA X)).flip (kernel (pencilFamily φ q)) hKq hK
  have := isFinitePresentation_dual_mumfordPull L
  have : (dualSheaf (mumfordPull L)).IsQuasicoherent := isQuasicoherent_of_isFinitePresentation _
  exact isFlatOver_tens (incP X) _ _
    (Stacks.AlgebraicGeometry.ReflexiveModules.isFiniteLocallyFree_dualSheaf _
      (isFiniteLocallyFree_mumfordPull L)) hA

/-- **`𝒢` is coherent.** -/
theorem isCoherent_incFamily (φ q : E ⟶ Q) : (incFamily L φ q).IsCoherent := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have := isLocallyNoetherian_incW (X := X)
  have : IsLocallyNoetherian (fam X) :=
    LocallyOfFiniteType.isLocallyNoetherian (famX X ≫ X.hom)
  have := isCoherent_pullback (famX X) E
  have := isCoherent_pullback (famX X) Q
  have : (kernel (pencilFamily φ q)).IsCoherent :=
    CoherentAbelian.isCoherent_kernel (pencilFamily φ q)
  have h1 := isCoherent_pullback (incQ X) (kernel (pencilFamily φ q))
  have h2 : (dualSheaf (mumfordPull L)).IsCoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFinitePresentation _
      (isFinitePresentation_dual_mumfordPull L)
  exact @AlgebraicGeometry.SheafOfModules.tensorSheaf_isCoherent (incW X).toRingedSpace _ _ h1 h2

/-- **`𝒢` is of finite presentation.** -/
theorem isFinitePresentation_incFamily (φ q : E ⟶ Q) :
    (incFamily L φ q).IsFinitePresentation :=
  have := isCoherent_incFamily L φ q
  Stacks.AlgebraicGeometry.CoherentTFAE.isFinitePresentation_of_isCoherent' _

end Family

section Proper

variable [IsProper X.hom]

/-- `W → X × 𝔸¹` is proper. -/
instance isProper_incP : IsProper (incP X) := inferInstance

/-- `W → X × 𝔸¹` is of finite presentation. -/
theorem finitePresentation_incP : FinitePresentation (incP X) := by
  have : IsLocallyNoetherian (fam X) :=
    LocallyOfFiniteType.isLocallyNoetherian (famX X ≫ X.hom)
  exact finitePresentation_of_finiteType (incP X)

end Proper

section Points

variable {X}

/-- The `ℂ`-point `(a, l)` of `X × 𝔸¹`. -/
noncomputable def incPt (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (l : ℂ) : Spec (.of ℂ) ⟶ fam X :=
  pullback.lift a.left (aff1Pt l) (by
    have h : a.left ≫ X.hom = 𝟙 _ := Over.w a
    rw [h, aff1Pt_aff1Str]
    rfl)

/-- The fibre `X ≅ {a} × X × {l}` of `W → X × 𝔸¹` over `(a, l)`. -/
noncomputable def incSec (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (l : ℂ) : X.left ⟶ incW X :=
  pullback.lift (X.hom ≫ incPt a l) (PencilFamily.fibreSection X l) (by
    rw [Category.assoc, incPt, pullback.lift_snd, fibreSection_famA])

@[reassoc (attr := simp)]
theorem incSec_incP (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (l : ℂ) :
    incSec a l ≫ incP X = X.hom ≫ incPt a l :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem incSec_incQ (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (l : ℂ) :
    incSec a l ≫ incQ X = PencilFamily.fibreSection X l :=
  pullback.lift_snd _ _ _

/-- **The fibre of `W → X × 𝔸¹` over `(a, l)` is `X`.** -/
theorem isPullback_incSec (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (l : ℂ) :
    IsPullback (incSec a l) X.hom (incP X) (incPt a l) := by
  have hr : IsPullback (incQ X) (incP X) (famA X) (famA X) :=
    (IsPullback.of_hasPullback (famA X) (famA X)).flip
  refine IsPullback.of_right ?_ (incSec_incP a l) hr
  rw [incSec_incQ, incPt, pullback.lift_snd]
  exact isPullback_fibreSection l

theorem incSec_incM [GrpObj X] (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (l : ℂ) :
    incSec a l ≫ incM X = (KLVanish.fibreSection X a).left := by
  have hP : IsPullback (snd X X).left (fst X X).left X.hom X.hom :=
    (IsPullback.of_hasPullback X.hom X.hom).flip
  refine hP.hom_ext ?_ ?_
  · rw [Category.assoc, incM_snd, incSec_incQ_assoc, fibreSection_famX,
      KLVanish.fibreSection_snd]
  · rw [Category.assoc, incM_fst, incSec_incP_assoc, incPt, pullback.lift_fst,
      ← Over.comp_left, lift_fst, Over.comp_left, KLBaseChange.toUnit_left]

end Points

section Sections

open Opposite

/-- `H⁰` over a field is nonzero iff the module has a nonzero global section. -/
theorem nontrivial_cohomologyOverField_zero_iff {k : Type} [Field k] {Y : Scheme.{0}}
    (f : Y ⟶ Spec (.of k)) (F : Y.Modules) :
    Nontrivial (cohomologyOverField k f F 0) ↔
      Nontrivial ((SheafOfModules.evaluation Y.ringCatSheaf (op ⊤)).obj F) :=
  let e := (cohomologyOverFieldZeroIsoSections k f F).toLinearEquiv.toEquiv
  ⟨fun h => @Equiv.nontrivial _ _ e.symm h, fun h => @Equiv.nontrivial _ _ e h⟩

/-- Isomorphic modules have nonzero global sections together. -/
theorem nontrivial_sections_congr {Y : Scheme.{0}} {F F' : Y.Modules} (e : F ≅ F') :
    Nontrivial ((SheafOfModules.evaluation Y.ringCatSheaf (op ⊤)).obj F) ↔
      Nontrivial ((SheafOfModules.evaluation Y.ringCatSheaf (op ⊤)).obj F') :=
  let e' := ((SheafOfModules.evaluation Y.ringCatSheaf (op ⊤)).mapIso e).toLinearEquiv.toEquiv
  ⟨fun _ => e'.symm.nontrivial, fun _ => e'.nontrivial⟩

end Sections

section Fibre

open Opposite Stacks.AlgebraicGeometry.ReflexiveModules

variable {X} [GrpObj X] (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
  {E Q : X.left.Modules}

theorem isFiniteLocallyFree_fibre (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (l : ℂ) :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0}
      ((Scheme.Modules.pullback (incSec a l)).obj (mumfordPull L)) :=
  AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.pullback_scheme _ _
    (isFiniteLocallyFree_mumfordPull L)

/-- **The fibre of `𝒢` over `(a, l)`**: `ker(φ - l q) ⊗ (𝒫|_{a})^∨` on `X`, the restriction of
`𝒫` read through `𝟙^*` so that it is the shape of `h0TwistLinearEquiv`. -/
noncomputable def incFibreIso [E.IsQuasicoherent] [Q.IsQuasicoherent] [LocallyOfFiniteType X.hom]
    (hQ : Q.IsFiniteType) (φ q : E ⟶ Q) (h : ∀ l : ℂ, Epi (φ - l • q))
    (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (l : ℂ) :
    (Scheme.Modules.pullback (incSec a l)).obj (incFamily L φ q) ≅
      tens X.left (kernel (φ - l • q)) (dualSheaf ((Scheme.Modules.pullback (𝟙 X.left)).obj
        ((Scheme.Modules.pullback (incSec a l)).obj (mumfordPull L)))) :=
  KL.pullbackTensIso (incSec a l) _ _ ≪≫
    ((Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨X.left.toRingedSpace.presheaf, X.left.toRingedSpace.IsSheaf⟩).mapIso
        ((Scheme.Modules.pullbackComp (incSec a l) (incQ X)).app _ ≪≫
          (Scheme.Modules.pullbackCongr (incSec_incQ a l)).app _ ≪≫
          kerFibreIso hQ φ q h l)).app _ ≪≫
    ((Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨X.left.toRingedSpace.presheaf, X.left.toRingedSpace.IsSheaf⟩).obj _).mapIso
        (Stacks.FundamentalGroup.pullbackDualSheafIso (incSec a l) (mumfordPull L)
            (isFiniteLocallyFree_mumfordPull L) ≪≫
          ((Scheme.Modules.pullbackId X.left).app _).symm ≪≫
          Stacks.FundamentalGroup.pullbackDualSheafIso (𝟙 X.left) _
            (isFiniteLocallyFree_fibre L a l))

variable [IsAbelianVariety ℂ X]

/-- **Sections of the fibre are maps from `P_a`**: `H⁰(X, K ⊗ P_a^∨) ≠ 0` iff there is a nonzero
map `P_a = t_a^* L ⊗ L⁻¹ → K`, for `K = ker(φ - l q)` (`h0TwistLinearEquiv`, `mumfordFibreIso`). -/
theorem nontrivial_fibre_iff (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (l : ℂ) (K : X.left.Modules) :
    Nontrivial ((SheafOfModules.evaluation X.left.ringCatSheaf (op ⊤)).obj
      (tens X.left K (dualSheaf ((Scheme.Modules.pullback (𝟙 X.left)).obj
        ((Scheme.Modules.pullback (incSec a l)).obj (mumfordPull L)))))) ↔
      ∃ u : KLVanish.fibreBundle L a ⟶ K, u ≠ 0 := by
  let e := h0TwistLinearEquiv (𝟙 X.left) X.hom _ (isFiniteLocallyFree_fibre L a l) K
  obtain ⟨eM⟩ := KLVanish.mumfordFibreIso X L a
  let eP : (Scheme.Modules.pullback (incSec a l)).obj (mumfordPull L) ≅
      KLVanish.fibreBundle L a :=
    (Scheme.Modules.pullbackComp (incSec a l) (incM X)).app _ ≪≫
      (Scheme.Modules.pullbackCongr (incSec_incM a l)).app _ ≪≫ eM
  let eH := (eP.homCongr ((Scheme.Modules.pushforwardId X.left).app K))
  rw [← nontrivial_cohomologyOverField_zero_iff (𝟙 X.left ≫ X.hom)]
  rw [← nontrivial_iff_exists_ne (0 : KLVanish.fibreBundle L a ⟶ K)]
  let f := e.toEquiv.trans eH
  exact ⟨fun h => @Equiv.nontrivial _ _ f.symm h, fun h => @Equiv.nontrivial _ _ f h⟩

end Fibre

section Incidence

open Opposite Stacks.AlgebraicGeometry.ReflexiveModules

variable {X} [GrpObj X] [IsAbelianVariety ℂ X] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L] {E Q : X.left.Modules} [E.IsCoherent] [Q.IsCoherent]

/-- `(W → X × 𝔸¹, 𝒢)` satisfies the hypotheses of Stacks 0BDN. -/
theorem isFlatFamily_incFamily (φ q : E ⟶ Q) (h : ∀ l : ℂ, Epi (φ - l • q)) :
    FibreBetti.IsFlatFamily (incP X) (incFamily L φ q) :=
  ⟨finitePresentation_incP X, inferInstance, isFinitePresentation_incFamily L φ q,
    isFlatOver_incFamily L φ q h⟩

/-- **The degree-`0` fibre Betti number of `𝒢` at `(a, l)` is nonzero iff
`Hom(P_a, ker(φ - l q)) ≠ 0`.** -/
theorem one_le_fibreBetti_iff (φ q : E ⟶ Q) (h : ∀ l : ℂ, Epi (φ - l • q))
    (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (l : ℂ) :
    1 ≤ FibreBetti.fibreBetti (incP X) (incFamily L φ q) 0
        ((incPt a l).base (IsLocalRing.closedPoint ℂ)) ↔
      ∃ u : KLVanish.fibreBundle L a ⟶ kernel (φ - l • q), u ≠ 0 := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hQ := Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent Q
  have := (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent E).1
  have := hQ.1
  set pt : Spec (.of ℂ) := IsLocalRing.closedPoint ℂ
  have hfam := isFlatFamily_incFamily L φ q h
  have hpb := congrFun (FibreBetti.fibreBetti_pullback (isPullback_incSec a l) hfam 0) pt
  simp only [Function.comp_apply] at hpb
  rw [← hpb]
  have hfam' := FibreBetti.isFlatFamily_pullback (isPullback_incSec a l) hfam
  have hpt : IsClosed ({pt} : Set (Spec (.of ℂ))) := IsLocalRing.isClosed_singleton_closedPoint _
  let e := residueFieldIsoBase (𝟙 (Spec (.of ℂ))) pt hpt
  have hs : (Spec (.of ℂ)).fromSpecResidueField pt = Spec.map e.inv := by
    rw [SpecMap_residueFieldIsoBase_inv, Category.comp_id]
  have hsq : IsPullback (𝟙 X.left) (X.hom ≫ Spec.map e.hom) X.hom
      ((Spec (.of ℂ)).fromSpecResidueField pt) := by
    rw [hs]
    refine IsPullback.of_horiz_isIso ⟨?_⟩
    rw [Category.id_comp, Category.assoc, ← Spec.map_comp, e.inv_hom_id, Spec.map_id,
      Category.comp_id]
  have hb := ProperFlatFibreEulerCharacteristic.fibreBetti_eq_finrank_cohomologyOverField hfam'
    pt _ _ hsq 0
  rw [Nat.cast_zero] at hb
  rw [hb]
  have := isCoherent_incFamily L φ q
  have := isCoherent_pullback (incSec a l) (incFamily L φ q)
  have := isCoherent_pullback (𝟙 X.left) ((Scheme.Modules.pullback (incSec a l)).obj
    (incFamily L φ q))
  have : IsProper (Spec.map e.hom) := inferInstance
  have := finiteDimensional_cohomologyOverField_of_isProper ((Spec (.of ℂ)).residueField pt)
    (X.hom ≫ Spec.map e.hom)
    ((Scheme.Modules.pullback (𝟙 X.left)).obj ((Scheme.Modules.pullback (incSec a l)).obj
      (incFamily L φ q))) 0
  rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Module.finrank_pos_iff,
    nontrivial_cohomologyOverField_zero_iff,
    nontrivial_sections_congr ((Scheme.Modules.pullbackId X.left).app _ ≪≫
      incFibreIso L hQ.2 φ q h a l),
    nontrivial_fibre_iff]

/-- **The incidence `Z = {(x, l) : Hom(P_x, ker(φ - l q)) ≠ 0}` is closed in `X × 𝔸¹`**: it is
the locus where the degree-`0` fibre Betti number of `𝒢` is at least `1`, closed by upper
semicontinuity (Stacks 0BDN), and its `ℂ`-points are the pairs `(a, l)` with a nonzero map
`P_a → ker(φ - l q)`. -/
theorem isClosed_incidence (φ q : E ⟶ Q) (h : ∀ l : ℂ, Epi (φ - l • q)) :
    ∃ Z : Set (fam X), IsClosed Z ∧
      ∀ (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (l : ℂ),
        (incPt a l).base (IsLocalRing.closedPoint ℂ) ∈ Z ↔
          ∃ u : KLVanish.fibreBundle L a ⟶ kernel (φ - l • q), u ≠ 0 := by
  have hfam := isFlatFamily_incFamily L φ q h
  have := hfam.isFinitePresentation
  have hus := (FibreBetti.fibreBetti_baseChange_upperSemicontinuous_isLocallyConstructible
    (incP X) hfam.finitePresentation (incFamily L φ q) hfam.isFlatOver 0).2.1
  refine ⟨{s | 1 ≤ FibreBetti.fibreBetti (incP X) (incFamily L φ q) 0 s}, ?_,
    one_le_fibreBetti_iff L φ q h⟩
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro s hs
  exact (hus s 1 (Nat.lt_of_not_le hs)).mono fun x hx => Nat.not_le_of_lt hx

end Incidence

section LM

open Stacks.Zeta

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- **The incidence for the Lazarsfeld–Mukai pencil is closed**: for `E = E_{C,A}`,
`Q = i_*(A^∨ ⊗ K_C)`, `q ≠ 0` and `φ ∉ ℂq`, the set of `(x, l) ∈ X × 𝔸¹` with
`Hom(P_x, ker(φ - l q)) ≠ 0` is closed, as a set whose `ℂ`-points are those pairs. -/
theorem isClosed_incidence_lmE (hdim : topologicalKrullDim X.left = 2)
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
    (q φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hq : q ≠ 0) (hφ : ∀ c : ℂ, φ ≠ c • q) :
    ∃ Z : Set (fam X), IsClosed Z ∧
      ∀ (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (l : ℂ),
        (incPt a l).base (IsLocalRing.closedPoint ℂ) ∈ Z ↔
          ∃ u : KLVanish.fibreBundle L a ⟶ kernel (φ - l • q), u ≠ 0 := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : (lmE _ s).IsCoherent := KernelsEigen.isCoherent_lmE hdim hamp n hn hh0 hNS t D s hD hs
  have : (pushedLineBundle L t (K - D)).IsCoherent := pushedCoherent X L t (K - D)
  have h : ∀ l : ℂ, Epi (φ - l • q) := fun l => by
    have := (KernelsChiZero.pencil_kernel hdim hamp n hn hh0 hNS t D K hKc s hD hs q φ hq hφ 1
      (-l) (Or.inl one_ne_zero)).1
    rwa [one_smul, neg_smul, ← sub_eq_add_neg] at this
  exact isClosed_incidence L φ q h

end LM

end AbelianPetri.PencilIncidence
