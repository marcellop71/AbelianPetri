/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.EvalEpi

/-!
# `LMGeneration`, proved

`lmGeneration : LMGeneration X L` for `X` integral and proper over `ℂ`. With the basis `s` of
`H⁰(C, A)` from `exists_epi_evalMap`, the evaluation map `𝒪_X^h → i_* A` is onto, and its
kernel `E^∨_{C,A}` has no global sections: a global section is a morphism `u : 𝒪_X → 𝒪_X^h`
with `u ≫ ev = 0`; its coordinates `α_j ∈ Γ(X, 𝒪_X) = ℂ` (through the biproduct
decomposition of `𝒪_X^h`) satisfy `∑ α_j s_j = 0` in `H⁰(C, A)`, so they vanish
(`eq_zero_of_comp_freeHom`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Stacks.Zeta

namespace AbelianPetri

/-- A morphism out of `𝒪_Y` is linear: its value at `r` is `r` times its value at `1`. -/
theorem unit_app_eq_smul {Y : Scheme.{0}} {M : Y.Modules}
    (φ : SheafOfModules.unit Y.ringCatSheaf ⟶ M) (r : Y.ringCatSheaf.obj.obj (op ⊤)) :
    (φ.val.app (op ⊤)).hom r = r • (φ.val.app (op ⊤)).hom (1 : Y.ringCatSheaf.obj.obj (op ⊤)) := by
  have h := (φ.val.app (op ⊤)).hom.map_smul r (1 : Y.ringCatSheaf.obj.obj (op ⊤))
  refine Eq.trans ?_ h
  congr 1
  exact (mul_one r).symm

/-- Global values of a finite sum of morphisms of sheaves of modules. -/
theorem sum_val_app {Y : Scheme.{0}} {M N : Y.Modules} {ι : Type*} (t : Finset ι)
    (g : ι → (M ⟶ N)) (x : M.val.obj (op ⊤)) :
    ((∑ j ∈ t, g j).val.app (op ⊤)).hom x = ∑ j ∈ t, ((g j).val.app (op ⊤)).hom x := by
  classical
  induction t using Finset.induction_on with
  | empty => rfl
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

/-- **A morphism `𝒪_Y → 𝒪_Y^h` killed by the evaluation map of `s` is zero** when the global
values of the `s j` are linearly independent over `Γ(Y, 𝒪_Y)`. -/
theorem eq_zero_of_comp_freeHom {Y : Scheme.{0}} {M : Y.Modules} {h : ℕ}
    (s : Fin h → M.sections)
    (hs : ∀ a : Fin h → Γ(Y, ⊤), ∑ j, a j • (s j).eval (op ⊤) = 0 → a = 0)
    (u : structureModule Y ⟶ trivialSheaf Y h)
    (hu : u ≫ M.freeHomEquiv.symm s = 0) : u = 0 := by
  let f : Fin h → Y.Modules := fun _ => structureModule Y
  let e := biproduct.isoCoproduct f
  let p : Fin h → (trivialSheaf Y h ⟶ structureModule Y) :=
    fun j => e.inv ≫ biproduct.π f j
  let ι : Fin h → (structureModule Y ⟶ trivialSheaf Y h) := fun j => SheafOfModules.ιFree j
  have hι : ∀ j, biproduct.ι f j ≫ e.hom = ι j := fun j => by
    simp only [e, biproduct.isoCoproduct_hom, biproduct.ι_desc]; rfl
  have htot : ∑ j, p j ≫ ι j = 𝟙 _ := by
    have : ∑ j, p j ≫ ι j =
        e.inv ≫ (∑ j, biproduct.π f j ≫ biproduct.ι f j) ≫ e.hom := by
      rw [Preadditive.sum_comp, Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [p, Category.assoc, hι]
      exact Category.assoc _ _ _
    rw [this, biproduct.total, Category.id_comp, e.inv_hom_id]
    rfl
  let a : Fin h → (structureModule Y ⟶ structureModule Y) :=
    fun j => u ≫ p j
  have hu_sum : u = ∑ j, a j ≫ ι j := by
    conv_lhs => rw [← Category.comp_id u, ← htot]
    simp only [Preadditive.comp_sum, Category.assoc, a]
  let α : Fin h → Γ(Y, ⊤) := fun j => ((a j).val.app (op ⊤)).hom (1 : Y.ringCatSheaf.obj.obj (op ⊤))
  have key : ∀ j (φ : structureModule Y ⟶ M),
      ((a j ≫ φ).val.app (op ⊤)).hom (1 : Y.ringCatSheaf.obj.obj (op ⊤)) =
        α j • (φ.val.app (op ⊤)).hom (1 : Y.ringCatSheaf.obj.obj (op ⊤)) := fun j φ =>
    unit_app_eq_smul φ (α j)
  let F : trivialSheaf Y h ⟶ M := M.freeHomEquiv.symm s
  have hev : ∀ j, ((ι j ≫ F).val.app (op ⊤)).hom (1 : Y.ringCatSheaf.obj.obj (op ⊤)) =
      (s j).eval (op ⊤) := fun j => by
    have e1 := SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply (M.freeHomEquiv.symm s) j
    rw [Equiv.apply_symm_apply] at e1
    have e2 := congrArg (fun σ : M.sections => σ.val (op ⊤)) (M.unitHomEquiv.apply_symm_apply (s j))
    rw [e1] at e2
    exact e2
  have hcomp : u ≫ F = ∑ j, a j ≫ (ι j ≫ F) := by
    rw [hu_sum, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun j _ => Category.assoc _ _ _
  have hu' : u ≫ F = 0 := hu
  rw [hcomp] at hu'
  have hsum0 : ∑ j, α j • (s j).eval (op ⊤) = 0 := by
    have h1 : ((∑ j, a j ≫ (ι j ≫ F)).val.app (op ⊤)).hom
        (1 : Y.ringCatSheaf.obj.obj (op ⊤)) = 0 := by
      rw [hu']; rfl
    refine Eq.trans ?_ ((sum_val_app Finset.univ (fun j => a j ≫ ι j ≫ F)
      (1 : Y.ringCatSheaf.obj.obj (op ⊤))).symm.trans h1)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hev j, ← key j]
  have hα := hs α hsum0
  have ha : ∀ j, a j = 0 := fun j => by
    apply (SheafOfModules.unitHomEquiv _).injective
    apply Subtype.ext
    funext U
    have g : op (⊤ : Y.Opens) ⟶ U := (homOfLE (le_top : U.unop ≤ ⊤)).op
    rw [← ((SheafOfModules.unitHomEquiv _) (a j)).2 g,
      ← ((SheafOfModules.unitHomEquiv _) (0 : structureModule Y ⟶ structureModule Y)).2 g]
    congr 1
    exact (congrFun hα j).trans rfl
  rw [hu_sum]
  exact Finset.sum_eq_zero fun j _ => by rw [ha j, zero_comp]

/-- **A kernel with no global sections**: if the global values of `s` are linearly independent
over `Γ(X, 𝒪_X)`, the kernel of `𝒪_X^h → M` has no nonzero global section. -/
theorem subsingleton_sections_lmDual {X : Over (Spec (.of ℂ))} {M : X.left.Modules} {h : ℕ}
    (s : Fin h → M.sections)
    (hs : ∀ a : Fin h → Γ(X.left, ⊤), ∑ j, a j • (s j).eval (op ⊤) = 0 → a = 0) :
    Subsingleton Γ(lmDual M s, ⊤) := by
  let F : trivialSheaf X.left h ⟶ M := evalMap M s
  let K : X.left.Modules := lmDual M s
  let κ : K ⟶ trivialSheaf X.left h := kernel.ι F
  have hκF : κ ≫ F = 0 := kernel.condition F
  have hmono : Mono κ := equalizer.ι_mono
  have hzero : ∀ x : Γ(K, ⊤), x = 0 := by
    intro x
    let σ := sectionOfGlobalValue K x
    let v : structureModule X.left ⟶ K := K.unitHomEquiv.symm σ
    have hv : v ≫ κ = 0 :=
      eq_zero_of_comp_freeHom s hs _ (by
        change (v ≫ κ) ≫ F = 0
        rw [Category.assoc, hκF, comp_zero])
    have hv0 : v = 0 := (cancel_mono κ).1 (hv.trans zero_comp.symm)
    have hσ : σ = K.unitHomEquiv v := (K.unitHomEquiv.apply_symm_apply σ).symm
    have hx : x = σ.eval (op ⊤) := (sectionOfGlobalValue_eval_top K x).symm
    rw [hx, hσ, hv0]
    rfl
  exact ⟨fun x y => (hzero x).trans (hzero y).symm⟩

variable (X : Over (Spec (.of ℂ))) [IsIntegral X.left] [IsProper X.hom] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]

omit [Stacks.Ample.IsInvertibleModule X.left L] in
/-- **`LMGeneration`, proved** (Costruzione, p. 8): for `A = 𝒪_C(D)` base point free on a smooth
`C ∈ |L|`, `h⁰(A) > 0`, and a basis of `H⁰(C, A)` makes `𝒪_X^h → i_* A` onto with
`H⁰(E^∨_{C,A}) = 0`. -/
theorem lmGeneration : LMGeneration X L := by
  intro t _ _ _ _ D hD
  obtain ⟨hpos, s, hepi, hlin⟩ := exists_epi_evalMap L t D hD
  refine ⟨hpos, s, hepi, ?_⟩
  have hiso : IsIso ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ X.hom.appTop) :=
    isIso_globalSections_of_isAlgClosed ℂ X.hom
  have hbij := ConcreteCategory.bijective_of_isIso ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ X.hom.appTop)
  have hs : ∀ a : Fin (h0 (curveOf X L t) D) → Γ(X.left, ⊤),
      ∑ j, a j • (s j).eval (op ⊤) = 0 → a = 0 := by
    intro a ha
    choose c hc using fun j => hbij.2 (a j)
    have hc' : a = fun j => ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ X.hom.appTop) (c j) :=
      funext fun j => (hc j).symm
    subst hc'
    have h0 := hlin c ha
    subst h0
    funext j
    exact map_zero _
  have hsub := subsingleton_sections_lmDual s hs
  have : Subsingleton (cohomologyOverField ℂ X.hom (lmDual _ s) 0) :=
    @Function.Injective.subsingleton _ _ _
      (cohomologyOverFieldZeroIsoSections ℂ X.hom (lmDual _ s)).toLinearEquiv.injective hsub
  exact Module.finrank_zero_of_subsingleton

/-- The 13 named statements that remain, `LMGeneration` being proved. -/
def SurfaceBackground39 (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ) : Prop :=
  DegreeDivisible X L ∧ BogomolovSemistable X L ∧ FlatInTrivial X L ∧ ChiStructureZero X ∧
    LMStableE X L n ∧ ImageOnCurve X L ∧ MukaiKernelHomogeneous X L ∧ CanonicalMap X L ∧
    Prop314 X L ∧ ExtensionStable X L ∧ Prop315 X L ∧ HomCount X L ∧
    InfinitesimalCriterion X L n

/-- **The thesis's theorem from 13 named statements**: `mainTheorem_of_38` with
`LMGeneration` proved (`lmGeneration`). -/
theorem mainTheorem_of_39
    (hX : ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
      topologicalKrullDim X.left = 2 →
      ∀ (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L],
      Scheme.Modules.IsAmple X.left L →
      ∀ n : ℕ, 2 ≤ n → Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n →
      (∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) →
      SurfaceBackground39 X L n) :
    MainTheorem :=
  mainTheorem_of_38 fun X _ _ hdim L _ hamp n hn hh0 hNS => by
    obtain ⟨hdiv, hBog, hF, hO, hE, hImg, hM, hcan, h314, hext, h315, hcount, h1⟩ :=
      hX X hdim L hamp n hn hh0 hNS
    exact ⟨hdiv, hBog, lmGeneration X L, hF, hO, hE, hImg, hM, hcan, h314, hext, h315,
      hcount, h1⟩

end AbelianPetri
