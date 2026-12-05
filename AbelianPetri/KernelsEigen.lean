/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.KernelsChiZero
import AbelianPetri.Pareschi.Delta
import AbelianPetri.Pareschi.EpsPush

/-!
# The eigenvalue step: the function `λ : D_B ∖ {0} → 𝔸¹`

The second step of the second proof for pencils in degree `g - 1` (`paper/degree-g-1.pdf`,
section "A second proof for pencils, by kernels"), after `KernelsChiZero.lean`. As there,
`E = E_{C,A}`, `Q = i_*(A^∨ ⊗ K_C)`, `q : E → Q` is the canonical map with kernel `𝒪_X^m`, and
`φ : E → Q` is any map. For `P ∈ Pic⁰(X)` nontrivial with `Hom(P, E) ≠ 0` (a point of `D_B ∖ {0}`,
`B = A^∨ ⊗ K_C`: by `KernelsChiZero.h0_twist_pos_of_hom_picZero` such a `P` has
`H⁰(C, B ⊗ (P|_C)^∨) ≠ 0`), the pencil `φ - l q` has a member that kills a nonzero map `P → E`.

## Proved here

Nothing in this file uses `deg A = g - 1` or `h⁰(A) = 2`; the general statements are for any
exact `0 → 𝒪_X^m → E → Q → 0` on the abelian surface.

* `bijective_rightComp_of_picZero`: for `P ∈ Pic⁰(X)` nontrivial, composition with `q` is a
  linear isomorphism `q_* : Hom(P, E) → Hom(P, Q)`. Injective because `Hom(P, 𝒪_X^m) = 0`
  (`KernelsChiZero.comp_ne_zero_of_picZero`). Onto (`exists_lift_of_picZero`) because
  `Ext¹(P, 𝒪_X^m) = H¹(P⁻¹)^m = 0` (`KLVanish.hi_eq_zero`); the project has no `Ext`, so the
  lifting is done after the twist by `P⁻¹`, an equivalence: `P → Q` becomes a section of
  `Q ⊗ P⁻¹`, which lifts to `E ⊗ P⁻¹` by the connecting map of `Delta.exact_conn`
  (`exists_unit_lift`), `H¹(𝒪_X^m ⊗ P⁻¹)` being `0` (`subsingleton_cohomology_map_trivialSheaf`).
* `exists_eigen_of_shortExact`, `exists_eigen`: **the eigenvalue step.** `Hom(P, E)` is finite
  dimensional (`E` coherent, `X` proper), so if it is nonzero the endomorphism `q_*⁻¹ ∘ φ_*` has
  an eigenvalue `l` (`ℂ` is algebraically closed): a nonzero `u : P → E` with
  `u ≫ (φ - l • q) = 0`, that is, a nonzero map `P → ker(φ - l q)`
  (`exists_kernel_hom_ne_zero`).
* `eigen_unique`, `existsUnique_eigen_of_finrank_eq_one`: a nonzero `u : P → E` is killed by
  `φ - l q` for at most one `l` (two would give `u ≫ q = 0`); so when `dim Hom(P, E) = 1` there is
  exactly one `l = λ(P)` with `Hom(P, E) ≫ (φ - l q) = 0`. `finrank_hom_eq_of_picZero`:
  `dim Hom(P, E) = dim Hom(P, Q)`.

## Not proved here

* That `λ` is a function on `D_B ∖ {0}` in the sense of algebraic geometry (a morphism to `𝔸¹`,
  or even a constructible function): here `λ(P)` is defined pointwise, for each `P` separately,
  and only where `dim Hom(P, E) = 1`. The project has no family of the `P ∈ Pic⁰(X)` over the
  dual abelian surface to state it with.
* The identification `dim Hom(P, Q) = h⁰(C, B ⊗ (P|_C)^∨)` as an equality of dimensions for the
  `ℂ`-structure used here: `HomCountProof.h0TwistLinearEquiv` is linear for
  `Scheme.Modules.linearOverBase`, this file works with `AlgebraicGeometry.modulesLinear` (as
  `KernelsChiZero.lean`), and the two structures are not identified in the project. Positivity
  is `KernelsChiZero.h0_twist_pos_of_hom_picZero`.
* Everything after the eigenvalue step: that `ker(φ - l q)` is an extension of two elements of
  `Pic⁰(X)`, and the conclusion `φ ∈ ℂ q` (see `KernelsChiZero.lean`, "Not proved here").
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Zeta

namespace AbelianPetri
namespace KernelsEigen

section Lift

/-- Sections lift along an epimorphism whose kernel has no `H¹`. -/
theorem exists_unit_lift {Y : Scheme.{0}} (g : Y ⟶ Spec (.of ℂ)) {S : ShortComplex Y.Modules}
    (hS : S.ShortExact) (h1 : Subsingleton (cohomologyOverField ℂ g S.X₁ 1))
    (c : structureModule Y ⟶ S.X₃) : ∃ b : structureModule Y ⟶ S.X₂, b ≫ S.g = c := by
  have hsurj : Function.Surjective (cohomologyOverFieldMap ℂ g S.g 0).hom := fun y =>
    (Delta.exact_conn ℂ g hS 0 y).1 (Subsingleton.elim _ _)
  have hΓ := (EpsPush.surjective_h0_iff_gamma g S.g).1 hsurj
  obtain ⟨y, hy⟩ := hΓ ((S.X₃.unitHomEquiv c).val (Opposite.op ⊤))
  obtain ⟨σ, hσ⟩ := (bijective_sections_eval_top S.X₂).2 y
  have hb : S.X₂.unitHomEquiv (S.X₂.unitHomEquiv.symm σ) = σ := Equiv.apply_symm_apply _ _
  refine ⟨S.X₂.unitHomEquiv.symm σ, S.X₃.unitHomEquiv.injective ?_⟩
  refine (SheafOfModules.unitHomEquiv_comp_apply (S.X₂.unitHomEquiv.symm σ) S.g).trans ?_
  refine (bijective_sections_eval_top S.X₃).1 ?_
  exact (congrArg (fun s : S.X₂.sections => S.g.val.app (Opposite.op ⊤) (s.val (Opposite.op ⊤)))
    hb).trans ((congrArg (fun z => S.g.val.app (Opposite.op ⊤) z) hσ).trans hy)

/-- An equivalence carries `𝒪^m` to an object whose `Hⁱ` vanishes when that of the image of
`𝒪` does. -/
theorem subsingleton_cohomology_map_trivialSheaf {Y : Scheme.{0}} (g : Y ⟶ Spec (.of ℂ))
    (F : Y.Modules ⥤ Y.Modules) [F.IsEquivalence] (i : ℕ)
    (h : Subsingleton (cohomologyOverField ℂ g (F.obj (structureModule Y)) i)) (m : ℕ) :
    Subsingleton (cohomologyOverField ℂ g (F.obj (trivialSheaf Y m)) i) := by
  have : F.Additive := Functor.additive_of_preserves_binary_products F
  have := preservesBinaryBiproducts_of_preservesBinaryProducts F
  induction m with
  | zero =>
    have hZ : IsZero (F.obj (trivialSheaf Y 0)) := F.map_isZero (isZero_trivialSheaf_zero Y)
    have h0 : IsZero (((SheafOfModules.evaluation Y.ringCatSheaf (Opposite.op ⊤)).rightDerived
        i).obj (F.obj (trivialSheaf Y 0))) := Functor.map_isZero _ hZ
    have hs := ModuleCat.isZero_iff_subsingleton.1 h0
    exact hs
  | succ k ih =>
    let e : F.obj (trivialSheaf Y (k + 1)) ≅ F.obj (structureModule Y) ⊞ F.obj (trivialSheaf Y k) :=
      F.mapIso (trivialSheafSuccIso Y k) ≪≫ F.mapBiprod _ _
    obtain ⟨e'⟩ := nonempty_cohomologyOverField_biprod_linearEquiv ℂ g
      (F.obj (structureModule Y)) (F.obj (trivialSheaf Y k)) i
    have : Subsingleton (cohomologyOverField ℂ g
        (F.obj (structureModule Y) ⊞ F.obj (trivialSheaf Y k)) i) := e'.toEquiv.subsingleton
    exact (cohomologyOverFieldIso ℂ g e i).toLinearEquiv.toEquiv.subsingleton

/-- Lifting through an equivalence: let `0 → 𝒪^m → E → Q → 0` be exact and `F` an equivalence
with `F P ≅ 𝒪` and `H¹(F 𝒪) = 0`. Then every `P → Q` lifts to `E`. -/
theorem exists_lift_of_equivalence {Y : Scheme.{0}} (g : Y ⟶ Spec (.of ℂ))
    (F : Y.Modules ⥤ Y.Modules) [F.IsEquivalence] {P E Q : Y.Modules} {m : ℕ}
    (e : F.obj P ≅ structureModule Y)
    (h : Subsingleton (cohomologyOverField ℂ g (F.obj (structureModule Y)) 1))
    (ι : trivialSheaf Y m ⟶ E) (q : E ⟶ Q) (w : ι ≫ q = 0)
    (hS : (ShortComplex.mk ι q w).ShortExact) (v : P ⟶ Q) : ∃ u : P ⟶ E, u ≫ q = v := by
  have hm := subsingleton_cohomology_map_trivialSheaf g F 1 h m
  have hS' : ((ShortComplex.mk ι q w).map F).ShortExact := hS.map_of_exact F
  obtain ⟨b, hb⟩ := exists_unit_lift g hS' hm (e.inv ≫ F.map v)
  refine ⟨F.preimage (e.hom ≫ b), F.map_injective ?_⟩
  have hb' : b ≫ F.map q = e.inv ≫ F.map v := hb
  rw [F.map_comp, F.map_preimage, Category.assoc, hb', Iso.hom_inv_id_assoc]

end Lift

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

attribute [local instance] AlgebraicGeometry.modulesLinear

section PicZero

open KLVanish DegDiv ExceptionalCurveContraction

/-- **`q_*` is onto.** Let `0 → 𝒪_X^m → E → Q → 0` be exact and `P ∈ Pic⁰(X)` nontrivial. Every
`v : P → Q` lifts to `E`: after the twist by `P⁻¹` it is a section of `Q ⊗ P⁻¹`, and
`H¹((P⁻¹)^m) = 0` (`KLVanish.hi_eq_zero`). This is `Ext¹(P, 𝒪_X^m) = 0`. -/
theorem exists_lift_of_picZero (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (P : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P]
    (hp : cls P ∈ Faltings.picZero ℂ X) (hne : cls P ≠ 0) {E Q : X.left.Modules} {m : ℕ}
    (ι : trivialSheaf X.left m ⟶ E) (q : E ⟶ Q) (w : ι ≫ q = 0)
    (hS : (ShortComplex.mk ι q w).ShortExact)
    (v : P ⟶ Q) : ∃ u : P ⟶ E, u ≫ q = v := by
  have := isInvertibleModule_invL P
  have : IsProper X.hom := inferInstance
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  let F : X.left.Modules ⥤ X.left.Modules := KL.tensR X.left (invL X P)
  have : F.IsEquivalence :=
    Stacks.SheafOfModules.Invertible.tensorRightFunctor_isEquivalence X.left.presheaf
      X.left.ringCatSheaf.property (invL X P)
  let e₁ : F.obj P ≅ structureModule X.left :=
    Stacks.SheafOfModules.TensorPresentations.tensorSheafSwap X.left.toRingedSpace P (invL X P) ≪≫
      invLTensorIso X P
  let e₂ : F.obj (structureModule X.left) ≅ invL X P := KL.unitTensIso X.left (invL X P)
  have hfd : FiniteDimensional ℂ (cohomologyOverField ℂ X.hom (invL X P) 1) := by
    have := invL_isCoherent X P
    exact finiteDimensional_cohomologyOverField_of_isProper ℂ X.hom _ 1
  have h1 : Subsingleton (cohomologyOverField ℂ X.hom (invL X P) 1) :=
    Module.finrank_zero_iff.1 (hi_eq_zero hdim L hamp hNS (invL X P)
      (by rw [cls_invL]; exact neg_mem hp) (by rw [cls_invL]; exact neg_ne_zero.2 hne) 1)
  have h1' : Subsingleton (cohomologyOverField ℂ X.hom (F.obj (structureModule X.left)) 1) :=
    (cohomologyOverFieldIso ℂ X.hom e₂ 1).toLinearEquiv.toEquiv.subsingleton
  exact exists_lift_of_equivalence X.hom F e₁ h1' ι q w hS v

/-- **`q_* : Hom(P, E) → Hom(P, Q)` is a linear isomorphism**, for `0 → 𝒪_X^m → E → Q → 0` exact
and `P ∈ Pic⁰(X)` nontrivial: injective because `Hom(P, 𝒪_X^m) = 0`
(`KernelsChiZero.comp_ne_zero_of_picZero`), onto because `H¹((P⁻¹)^m) = 0`
(`exists_lift_of_picZero`). -/
theorem bijective_rightComp_of_picZero (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (P : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P]
    (hp : cls P ∈ Faltings.picZero ℂ X) (hne : cls P ≠ 0) {E Q : X.left.Modules} {m : ℕ}
    (ι : trivialSheaf X.left m ⟶ E) (q : E ⟶ Q) (w : ι ≫ q = 0)
    (hS : (ShortComplex.mk ι q w).ShortExact) :
    Function.Bijective (Linear.rightComp ℂ P q) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun u hu => ?_, fun v => ?_⟩
  · by_contra h
    exact KernelsChiZero.comp_ne_zero_of_picZero hdim hamp hNS P hp hne ι q w hS u h hu
  · exact exists_lift_of_picZero hdim hamp hNS P hp hne ι q w hS v

/-- `dim Hom(P, E) = dim Hom(P, Q)` for `0 → 𝒪_X^m → E → Q → 0` exact and `P ∈ Pic⁰(X)`
nontrivial. -/
theorem finrank_hom_eq_of_picZero (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (P : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P]
    (hp : cls P ∈ Faltings.picZero ℂ X) (hne : cls P ≠ 0) {E Q : X.left.Modules} {m : ℕ}
    (ι : trivialSheaf X.left m ⟶ E) (q : E ⟶ Q) (w : ι ≫ q = 0)
    (hS : (ShortComplex.mk ι q w).ShortExact) :
    Module.finrank ℂ (P ⟶ E) = Module.finrank ℂ (P ⟶ Q) :=
  (LinearEquiv.ofBijective (Linear.rightComp ℂ P q)
    (bijective_rightComp_of_picZero hdim hamp hNS P hp hne ι q w hS)).finrank_eq

/-- **The eigenvalue step.** Let `0 → 𝒪_X^m → E → Q → 0` be exact with `E` coherent, `P ∈ Pic⁰(X)`
nontrivial with `Hom(P, E) ≠ 0`, and `φ : E → Q` any map. The endomorphism `q_*⁻¹ ∘ φ_*` of the
finite-dimensional space `Hom(P, E)` has an eigenvalue `l`: there is a nonzero `u : P → E` with
`u ≫ (φ - l • q) = 0`. -/
theorem exists_eigen_of_shortExact (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (P : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P]
    (hp : cls P ∈ Faltings.picZero ℂ X) (hne : cls P ≠ 0) {E Q : X.left.Modules} {m : ℕ}
    (ι : trivialSheaf X.left m ⟶ E) (q : E ⟶ Q) (w : ι ≫ q = 0)
    (hS : (ShortComplex.mk ι q w).ShortExact)
    (hE : E.IsCoherent) (φ : E ⟶ Q) (u₀ : P ⟶ E) (hu₀ : u₀ ≠ 0) :
    ∃ (l : ℂ) (u : P ⟶ E), u ≠ 0 ∧ u ≫ (φ - l • q) = 0 := by
  have : IsProper X.hom := inferInstance
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hP : P.IsCoherent :=
    Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible X.left P
  have : FiniteDimensional ℂ (P ⟶ E) :=
    Deformation.Examples.finiteDimensional_hom_of_isCoherent_of_isProper X P E hP hE
  have : Nontrivial (P ⟶ E) := ⟨⟨u₀, 0, hu₀⟩⟩
  let A : (P ⟶ E) ≃ₗ[ℂ] (P ⟶ Q) := LinearEquiv.ofBijective (Linear.rightComp ℂ P q)
    (bijective_rightComp_of_picZero hdim hamp hNS P hp hne ι q w hS)
  let T : Module.End ℂ (P ⟶ E) := A.symm.toLinearMap ∘ₗ Linear.rightComp ℂ P φ
  obtain ⟨l, hl⟩ := Module.End.exists_eigenvalue T
  obtain ⟨u, hu⟩ := hl.exists_hasEigenvector
  refine ⟨l, u, hu.2, ?_⟩
  have h1 : A.symm (u ≫ φ) = l • u := hu.apply_eq_smul
  have h2 : u ≫ φ = l • (u ≫ q) := by
    have h := congrArg A h1
    rw [LinearEquiv.apply_symm_apply, map_smul] at h
    exact h
  rw [Preadditive.comp_sub, Linear.comp_smul, h2, sub_self]

end PicZero

section Unique

variable {C : Type*} [Category C] [Preadditive C] [Linear ℂ C]

/-- **(c)** A map `u` with `u ≫ q ≠ 0` is killed by `φ - l • q` for at most one `l`: if it is
killed for `l` and for `l'` then `(l' - l) • (u ≫ q) = 0`. -/
theorem eigen_unique {P E Q : C} (q φ : E ⟶ Q) (u : P ⟶ E) (hu : u ≫ q ≠ 0) {l l' : ℂ}
    (h : u ≫ (φ - l • q) = 0) (h' : u ≫ (φ - l' • q) = 0) : l = l' := by
  rw [Preadditive.comp_sub, Linear.comp_smul, sub_eq_zero] at h h'
  have h2 : (l - l') • (u ≫ q) = 0 := by rw [sub_smul, ← h, ← h', sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right hu)

end Unique

section Eigen

open KLVanish DegDiv ExceptionalCurveContraction

/-- The nonzero map to the kernel: a nonzero `u : P → E` with `u ≫ ψ = 0` is a nonzero map
`P → ker ψ`. -/
theorem exists_kernel_hom_ne_zero {C : Type*} [Category C] [Preadditive C] {P E Q : C}
    (ψ : E ⟶ Q) [HasKernel ψ] (u : P ⟶ E) (hu : u ≠ 0) (h : u ≫ ψ = 0) :
    ∃ k : P ⟶ kernel ψ, k ≠ 0 ∧ k ≫ kernel.ι ψ = u :=
  ⟨kernel.lift ψ u h, fun h0 => hu (by rw [← kernel.lift_ι ψ u h, h0, zero_comp]),
    kernel.lift_ι ψ u h⟩

/-- **(c), the function `λ`.** Let `0 → 𝒪_X^m → E → Q → 0` be exact with `E` coherent and
`P ∈ Pic⁰(X)` nontrivial with `dim Hom(P, E) = 1`. For every `φ : E → Q` there is exactly one
`l ∈ ℂ` such that `φ - l • q` kills every map `P → E`. -/
theorem existsUnique_eigen_of_finrank_eq_one (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (P : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P]
    (hp : cls P ∈ Faltings.picZero ℂ X) (hne : cls P ≠ 0) {E Q : X.left.Modules} {m : ℕ}
    (ι : trivialSheaf X.left m ⟶ E) (q : E ⟶ Q) (w : ι ≫ q = 0)
    (hS : (ShortComplex.mk ι q w).ShortExact)
    (hE : E.IsCoherent) (h1 : Module.finrank ℂ (P ⟶ E) = 1) (φ : E ⟶ Q) :
    ∃! l : ℂ, ∀ u : P ⟶ E, u ≫ (φ - l • q) = 0 := by
  have : Module.Finite ℂ (P ⟶ E) := Module.finite_of_finrank_eq_succ h1
  obtain ⟨u₀, hu₀⟩ := Module.finrank_pos_iff_exists_ne_zero.1
    (by omega : 0 < Module.finrank ℂ (P ⟶ E))
  obtain ⟨l, u, hu, hl⟩ :=
    exists_eigen_of_shortExact hdim hamp hNS P hp hne ι q w hS hE φ u₀ hu₀
  refine ⟨l, fun u' => ?_, fun l' hl' => ?_⟩
  · obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' u hu).1 h1 u'
    rw [Linear.smul_comp, hl, smul_zero]
  · exact eigen_unique q φ u
      (KernelsChiZero.comp_ne_zero_of_picZero hdim hamp hNS P hp hne ι q w hS u hu) (hl' u) hl

/-- `E_{C,A}` is coherent. -/
theorem isCoherent_lmE (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s) :
    (lmE _ s).IsCoherent := by
  have : IsProper X.hom := inferInstance
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : Smooth X.hom := smooth_hom X
  have : IsNormal X.left := isNormal_of_smooth_over_field X.hom
  have hχ : chi X L = n := by rw [chi_eq_h0 X hdim L hamp, hh0]
  have hpos : 0 < chi X L := by rw [hχ]; exact_mod_cast (by omega : 0 < n)
  have hdiv := degreeDivisible X hdim L hamp n hn hh0 hNS
  have hO := chiStructureZero X hdim L hamp
  have hLM := lmStability_of X hdim L hamp hpos hdiv (flatInTrivial hdim hamp hO)
  exact (lmStableE_of X hdim L hamp n hχ hLM t D s hD hs).1.1

/-- **The eigenvalue step for Lazarsfeld–Mukai data.** For `(C, A)` Lazarsfeld–Mukai data there
is the canonical sequence `0 → 𝒪_X^m → E_{C,A} → i_*(A^∨ ⊗ K_C) → 0` with quotient map `q ≠ 0`
such that, for every nontrivial `P ∈ Pic⁰(X)`:

* `q_* : Hom(P, E) → Hom(P, Q)` is bijective;
* if `Hom(P, E) ≠ 0`, every `φ : E → Q` has an eigenvalue on `P`: some `l ∈ ℂ` and a nonzero
  `u : P → E` with `u ≫ (φ - l • q) = 0`, hence a nonzero map `P → ker(φ - l • q)`; and `u` is
  killed by `φ - l' • q` for no other `l'`. -/
theorem exists_eigen (hdim : topologicalKrullDim X.left = 2)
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
    (P : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P]
    (hp : cls P ∈ Faltings.picZero ℂ X) (hne : cls P ≠ 0) :
    ∃ (m : ℕ) (ι : trivialSheaf X.left m ⟶ lmE _ s)
      (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : ι ≫ q = 0),
      (ShortComplex.mk ι q w).ShortExact ∧ q ≠ 0 ∧
      Function.Bijective (Linear.rightComp ℂ P q) ∧
      ∀ u₀ : P ⟶ lmE _ s, u₀ ≠ 0 → ∀ φ : lmE _ s ⟶ pushedLineBundle L t (K - D),
        ∃ (l : ℂ) (u : P ⟶ lmE _ s), u ≠ 0 ∧ u ≫ (φ - l • q) = 0 ∧
          (∃ k : P ⟶ kernel (φ - l • q), k ≠ 0 ∧ k ≫ kernel.ι (φ - l • q) = u) ∧
          ∀ l' : ℂ, u ≫ (φ - l' • q) = 0 → l' = l := by
  obtain ⟨m, ι, q, w, hS, hq⟩ := KernelsChiZero.canonicalSequence hdim hamp n hh0 t D K s hKc hD hs
  have hE := isCoherent_lmE hdim hamp n hn hh0 hNS t D s hD hs
  refine ⟨m, ι, q, w, hS, hq, bijective_rightComp_of_picZero hdim hamp hNS P hp hne ι q w hS,
    fun u₀ hu₀ φ => ?_⟩
  obtain ⟨l, u, hu, hl⟩ :=
    exists_eigen_of_shortExact hdim hamp hNS P hp hne ι q w hS hE φ u₀ hu₀
  exact ⟨l, u, hu, hl, exists_kernel_hom_ne_zero _ u hu hl, fun l' hl' => eigen_unique q φ u
    (KernelsChiZero.comp_ne_zero_of_picZero hdim hamp hNS P hp hne ι q w hS u hu) hl' hl⟩

end Eigen

end KernelsEigen
end AbelianPetri
