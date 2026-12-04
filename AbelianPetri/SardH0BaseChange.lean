/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.MumfordStalks
import StacksFrontier.Homology.Perfect.Defs

/-!
# `H0TwoTermComplex` from the general base-change complex

`H0BaseChangeComplex`: near every point of a locally noetherian base, a proper flat family and an
invertible module have a matrix `d` over an affine open `Spec A` with
`H⁰(P_B, F_B) ≅ ker (d ⊗ B)` as `B`-modules for EVERY `A → B` (the seesaw needs all `B`).
`h0TwoTermComplex_of` reads it at `B = ℂ` and `B = ℂ[ε]`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace AbelianPetri
namespace Sard

open InfBN

/-- The `B`-module `H⁰(P ×_S Spec B, F_B)` of a family `q : P → S` along `t : Spec B → S`. -/
noncomputable abbrev sectionsAlong {S P : Scheme.{0}} (q : P ⟶ S) (F : P.Modules)
    {B : CommRingCat.{0}} (t : Spec B ⟶ S) : ModuleCat.{0} B :=
  (ModuleCat.restrictScalars ((Scheme.ΓSpecIso B).inv ≫ (pullback.snd q t).appTop).hom).obj
    ((SheafOfModules.evaluation (pullback q t).ringCatSheaf (op (⊤ : (pullback q t).Opens))).obj
      ((Scheme.Modules.pullback (pullback.fst q t)).obj F))

/-- **`H⁰` of a proper flat family is the kernel of a matrix, after every base change** (named,
true; EGA III 7.7.5, Mumford *Abelian varieties* §5). Near every point `x` of a locally noetherian
`S` there is an affine open `Spec A ⊆ S` and a matrix `d : A^a → A^b` with
`H⁰(P_B, F_B) ≅ ker (d ⊗_A B)` as `B`-modules for every ring map `A → B`. -/
def H0BaseChangeComplex : Prop :=
  ∀ (S : Scheme.{0}) [IsLocallyNoetherian S] (P : Scheme.{0}) (q : P ⟶ S) [IsProper q] [Flat q]
    (F : P.Modules) [Stacks.Ample.IsInvertibleModule P F] (x : S),
    ∃ (A : Type) (_ : CommRing A) (U : Spec (.of A) ⟶ S) (_ : IsOpenImmersion U),
      x ∈ Set.range U.base ∧ ∃ (a b : ℕ) (d : Matrix (Fin b) (Fin a) A),
        ∀ (B : CommRingCat.{0}) (β : CommRingCat.of A ⟶ B),
          Nonempty (sectionsAlong q F (Spec.map β ≫ U) ≅
            ModuleCat.of B (LinearMap.ker (d.map β.hom).mulVecLin))

namespace H0BC

/-- `Spec ℂ[ε]` has one point, `(ε)`. -/
theorem asIdeal_eq_epsIdeal (p : PrimeSpectrum (DualNumber ℂ)) : p.asIdeal = EpsSeq.epsIdeal := by
  have hmax : EpsSeq.epsIdeal.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ (fun z => ⟨TrivSqZeroExt.inl z, rfl⟩)
  have hle : EpsSeq.epsIdeal ≤ p.asIdeal := by
    intro x hx
    apply p.isPrime.mem_of_pow_mem 2
    have h2 := Ideal.mul_mem_mul hx hx
    rw [← pow_two x, ← pow_two EpsSeq.epsIdeal, EpsSeq.epsIdeal_sq, Ideal.mem_bot] at h2
    rw [h2]
    exact p.asIdeal.zero_mem
  exact (hmax.eq_of_le p.isPrime.ne_top hle).symm

theorem prime_eq (p p' : PrimeSpectrum (DualNumber ℂ)) : p = p' :=
  PrimeSpectrum.ext ((asIdeal_eq_epsIdeal p).trans (asIdeal_eq_epsIdeal p').symm)

open TrivSqZeroExt Matrix in
theorem mulVec_fst {A : Type} [CommRing A] [Algebra ℂ A] {a b : ℕ} (d : Matrix (Fin b) (Fin a) A)
    (ψ : A →ₐ[ℂ] DualNumber ℂ) (v : Fin a → DualNumber ℂ) (i : Fin b) :
    (((d.map ψ) *ᵥ v) i).fst = ((d.map fun z => (ψ z).fst) *ᵥ fun j => (v j).fst) i := by
  simp [mulVec, dotProduct, fst_sum]

open TrivSqZeroExt Matrix in
theorem mulVec_snd {A : Type} [CommRing A] [Algebra ℂ A] {a b : ℕ} (d : Matrix (Fin b) (Fin a) A)
    (ψ : A →ₐ[ℂ] DualNumber ℂ) (v : Fin a → DualNumber ℂ) (i : Fin b) :
    (((d.map ψ) *ᵥ v) i).snd = ((d.map fun z => (ψ z).snd) *ᵥ fun j => (v j).fst) i +
      ((d.map fun z => (ψ z).fst) *ᵥ fun j => (v j).snd) i := by
  simp only [mulVec, dotProduct, snd_sum, snd_mul, map_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul]
  ring

open Matrix in
/-- `ker (d ⊗_ψ ℂ[ε])` in the coordinates `x₀ + ε x₁`. -/
theorem mulVec_eq_zero_iff {A : Type} [CommRing A] [Algebra ℂ A] {a b : ℕ}
    (d : Matrix (Fin b) (Fin a) A) (ψ : A →ₐ[ℂ] DualNumber ℂ) (v : Fin a → DualNumber ℂ) :
    (d.map ψ) *ᵥ v = 0 ↔
      epsMatrix d ψ *ᵥ Sum.elim (fun j => (v j).fst) (fun j => (v j).snd) = 0 := by
  rw [epsMatrix, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero]
  constructor
  · intro h
    funext k
    cases k with
    | inl i =>
      have := congrArg TrivSqZeroExt.fst (congrFun h i)
      rw [mulVec_fst] at this
      simpa using this
    | inr i =>
      have := congrArg TrivSqZeroExt.snd (congrFun h i)
      rw [mulVec_snd] at this
      simpa using this
  · intro h
    funext i
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [mulVec_fst]
      simpa using congrFun h (Sum.inl i)
    · rw [mulVec_snd]
      simpa using congrFun h (Sum.inr i)

/-- **`h⁰` over `ℂ[ε]` read through a `ℂ[ε]`-linear iso with `ker (d ⊗_ψ ℂ[ε])`.** -/
theorem finrank_h0_eps {Z : Scheme.{0}} (g : Z ⟶ Spec (.of (DualNumber ℂ))) (G : Z.Modules)
    {A : Type} [CommRing A] [Algebra ℂ A] {a b : ℕ} (d : Matrix (Fin b) (Fin a) A)
    (ψ : A →ₐ[ℂ] DualNumber ℂ)
    (i : (ModuleCat.restrictScalars
        ((Scheme.ΓSpecIso (.of (DualNumber ℂ))).inv ≫ g.appTop).hom).obj
        ((SheafOfModules.evaluation Z.ringCatSheaf (op (⊤ : Z.Opens))).obj G) ≅
      ModuleCat.of (DualNumber ℂ) (LinearMap.ker (d.map ψ.toRingHom).mulVecLin)) :
    Module.finrank ℂ (cohomologyOverField ℂ (g ≫ dualStructure) G 0) =
      Module.finrank ℂ (LinearMap.ker (epsMatrix d ψ).mulVecLin) := by
  rw [(cohomologyOverFieldZeroIsoSections ℂ (g ≫ dualStructure) G).toLinearEquiv.finrank_eq]
  have hρ : (Scheme.ΓSpecIso (.of ℂ)).inv ≫ (g ≫ dualStructure).appTop =
      CommRingCat.ofHom (algebraMap ℂ (DualNumber ℂ)) ≫
        (Scheme.ΓSpecIso (.of (DualNumber ℂ))).inv ≫ g.appTop := by
    change (Scheme.ΓSpecIso (.of ℂ)).inv ≫ dualStructure.appTop ≫ g.appTop = _
    rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
  let F := i.hom.hom
  let T : LinearMap.ker (d.map ψ.toRingHom).mulVecLin → LinearMap.ker (epsMatrix d ψ).mulVecLin :=
    fun v => ⟨Sum.elim (fun j => (v.1 j).fst) (fun j => (v.1 j).snd),
      (mulVec_eq_zero_iff d ψ v.1).1 v.2⟩
  have hT : ∀ v, (T v).1 = Sum.elim (fun j => (v.1 j).fst) (fun j => (v.1 j).snd) := fun _ => rfl
  have hc : ∀ c : ℂ, ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (g ≫ dualStructure).appTop).hom c =
      ((Scheme.ΓSpecIso (.of (DualNumber ℂ))).inv ≫ g.appTop).hom
        (algebraMap ℂ (DualNumber ℂ) c) := fun c => by rw [hρ]; rfl
  let L : (ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of ℂ)).inv ≫
      (g ≫ dualStructure).appTop).hom).obj
      ((SheafOfModules.evaluation Z.ringCatSheaf (op (⊤ : Z.Opens))).obj G) →ₗ[ℂ]
      LinearMap.ker (epsMatrix d ψ).mulVecLin :=
    { toFun := fun x => T (F x)
      map_add' := fun x y => by
        have h1 : F (x + y) = F x + F y := F.map_add x y
        apply Subtype.ext
        funext k
        cases k <;> (simp only [T, Sum.elim_inl, Sum.elim_inr]; erw [h1]; rfl)
      map_smul' := fun c x => by
        have h1 : F (c • x) = algebraMap ℂ (DualNumber ℂ) c • F x := by
          erw [ModuleCat.restrictScalars.smul_def, hc]
          exact F.map_smul (algebraMap ℂ (DualNumber ℂ) c) x
        apply Subtype.ext
        funext k
        cases k <;> (simp only [T, Sum.elim_inl, Sum.elim_inr]; erw [h1]
                     simp [TrivSqZeroExt.algebraMap_eq_inl]) }
  have hinj : Function.Injective L := by
    intro x y hxy
    apply (ConcreteCategory.bijective_of_isIso i.hom).1
    apply Subtype.ext
    funext j
    have h := congrArg Subtype.val hxy
    refine TrivSqZeroExt.ext ?_ ?_
    · exact congrFun h (Sum.inl j)
    · exact congrFun h (Sum.inr j)
  have hsurj : Function.Surjective L := by
    intro w
    let v : Fin a → DualNumber ℂ :=
      fun j => TrivSqZeroExt.inl (w.1 (Sum.inl j)) + TrivSqZeroExt.inr (w.1 (Sum.inr j))
    have hv : Sum.elim (fun j => (v j).fst) (fun j => (v j).snd) = w.1 := by
      funext k
      cases k <;> simp [v]
    have hmem : v ∈ LinearMap.ker (d.map ψ.toRingHom).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      exact (mulVec_eq_zero_iff d ψ v).2 (by rw [hv]; exact w.2)
    obtain ⟨x, hx⟩ := (ConcreteCategory.bijective_of_isIso i.hom).2 ⟨v, hmem⟩
    refine ⟨x, Subtype.ext ?_⟩
    have hx' : F x = ⟨v, hmem⟩ := hx
    change Sum.elim (fun j => ((F x).1 j).fst) (fun j => ((F x).1 j).snd) = w.1
    rw [hx']
    exact hv
  exact (LinearEquiv.ofBijective L ⟨hinj, hsurj⟩).finrank_eq

end H0BC
end Sard
end AbelianPetri



namespace AbelianPetri
namespace Sard

open InfBN

/-- **`H0TwoTermComplex` from `H0BaseChangeComplex`.** -/
theorem h0TwoTermComplex_of (h : H0BaseChangeComplex) : H0TwoTermComplex := by
  intro W _ s _ P q _ _ 𝒜 _ ξ' hξ
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian s
  let p0 : PrimeSpectrum (DualNumber ℂ) := ⟨EpsSeq.epsIdeal,
    (RingHom.ker_isMaximal_of_surjective _ fun z => ⟨TrivSqZeroExt.inl z, rfl⟩).isPrime⟩
  obtain ⟨A, _, U, _, hx, a, b, d, hiso⟩ := h W P q 𝒜 (ξ'.base p0)
  have hrange : Set.range ξ'.base ⊆ Set.range U.base := by
    rintro _ ⟨y, rfl⟩
    rw [show y = p0 from H0BC.prime_eq y p0]
    exact hx
  let ξ'' := IsOpenImmersion.lift U ξ' hrange
  have hξ'' : ξ'' ≫ U = ξ' := IsOpenImmersion.lift_fac U ξ' hrange
  let σ : CommRingCat.of ℂ ⟶ CommRingCat.of A := Spec.preimage (U ≫ s)
  let : Algebra ℂ A := σ.hom.toAlgebra
  have hUs : U ≫ s = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) :=
    (Spec.map_preimage (U ≫ s)).symm
  let ψr : CommRingCat.of A ⟶ CommRingCat.of (DualNumber ℂ) := Spec.preimage ξ''
  have hψr : Spec.map ψr = ξ'' := Spec.map_preimage ξ''
  have hcomm : σ ≫ ψr = CommRingCat.ofHom (algebraMap ℂ (DualNumber ℂ)) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hψr, Spec.map_preimage, ← Category.assoc, hξ'', hξ]
  let ψ : A →ₐ[ℂ] DualNumber ℂ :=
    { ψr.hom with commutes' := fun c => congrArg (fun f => CommRingCat.Hom.hom f c) hcomm }
  have hred : _root_.IsReduced A := by
    have : IsReduced (Spec (.of A)) := isReduced_of_isOpenImmersion U
    exact (affine_isReduced_iff (.of A)).1 this
  have hft : Algebra.FiniteType ℂ A := by
    have h1 : LocallyOfFiniteType (U ≫ s) := inferInstance
    rw [hUs] at h1
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 h1
  have hξ2 : ξ' = Spec.map ψr ≫ U := by rw [hψr, hξ'']
  refine ⟨A, inferInstance, inferInstance, hred, hft, U, inferInstance, a, b, d, ψ, hUs,
    hξ2.symm, ?_, ?_⟩
  · intro φ
    obtain ⟨i⟩ := hiso (.of ℂ) (CommRingCat.ofHom φ.toRingHom)
    exact ((cohomologyOverFieldZeroIsoSections ℂ _ _) ≪≫ i).toLinearEquiv.finrank_eq
  · obtain ⟨i⟩ := hiso (.of (DualNumber ℂ)) ψr
    rw [hξ2]
    exact H0BC.finrank_h0_eps _ _ d ψ i

end Sard
end AbelianPetri



/-!
# `H0BaseChangeComplex` split: the Čech model and the finite free replacement

* `CechH0Model` (geometric, named, true): near `x`, an affine open `Spec A ⊆ S` and a bounded
  complex `C` of flat `A`-modules, perfect in `D(A)`, with `H⁰(P_B, F_B) ≅ ker (C⁰ ⊗ B → C¹ ⊗ B)`
  for every `A → B`. Stacks supplies `C` = `baseAlternatingCechComplex` of a finite affine cover
  (bounds, `flat_baseAlternatingCechComplex_X`, `alternatingCechIsoDerivedGlobalSectionsOverBase`,
  `isPerfect_derivedGlobalSectionsOverBase_of_isProper`); what is missing is only the last clause,
  the Čech `H⁰` of `P_B` with the pulled-back cover being `C ⊗ B` in degrees `0, 1`.
* `FlatPerfectH0Model` (pure algebra, named, true): such a `C` is, locally on `Spec A`, a matrix
  for `H⁰` after every base change (finite free model of a perfect complex, truncated at `0`).
-/

open CategoryTheory

attribute [local instance 10000] HasDerivedCategory.standard

namespace AbelianPetri
namespace Sard

/-- **The Čech model of `RΓ` near a point, with `H⁰` after base change** (named, true). -/
def CechH0Model : Prop :=
  ∀ (S : Scheme.{0}) [IsLocallyNoetherian S] (P : Scheme.{0}) (q : P ⟶ S) [IsProper q] [Flat q]
    (F : P.Modules) [Stacks.Ample.IsInvertibleModule P F] (x : S),
    ∃ (A : Type) (_ : CommRing A) (U : Spec (.of A) ⟶ S) (_ : IsOpenImmersion U),
      x ∈ Set.range U.base ∧ ∃ (C : CochainComplex (ModuleCat.{0} A) ℤ) (n : ℤ),
        C.IsStrictlyGE 0 ∧ C.IsStrictlyLE n ∧ (∀ i, Module.Flat A (C.X i)) ∧
        StacksDraft.Perfect.IsPerfect (DerivedCategory.Q.obj C) ∧
        ∀ (B : CommRingCat.{0}) (β : CommRingCat.of A ⟶ B),
          letI := β.hom.toAlgebra
          Nonempty (sectionsAlong q F (Spec.map β ≫ U) ≅
            ModuleCat.of B (LinearMap.ker ((C.d 0 1).hom.baseChange B)))

/-- **A bounded flat perfect complex is locally a matrix for `H⁰` after every base change**
(named, true; pure algebra, any commutative ring). Locally `C ≃ K` with `K` finite free; the
cokernel of `K⁻¹ → K⁰` is finite projective since `H^{<0}` vanishes after every base change, so
`H⁰(C ⊗ B) = ker (d ⊗ B)` with `d` the matrix of `coker(K⁻¹ → K⁰) → K¹` on a basic open. -/
def FlatPerfectH0Model : Prop :=
  ∀ (A : Type) [CommRing A] (C : CochainComplex (ModuleCat.{0} A) ℤ) (n : ℤ),
    C.IsStrictlyGE 0 → C.IsStrictlyLE n → (∀ i, Module.Flat A (C.X i)) →
    StacksDraft.Perfect.IsPerfect (DerivedCategory.Q.obj C) →
    ∀ y : PrimeSpectrum A, ∃ f : A, f ∉ y.asIdeal ∧
      ∃ (a b : ℕ) (d : Matrix (Fin b) (Fin a) (Localization.Away f)),
        ∀ (B : CommRingCat.{0}) (β : CommRingCat.of (Localization.Away f) ⟶ B),
          letI := (β.hom.comp (algebraMap A (Localization.Away f))).toAlgebra
          Nonempty (ModuleCat.of B (LinearMap.ker ((C.d 0 1).hom.baseChange B)) ≅
            ModuleCat.of B (LinearMap.ker (d.map β.hom).mulVecLin))

/-- **`H0BaseChangeComplex` from the Čech model and the finite free replacement.** -/
theorem h0BaseChangeComplex_of (hC : CechH0Model) (hF : FlatPerfectH0Model) :
    H0BaseChangeComplex := by
  intro S _ P q _ _ F _ x
  obtain ⟨A, _, U, _, ⟨y, rfl⟩, C, n, h1, h2, h3, h4, hiso⟩ := hC S P q F x
  obtain ⟨f, hf, a, b, d, hd⟩ := hF A C n h1 h2 h3 h4 y
  refine ⟨Localization.Away f, inferInstance,
    Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away f))) ≫ U, inferInstance, ?_,
    a, b, d, fun B β => ?_⟩
  · have hy : y ∈ Set.range (PrimeSpectrum.comap (algebraMap A (Localization.Away f))) := by
      rw [PrimeSpectrum.localization_away_comap_range (Localization.Away f) f]
      exact hf
    obtain ⟨z, hz⟩ := hy
    refine ⟨z, ?_⟩
    change U.base ((Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away f)))).base z) =
      U.base y
    exact congrArg U.base hz
  · obtain ⟨i⟩ := hiso B (CommRingCat.ofHom (algebraMap A (Localization.Away f)) ≫ β)
    obtain ⟨j⟩ := hd B β
    rw [← Category.assoc, ← Spec.map_comp]
    exact ⟨i ≪≫ j⟩

end Sard
end AbelianPetri
