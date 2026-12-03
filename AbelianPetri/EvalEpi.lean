/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.CurveGeneration
import AbelianPetri.RRFinite

/-!
# The evaluation map onto `i_* A` is surjective

Second step of `LMGeneration` (Prop. 2.1's construction), proved. For `A = 𝒪_C(D)` base point
free on a smooth `C ∈ |L|`:

* `h0_pos_of_isBasePointFree`: `h⁰(A) > 0`;
* `exists_sections_basis`: `H⁰(C, A)` has a basis of `h⁰(D)` global sections (its dimension is
  `dim L(D)` through the coordinate `Stacks.Zeta.coordLinear`);
* `epi_freeHom_pushforward`: for a closed immersion `i`, a family of sections of `i_* A` whose
  germs span those of every global section, with `A` generated at every point by one global
  section, gives an epimorphism `𝒪_X^h → i_* A`. Off `i(C)` the stalks of `i_* A` are zero
  (`pushforward_stalk_eq_zero`); at `i z` the stalk is `A_z` (`Stacks.Chow`'s comparison);
  the test is Stacks 01AN (`generates_iff_stalkwise_generates`);
* `exists_epi_evalMap`: the evaluation map of a basis of `H⁰(A)` is onto `i_* A`.

What `LMGeneration` still needs is `H⁰(E^∨_{C,A}) = 0`: the kernel's global sections are those of
`ℂ^h → H⁰(A)`, injective on a basis.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.ModuleStalk Stacks.Zeta

namespace AbelianPetri

/-- Off the image of a closed immersion the stalk of a pushforward is zero. -/
theorem pushforward_stalk_eq_zero {X C : Scheme.{0}} (i : C ⟶ X) [IsClosedImmersion i]
    (A : C.Modules) (x : X) (hx : x ∉ Set.range i)
    (m : ((Scheme.Modules.pushforward i).obj A).presheaf.stalk x) : m = 0 := by
  obtain ⟨U, hU, a, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ m
  let V : X.Opens := U ⊓ ⟨(Set.range i)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hxV : x ∈ V := ⟨hU, hx⟩
  have hV : i ⁻¹ᵁ V = ⊥ := by
    refine eq_bot_iff.2 fun z hz => (hz.2 ⟨z, rfl⟩).elim
  rw [← TopCat.Presheaf.germ_res_apply _ (homOfLE (inf_le_left : V ≤ U)) x hxV a]
  have h0 : ((Scheme.Modules.pushforward i).obj A).presheaf.map
      (homOfLE (inf_le_left : V ≤ U)).op a = 0 :=
    eq_zero_of_eq_bot A hV _
  rw [h0]; exact map_zero _

/-- **Surjectivity of an evaluation map onto `i_* A`**, `i` a closed immersion: if at every
point `z` of `C` the germs of the `s j` (sections of `A` over `C`) span, over `𝒪_{C,z}`, the germ
of every global section, and every stalk of `A` is spanned by the germ of one global section,
then `𝒪_X^h → i_* A` is an epimorphism. -/
theorem epi_freeHom_pushforward {X C : Scheme.{0}} (i : C ⟶ X) [IsClosedImmersion i]
    (A : C.Modules) {h : ℕ} (s : Fin h → ((Scheme.Modules.pushforward i).obj A).sections)
    (hs : ∀ (z : C) (τ : Γ(A, ⊤)), (A.presheaf.germ ⊤ z trivial).hom τ ∈
      Submodule.span (C.presheaf.stalk z)
        (Set.range fun j => (A.presheaf.germ ⊤ z trivial).hom ((s j).eval (op ⊤))))
    (hgen : ∀ z : C, ∃ τ : Γ(A, ⊤),
      Submodule.span (C.presheaf.stalk z) {(A.presheaf.germ ⊤ z trivial).hom τ} = ⊤) :
    Epi (((Scheme.Modules.pushforward i).obj A).freeHomEquiv.symm s) := by
  refine (AlgebraicGeometry.generates_iff_stalkwise_generates (O_X := X.ringCatSheaf)
    (F := (Scheme.Modules.pushforward i).obj A) s).2 fun x => ?_
  let M := (Scheme.Modules.pushforward i).obj A
  apply Submodule.eq_top_iff'.2
  intro (m : M.presheaf.stalk x)
  -- the span of the germs, over the stalk of `𝒪_X`, as the scoped module structure sees it
  let S : Submodule (X.presheaf.stalk x) (M.presheaf.stalk x) :=
    Submodule.span (X.presheaf.stalk x)
      (Set.range fun j => (M.presheaf.Γgerm x).hom ((s j).eval (op ⊤)))
  suffices hm : m ∈ S by
    refine Submodule.span_induction (p := fun v _ => v ∈ _) ?_ ?_ ?_ ?_ hm
    · rintro _ ⟨j, rfl⟩; exact Submodule.subset_span ⟨j, rfl⟩
    · exact Submodule.zero_mem _
    · intro a b _ _ ha hb; exact Submodule.add_mem _ ha hb
    · intro c v _ hv
      have h1 := Submodule.smul_mem _ ((Stacks.StalkFiniteType.ringCatStalkRingEquiv x).symm c) hv
      have e := Stacks.StalkFiniteType.ringCatStalk_smul_eq M x c v
      exact e ▸ h1
  by_cases hx : x ∈ Set.range i
  · obtain ⟨z, rfl⟩ := hx
    have key : ∀ m' : M.presheaf.stalk (i z), m' ∈ S := by
      intro m'
      let c := Stacks.Chow.stalkPushforwardComparison i A z
      have hbij : Function.Bijective c :=
        Stacks.Chow.bijective_stalkPushforwardComparison i A z i.isClosedEmbedding.isInducing
      -- every element of the span of the germs of the `s j` on `C` comes from `S`
      have lift : ∀ w ∈ Submodule.span (C.presheaf.stalk z)
          (Set.range fun j => (A.presheaf.germ ⊤ z trivial).hom ((s j).eval (op ⊤))),
          ∃ v ∈ S, c v = w := by
        intro w hw
        refine Submodule.span_induction (p := fun w _ => ∃ v ∈ S, c v = w) ?_ ?_ ?_ ?_ hw
        · rintro _ ⟨j, rfl⟩
          exact ⟨_, Submodule.subset_span ⟨j, rfl⟩,
            Stacks.Chow.stalkPushforwardComparison_germ i A z ⊤ trivial _⟩
        · refine ⟨0, S.zero_mem, ?_⟩
          have h := Stacks.Chow.stalkPushforwardComparison_add i A z 0 0
          rw [add_zero] at h
          exact add_left_cancel (a := c 0) (by rw [add_zero]; exact h.symm)
        · rintro a b _ _ ⟨va, hva, rfl⟩ ⟨vb, hvb, rfl⟩
          exact ⟨va + vb, S.add_mem hva hvb, Stacks.Chow.stalkPushforwardComparison_add i A z _ _⟩
        · rintro r w _ ⟨v, hv, rfl⟩
          obtain ⟨r', rfl⟩ := i.stalkMap_surjective z r
          exact ⟨r' • v, S.smul_mem r' hv, Stacks.Chow.stalkPushforwardComparison_smul i A z r' v⟩
      obtain ⟨τ0, hτ0⟩ := hgen z
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (hτ0 ▸ Submodule.mem_top : c m' ∈ _)
      obtain ⟨v, hv, hcv⟩ := lift _ (hr ▸ Submodule.smul_mem _ r (hs z τ0))
      rw [hbij.1 hcv] at hv
      exact hv
    exact key m
  · have h0 := pushforward_stalk_eq_zero i A x hx m
    change m = 0 at h0
    rw [h0]; exact S.zero_mem

/-- **`H⁰(C, 𝒪_C(D))` has a basis of `h⁰(D)` sections**: global sections `b j` of the invertible
sheaf of class `[D]` such that every global section is `∑ c_j b_j` with `c_j ∈ ℂ`. -/
theorem exists_sections_basis {C : Scheme.{0}} (g : C ⟶ Spec (.of ℂ)) [IsProper g]
    [Smooth g] [IsCurve ℂ g] [IsLocallyNoetherian C] (D : ClosedPoint C →₀ ℤ) :
    ∃ b : Fin (h0 g D) → Γ(divisorSheaf g D, ⊤),
      (∀ τ : Γ(divisorSheaf g D, ⊤),
        ∃ c : Fin (h0 g D) → ℂ, τ = ∑ j, globalAlgebraMap g (c j) • b j) ∧
      ∀ c : Fin (h0 g D) → ℂ, ∑ j, globalAlgebraMap g (c j) • b j = 0 → c = 0 := by
  let := ffAlg g
  set c := divisorClass g D
  set A : C.Modules := divisorSheaf g D
  have hL : Stacks.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property A :=
    (Stacks.Picard.picardRepresentative C.toRingedSpace c).property
  have : AlgebraicGeometry.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property A :=
    hL.toAlgebraicGeometry
  obtain ⟨s, hs⟩ := exists_isRegularMeromorphicSection_of_isIntegral C A
  have hcls : divisorClass g (sectionDivisor g A s hs) = c :=
    (divisorClass_sectionDivisor g A s hs hL).trans
      (Stacks.Picard.classOf_picardRepresentative C.toRingedSpace c)
  let V := (ModuleCat.restrictScalars (globalAlgebraMap g)).obj
    ((_root_.SheafOfModules.evaluation C.ringCatSheaf (Opposite.op (⊤ : C.Opens))).obj A)
  have hcoh := Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible C A
  have : FiniteDimensional ℂ (cohomologyOverField ℂ g A 0) :=
    @finiteDimensional_cohomologyOverField_of_isProper ℂ _ C g _ A hcoh 0
  have : FiniteDimensional ℂ V :=
    (cohomologyOverFieldZeroIsoSections ℂ g A).toLinearEquiv.finiteDimensional
  have hfin : Module.finrank ℂ V = h0 g D := by
    rw [← LinearMap.finrank_range_of_inj (coordLinear_injective g A s hs), range_coordLinear,
      Stacks.Zeta.finrank_rrSpace, hcls, h0, Stacks.Zeta.finrank_rrSpace]
  let bV := Module.finBasisOfFinrankEq ℂ V hfin
  refine ⟨fun j => bV j, fun τ => ⟨bV.repr τ, (bV.sum_repr τ).symm⟩, fun c hc => ?_⟩
  exact funext (Fintype.linearIndependent_iff.1 bV.linearIndependent c hc)

/-- A base-point-free divisor has `h⁰(D) > 0`. -/
theorem h0_pos_of_isBasePointFree {C : Scheme.{0}} (g : C ⟶ Spec (.of ℂ)) [IsProper g]
    [Smooth g] [IsCurve ℂ g] [IsLocallyNoetherian C] (D : ClosedPoint C →₀ ℤ)
    (hD : IsBasePointFree g D) : 0 < h0 g D := by
  let := ffAlg g
  have : IsIntegral C := inferInstance
  obtain ⟨x, hx⟩ := Stacks.EtaleCohomology.nonempty_closedPoints_of_isCurve g
  obtain ⟨φ, hφ, hφ0, -⟩ := hD ⟨x, hx⟩
  have := rrSpaceFinite g D
  have hne : (⟨φ, hφ⟩ : rrSpace g D) ≠ 0 := fun h => hφ0 (congrArg Subtype.val h)
  exact Module.finrank_pos_iff_exists_ne_zero (R := ℂ) (M := rrSpace g D) |>.2 ⟨_, hne⟩

/-- **The evaluation map of a basis of `H⁰(A)` is onto `i_* A`**, for `A = 𝒪_C(D)` base point
free on a smooth `C ∈ |L|`; and `h⁰(A) > 0`. -/
theorem exists_epi_evalMap {X : Over (Spec (.of ℂ))} (L : X.left.Modules) (t : Γ(L, ⊤))
    [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hD : IsBasePointFree (curveOf X L t) D) :
    0 < h0 (curveOf X L t) D ∧
      ∃ s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections,
        Epi (evalMap _ s) ∧ ∀ c : Fin (h0 (curveOf X L t) D) → ℂ,
          ∑ j, globalAlgebraMap (curveOf X L t) (c j) •
            (show Γ(divisorSheaf (curveOf X L t) D, ⊤) from (s j).eval (op ⊤)) = 0 → c = 0 := by
  let g := curveOf X L t
  let := ffAlg g
  constructor
  · exact h0_pos_of_isBasePointFree g D hD
  obtain ⟨b, hb, hlin⟩ := exists_sections_basis g D
  let s : Fin (h0 g D) → (pushedLineBundle L t D).sections := fun j =>
    sectionOfGlobalValue (pushedLineBundle L t D) (b j)
  refine ⟨s, epi_freeHom_pushforward (curveι L t) _ s ?_
    (exists_section_span_germ_eq_top g D hD), fun c hc => hlin c ?_⟩
  swap
  · refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hc
    rw [show (show Γ(divisorSheaf (curveOf X L t) D, ⊤) from (s j).eval (op ⊤)) = b j from
      sectionOfGlobalValue_eval_top (pushedLineBundle L t D) (b j)]
  intro z τ
  let A := divisorSheaf g D
  let S : Submodule
      ((Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.presheaf.stalk z)
      (A.presheaf.stalk z) :=
    Submodule.span _ (Set.range fun j => (A.presheaf.germ ⊤ z trivial).hom ((s j).eval (op ⊤)))
  change (A.presheaf.germ ⊤ z trivial).hom τ ∈ S
  obtain ⟨c, rfl⟩ := hb τ
  rw [map_sum]
  refine S.sum_mem fun j _ => ?_
  rw [show (A.presheaf.germ ⊤ z trivial).hom (globalAlgebraMap g (c j) • b j) =
      (A.presheaf.Γgerm z).hom (globalAlgebraMap g (c j) • b j) from rfl, Γgerm_smul]
  refine S.smul_mem _ (Submodule.subset_span ⟨j, ?_⟩)
  exact congrArg (A.presheaf.germ ⊤ z trivial).hom
    (sectionOfGlobalValue_eval_top (pushedLineBundle L t D) (b j))

end AbelianPetri
