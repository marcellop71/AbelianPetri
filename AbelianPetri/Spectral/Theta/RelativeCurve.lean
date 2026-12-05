/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.Theta.Numerics2
import AbelianPetri.MinimalExtension

/-!
# The relative curve `X × C`: the numbers of the theta transform of a pencil

Item (b) of the design note on the theta numerics (plan J, version 3, T2). Setting of
`Theta/Numerics2.lean`: `X` an abelian surface over `ℂ` with `NS(X) = ℤ[L]`, `C = Z(t) ∈ |L|` a
smooth curve, `A = 𝒪_C(D)`, `i : C → X`, `Λ = μ^* L ⊗ pr₂^* L^∨` the Mumford bundle,
`Φ_N(M) = R pr₁_*(pr₂^* M ⊗ Λ ⊗ pr₁^* N)`, `𝒲 = ker(𝒪² → i_* A)` and `𝒯 = R²Φ_N(𝒲)`.

The family of `i_* A` on `X × X` is carried by the closed subscheme `X × C`
(`prodMap : X × C → X × X`, `familyIso`), where it is an invertible sheaf (`relFamily`); so
everything is read on `X × C`, with its two projections.

## Proved here

* `isZero_cohomology_RPush_one`: **Leray with the one row `q = 1`, in vanishing form.** If
  `R^q f_* F = 0` for `q ≠ 1` and `H^*(Y, F) = 0`, then `H^*(Z, R¹ f_* F) = 0`. One shift through
  an injective module; no spectral sequence, and not the open `KL.LerayOneRow`.
* `isZero_cohomology_of_fibres`, `isZero_cohomology_family_pushforward`: the family of `i_* A`
  has no cohomology on `X × X` when `[N] + [L] ∈ Pic⁰` and `[N] + [L] + φ_L(y) ≠ 0` for every
  `y ∈ C(ℂ)`: its restriction to `X × {y}` is the nontrivial class `[N] + [L] + φ_L(y)` of
  `Pic⁰(X)` (`cls_sec₂_relFamily`), and the direct images along `pr_C` have no support.
* `chi_thetaFunctor_one_pushedLineBundle`: **`c₀ = χ(R¹Φ_N(i_* A)) = 0`** under those two
  conditions on `N`, given `R⁰Φ₀(i_* A) = 0` (in fact `h^p(R¹Φ_N(i_* A)) = 0` for every `p`,
  `hi_thetaFunctor_one_pushedLineBundle`).
* `isZero_Phi0_zero_of_point`: **`R⁰Φ₀(i_* A) = 0` from one point**: if
  `H^*(X, i_* A ⊗ P_{a₀}) = 0` for one `ℂ`-point `a₀` (`P_a = t_a^* L ⊗ L^∨`). `R⁰Φ₀(i_* A)` is
  `pr_{X*}` of an invertible sheaf on the integral scheme `X × C` (`phi0Iso`), so it is torsion
  free (`isTorsionFree_pushforward`), and `a₀` is off its support (base change), so its rank is
  zero.
* `hi_pushedLineBundle_tens_fibreBundle`: for `φ_L(a₀) ≠ 0`, `deg D = n`, `g = n + 1`,
  `H²(X, 𝒲 ⊗ P_{a₀}) = 0` (the hypothesis `ha` of `rk_thetaSheaf_eq_zero`) gives
  `H^*(X, i_* A ⊗ P_{a₀}) = 0`.
* `theta_numerics_of_point`, `theta_numerics_twistN`: **`χ(𝒯) = 2 n²` and `rk 𝒯 = 0`** for the
  pencil, from one `ℂ`-point `a₀` with `φ_L(a₀) ≠ 0` and `H²(X, 𝒲 ⊗ P_{a₀}) = 0`; no named
  statement is used. In `theta_numerics_twistN` the twist is `N = L⁻¹ ⊗ P_{x₀}⁻¹` (`twistN`).

## The condition on `x₀`

With `[N] = -[L] - φ_L(x₀)` the condition is `φ_L(x₀) ≠ φ_L(y)` for every `y ∈ C(ℂ)`, that is
`x₀ ∉ C + K(L)`; such points exist (`DualCurveInfinite.exists_phi_ne`). With the other sign,
`[N] = -[L] + φ_L(x₀)`, it is `x₀ ∉ -C + K(L)`. The theorems are stated for any `N` with
`hN : [N] + [L] ∈ Pic⁰` and `hx : ∀ y ∈ C(ℂ), [N] + [L] + φ_L(y) ≠ 0`.

## Not proved here

* **The existence of the point `a₀`**: a `ℂ`-point with `φ_L(a₀) ≠ 0` and
  `H²(X, 𝒲 ⊗ P_{a₀}) = 0`. It is a hypothesis of `theta_numerics_of_point` and
  `theta_numerics_twistN`. It says that the dual curve of the pencil is not the whole of
  `X ∖ K(L)`; this needs the second homomorphism (closed incidence with finite fibres over `𝔸¹`,
  of dimension at most one) and is not a consequence of the hypotheses used here.
* `deg_H 𝒯` (it needs `c₁`, the same computation for `N ⊗ L`, where the restrictions to
  `X × {y}` are ample and not acyclic).
* Vanishing of `R⁰Φ₀(i_* A)` on an open set of points is not needed: one point is enough, since
  the sheaf is torsion free.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

namespace AbelianPetri.Spectral.Theta

open Stacks.ProjectionFormula (tensorRightInvertible)
open KLVanish ExceptionalCurveContraction DegDiv LengthBoundProof BasePointsClosedProof
open DualCurveInfinite
open Stacks.AlgebraicGeometry.ReflexiveModules

open Stacks.Cohomology.CechDelta (rightDerivedPlusδ rightDerivedPlus_deltaAxioms)

section Leray

variable {Y Z : Scheme.{0}}

/-- Vanishing of `Hᵖ(Z, M)` read on the derived-category convention of `Γ(Z, -)`. -/
theorem isZero_cohomologyOverField_iff_plus (g : Z ⟶ Spec (.of ℂ)) (M : Z.Modules) (p : ℕ) :
    IsZero (cohomologyOverField ℂ g M p) ↔
      IsZero (((Stacks.Cohomology.AffineBase.moduleGlobalSections Z).rightDerivedPlus p).obj
        M) := by
  rw [← Stacks.DerivedIndexing.isZero_rightDerived_obj_iff]
  constructor
  · intro h
    rw [ModuleCat.isZero_iff_subsingleton] at h ⊢
    exact h
  · intro h
    rw [ModuleCat.isZero_iff_subsingleton] at h ⊢
    exact h

/-- The higher direct images of an injective module vanish. -/
theorem isZero_RPush_injective (f : Y ⟶ Z) (I : Y.Modules) [Injective I] (q : ℕ) (hq : 0 < q) :
    IsZero (KL.RPush f q I) := by
  obtain ⟨q, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  exact (Stacks.DerivedIndexing.isZero_rightDerived_obj_iff _ _ _).1
    (Functor.isZero_rightDerived_obj_injective_succ _ q I)

/-- The cohomology of an injective module vanishes in positive degrees. -/
theorem isZero_cohomologyOverField_injective (g : Z ⟶ Spec (.of ℂ)) (I : Z.Modules) [Injective I]
    (p : ℕ) (hp : 0 < p) : IsZero (cohomologyOverField ℂ g I p) := by
  obtain ⟨p, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  rw [isZero_cohomologyOverField_iff_plus]
  exact (Stacks.DerivedIndexing.isZero_rightDerived_obj_iff _ _ _).1
    (Functor.isZero_rightDerived_obj_injective_succ _ p I)

/-- The long exact sequence of cohomology at `Hᵖ(S.X₃)`, vanishing form. -/
theorem isZero_cohomologyOverField_X₃ (g : Z ⟶ Spec (.of ℂ)) {S : ShortComplex Z.Modules}
    (hS : S.ShortExact) (p : ℕ) (h₂ : IsZero (cohomologyOverField ℂ g S.X₂ p))
    (h₁ : IsZero (cohomologyOverField ℂ g S.X₁ (p + 1))) :
    IsZero (cohomologyOverField ℂ g S.X₃ p) := by
  rw [isZero_cohomologyOverField_iff_plus] at h₂ h₁ ⊢
  exact ((rightDerivedPlus_deltaAxioms (Stacks.Cohomology.AffineBase.moduleGlobalSections
    Z)).2.2.2.1 hS p).choose_spec.isZero_of_both_zeros (h₂.eq_of_src _ _) (h₁.eq_of_tgt _ _)

/-- **Leray with the one row `q = 1`, vanishing form.** If `R^q f_* F = 0` for `q ≠ 1` and
`H^*(Y, F) = 0`, then `H^*(Z, R¹ f_* F) = 0`. One shift through an injective module `F ↪ I`:
the quotient `Q = I / F` has the one row `q = 0`, and `0 ⟶ f_* I ⟶ f_* Q ⟶ R¹ f_* F ⟶ 0`. -/
theorem isZero_cohomology_RPush_one (f : Y ⟶ Z) (g : Z ⟶ Spec (.of ℂ)) (F : Y.Modules)
    (hv : ∀ q : ℕ, q ≠ 1 → IsZero (KL.RPush f q F))
    (hY : ∀ n : ℕ, IsZero (cohomologyOverField ℂ (f ≫ g) F n)) (p : ℕ) :
    IsZero (cohomologyOverField ℂ g (KL.RPush f 1 F) p) := by
  let S : ShortComplex Y.Modules :=
    ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F)) (cokernel.condition _)
  have hS : S.ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel _) inferInstance inferInstance
  have ax := rightDerivedPlus_deltaAxioms (Scheme.Modules.pushforward f)
  have hI : ∀ q : ℕ, 0 < q → IsZero (KL.RPush f q S.X₂) := fun q hq =>
    isZero_RPush_injective f (Injective.under F) q hq
  have hQ : ∀ q : ℕ, 0 < q → IsZero (KL.RPush f q S.X₃) := fun q hq =>
    (ax.2.2.2.1 hS q).choose_spec.isZero_of_both_zeros ((hI q hq).eq_of_src _ _)
      ((hv (q + 1) (by omega)).eq_of_tgt _ _)
  -- the sequence `0 ⟶ R⁰ f_* I ⟶ R⁰ f_* Q ⟶ R¹ f_* F ⟶ 0`
  let T : ShortComplex Z.Modules := ShortComplex.mk _ _ (ax.2.2.2.1 hS 0).choose
  have hT : T.ShortExact :=
    have hm : Mono T.f := (ax.2.2.1 hS 0).choose_spec.mono_g ((hv 0 (by omega)).eq_of_src _ _)
    have he : Epi T.g := (ax.2.2.2.2.1 hS 0).choose_spec.epi_f ((hI 1 (by omega)).eq_of_tgt _ _)
    ShortComplex.ShortExact.mk' (ax.2.2.2.1 hS 0).choose_spec hm he
  have e0 : ∀ M : Y.Modules, KL.RPush f 0 M ≅ (Scheme.Modules.pushforward f).obj M := fun M =>
    (Stacks.RightDerivedPlus.rightDerivedPlusZeroIso (Scheme.Modules.pushforward f)).app M
  -- cohomology of `Q` on `Y`
  have hYQ : ∀ n : ℕ, 0 < n → IsZero (cohomologyOverField ℂ (f ≫ g) S.X₃ n) := fun n hn =>
    isZero_cohomologyOverField_X₃ (f ≫ g) hS n
      (isZero_cohomologyOverField_injective (f ≫ g) (Injective.under F) n hn) (hY (n + 1))
  have hZQ : ∀ n : ℕ, 0 < n → IsZero (cohomologyOverField ℂ g T.X₂ n) := fun n hn =>
    ((hYQ n hn).of_iso (KL.cohomologyPushforwardIsoOfIsZero f g S.X₃ hQ n).symm).of_iso
      (cohomologyOverFieldIso ℂ g (e0 S.X₃) n)
  have hZI : ∀ n : ℕ, 0 < n → IsZero (cohomologyOverField ℂ g T.X₁ n) := fun n hn => by
    refine IsZero.of_iso ?_ (cohomologyOverFieldIso ℂ g (e0 S.X₂) n)
    rw [isZero_cohomologyOverField_iff_plus, ← Stacks.DerivedIndexing.isZero_rightDerived_obj_iff]
    exact (Stacks.DerivedIndexing.rightAcyclic_iff_forall_nat _ _).1
      (Stacks.Cohomology.AffineComparison.rightAcyclic_moduleGlobalSections_pushforward_obj f _
        inferInstance) n hn
  have hpos : ∀ n : ℕ, 0 < n → IsZero (cohomologyOverField ℂ g (KL.RPush f 1 F) n) := fun n hn =>
    isZero_cohomologyOverField_X₃ g hT n (hZQ n hn) (hZI (n + 1) (by omega))
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have hvan' : ∀ p q : ℕ, 0 < p →
        IsZero (((Stacks.Cohomology.AffineBase.moduleGlobalSections Z).rightDerived p).obj
          (((Scheme.Modules.pushforward f).rightDerived q).obj F)) := fun p q hp => by
      have h1 : IsZero (cohomologyOverField ℂ g (KL.RPush f q F) p) := by
        by_cases hq : q = 1
        · subst hq; exact hpos p hp
        · exact KL.isZero_cohomologyOverField_of_isZero g (hv q hq) p
      have h2 : IsZero
          (cohomologyOverField ℂ g (((Scheme.Modules.pushforward f).rightDerived q).obj F) p) :=
        h1.of_iso (cohomologyOverFieldIso ℂ g
          ((Stacks.DerivedIndexing.rightDerivedIso (Scheme.Modules.pushforward f) q).app F) p)
      rw [ModuleCat.isZero_iff_subsingleton] at h2 ⊢
      exact h2
    exact ((hY 1).of_iso (KL.cohomologyOverFieldEdgeIso f F g hvan' 1).symm).of_iso
      (cohomologyOverFieldIso ℂ g
        ((Stacks.DerivedIndexing.rightDerivedIso (Scheme.Modules.pushforward f) 1).app F) 0).symm
  · exact hpos p hp

end Leray

section Square

variable {X : Over (Spec (.of ℂ))} (L : X.left.Modules) (t : Γ(L, ⊤))

/-- The square `X × C ⟶ C`, `X × C ⟶ X × X` over `C ⟶ X`, `pr₂ : X × X ⟶ X` is cartesian. -/
theorem isPullback_prodMap :
    IsPullback (pullback.snd X.hom (curveOf X L t)) (prodMap L t) (curveι L t) (snd X X).left := by
  refine IsPullback.of_bot (h₃₁ := X.hom) (v₂₁ := (fst X X).left) (v₂₂ := X.hom) ?_
    (prodMap_snd L t).symm (KL.isPullback_fst_snd X).flip
  rw [prodMap_fst]
  exact (IsPullback.of_hasPullback X.hom (curveOf X L t)).flip

instance : IsClosedImmersion (prodMap L t) :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion) (isPullback_prodMap L t) inferInstance

variable (A : (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules)
  (K : (X ⊗ X).left.Modules) (N : X.left.Modules)

/-- The family on `X × C`. -/
noncomputable def relFamily : (pullback X.hom (curveOf X L t)).Modules :=
  tens _ (tens _ ((Scheme.Modules.pullback (pullback.snd X.hom (curveOf X L t))).obj A)
      ((Scheme.Modules.pullback (prodMap L t)).obj K))
    ((Scheme.Modules.pullback (prodMap L t)).obj ((Scheme.Modules.pullback (fst X X).left).obj N))

/-- Affine base change: `pr₂^* i_* A ≅ j_* pr_C^* A`. -/
noncomputable def baseChangeIso [A.IsQuasicoherent] :
    (Scheme.Modules.pullback (snd X X).left).obj ((Scheme.Modules.pushforward (curveι L t)).obj A) ≅
      (Scheme.Modules.pushforward (prodMap L t)).obj
        ((Scheme.Modules.pullback (pullback.snd X.hom (curveOf X L t))).obj A) :=
  haveI := Stacks.AlgebraicGeometry.AffineBaseChangeIso.isIso_baseChangeNatTrans_of_isAffineHom
    (isPullback_prodMap L t) A
  asIso ((Stacks.AlgebraicGeometry.AffinePushforward.baseChangeNatTrans
    (isPullback_prodMap L t).w).app A)

/-- The projection formula for the closed immersion `j : X × C ⟶ X × X`, in `tens`. -/
noncomputable def projIso (G : (pullback X.hom (curveOf X L t)).Modules)
    (H : (X ⊗ X).left.Modules) :
    tens _ ((Scheme.Modules.pushforward (prodMap L t)).obj G) H ≅
      (Scheme.Modules.pushforward (prodMap L t)).obj
        (tens _ G ((Scheme.Modules.pullback (prodMap L t)).obj H)) :=
  Stacks.AffineProjectionFormula.closedImmersionProjectionFormulaIso (prodMap L t) G H

/-- `- ⊗ H` on an isomorphism. -/
noncomputable def tensMapIso {Y : Scheme.{0}} {F G : Y.Modules} (e : F ≅ G) (H : Y.Modules) :
    tens Y F H ≅ tens Y G H :=
  ((Stacks.SheafOfModules.Tensor.sheafTensor
    ⟨Y.toRingedSpace.presheaf, Y.toRingedSpace.IsSheaf⟩).mapIso e).app H

noncomputable def familyIso [A.IsQuasicoherent] :
    (family X K N).obj ((Scheme.Modules.pushforward (curveι L t)).obj A) ≅
      (Scheme.Modules.pushforward (prodMap L t)).obj (relFamily L t A K N) :=
  tensMapIso (tensMapIso (baseChangeIso L t A) K ≪≫ projIso L t _ K) _ ≪≫ projIso L t _ _

end Square

section Product

variable {Z₁ Z₂ : Scheme.{0}} (g₁ : Z₁ ⟶ Spec (.of ℂ)) (g₂ : Z₂ ⟶ Spec (.of ℂ))
  [IsProper g₁] [IsProper g₂] [Flat g₁]

/-- **No cohomology on a product from the fibres of `pr₂`.** -/
theorem isZero_cohomology_of_fibres (hP₂ : FinitePresentation (pullback.snd g₁ g₂))
    (G : (pullback g₁ g₂).Modules) [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} G 1]
    (h₂ : ∀ (y : Spec (.of ℂ) ⟶ Z₂) (hy : y ≫ g₂ = 𝟙 _) (i : ℕ), IsZero
      (cohomologyOverField ℂ g₁ ((Scheme.Modules.pullback (sec₂ g₁ g₂ y hy)).obj G) i))
    (n : ℕ) : IsZero (cohomologyOverField ℂ (pullback.fst g₁ g₂ ≫ g₁) G n) := by
  set r := pullback.snd g₁ g₂ with hr
  have : IsLocallyNoetherian Z₂ := LocallyOfFiniteType.isLocallyNoetherian g₂
  have : IsLocallyNoetherian (pullback g₁ g₂) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst g₁ g₂ ≫ g₁)
  have hGc : G.IsCoherent := AlgebraicGeometry.isCoherent_of_isFiniteLocallyFreeOfRank _ 1
  have hcoh₂ : ∀ q, (KL.RPush r q G).IsCoherent := fun q =>
    ProperCoherenceWitness.higherDirectImageIsCoherent _ _ _ inferInstance inferInstance _ hGc q
  have s1 : ∀ q, IsZero (KL.RPush r q G) := fun q => by
    have := hcoh₂ q
    have : (KL.RPush r q G).IsFiniteType := SheafOfModules.IsCoherent.isFiniteType
    refine KL.isZero_of_supp_eq_empty _ (Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_)
    obtain ⟨y, ⟨hy, -⟩, -⟩ := (supp_subset_image_pt g₂ (KL.RPush r q G) ∅ Set.finite_empty
      fun y hy _ => not_mem_supp_RPush_of_fibre r g₂ hP₂ G g₁ (sec₂ g₁ g₂ y hy) y hy
        (isPullback_sec₂ g₁ g₂ y hy) (h₂ y hy) q).1 hx
    exact hy
  have := KL.isZero_cohomology_of_baseVanishing r g₂ G
    (fun p q _ => KL.isZero_cohomologyOverField_of_isZero g₂ (s1 q) p) n (s1 n)
  rwa [← pullback.condition] at this

end Product

section Vanishing

open Stacks.Zeta

attribute [local instance] isInvertible_pullbackObj isInvertibleModule_invL
  KL.Reduced.isInvertibleModule_mumfordBundle KernelsDet.ofRank_one

variable {X : Over (Spec (.of ℂ))} (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- `L^∨` is invertible. -/
theorem isInvertibleModule_dualModule :
    Stacks.Ample.IsInvertibleModule X.left (Stacks.Duality.dualModule L) :=
  KernelsDet.isInvertibleModule_of_iso (invLIsoDual X L (isFiniteLocallyFree_of_invertible L))

attribute [local instance] isInvertibleModule_dualModule

/-- `[L^∨] = -[L]`. -/
theorem cls_dualModule : cls (Stacks.Duality.dualModule L) = -cls L := by
  rw [← KernelsDet.cls_congr (invLIsoDual X L (isFiniteLocallyFree_of_invertible L)), cls_invL]

variable [GrpObj X]

/-- `[Λ] = μ^*[L] - pr₂^*[L]`. -/
theorem cls_mumfordBundle : cls (KL.mumfordBundle X L) =
    Stacks.Picard.schemePullbackClass μ[X].left (cls L) -
      Stacks.Picard.schemePullbackClass (snd X X).left (cls L) := by
  unfold KL.mumfordBundle
  rw [KernelsDet.cls_tens, ← schemePullbackClass_cls μ[X].left L,
    ← schemePullbackClass_cls (snd X X).left (Stacks.Duality.dualModule L), cls_dualModule,
    spc_neg, sub_eq_add_neg]

variable (t : Γ(L, ⊤))
  (A : (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules)
  [Stacks.Ample.IsInvertibleModule _ A]
  (N : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left N]

/-- The family on `X × C` is invertible. -/
theorem isInvertibleModule_relFamily :
    Stacks.Ample.IsInvertibleModule _ (relFamily L t A (KL.mumfordBundle X L) N) := by
  unfold relFamily
  infer_instance

attribute [local instance] isInvertibleModule_relFamily

/-- **The restriction of the family to `X × {y}`** has class `[N] + [L] + φ_L(y)`. -/
theorem cls_sec₂_relFamily (y : Spec (.of ℂ) ⟶ (Stacks.RegularSectionSequence.zeroScheme X.left L
    t).subscheme) (hy : y ≫ curveOf X L t = 𝟙 _) :
    cls ((Scheme.Modules.pullback (sec₂ X.hom (curveOf X L t) y hy)).obj
        (relFamily L t A (KL.mumfordBundle X L) N)) =
      cls N + cls L + KL.phi X L (ptX L t y hy) := by
  have hptB : Stacks.Picard.schemePullbackClass (X.hom ≫ y) (cls A) = 0 :=
    spc_point (X' := Over.mk (curveOf X L t)) A (Over.homMk y hy) (toUnit X)
      (by rw [Over.comp_left, KLBaseChange.toUnit_left]; rfl)
  have hptL : Stacks.Picard.schemePullbackClass (toUnit X ≫ ptX L t y hy).left (cls L) = 0 :=
    spc_point (X' := X) L (ptX L t y hy) (toUnit X) rfl
  have hμ : (lift (𝟙 X) (toUnit X ≫ ptX L t y hy)).left ≫ μ[X].left =
      (translate X (ptX L t y hy)).left := by
    rw [← Over.comp_left]; rfl
  have hs : (lift (𝟙 X) (toUnit X ≫ ptX L t y hy)).left ≫ (snd X X).left =
      (toUnit X ≫ ptX L t y hy).left := by
    rw [← Over.comp_left, lift_snd]
  have hf : (lift (𝟙 X) (toUnit X ≫ ptX L t y hy)).left ≫ (fst X X).left = 𝟙 X.left := by
    rw [← Over.comp_left, lift_fst, Over.id_left]
  have hcls : cls (relFamily L t A (KL.mumfordBundle X L) N) =
      Stacks.Picard.schemePullbackClass (pullback.snd X.hom (curveOf X L t)) (cls A) +
        Stacks.Picard.schemePullbackClass (prodMap L t) (cls (KL.mumfordBundle X L)) +
        Stacks.Picard.schemePullbackClass (prodMap L t)
          (Stacks.Picard.schemePullbackClass (fst X X).left (cls N)) := by
    unfold relFamily
    rw [KernelsDet.cls_tens, KernelsDet.cls_tens,
      ← schemePullbackClass_cls (pullback.snd X.hom (curveOf X L t)) A,
      ← schemePullbackClass_cls (prodMap L t) (KL.mumfordBundle X L),
      ← schemePullbackClass_cls (prodMap L t) ((Scheme.Modules.pullback (fst X X).left).obj N),
      ← schemePullbackClass_cls (fst X X).left N]
  rw [← schemePullbackClass_cls (sec₂ X.hom (curveOf X L t) y hy), hcls, cls_mumfordBundle]
  rw [sub_eq_add_neg]
  simp only [Stacks.Picard.schemePullbackClass_add, spc_neg,
    Stacks.Picard.schemePullbackClass_comp (sec₂ X.hom (curveOf X L t) y hy) (prodMap L t),
    Stacks.Picard.schemePullbackClass_comp (sec₂ X.hom (curveOf X L t) y hy)
      (pullback.snd X.hom (curveOf X L t))]
  rw [sec₂_prodMap, sec₂_snd]
  simp only [Stacks.Picard.schemePullbackClass_comp]
  rw [hμ, hs, hf, hptB, hptL, Stacks.Picard.schemePullbackClass_id, phi_eq]
  change _ = cls N + cls L +
    (Stacks.Picard.schemePullbackClass (translate X (ptX L t y hy)).left (cls L) - cls L)
  abel

variable [IsAbelianVariety ℂ X]
  (hdim : topologicalKrullDim X.left = 2)
  (hamp : Scheme.Modules.IsAmple X.left L)
  (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)
  [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]

omit [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme] in
include hdim hamp hNS in
/-- **The family on `X × C` has no cohomology** when `[N] + [L] ∈ Pic⁰` and
`[N] + [L] + φ_L(y) ≠ 0` for every `y ∈ C`. -/
theorem isZero_cohomology_relFamily (hN : cls N + cls L ∈ Faltings.picZero ℂ X)
    (hx : ∀ (y : Spec (.of ℂ) ⟶ (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme)
      (hy : y ≫ curveOf X L t = 𝟙 _), cls N + cls L + KL.phi X L (ptX L t y hy) ≠ 0) (n : ℕ) :
    IsZero (cohomologyOverField ℂ (pullback.fst X.hom (curveOf X L t) ≫ X.hom)
      (relFamily L t A (KL.mumfordBundle X L) N) n) := by
  refine isZero_cohomology_of_fibres X.hom (curveOf X L t)
    ⟨inferInstance, inferInstance, inferInstance⟩ _ (fun y hy i => ?_) n
  have hc := cls_sec₂_relFamily L t A N y hy
  have hz := hi_eq_zero hdim L hamp hNS _
    (hc ▸ add_mem hN (phi_mem_picZero L _)) (hc ▸ hx y hy) i
  have hcoh := Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible _
    ((Scheme.Modules.pullback (sec₂ X.hom (curveOf X L t) y hy)).obj
      (relFamily L t A (KL.mumfordBundle X L) N))
  have := finiteDimensional_cohomologyOverField_of_isProper ℂ X.hom
    ((Scheme.Modules.pullback (sec₂ X.hom (curveOf X L t) y hy)).obj
      (relFamily L t A (KL.mumfordBundle X L) N)) i
  exact ModuleCat.isZero_iff_subsingleton.2 (Module.finrank_zero_iff.1 hz)

omit [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)] in
include hdim hamp hNS in
/-- **The family of `i_* A` on `X × X` has no cohomology**, under the same hypotheses. -/
theorem isZero_cohomology_family_pushforward (hN : cls N + cls L ∈ Faltings.picZero ℂ X)
    (hx : ∀ (y : Spec (.of ℂ) ⟶ (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme)
      (hy : y ≫ curveOf X L t = 𝟙 _), cls N + cls L + KL.phi X L (ptX L t y hy) ≠ 0) (n : ℕ) :
    IsZero (cohomologyOverField ℂ ((fst X X).left ≫ X.hom)
      ((family X (KL.mumfordBundle X L) N).obj
        ((Scheme.Modules.pushforward (curveι L t)).obj A)) n) := by
  have : IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme :=
    inferInstance
  have hAc := Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible _ A
  have : A.IsQuasicoherent :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent A).1
  have h1 := isZero_cohomology_relFamily L t A N hdim hamp hNS hN hx n
  have e : prodMap L t ≫ (fst X X).left ≫ X.hom =
      pullback.fst X.hom (curveOf X L t) ≫ X.hom := by rw [prodMap_fst_assoc]
  rw [← e] at h1
  exact (h1.of_iso (cohomologyOverFieldPushforwardIsoOfIsClosedImmersion ℂ (prodMap L t)
    ((fst X X).left ≫ X.hom) _ n).symm).of_iso
      (cohomologyOverFieldIso ℂ _ (familyIso L t A (KL.mumfordBundle X L) N) n)

end Vanishing

section TorsionFree

/-- **The direct image of a torsion-free module along a surjective morphism of integral schemes is
torsion free.** -/
theorem isTorsionFree_pushforward {Y X : Scheme.{0}} [IsIntegral Y] [IsIntegral X] (f : Y ⟶ X)
    [Surjective f] (G : Y.Modules) [G.IsQuasicoherent] (hG : IsTorsionFree G)
    [((Scheme.Modules.pushforward f).obj G).IsQuasicoherent] :
    IsTorsionFree ((Scheme.Modules.pushforward f).obj G) := by
  rw [isTorsionFree_iff_forall_isAffineOpen]
  intro U hU
  refine ⟨fun r hr s t hst => ?_⟩
  by_cases hne : Nonempty U
  · have : IsDomain Γ(X, U) := IsIntegral.component_integral U
    have hr0 : r ≠ 0 := hr.ne_zero
    have hb : f.app U r ≠ 0 := by
      intro hb0
      have h1 : f ⁻¹ᵁ X.basicOpen r = ⊥ := by
        rw [Scheme.preimage_basicOpen, hb0, Scheme.basicOpen_zero]
      have h2 : X.basicOpen r = ⊥ := by
        ext x
        simp only [TopologicalSpace.Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
        intro hx
        obtain ⟨y, rfl⟩ := f.surjective x
        have : y ∈ f ⁻¹ᵁ X.basicOpen r := hx
        rw [h1] at this
        exact this
      exact hr0 ((basicOpen_eq_bot_iff r).1 h2)
    have hbs : f.app U r • (show Γ(G, f ⁻¹ᵁ U) from s - t) = 0 := by
      have : r • (s - t) = 0 := by rw [smul_sub]; exact sub_eq_zero.2 hst
      exact this
    exact sub_eq_zero.1 (hG _ _
      (Stacks.AlgebraicGeometry.TorsionQuasicoherent.isTorsionSection_of_smul_eq_zero G hb hbs))
  · have hbot : U = ⊥ := by
      ext y
      simp only [TopologicalSpace.Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
      exact fun hy => hne ⟨⟨y, hy⟩⟩
    rw [eq_zero_of_eq_bot _ hbot s, eq_zero_of_eq_bot _ hbot t]

end TorsionFree

section Zero

open Stacks.Zeta

attribute [local instance] isInvertible_pullbackObj isInvertibleModule_invL
  KL.Reduced.isInvertibleModule_mumfordBundle KernelsDet.ofRank_one isInvertibleModule_fibreBundle

variable {X : Over (Spec (.of ℂ))} (L : X.left.Modules) (t : Γ(L, ⊤))
  (A : (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules)
  (K : (X ⊗ X).left.Modules)

/-- The untwisted family on `X × C`: `pr_C^* A ⊗ K|_{X × C}`. -/
noncomputable def relFamily0 : (pullback X.hom (curveOf X L t)).Modules :=
  tens _ ((Scheme.Modules.pullback (pullback.snd X.hom (curveOf X L t))).obj A)
    ((Scheme.Modules.pullback (prodMap L t)).obj K)

/-- **`R⁰Φ₀(i_* A) ≅ pr_{X*}(pr_C^* A ⊗ K|_{X × C})`**. -/
noncomputable def phi0Iso [A.IsQuasicoherent] :
    (Phi0 X K 0).obj ((Scheme.Modules.pushforward (curveι L t)).obj A) ≅
      (Scheme.Modules.pushforward (pullback.fst X.hom (curveOf X L t))).obj
        (relFamily0 L t A K) :=
  (Stacks.RightDerivedPlus.rightDerivedPlusZeroIso
      (Scheme.Modules.pushforward (fst X X).left)).app _ ≪≫
    (Scheme.Modules.pushforward (fst X X).left).mapIso
      (tensMapIso (baseChangeIso L t A) K ≪≫ projIso L t _ K) ≪≫
    (Scheme.Modules.pushforwardComp (prodMap L t) (fst X X).left).app _ ≪≫
    (Scheme.Modules.pushforwardCongr (prodMap_fst L t)).app _

variable [GrpObj X] [Stacks.Ample.IsInvertibleModule X.left L]
  [Stacks.Ample.IsInvertibleModule _ A]

/-- The untwisted family is invertible. -/
theorem isInvertibleModule_relFamily0 :
    Stacks.Ample.IsInvertibleModule _ (relFamily0 L t A (KL.mumfordBundle X L)) := by
  unfold relFamily0
  infer_instance

attribute [local instance] isInvertibleModule_relFamily0 isInvertibleModule_dualModule

variable [IsAbelianVariety ℂ X]

/-- **The restriction of the untwisted family to `{a} × C`** is `A ⊗ (P_a|_C)`. -/
theorem nonempty_sec₁_relFamily0_iso (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    Nonempty ((Scheme.Modules.pullback (sec₁ X.hom (curveOf X L t) a.left (Over.w a))).obj
        (relFamily0 L t A (KL.mumfordBundle X L)) ≅
      tens _ A ((Scheme.Modules.pullback (curveι L t)).obj (fibreBundle L a))) := by
  refine KernelsDet.nonempty_iso_of_cls_eq ?_
  have hcls : cls (relFamily0 L t A (KL.mumfordBundle X L)) =
      Stacks.Picard.schemePullbackClass (pullback.snd X.hom (curveOf X L t)) (cls A) +
        Stacks.Picard.schemePullbackClass (prodMap L t) (cls (KL.mumfordBundle X L)) := by
    unfold relFamily0
    rw [KernelsDet.cls_tens,
      ← schemePullbackClass_cls (pullback.snd X.hom (curveOf X L t)) A,
      ← schemePullbackClass_cls (prodMap L t) (KL.mumfordBundle X L)]
  rw [← schemePullbackClass_cls (sec₁ X.hom (curveOf X L t) a.left (Over.w a)), hcls,
    cls_mumfordBundle, sub_eq_add_neg]
  simp only [Stacks.Picard.schemePullbackClass_add, spc_neg,
    Stacks.Picard.schemePullbackClass_comp (sec₁ X.hom (curveOf X L t) a.left (Over.w a))
      (prodMap L t),
    Stacks.Picard.schemePullbackClass_comp (sec₁ X.hom (curveOf X L t) a.left (Over.w a))
      (pullback.snd X.hom (curveOf X L t))]
  rw [sec₁_prodMap, sec₁_snd]
  simp only [Stacks.Picard.schemePullbackClass_comp, Category.assoc]
  rw [fibreSection_mu, fibreSection_snd, Category.comp_id,
    Stacks.Picard.schemePullbackClass_id, KernelsDet.cls_tens,
    ← schemePullbackClass_cls (curveι L t) (fibreBundle L a), cls_fibreBundle, phi_eq]
  rw [show ∀ x y, Stacks.Picard.schemePullbackClass (curveι L t) (x - y) =
      Stacks.Picard.schemePullbackClass (curveι L t) x -
        Stacks.Picard.schemePullbackClass (curveι L t) y from
    fun x y => map_sub (Stacks.Picard.schemePullbackClassHom (curveι L t)) x y]
  change _ = cls A + (Stacks.Picard.schemePullbackClass (curveι L t)
    (Stacks.Picard.schemePullbackClass (translate X a).left (cls L)) -
      Stacks.Picard.schemePullbackClass (curveι L t) (cls L))
  rw [Stacks.Picard.schemePullbackClass_comp]
  abel

variable [IsProper (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]

/-- **`R⁰Φ₀(i_* A) = 0` from one point.** If `H^*(X, i_* A ⊗ P_{a₀}) = 0` for one `ℂ`-point `a₀`,
`P_a = t_a^* L ⊗ L^∨`, then `pr₁_*(pr₂^*(i_* A) ⊗ Λ) = 0`: it is `pr_{X*}` of an invertible
sheaf on the integral `X × C`, hence torsion free, and `a₀` is off its support (base change). -/
theorem isZero_Phi0_zero_of_point (a₀ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (hX : ∀ i : ℕ, hi X (tens X.left ((Scheme.Modules.pushforward (curveι L t)).obj A)
      (fibreBundle L a₀)) i = 0) :
    IsZero ((Phi0 X (KL.mumfordBundle X L) 0).obj
      ((Scheme.Modules.pushforward (curveι L t)).obj A)) := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hAc := Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible _ A
  have : A.IsQuasicoherent :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent A).1
  have : IsIntegral (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme :=
    (inferInstance : IsVariety ℂ (curveOf X L t)).toIsIntegral
  set G := relFamily0 L t A (KL.mumfordBundle X L) with hG
  set pX := pullback.fst X.hom (curveOf X L t) with hpX
  have : IsLocallyNoetherian (pullback X.hom (curveOf X L t)) :=
    LocallyOfFiniteType.isLocallyNoetherian (pX ≫ X.hom)
  have hGc : G.IsCoherent := Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible _ G
  have : G.IsQuasicoherent :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent G).1
  have hGtf : IsTorsionFree G :=
    isTorsionFree_of_isReflexive G (isReflexive_of_isFiniteLocallyFree G)
  refine IsZero.of_iso ?_ (phi0Iso L t A (KL.mumfordBundle X L))
  have e0 : KL.RPush pX 0 G ≅ (Scheme.Modules.pushforward pX).obj G :=
    (Stacks.RightDerivedPlus.rightDerivedPlusZeroIso (Scheme.Modules.pushforward pX)).app G
  have hRc : (KL.RPush pX 0 G).IsCoherent :=
    ProperCoherenceWitness.higherDirectImageIsCoherent _ _ _ inferInstance inferInstance _ hGc 0
  have hMc : ((Scheme.Modules.pushforward pX).obj G).IsCoherent :=
    Stacks.AlgebraicGeometry.IrreducibleDevissage.isCoherent_of_iso' e0.symm hRc
  have : ((Scheme.Modules.pushforward pX).obj G).IsQuasicoherent :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent _).1
  have hMtf := isTorsionFree_pushforward pX G hGtf
  -- the point `a₀` is off the support
  have hvan : ∀ i : ℕ, IsZero (cohomologyOverField ℂ (curveOf X L t)
      ((Scheme.Modules.pullback (sec₁ X.hom (curveOf X L t) a₀.left (Over.w a₀))).obj G) i) := by
    intro i
    obtain ⟨e⟩ := nonempty_sec₁_relFamily0_iso L t A a₀
    have hc1 := Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible _
      ((Scheme.Modules.pullback (sec₁ X.hom (curveOf X L t) a₀.left (Over.w a₀))).obj G)
    have := finiteDimensional_cohomologyOverField_of_isProper ℂ (curveOf X L t)
      ((Scheme.Modules.pullback (sec₁ X.hom (curveOf X L t) a₀.left (Over.w a₀))).obj G) i
    have h1 := finrank_cohomologyOverField_eq_of_iso ℂ (curveOf X L t) e i
    have h2 := finrank_cohomologyOverField_pushforward_of_isClosedImmersion ℂ (curveι L t) X.hom
      (tens _ A ((Scheme.Modules.pullback (curveι L t)).obj (fibreBundle L a₀))) i
    have h3 := finrank_cohomologyOverField_eq_of_iso ℂ X.hom
      (Stacks.AffineProjectionFormula.closedImmersionProjectionFormulaIso (curveι L t) A
        (fibreBundle L a₀)) i
    have h4 : Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t)
        ((Scheme.Modules.pullback (sec₁ X.hom (curveOf X L t) a₀.left (Over.w a₀))).obj G) i) =
        0 := by
      rw [h1]
      exact h2.trans (h3.symm.trans (hX i))
    exact ModuleCat.isZero_iff_subsingleton.2 (Module.finrank_zero_iff.1 h4)
  have hns : pt a₀.left ∉ _root_.SheafOfModules.supp ((Scheme.Modules.pushforward pX).obj G) := by
    rw [← SheafOfModules.supp_eq_of_iso e0]
    exact not_mem_supp_RPush_of_fibre pX X.hom ⟨inferInstance, inferInstance, inferInstance⟩ G
      (curveOf X L t) (sec₁ X.hom (curveOf X L t) a₀.left (Over.w a₀)) a₀.left (Over.w a₀)
      (isPullback_sec₁ X.hom (curveOf X L t) a₀.left (Over.w a₀)) hvan 0
  have : ((Scheme.Modules.pushforward pX).obj G).IsFiniteType :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent _).2
  have hrk : rk X ((Scheme.Modules.pushforward pX).obj G) = 0 :=
    ChiEndCore.rk_eq_zero_of_supp X _ _ (SheafOfModules.isClosed_supp _)
      (fun hu => hns (hu ▸ Set.mem_univ _)) subset_rfl
  exact ExtMin.isZero_of_mono_of_rk_zero (𝟙 _) hMc hMtf hMc hrk

end Zero

section Main

open Stacks.Zeta

attribute [local instance] KernelsDet.ofRank_one

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  (hdim : topologicalKrullDim X.left = 2)
  (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
  (hamp : Scheme.Modules.IsAmple X.left L)
  (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)
  (N : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left N]
  (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
  (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)

include hdim hamp hNS in
/-- **`H^*(X, R¹Φ_N(i_* 𝒪_C(D))) = 0`** for `[N] + [L] ∈ Pic⁰` with `[N] + [L] + φ_L(y) ≠ 0` on
`C`, given `R⁰Φ₀(i_* 𝒪_C(D)) = 0`. -/
theorem hi_thetaFunctor_one_pushedLineBundle (hN : cls N + cls L ∈ Faltings.picZero ℂ X)
    (hx : ∀ (y : Spec (.of ℂ) ⟶ (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme)
      (hy : y ≫ curveOf X L t = 𝟙 _), cls N + cls L + KL.phi X L (ptX L t y hy) ≠ 0)
    (h0 : IsZero ((Phi0 X (KL.mumfordBundle X L) 0).obj (pushedLineBundle L t D))) (p : ℕ) :
    hi X ((thetaFunctor L N 1).obj (pushedLineBundle L t D)) p = 0 := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hM : (pushedLineBundle L t D).IsCoherent := pushedCoherent X L t D
  have hs := pushedSuppDim L t D
  have hA := isInvertibleModule_lineBundle L t D
  have hv : ∀ q : ℕ, q ≠ 1 → IsZero (KL.RPush (fst X X).left q
      ((family X (KL.mumfordBundle X L) N).obj (pushedLineBundle L t D))) := by
    intro q hq
    obtain rfl | rfl | h3 : q = 0 ∨ q = 2 ∨ 2 < q := by omega
    · exact isZero_thetaFunctor_of_isZero_Phi0 L N 0 h0
    · exact isZero_Phi_two_of_supp_dim_le_one hdim _ N hM hs
    · exact isZero_Phi_of_two_lt hdim _ N hM q h3
  have hz := isZero_cohomology_RPush_one (fst X X).left X.hom _ hv
    (isZero_cohomology_family_pushforward L t (lineBundle L t D) N hdim hamp hNS hN hx) p
  have : Subsingleton (cohomologyOverField ℂ X.hom
      ((thetaFunctor L N 1).obj (pushedLineBundle L t D)) p) :=
    ModuleCat.isZero_iff_subsingleton.1 hz
  exact Module.finrank_zero_of_subsingleton

include hdim hamp hNS in
/-- **`c₀ = 0`**: `χ(R¹Φ_N(i_* 𝒪_C(D))) = 0`. -/
theorem chi_thetaFunctor_one_pushedLineBundle (hN : cls N + cls L ∈ Faltings.picZero ℂ X)
    (hx : ∀ (y : Spec (.of ℂ) ⟶ (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme)
      (hy : y ≫ curveOf X L t = 𝟙 _), cls N + cls L + KL.phi X L (ptX L t y hy) ≠ 0)
    (h0 : IsZero ((Phi0 X (KL.mumfordBundle X L) 0).obj (pushedLineBundle L t D))) :
    chi X ((thetaFunctor L N 1).obj (pushedLineBundle L t D)) = 0 := by
  unfold chi
  simp [hi_thetaFunctor_one_pushedLineBundle hdim L hamp hNS N t D hN hx h0]

/-- An additive functor that kills `𝒪` kills `𝒪^h` (any preadditive target). -/
theorem isZero_obj_free' {Y : Scheme.{0}} {D : Type*} [Category D] [Preadditive D]
    (F : Y.Modules ⥤ D) [F.Additive] (h : ℕ)
    (hz : IsZero (F.obj (SheafOfModules.unit Y.ringCatSheaf))) :
    IsZero (F.obj (SheafOfModules.free (R := Y.ringCatSheaf) (Fin h))) := by
  let f : Fin h → Y.Modules := fun _ => SheafOfModules.unit Y.ringCatSheaf
  have hb : IsZero (F.obj (⨁ f)) := by
    rw [IsZero.iff_id_eq_zero, ← F.map_id, ← biproduct.total, F.map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [F.map_comp, hz.eq_of_tgt (F.map (biproduct.π f j)) 0, zero_comp]
  exact hb.of_iso (F.mapIso (biproduct.isoCoproduct f).symm)

include hdim hamp hNS in
/-- **From `H²(𝒲 ⊗ P_a) = 0` to `H^*(i_* A ⊗ P_a) = 0`**, for `φ_L(a) ≠ 0`, `deg D = n`,
`g = n + 1`: the sequence `0 ⟶ 𝒲 ⊗ P ⟶ P^h ⟶ i_* A ⊗ P ⟶ 0`, `H^*(P) = 0`, and
`χ(i_* A ⊗ P) = χ(i_* A) = 0`. -/
theorem hi_pushedLineBundle_tens_fibreBundle (n : ℕ) (hg : genus (curveOf X L t) = n + 1)
    (hd : divDeg D = n) {h : ℕ} (s : Fin h → (pushedLineBundle L t D).sections)
    (hepi : Epi (evalMap _ s)) (a₀ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (hφ : KL.phi X L a₀ ≠ 0)
    (ha : hi X (tens X.left (lmDual _ s) (fibreBundle L a₀)) 2 = 0) (i : ℕ) :
    hi X (tens X.left (pushedLineBundle L t D) (fibreBundle L a₀)) i = 0 := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hPinv := isInvertibleModule_fibreBundle L a₀
  set P := fibreBundle L a₀ with hP
  have hcls : cls P = KL.phi X L a₀ := cls_fibreBundle L a₀
  have hp : cls P ∈ Faltings.picZero ℂ X := by rw [hcls]; exact phi_mem_picZero L a₀
  have hne : cls P ≠ 0 := by rw [hcls]; exact hφ
  have hM : (pushedLineBundle L t D).IsCoherent := pushedCoherent X L t D
  have hS := (lmSeq_shortExact _ s hepi).map_of_exact (tensorRightInvertible X.left P)
  -- the middle term has no cohomology
  have hmid : ∀ p : ℕ, IsZero (cohomologyOverField ℂ X.hom
      ((tensorRightInvertible X.left P).obj (SheafOfModules.free (Fin h))) p) := by
    intro p
    rw [isZero_cohomologyOverField_iff_plus]
    refine isZero_obj_free' (tensorRightInvertible X.left P ⋙
      (Stacks.Cohomology.AffineBase.moduleGlobalSections X.left).rightDerivedPlus p) h ?_
    change IsZero (((Stacks.Cohomology.AffineBase.moduleGlobalSections X.left).rightDerivedPlus
      p).obj (tens X.left (SheafOfModules.unit X.left.ringCatSheaf) P))
    rw [← isZero_cohomologyOverField_iff_plus X.hom]
    have h1 := hi_eq_zero hdim L hamp hNS P hp hne p
    have h2 := finrank_cohomologyOverField_eq_of_iso ℂ X.hom (KL.unitTensIso X.left P) p
    have hPc := Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible X.left P
    have := Stacks.AlgebraicGeometry.IrreducibleDevissage.isCoherent_of_iso'
      (KL.unitTensIso X.left P) hPc
    have := finiteDimensional_cohomologyOverField_of_isProper ℂ X.hom
      (tens X.left (SheafOfModules.unit X.left.ringCatSheaf) P) p
    exact ModuleCat.isZero_iff_subsingleton.2 (Module.finrank_zero_iff.1 (h2.trans h1))
  have hWc : (tens X.left (lmDual _ s) P).IsCoherent := by
    have := isCoherent_lmDual hM s
    exact SheafOfModules.isCoherent_tensorSheaf_of_isInvertible X.left _ _
  have hW : ∀ p : ℕ, 2 ≤ p → IsZero (cohomologyOverField ℂ X.hom
      (tens X.left (lmDual _ s) P) p) := by
    intro p hp2
    obtain rfl | h3 : p = 2 ∨ 2 < p := by omega
    · have := finiteDimensional_cohomologyOverField_of_isProper ℂ X.hom
        (tens X.left (lmDual _ s) P) 2
      exact ModuleCat.isZero_iff_subsingleton.2 (Module.finrank_zero_iff.1 ha)
    · exact isZero_cohomologyOverField_of_topologicalKrullDim_le ℂ X.hom _
        (by rw [hdim]; rfl) (by omega)
  have hpos : ∀ p : ℕ, 1 ≤ p → IsZero (cohomologyOverField ℂ X.hom
      (tens X.left (pushedLineBundle L t D) P) p) := fun p hp1 =>
    isZero_cohomologyOverField_X₃ X.hom hS p (hmid p) (hW (p + 1) (by omega))
  have hfin : ∀ p : ℕ, 1 ≤ p → hi X (tens X.left (pushedLineBundle L t D) P) p = 0 := by
    intro p hp1
    have : Subsingleton (cohomologyOverField ℂ X.hom
        (tens X.left (pushedLineBundle L t D) P) p) :=
      ModuleCat.isZero_iff_subsingleton.1 (hpos p hp1)
    exact Module.finrank_zero_of_subsingleton
  obtain _ | i := i
  · have hχ := chi_pushedLineBundle_tens hdim L hamp hNS t D P 0 (by simpa using hp)
    rw [chi_pushedLineBundle L t D, hd, hg,
      AbelianPetri.chi_eq_of_hi_eq_zero X _ (fun m hm => hfin m (by omega)),
      hfin 1 le_rfl, hfin 2 (by norm_num)] at hχ
    push_cast at hχ
    omega
  · exact hfin _ (by omega)

include hdim in
/-- **T2 for the pencil, from one point.** `χ(𝒯) = 2 n²` and `rk 𝒯 = 0`, for `N` of class
`-[L] + ξ`, `ξ ∈ Pic⁰` with `ξ + φ_L(y) ≠ 0` on `C`, given one `ℂ`-point `a₀` off `K(L)` with
`H²(X, 𝒲 ⊗ P_{a₀}) = 0`. No named statement is used. -/
theorem theta_numerics_of_point (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)
    (hg : genus (curveOf X L t) = n + 1) (hd : divDeg D = n)
    (hN : cls N + cls L ∈ Faltings.picZero ℂ X)
    (hx : ∀ (y : Spec (.of ℂ) ⟶ (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme)
      (hy : y ≫ curveOf X L t = 𝟙 _), cls N + cls L + KL.phi X L (ptX L t y hy) ≠ 0)
    (s : Fin 2 → (pushedLineBundle L t D).sections) (hepi : Epi (evalMap _ s))
    (a₀ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (hφ : KL.phi X L a₀ ≠ 0)
    (ha : hi X (tens X.left (lmDual _ s) (fibreBundle L a₀)) 2 = 0) :
    chi X (thetaSheaf L N _ s) = 2 * (n : ℤ) ^ 2 ∧ rk X (thetaSheaf L N _ s) = 0 := by
  have hA := isInvertibleModule_lineBundle L t D
  have h0 : IsZero ((Phi0 X (KL.mumfordBundle X L) 0).obj (pushedLineBundle L t D)) :=
    isZero_Phi0_zero_of_point L t (lineBundle L t D) a₀
      (hi_pushedLineBundle_tens_fibreBundle hdim L hamp hNS t D n hg hd s hepi a₀ hφ ha)
  have hc := chi_thetaFunctor_one_pushedLineBundle hdim L hamp hNS N t D hN hx h0
  obtain ⟨h1, -, h3⟩ := theta_numerics_of_chi_one hdim L N hamp n hn hh0 hNS t D s hepi a₀ ha 0 _
    hc rfl
  exact ⟨by rw [h1, zero_add], h3⟩

/-- **The twist**: `N_{x₀} = L⁻¹ ⊗ P_{x₀}⁻¹`, of class `-[L] - φ_L(x₀)`. -/
noncomputable def twistN (x₀ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) : X.left.Modules :=
  tens X.left (invL X L) (invL X (fibreBundle L x₀))

omit [IsAbelianVariety ℂ X] in
/-- The twist is invertible. -/
theorem isInvertibleModule_twistN (x₀ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    Stacks.Ample.IsInvertibleModule X.left (twistN L x₀) := by
  have := isInvertibleModule_fibreBundle L x₀
  have := isInvertibleModule_invL L
  have := isInvertibleModule_invL (fibreBundle L x₀)
  exact KernelsDet.isInvertibleModule_tens _ _

attribute [local instance] isInvertibleModule_twistN

omit [IsAbelianVariety ℂ X] in
/-- `[N_{x₀}] = -[L] - φ_L(x₀)`. -/
theorem cls_twistN (x₀ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    cls (twistN L x₀) = -cls L - KL.phi X L x₀ := by
  have := isInvertibleModule_fibreBundle L x₀
  have := isInvertibleModule_invL L
  have := isInvertibleModule_invL (fibreBundle L x₀)
  unfold twistN
  rw [KernelsDet.cls_tens, cls_invL, cls_invL, cls_fibreBundle, sub_eq_add_neg]

include hdim in
/-- **T2 for the pencil, with the twist chosen.** For `x₀ ∉ C + K(L)` (that is
`φ_L(x₀) ≠ φ_L(y)` for `y ∈ C(ℂ)`; such points exist, `DualCurveInfinite.exists_phi_ne`) and
`N = L⁻¹ ⊗ P_{x₀}⁻¹`: `χ(𝒯) = 2 n²` and `rk 𝒯 = 0`, given one `ℂ`-point `a₀` off `K(L)` with
`H²(X, 𝒲 ⊗ P_{a₀}) = 0`. -/
theorem theta_numerics_twistN (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)
    (hg : genus (curveOf X L t) = n + 1) (hd : divDeg D = n)
    (x₀ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (hx₀ : ∀ (y : Spec (.of ℂ) ⟶ (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme)
      (hy : y ≫ curveOf X L t = 𝟙 _), KL.phi X L x₀ ≠ KL.phi X L (ptX L t y hy))
    (s : Fin 2 → (pushedLineBundle L t D).sections) (hepi : Epi (evalMap _ s))
    (a₀ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (hφ : KL.phi X L a₀ ≠ 0)
    (ha : hi X (tens X.left (lmDual _ s) (fibreBundle L a₀)) 2 = 0) :
    chi X (thetaSheaf L (twistN L x₀) _ s) = 2 * (n : ℤ) ^ 2 ∧
      rk X (thetaSheaf L (twistN L x₀) _ s) = 0 := by
  have hc : cls (twistN L x₀) + cls L = -KL.phi X L x₀ := by rw [cls_twistN]; abel
  refine theta_numerics_of_point hdim L (twistN L x₀) t D hamp n hn hh0 hNS hg hd ?_ ?_ s hepi a₀
    hφ ha
  · rw [hc]
    exact (Faltings.picZero ℂ X).neg_mem (phi_mem_picZero L x₀)
  · intro y hy h
    rw [hc, neg_add_eq_zero] at h
    exact hx₀ y hy h

end Main

end AbelianPetri.Spectral.Theta
