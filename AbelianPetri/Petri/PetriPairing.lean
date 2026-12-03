/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.KLFirstOrder
import StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.TensorSection
import AbelianPetri.Petri.PetriModel

/-!
# (F) The Petri map is the multiplication of sections

`petriMap g D K` is the multiplication `L(D) ⊗ L(K - D) → ℂ(C)` in the function field. Here it is
compared with the sheaf multiplication `Γ(𝒪(D)) × Γ(𝒪(K - D)) → Γ(𝒪(D) ⊗ 𝒪(K - D))`:

* `mulSec L N m n`: the product of two global sections, a global section of `L ⊗ N`;
* `TensorPairingInjective g L N`: the multiplication `Γ(L) ⊗_ℂ Γ(N) → Γ(L ⊗ N)` is injective,
  stated without the tensor product of the two spaces of sections;
* `petriMap_injective_iff_tensorPairing` (proved): `petriMap g D K` is injective iff
  `TensorPairingInjective g 𝒪(D) 𝒪(K - D)`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TensorProduct

set_option synthInstance.maxHeartbeats 200000

namespace AbelianPetri
namespace Sard

open InfBN Stacks.Zeta

namespace PetriPairing

/-! ### Linear algebra -/

section LinAlg

variable {k : Type} [Field k]

/-- Over a field: `∑ aᵢ ⊗ bᵢ = 0` with the `aᵢ` linearly independent forces every `bᵢ = 0`. -/
theorem eq_zero_of_sum_tmul_eq_zero {P Q : Type} [AddCommGroup P] [Module k P] [AddCommGroup Q]
    [Module k Q] {d : ℕ} (a : Fin d → P) (b : Fin d → Q) (ha : LinearIndependent k a)
    (h : ∑ i, a i ⊗ₜ[k] b i = 0) : ∀ i, b i = 0 := by
  classical
  intro j
  obtain ⟨g, hg⟩ := (Finsupp.linearCombination k a).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 ha)
  let φ : P →ₗ[k] k := Finsupp.lapply j ∘ₗ g
  have hφ : ∀ i, φ (a i) = if i = j then 1 else 0 := by
    intro i
    have h1 : g (a i) = Finsupp.single i 1 := by
      have := LinearMap.congr_fun hg (Finsupp.single i 1)
      simpa using this
    change (g (a i)) j = _
    rw [h1, Finsupp.single_apply]
  have h2 := congrArg ((TensorProduct.lid k Q).toLinearMap ∘ₗ LinearMap.rTensor Q φ) h
  simpa [map_sum, hφ] using h2

/-- **Injectivity of a multiplication map, without the tensor product.** `P, Q` subspaces of a
field extension `F` of `k`, identified with `V, W`; `m : V → W → T` a product whose sums vanish
exactly when the corresponding sums of products in `F` do. Then `P ⊗ Q → F` is injective iff
`∑ m(vᵢ, wᵢ) = 0` with the `vᵢ` independent forces `wᵢ = 0`. -/
theorem injective_iff_pairing {F : Type} [Field F] [Algebra k F] (P Q : Submodule k F)
    [FiniteDimensional k P] {V W T : Type} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] [AddCommGroup T] (α : V ≃ₗ[k] P) (β : W ≃ₗ[k] Q) (m : V → W → T)
    (hm : ∀ (d : ℕ) (v : Fin d → V) (w : Fin d → W),
      ∑ i, m (v i) (w i) = 0 ↔ ∑ i, (α (v i) : F) * (β (w i) : F) = 0) :
    Function.Injective (TensorProduct.lift ((LinearMap.mul k F).compl₁₂ P.subtype Q.subtype)) ↔
      ∀ (d : ℕ) (v : Fin d → V) (w : Fin d → W), LinearIndependent k v →
        ∑ i, m (v i) (w i) = 0 → ∀ i, w i = 0 := by
  set μ := TensorProduct.lift ((LinearMap.mul k F).compl₁₂ P.subtype Q.subtype) with hμdef
  have hμ : ∀ (d : ℕ) (a : Fin d → P) (b : Fin d → Q),
      μ (∑ i, a i ⊗ₜ[k] b i) = ∑ i, (a i : F) * (b i : F) := by
    intro d a b
    simp [hμdef, map_sum]
  constructor
  · intro hinj d v w hv hsum i
    have h1 := (hm d v w).1 hsum
    have h0 : ∑ i, α (v i) ⊗ₜ[k] β (w i) = 0 := by
      apply hinj
      rw [hμ, h1, map_zero]
    have h2 := eq_zero_of_sum_tmul_eq_zero (fun i => α (v i)) (fun i => β (w i))
      (hv.map' α.toLinearMap α.ker) h0 i
    exact (LinearEquiv.map_eq_zero_iff β).1 h2
  · intro h
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_left (Module.finBasis k P) z
    rw [Finsupp.sum_fintype _ _ (fun i => tmul_zero _ _)] at hz ⊢
    rw [hμ] at hz
    have hw := h _ (fun i => α.symm (Module.finBasis k P i)) (fun i => β.symm (c i))
      ((Module.finBasis k P).linearIndependent.map' α.symm.toLinearMap α.symm.ker)
      ((hm _ _ _).2 (by simpa using hz))
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [(LinearEquiv.map_eq_zero_iff β.symm).1 (hw i), tmul_zero]

end LinAlg

/-! ### The product of two global sections -/

section Mul

variable {X : Scheme.{0}} (L N : X.Modules)

/-- The product of two global sections, a global section of `L ⊗ N`. -/
noncomputable def mulSec (m : Γ(L, ⊤)) (n : Γ(N, ⊤)) : Γ(Scheme.Modules.tensorObj L N, ⊤) :=
  (PresheafOfModules.tensorSheafUnit L N).app (op ⊤) (m ⊗ₜ n)

/-- The germ of a product is the product of the germs. -/
theorem germ_mulSec (m : Γ(L, ⊤)) (n : Γ(N, ⊤)) (x : X) :
    (Scheme.Modules.tensorObj L N).presheaf.germ ⊤ x trivial (mulSec L N m n) =
      tensorStalkTmul L N x (L.presheaf.germ ⊤ x trivial m) (N.presheaf.germ ⊤ x trivial n) :=
  ((tensorStalkTmul_germ L N x ⊤ trivial m n).trans
    (PresheafOfModules.tensorSheafGerm_eq X.sheaf L N x ⊤ trivial m n)).symm

end Mul

section Coord

variable (X : Scheme.{0}) [IsIntegral X] [IsLocallyNoetherian X] (L N : X.Modules)
  [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
  [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property N]
  (s : MeromorphicSection X.sheaf L) (hs : IsRegularMeromorphicSection X.sheaf L s)
  (t : MeromorphicSection X.sheaf N) (ht : IsRegularMeromorphicSection X.sheaf N t)

/-- `L ⊗ N` is invertible. -/
theorem isInvertible_tensorObj :
    AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property
      (Scheme.Modules.tensorObj L N) := by
  have : Stacks.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ inferInstance
  have : Stacks.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property N :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ inferInstance
  exact (Stacks.SheafOfModules.isInvertible_tensorSheaf X.sheaf.obj X.ringCatSheaf.property
    L N).toAlgebraicGeometry

/-- **Sums of products of sections vanish iff the sums of products of coordinates do**: the
generic germ of `∑ vᵢ wᵢ` is `(∑ ρ(vᵢ) ρ(wᵢ)) • (v_L ⊗ v_N)`, `v_L ⊗ v_N` is a basis of the
generic stalk of `L ⊗ N`, and a section of `L ⊗ N` with zero generic germ is zero. -/
theorem sum_mulSec_eq_zero_iff {d : ℕ} (v : Fin d → Γ(L, ⊤)) (w : Fin d → Γ(N, ⊤)) :
    ∑ i, mulSec L N (v i) (w i) = 0 ↔
      ∑ i, genericCoord X L s hs (v i) * genericCoord X N t ht (w i) = 0 := by
  haveI := isInvertible_tensorObj X L N
  obtain ⟨s', hs'⟩ := exists_isRegularMeromorphicSection_of_isIntegral (X := X)
    (F := Scheme.Modules.tensorObj L N)
  set u := tensorStalkTmul L N (genericPoint X) (genericValue X L s) (genericValue X N t) with hu
  have hub : Stacks.Divisors.IsStalkBasis (Scheme.Modules.tensorObj L N) (genericPoint X) u :=
    isStalkBasis_tensorStalkTmul L N (genericPoint X)
      (isStalkBasis_genericPoint_of_ne_zero X L (genericValue_ne_zero X L s hs))
      (isStalkBasis_genericPoint_of_ne_zero X N (genericValue_ne_zero X N t ht))
  have hgerm : (Scheme.Modules.tensorObj L N).presheaf.germ ⊤ (genericPoint X) trivial
      (∑ i, mulSec L N (v i) (w i)) =
      (∑ i, genericCoord X L s hs (v i) * genericCoord X N t ht (w i)) • u := by
    rw [map_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [germ_mulSec, genericCoord_spec X L s hs (v i), genericCoord_spec X N t ht (w i)]
    exact tensorStalkTmul_smul_smul L N (genericPoint X) _ _ _ _
  constructor
  · intro h
    rw [h, map_zero] at hgerm
    apply hub.injective
    change _ • u = (0 : X.presheaf.stalk (genericPoint X)) • u
    rw [zero_smul]
    exact hgerm.symm
  · intro h
    rw [h, zero_smul] at hgerm
    apply genericCoord_injective X (Scheme.Modules.tensorObj L N) s' hs'
    change (genericBasisEquiv X _ s' hs').symm _ = (genericBasisEquiv X _ s' hs').symm _
    rw [hgerm, map_zero, map_zero, map_zero]

end Coord

end PetriPairing

/-! ### The comparison -/

section Curve

variable {C : Scheme.{0}} (g : C ⟶ Spec (.of ℂ)) [IsProper g] [Smooth g] [IsCurve ℂ g]
  [IsLocallyNoetherian C]

/-- **The multiplication `Γ(L) ⊗_ℂ Γ(N) → Γ(L ⊗ N)` is injective**, stated on families: if
`v₁, …, v_d ∈ Γ(L)` are `ℂ`-linearly independent and `∑ vᵢ wᵢ = 0` in `Γ(L ⊗ N)` then every
`wᵢ = 0`. -/
def TensorPairingInjective (L N : C.Modules) : Prop :=
  ∀ (d : ℕ)
    (v : Fin d → (ModuleCat.restrictScalars (globalAlgebraMap g)).obj
      ((_root_.SheafOfModules.evaluation C.ringCatSheaf (op (⊤ : C.Opens))).obj L))
    (w : Fin d → (ModuleCat.restrictScalars (globalAlgebraMap g)).obj
      ((_root_.SheafOfModules.evaluation C.ringCatSheaf (op (⊤ : C.Opens))).obj N)),
    LinearIndependent ℂ v →
      ∑ i, PetriPairing.mulSec L N (v i) (w i) = 0 → ∀ i, w i = 0

/-- **(F) The Petri map is the multiplication of sections** (proved): `μ₀ : L(D) ⊗ L(K - D) →
ℂ(C)` is injective iff `Γ(𝒪(D)) ⊗ Γ(𝒪(K - D)) → Γ(𝒪(D) ⊗ 𝒪(K - D))` is. -/
theorem petriMap_injective_iff_tensorPairing (D K : ClosedPoint C →₀ ℤ) :
    Function.Injective (petriMap g D K) ↔
      TensorPairingInjective g (RR.rep g D) (RR.rep g (K - D)) := by
  letI := ffAlg g
  have : IsIntegral C := inferInstance
  haveI : FiniteDimensional ℂ (rrSpace g D) := rrSpaceFinite g D
  obtain ⟨s, hs, f, hf, hD⟩ := RR.exists_frame g D
  obtain ⟨t, ht, f', hf', hE⟩ := RR.exists_frame g (K - D)
  let α := (RR.sectionsEquivRR g (RR.rep g D) s hs hf).trans
    (LinearEquiv.ofEq _ _ (by rw [hD]))
  let β := (RR.sectionsEquivRR g (RR.rep g (K - D)) t ht hf').trans
    (LinearEquiv.ofEq _ _ (by rw [hE]))
  refine PetriPairing.injective_iff_pairing (rrSpace g D) (rrSpace g (K - D)) α β
    (fun v w => PetriPairing.mulSec (RR.rep g D) (RR.rep g (K - D)) v w) fun d v w => ?_
  have hsum : ∑ i, ((α (v i) : C.functionField)) * ((β (w i) : C.functionField)) =
      (f⁻¹ * f'⁻¹) * ∑ i, genericCoord C (RR.rep g D) s hs (v i) *
        genericCoord C (RR.rep g (K - D)) t ht (w i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (f⁻¹ * genericCoord C (RR.rep g D) s hs (v i)) *
      (f'⁻¹ * genericCoord C (RR.rep g (K - D)) t ht (w i)) = _
    ring
  rw [hsum, mul_eq_zero]
  rw [PetriPairing.sum_mulSec_eq_zero_iff C (RR.rep g D) (RR.rep g (K - D)) s hs t ht v w]
  constructor
  · intro h
    exact Or.inr h
  · rintro (h | h)
    · exact absurd h (mul_ne_zero (inv_ne_zero hf) (inv_ne_zero hf'))
    · exact h

end Curve


end Sard
end AbelianPetri
