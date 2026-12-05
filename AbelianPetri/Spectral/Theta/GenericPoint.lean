/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.Theta.RelativeCurve
import AbelianPetri.IncidenceScheme
import StacksFrontier.AlgebraicGeometry.Variety.ImageDimension

/-!
# A point off the dual curve: the numbers of the theta transform without a hypothesis

Plan J, version 3, §7 flag 3 and T2. Setting of `Spectral/PencilEnd.exists_normalForms_lmE`:
`X` an abelian surface over `ℂ` with `NS(X) = ℤ[L]`, `h⁰(L) = n ≥ 2`, `C = Z(t) ∈ |L|` a smooth
curve, `A = 𝒪_C(D)` a base-point-free pencil, `𝒲 = ker(𝒪² → i_* A)` (`lmDual`),
`E = 𝒲^∨` (`lmE`), the canonical sequence `0 → 𝒪^m → E → Q → 0` with quotient `q`, and a second
homomorphism `φ : E → Q` that is not a multiple of `q`. `P_a = t_a^* L ⊗ L⁻¹` (`fibreBundle`).

## Proved here

* `exists_hom_ne_zero_of_tens`: for `P` invertible, a nonzero `θ : W ⊗ P → 𝒪` gives a nonzero
  `P → W^∨` (twist by `P⁻¹`, then the unit of the duality `P → P^∨∨`; no reflexivity is used).
* `hi_two_tens_eq_zero_of_hom`: on the surface, `H²(X, W ⊗ P) = 0` if `Hom(P, W^∨) = 0`, for `W`
  coherent and `P` invertible (top-degree Serre duality, `KL.finrank_hom_unit`).
* `exists_point_not_ptIn`: **a closed subset of `X × 𝔸¹` with finite fibres over `𝔸¹` does not
  project onto the complement of a finite set of points of `X`.** Its reduced subscheme has
  dimension `≤ 1` (`IncidenceScheme.topologicalKrullDim_redSub_le_one`), so the closure of its
  image in `X` has dimension `≤ 1` (the image dimension bound, EGA IV 5.4.2) and misses the
  generic point of the surface; `X` is Jacobson.
* `exists_point_hi_two_eq_zero`: **the point `a₀`**: there is a `ℂ`-point `a₀` with
  `φ_L(a₀) ≠ 0` and `H²(X, 𝒲 ⊗ P_{a₀}) = 0`. The incidence
  `Z = {(a, l) : Hom(P_a, ker(φ - l q)) ≠ 0}` is closed with finite fibres over `𝔸¹`; a point `a`
  off `K(L)` and off its projection has `Hom(P_a, E) = 0`
  (`PencilIncidenceFibres.exists_inZ_iff`).
* `theta_numerics_lmE`: **`χ(𝒯) = 2 n²` and `rk 𝒯 = 0`** for `N = L⁻¹ ⊗ P_{x₀}⁻¹` and `x₀` off
  `C + K(L)`, with no hypothesis on a point `a₀`; `exists_theta_numerics_lmE`: such an `x₀`
  exists.

## Not proved here

* That the set of `a` with `Hom(P_a, E) ≠ 0` is a curve, or closed: only that it is not the
  complement of `K(L)`.
* Nothing without the second homomorphism `φ`: the incidence is the incidence of `(φ, q)`.
* `deg_H 𝒯` (see `Theta/RelativeCurve.lean`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace AbelianPetri.Spectral.Theta

open KLVanish ExceptionalCurveContraction DegDiv LengthBoundProof BasePointsClosedProof
open DualCurveInfinite PencilFamily PencilIncidence DegreeGMinusOne IncidenceScheme
open PencilIncidenceFibres Stacks.Zeta
open Stacks.AlgebraicGeometry.ReflexiveModules

section Duality

variable {X : Over (Spec (.of ℂ))}

/-- **From `W ⊗ P → 𝒪` to `P → W^∨`**, for `P` invertible: a nonzero `θ : W ⊗ P → 𝒪` gives a
nonzero map `P → W^∨`. Twisting by `P⁻¹` gives `ψ : W → P⁻¹ ≅ P^∨`, and the map is
`P → P^∨∨ → W^∨`; it determines `ψ` by the triangle identity of the dual. -/
theorem exists_hom_ne_zero_of_tens (W P : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left P]
    (θ : tens X.left W P ⟶ Stacks.Ample.unitModule X.left) (hθ : θ ≠ 0) :
    ∃ u : P ⟶ dualSheaf W, u ≠ 0 := by
  have := isInvertibleModule_invL P
  let F : X.left.Modules ⥤ X.left.Modules := KL.tensR X.left P
  have : F.IsEquivalence :=
    Stacks.SheafOfModules.Invertible.tensorRightFunctor_isEquivalence X.left.presheaf
      X.left.ringCatSheaf.property P
  let e : F.obj (invL X P) ≅ Stacks.Ample.unitModule X.left := invLTensorIso X P
  let θ' : W ⟶ invL X P := F.preimage (θ ≫ e.inv)
  have hθ' : θ' ≠ 0 := by
    intro h
    have h1 : F.map θ' = θ ≫ e.inv := F.map_preimage _
    rw [h, F.map_zero] at h1
    refine hθ ?_
    rw [← cancel_mono e.inv, zero_comp]
    exact h1.symm
  let d := invLIsoDual X P (isFiniteLocallyFree_of_invertible P)
  let ψ : W ⟶ dualSheaf P := θ' ≫ d.hom
  have hψ : ψ ≠ 0 := by
    intro h
    refine hθ' ?_
    rw [← cancel_mono d.hom, zero_comp]
    exact h
  refine ⟨toDoubleDual P ≫ dualMap ψ, fun h => hψ ?_⟩
  calc ψ = ψ ≫ toDoubleDual (dualSheaf P) ≫ dualMap (toDoubleDual P) := by
        rw [toDoubleDual_dualMap_comp, Category.comp_id]
    _ = toDoubleDual W ≫ dualMap (dualMap ψ) ≫ dualMap (toDoubleDual P) := by
        rw [← Category.assoc, toDoubleDual_naturality, Category.assoc]
        rfl
    _ = toDoubleDual W ≫ dualMap (toDoubleDual P ≫ dualMap ψ) := by rw [dualMap_comp]
    _ = 0 := by rw [h, dualMap_zero, comp_zero]

variable [GrpObj X] [IsAbelianVariety ℂ X]

/-- **`H²(X, W ⊗ P) = 0` if `Hom(P, W^∨) = 0`**, for `W` coherent and `P` invertible on the
abelian surface: `h²(F) = dim Hom(F, 𝒪_X)` (`KL.finrank_hom_unit`). -/
theorem hi_two_tens_eq_zero_of_hom (hdim : topologicalKrullDim X.left = 2)
    (W P : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P] [W.IsCoherent]
    (h : ∀ u : P ⟶ dualSheaf W, u = 0) : hi X (tens X.left W P) 2 = 0 := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hc : (tens X.left W P).IsCoherent :=
    SheafOfModules.isCoherent_tensorSheaf_of_isInvertible X.left _ _
  have : (tens X.left W P).IsQuasicoherent :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent _).1
  let := Scheme.linearOver X.hom
  obtain ⟨h1, -⟩ := KL.finrank_hom_unit X hdim (tens X.left W P)
  unfold hi
  rw [← h1]
  have hz : ∀ θ : tens X.left W P ⟶ Stacks.Ample.unitModule X.left, θ = 0 := by
    intro θ
    by_contra hθ
    obtain ⟨u, hu⟩ := exists_hom_ne_zero_of_tens W P θ hθ
    exact hu (h u)
  have : Subsingleton (tens X.left W P ⟶ Stacks.Ample.unitModule X.left) :=
    ⟨fun a b => (hz a).trans (hz b).symm⟩
  exact Module.finrank_zero_of_subsingleton

end Duality

section Dimension

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]

/-- **A closed subset of `X × 𝔸¹` with finite fibres over `𝔸¹` does not project onto the
complement of a finite set of points of the surface `X`.** -/
theorem exists_point_not_ptIn (hdim : topologicalKrullDim X.left = 2) (Z : Closeds (fam X))
    (hfin : ∀ l : ℂ, {a | PtIn X Z a l}.Finite) (S : Set (𝟙_ (Over (Spec (.of ℂ))) ⟶ X))
    (hS : S.Finite) :
    ∃ a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X, a ∉ S ∧ ∀ l : ℂ, ¬ PtIn X Z a l := by
  let f : redSub Z ⟶ X.left := redι Z ≫ famX X
  have hf : f ≫ X.hom = redι Z ≫ famX X ≫ X.hom := Category.assoc _ _ _
  have : IsLocallyNoetherian (fam X) :=
    LocallyOfFiniteType.isLocallyNoetherian (famX X ≫ X.hom)
  have : NoetherianSpace (redSub Z) := (redι Z).isClosedEmbedding.isInducing.noetherianSpace
  set W : Set X.left := closure (Set.range f.base) with hW
  have hWcl : IsClosed W := isClosed_closure
  have hWdim : topologicalKrullDim W ≤ 1 := by
    have h1 := topologicalKrullDim_closure_image_le ℂ f (redι Z ≫ famX X ≫ X.hom) X.hom hf
      (A := Set.univ) isClosed_univ
    rw [Set.image_univ] at h1
    refine h1.trans (le_trans (le_of_eq ?_) (topologicalKrullDim_redSub_le_one Z hfin))
    exact (IsHomeomorph.topologicalKrullDim_eq _
      (Homeomorph.Set.univ (redSub Z)).isHomeomorph)
  let T : Set X.left := ⋃ a ∈ S, {pointOf X a}
  have hT : IsClosed T := hS.isClosed_biUnion fun a _ => isClosed_pointOf X a
  have hgen := genericPoint_spec X.left
  have hgenW : genericPoint X.left ∉ W := by
    intro h
    have huniv : W = Set.univ :=
      Set.eq_univ_of_univ_subset (hgen.def ▸
        hWcl.closure_subset_iff.2 (Set.singleton_subset_iff.2 h))
    have h2 : topologicalKrullDim X.left = topologicalKrullDim W := by
      rw [huniv]
      exact (IsHomeomorph.topologicalKrullDim_eq _
        (Homeomorph.Set.univ X.left).isHomeomorph).symm
    rw [← h2, hdim] at hWdim
    exact absurd hWdim (by decide)
  have hgenT : genericPoint X.left ∉ T := by
    intro h
    obtain ⟨a, -, ha⟩ := Set.mem_iUnion₂.1 h
    have hcl : IsClosed ({genericPoint X.left} : Set X.left) := by
      rw [Set.mem_singleton_iff.1 ha]
      exact isClosed_pointOf X a
    have huniv : ({genericPoint X.left} : Set X.left) = Set.univ := by
      rw [← hcl.closure_eq]
      exact hgen.def
    have : Subsingleton X.left :=
      ⟨fun x y => by
        have hx : x ∈ ({genericPoint X.left} : Set X.left) := huniv ▸ Set.mem_univ x
        have hy : y ∈ ({genericPoint X.left} : Set X.left) := huniv ▸ Set.mem_univ y
        exact (Set.mem_singleton_iff.1 hx).trans (Set.mem_singleton_iff.1 hy).symm⟩
    have : Nonempty X.left := ⟨genericPoint X.left⟩
    have h0 : topologicalKrullDim X.left = 0 :=
      topologicalKrullDim_eq_zero_of_discreteTopology_nonempty
    rw [hdim] at h0
    exact absurd h0 (by decide)
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  obtain ⟨x, hxZ, hxcl⟩ := nonempty_inter_closedPoints (Z := (W ∪ T)ᶜ)
    ⟨_, fun h => h.elim hgenW hgenT⟩ (hWcl.union hT).isOpen_compl.isLocallyClosed
  obtain ⟨a, rfl⟩ := exists_pointOf (X := X) x hxcl
  refine ⟨a, fun ha => hxZ (Or.inr (Set.mem_iUnion₂.2 ⟨a, ha, rfl⟩)), fun l hl => ?_⟩
  have h' : (incPt a l).base (IsLocalRing.closedPoint ℂ) ∈ Set.range (redι Z).base := by
    rw [range_redι]
    exact hl
  obtain ⟨w, hw⟩ := h'
  refine hxZ (Or.inl (subset_closure ⟨w, ?_⟩))
  have h3 : (incPt a l ≫ famX X).base (IsLocalRing.closedPoint ℂ) = pointOf X a := by
    rw [incPt_famX]
  change (famX X).base ((redι Z).base w) = _
  rw [hw]
  exact h3

end Dimension

section Main

attribute [local instance] AlgebraicGeometry.modulesLinear

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

/-- **The point `a₀`.** In the setting of `PencilEnd.exists_normalForms_lmE` (a base-point-free
pencil `D` on `C = Z(t)`, the canonical sequence with quotient `q` and a second homomorphism
`φ ∉ ℂ q`), there is a `ℂ`-point `a₀` off `K(L)` with `H²(X, 𝒲 ⊗ P_{a₀}) = 0`: the hypotheses
`(a₀, hφ, ha)` of `theta_numerics_of_point` and `theta_numerics_twistN`. -/
theorem exists_point_hi_two_eq_zero (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    (h2 : h0 (curveOf X L t) D = 2)
    {m : ℕ} (j : trivialSheaf X.left m ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hq : q ≠ 0) (hφ : ∀ c : ℂ, φ ≠ c • q) :
    ∃ a₀ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X, KL.phi X L a₀ ≠ 0 ∧
      hi X (tens X.left (lmDual _ s) (fibreBundle L a₀)) 2 = 0 := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  obtain ⟨Z, hZ, hmem⟩ := isClosed_inZ hdim hamp n hn hh0 hNS t D K hKc s hD hs q φ hq hφ
  have hfin : ∀ l : ℂ, {a | PtIn X (⟨Z, hZ⟩ : Closeds (fam X)) a l}.Finite := fun l =>
    (finite_inZ_fibre hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 q φ hφ l).1.subset
      fun a ha => (hmem a l).1 ha
  obtain ⟨a, haS, hal⟩ := exists_point_not_ptIn hdim ⟨Z, hZ⟩ hfin (KL.kernelSet X L)
    (openKLFinite X hdim L hamp n hn hh0 hNS)
  have hφa : KL.phi X L a ≠ 0 := fun h => haS ((KL.mem_kernelSet_iff X L a).2 h)
  refine ⟨a, hφa, ?_⟩
  have := isInvertibleModule_fibreBundle L a
  have hW : (lmDual (pushedLineBundle L t D) s).IsCoherent :=
    isCoherent_lmDual (pushedCoherent X L t D) s
  refine hi_two_tens_eq_zero_of_hom hdim _ _ fun u => ?_
  by_contra hu
  obtain ⟨l, hl⟩ := (exists_inZ_iff hdim hamp n hn hh0 hNS t D K s hD hs j q w hS φ hφa).2
    ⟨u, hu⟩
  exact hal l ((hmem a l).2 hl)

attribute [local instance] isInvertibleModule_twistN

/-- `theta_numerics_twistN` for sections indexed by `Fin h`, `h = 2`. -/
theorem theta_numerics_twistN_of_eq (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hg : genus (curveOf X L t) = n + 1) (hd : divDeg D = n)
    (x₀ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (hx₀ : ∀ (y : Spec (.of ℂ) ⟶ (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme)
      (hy : y ≫ curveOf X L t = 𝟙 _), KL.phi X L x₀ ≠ KL.phi X L (ptX L t y hy))
    {h : ℕ} (hh : h = 2) (s : Fin h → (pushedLineBundle L t D).sections)
    (hepi : Epi (evalMap _ s)) (a₀ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (hφ : KL.phi X L a₀ ≠ 0)
    (ha : hi X (tens X.left (lmDual _ s) (fibreBundle L a₀)) 2 = 0) :
    chi X (thetaSheaf L (twistN L x₀) _ s) = 2 * (n : ℤ) ^ 2 ∧
      rk X (thetaSheaf L (twistN L x₀) _ s) = 0 := by
  subst hh
  exact theta_numerics_twistN hdim L t D hamp n hn hh0 hNS hg hd x₀ hx₀ s hepi a₀ hφ ha

/-- **T2 for the pencil, with no hypothesis on a point.** In the setting of
`PencilEnd.exists_normalForms_lmE`, for `x₀ ∉ C + K(L)` (that is `φ_L(x₀) ≠ φ_L(y)` for
`y ∈ C(ℂ)`) and `N = L⁻¹ ⊗ P_{x₀}⁻¹`: `χ(𝒯) = 2 n²` and `rk 𝒯 = 0`. -/
theorem theta_numerics_lmE (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    (h2 : h0 (curveOf X L t) D = 2)
    {m : ℕ} (j : trivialSheaf X.left m ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hq : q ≠ 0) (hφ : ∀ c : ℂ, φ ≠ c • q)
    (hdeg : divDeg D = n) (hg : IsSmoothCurveOfGenus X L t (n + 1))
    (x₀ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (hx₀ : ∀ (y : Spec (.of ℂ) ⟶ (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme)
      (hy : y ≫ curveOf X L t = 𝟙 _), KL.phi X L x₀ ≠ KL.phi X L (ptX L t y hy)) :
    chi X (thetaSheaf L (twistN L x₀) _ s) = 2 * (n : ℤ) ^ 2 ∧
      rk X (thetaSheaf L (twistN L x₀) _ s) = 0 := by
  obtain ⟨a₀, hφa, ha⟩ := exists_point_hi_two_eq_zero hdim hamp n hn hh0 hNS t D K hKc s hD hs
    h2 j q w hS φ hq hφ
  exact theta_numerics_twistN_of_eq hdim hamp n hn hh0 hNS t D hg.2 hdeg x₀ hx₀ h2 s hs.1 a₀
    hφa ha

/-- **T2 for the pencil: a twist exists.** In the setting of
`PencilEnd.exists_normalForms_lmE` there is a `ℂ`-point `x₀` off `C + K(L)`, and for it
`χ(𝒯) = 2 n²` and `rk 𝒯 = 0`, `N = L⁻¹ ⊗ P_{x₀}⁻¹`. -/
theorem exists_theta_numerics_lmE (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    (h2 : h0 (curveOf X L t) D = 2)
    {m : ℕ} (j : trivialSheaf X.left m ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hq : q ≠ 0) (hφ : ∀ c : ℂ, φ ≠ c • q)
    (hdeg : divDeg D = n) (hg : IsSmoothCurveOfGenus X L t (n + 1)) :
    ∃ x₀ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X,
      (∀ (y : Spec (.of ℂ) ⟶ (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme)
        (hy : y ≫ curveOf X L t = 𝟙 _), KL.phi X L x₀ ≠ KL.phi X L (ptX L t y hy)) ∧
      chi X (thetaSheaf L (twistN L x₀) _ s) = 2 * (n : ℤ) ^ 2 ∧
      rk X (thetaSheaf L (twistN L x₀) _ s) = 0 := by
  obtain ⟨x₀, hx₀⟩ := exists_phi_ne hdim L t (openKLFinite X hdim L hamp n hn hh0 hNS)
  exact ⟨x₀, hx₀, theta_numerics_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 j q w hS φ hq
    hφ hdeg hg x₀ hx₀⟩

end Main

end AbelianPetri.Spectral.Theta
