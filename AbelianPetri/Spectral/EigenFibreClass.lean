/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.EigenQuotientPencil

/-!
# The fibres of the eigen-quotient of the pencil are line bundles of `Pic⁰`

Plan J v3, the class statement consumed by G3 and H4 step 2. `K_l = ker(φ - l q)` for the
Lazarsfeld–Mukai pencil of degree `g - 1` with `h⁰(A) = 2`; `Y(l)` is the endomorphism of `K_l`
induced by the generator `Y` of a normal form (`EigenQuotient.fibreEnd`).

## Proved

* `nonempty_cokernel_iso_of_pencil`: for `P ∈ Pic⁰(X)`, a nonzero `u : P ⟶ K_l` and a nonzero
  endomorphism `W` of `K_l` with `u ≫ W = 0`: `cokernel W ≅ P`. So the QUOTIENT `K_l / W K_l`
  and the SUB `P ⊆ ker W` have the same class, in `Pic⁰`. (Proof: `K_l / P ≅ P⁻¹` by
  `KernelsDet.exists_shortExact_invL_of_pencil`; `W` factors through a nonzero
  `v : P⁻¹ ⟶ K_l`; the same lemma for `v` gives `K_l / v P⁻¹ ≅ (P⁻¹)⁻¹ ≅ P`. No cyclicity and no
  determinant is used.)
* `sub_smul_ne_zero_and_not_mono`: if `N ≫ N = d`, `N` is not a constant and `c² = d`, then
  `N - c` is nonzero and not injective.
* `fibreEnd_comp_self`, `fibreEnd_ne_smul`: `Y(l)² = f(l)` and `Y(l)` is not a constant.
* `exists_picZero_cokernel_fibreEnd`: for every `l` and `y₀` with `y₀² = f(l)` (including the
  branch points `f(l) = 0`, `y₀ = 0`) there are `P` invertible with `[P] ∈ Pic⁰(X)` and a nonzero
  `u : P ⟶ K_l` with `u ≫ (Y(l) - y₀) = 0` and `cokernel (Y(l) - y₀) ≅ P`.
* `nonempty_cokernel_fibreEnd_iso`: the characterisation: the cokernel of `Y(l) - y₀` is
  isomorphic to EVERY `P ∈ Pic⁰(X)` with a nonzero `u : P ⟶ K_l`, `u ≫ (Y(l) - y₀) = 0`.
* `exists_picZero_fibre_chartQuot`: the fibre of `chartQuot` over a `ℂ`-point `τ = (l, y₀)` of the
  chart, along the morphism `x ↦ (x, τ)` of the seesaw, is such a `P`;
  `cls_fibre_chartQuot_mem_picZero`: its class is in `Faltings.picZero ℂ X`.
  The chart at infinity is the same statement for the pair `(φ, q)` in place of `(q, φ)`
  (`PencilChart.pencilFamilyInfty φ q` is by definition `pencilFamily q φ`):
  `exists_picZero_fibre_chartQuot_infty`.

## Not proved

* Nothing is said on which of the two classes `±c(l)` of `Pic⁰` that map to `K_l`
  (`KernelsDet.cls_eq_neg_of_pencil`) the fibre over `(l, y₀)` is, beyond the characterisation
  above; the comparison of two configurations (G3: the sign `ε`) is not treated.
* `cokernel (Y(l) - y₀) ≅ kernel (Y(l) - y₀)` as sheaves is not stated (it follows: both are
  isomorphic to `P`, the kernel because `K_l / P ≅ P⁻¹` is torsion free).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AbelianPetri.PencilFamily Stacks.RegularSequence

namespace AbelianPetri.Spectral.EigenFibreClass

open PencilEndRestrict PencilEndFibre PencilEnd PencilChart SpectralLine ProductSigma DoubleCover
open EigenQuotient MonoidalCategory CartesianMonoidalCategory

section General

attribute [local instance] AlgebraicGeometry.modulesLinear

/-- If `N ≫ N = d`, `N` is not a constant and `c ^ 2 = d`, then `N - c` is a nonzero,
non-injective endomorphism. -/
theorem sub_smul_ne_zero_and_not_mono {X : Over (Spec (.of ℂ))} {K : X.left.Modules} (N : K ⟶ K)
    (d : ℂ) (hN : N ≫ N = d • 𝟙 K) (hns : ∀ c : ℂ, N ≠ c • 𝟙 K) (c : ℂ) (hc : c ^ 2 = d) :
    N - c • 𝟙 K ≠ 0 ∧ ¬ Mono (N - c • 𝟙 K) := by
  refine ⟨sub_ne_zero.2 (hns c), fun hm => ?_⟩
  have hprod : (N + c • 𝟙 K) ≫ (N - c • 𝟙 K) = (d - c ^ 2) • 𝟙 K := by
    simp only [Preadditive.add_comp, Preadditive.comp_sub, hN, Linear.comp_smul, Linear.smul_comp,
      Category.comp_id, Category.id_comp]
    module
  have h4 : (N + c • 𝟙 K) ≫ (N - c • 𝟙 K) = 0 ≫ (N - c • 𝟙 K) := by
    rw [hprod, hc, sub_self, zero_smul, zero_comp]
  have h5 := (cancel_mono (N - c • 𝟙 K)).1 h4
  exact hns (-c) (by rw [neg_smul]; exact add_eq_zero_iff_eq_neg.1 h5)

end General

section Fibre

attribute [local instance] AlgebraicGeometry.modulesLinear famLinear

variable {X : Over (Spec (.of ℂ))} [LocallyOfFiniteType X.hom] {E Q : X.left.Modules}
  [E.IsQuasicoherent] [Q.IsQuasicoherent]

/-- `Y(l) ≫ Y(l) = f(l)` for a normal form `Y² = f`. -/
theorem fibreEnd_comp_self (hQ : Q.IsFiniteType) (φ q : E ⟶ Q) (h : ∀ l : ℂ, Epi (φ - l • q))
    (b : End (kernel (pencilFamily φ q))) (f : Polynomial ℂ)
    (hf : b * b = f • (1 : End (kernel (pencilFamily φ q)))) (l : ℂ) :
    fibreEnd hQ φ q h (endLin (R := Polynomial ℂ) _ b) l ≫
        fibreEnd hQ φ q h (endLin (R := Polynomial ℂ) _ b) l =
      f.eval l • 𝟙 (kernel (φ - l • q)) := by
  have h2 := pullback_fibreSection_map_smul l f (𝟙 (kernel (pencilFamily φ q)))
  rw [KernelsPicZero.linearOverBase_eq_modulesLinear] at h2
  have hM : (Scheme.Modules.pullback (fibreSection X l)).map (endLin (R := Polynomial ℂ) _ b) ≫
      (Scheme.Modules.pullback (fibreSection X l)).map (endLin (R := Polynomial ℂ) _ b) =
      f.eval l • 𝟙 _ := by
    rw [← Functor.map_comp, ← endLin_mul, hf, map_smul, endLin_one, h2,
      CategoryTheory.Functor.map_id]
  unfold fibreEnd
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% hM, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.inv_hom_id]

/-- `Y(l)` is not a constant, for a normal form `(1, Y)`. -/
theorem fibreEnd_ne_smul (hQ : Q.IsFiniteType) (φ q : E ⟶ Q) (h : ∀ l : ℂ, Epi (φ - l • q))
    (hF : SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} (kernel (pencilFamily φ q)))
    (b : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily φ q)))) (h0 : b 0 = 1)
    (l c : ℂ) :
    fibreEnd hQ φ q h (endLin (R := Polynomial ℂ) _ (b 1)) l ≠
      c • 𝟙 (kernel (φ - l • q)) := by
  intro heq
  refine pullback_fibreSection_map_ne_smul hF b h0 l c ?_
  have h1 : (Scheme.Modules.pullback (fibreSection X l)).map
      (endLin (R := Polynomial ℂ) _ (b 1)) =
      (kerFibreIso hQ φ q h l).hom ≫ (c • 𝟙 (kernel (φ - l • q))) ≫
        (kerFibreIso hQ φ q h l).inv := by
    rw [← heq, fibreEnd]
    simp
  have h3 : (kerFibreIso hQ φ q h l).hom ≫ (c • 𝟙 (kernel (φ - l • q))) ≫
        (kerFibreIso hQ φ q h l).inv = c • 𝟙 _ := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.hom_inv_id]
  exact h1.trans h3

end Fibre

section LM

open Stacks.Zeta KLVanish DegDiv ExceptionalCurveContraction
open scoped CategoryTheory.MonObj

attribute [local instance] AlgebraicGeometry.modulesLinear famLinear

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

/-- **The quotient by a nonzero endomorphism killing `P ∈ Pic⁰` is `P`.** For the pencil with
`h⁰(A) = 2`, `P` invertible with `[P] ∈ Pic⁰(X)`, a nonzero `u : P ⟶ K_l = ker(φ - l q)` and a
nonzero endomorphism `W` of `K_l` with `u ≫ W = 0`: `cokernel W ≅ P`. -/
theorem nonempty_cokernel_iso_of_pencil (hdim : topologicalKrullDim X.left = 2)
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
    (h2 : h0 (curveOf X L t) D = 2)
    (q φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hφ : ∀ c : ℂ, φ ≠ c • q) (l : ℂ)
    (P : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P]
    (hp : cls P ∈ Faltings.picZero ℂ X) (u : P ⟶ kernel (φ - l • q)) (hu : u ≠ 0)
    (W : kernel (φ - l • q) ⟶ kernel (φ - l • q)) (hW : W ≠ 0) (huW : u ≫ W = 0) :
    Nonempty (cokernel W ≅ P) := by
  have hinv := isInvertibleModule_invL P
  have hpi : cls (invL X P) ∈ Faltings.picZero ℂ X := by rw [cls_invL]; exact neg_mem hp
  obtain ⟨π, w, hS⟩ := KernelsDet.exists_shortExact_invL_of_pencil
    hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 q φ hφ l P hp u hu
  have : Epi π := hS.epi_g
  have hv : π ≫ hS.exact.desc W huW = W := hS.exact.g_desc W huW
  have hv0 : hS.exact.desc W huW ≠ 0 := fun h0 => hW (by rw [← hv, h0, comp_zero])
  obtain ⟨π', w', hS'⟩ := KernelsDet.exists_shortExact_invL_of_pencil
    hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 q φ hφ l (invL X P) hpi _ hv0
  have hinv2 := isInvertibleModule_invL (invL X P)
  have hcls : cls (invL X (invL X P)) = cls P := by rw [cls_invL, cls_invL, neg_neg]
  obtain ⟨e⟩ := KernelsDet.nonempty_iso_of_cls_eq hcls
  exact ⟨cokernelIsoOfEq hv.symm ≪≫ cokernelEpiComp π _ ≪≫
    (cokernelIsCokernel _).coconePointUniqueUpToIso hS'.gIsCokernel ≪≫ e⟩

/-- **The eigen-quotient at `(l, y₀)` is a line bundle of `Pic⁰`.** For a normal form `(1, Y)`,
`Y² = f`, of the endomorphisms of the family of kernels and `y₀² = f(l)`: there are `P` invertible
with `[P] ∈ Pic⁰(X)` and a nonzero `u : P ⟶ K_l` with `u ≫ (Y(l) - y₀) = 0` and
`cokernel (Y(l) - y₀) ≅ P`. -/
theorem exists_picZero_cokernel_fibreEnd (hdim : topologicalKrullDim X.left = 2)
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
    (h2 : h0 (curveOf X L t) D = 2)
    (q φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hq : q ≠ 0) (hφ : ∀ c : ℂ, φ ≠ c • q)
    [(lmE _ s).IsQuasicoherent] [(pushedLineBundle L t (K - D)).IsQuasicoherent]
    (hQ : (pushedLineBundle L t (K - D)).IsFiniteType) (h : ∀ l : ℂ, Epi (φ - l • q))
    (b₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily φ q))))
    (f : Polynomial ℂ) (h₀ : b₀ 0 = 1) (hf : b₀ 1 * b₀ 1 = f • (1 : End _)) (l y₀ : ℂ)
    (hy : y₀ ^ 2 = f.eval l) :
    ∃ (P : X.left.Modules) (_ : Stacks.Ample.IsInvertibleModule X.left P)
      (u : P ⟶ kernel (φ - l • q)), cls P ∈ Faltings.picZero ℂ X ∧ u ≠ 0 ∧
        u ≫ (fibreEnd hQ φ q h (endLin (R := Polynomial ℂ) _ (b₀ 1)) l -
          y₀ • 𝟙 (kernel (φ - l • q))) = 0 ∧
        Nonempty (cokernel (fibreEnd hQ φ q h (endLin (R := Polynomial ℂ) _ (b₀ 1)) l -
          y₀ • 𝟙 (kernel (φ - l • q))) ≅ P) := by
  have hF := SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree _ _
    (hM := (pencilChart_lmE
      hdim hamp n hn hh0 hNS t D K hKc s hD hs q φ hq hφ).1)
  obtain ⟨hW, hm⟩ := sub_smul_ne_zero_and_not_mono _ (f.eval l)
    (fibreEnd_comp_self hQ φ q h (b₀ 1) f hf l) (fibreEnd_ne_smul hQ φ q h hF b₀ h₀ l) y₀ hy
  obtain ⟨P, hP, u, hp, hu, huW⟩ := exists_picZero_kernel
    hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 q φ hq hφ l _ hW hm
  exact ⟨P, hP, u, hp, hu, huW, nonempty_cokernel_iso_of_pencil
    hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 q φ hφ l P hp u hu _ hW huW⟩

/-- **Characterisation of the eigen-quotient at `(l, y₀)`.** It is isomorphic to every
`P ∈ Pic⁰(X)` that maps nontrivially into `K_l` and is killed by `Y(l) - y₀`. -/
theorem nonempty_cokernel_fibreEnd_iso (hdim : topologicalKrullDim X.left = 2)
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
    (h2 : h0 (curveOf X L t) D = 2)
    (q φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hq : q ≠ 0) (hφ : ∀ c : ℂ, φ ≠ c • q)
    [(lmE _ s).IsQuasicoherent] [(pushedLineBundle L t (K - D)).IsQuasicoherent]
    (hQ : (pushedLineBundle L t (K - D)).IsFiniteType) (h : ∀ l : ℂ, Epi (φ - l • q))
    (b₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily φ q))))
    (h₀ : b₀ 0 = 1) (l y₀ : ℂ)
    (P : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P]
    (hp : cls P ∈ Faltings.picZero ℂ X) (u : P ⟶ kernel (φ - l • q)) (hu : u ≠ 0)
    (huW : u ≫ (fibreEnd hQ φ q h (endLin (R := Polynomial ℂ) _ (b₀ 1)) l -
      y₀ • 𝟙 (kernel (φ - l • q))) = 0) :
    Nonempty (cokernel (fibreEnd hQ φ q h (endLin (R := Polynomial ℂ) _ (b₀ 1)) l -
      y₀ • 𝟙 (kernel (φ - l • q))) ≅ P) := by
  have hF := SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree _ _
    (hM := (pencilChart_lmE
      hdim hamp n hn hh0 hNS t D K hKc s hD hs q φ hq hφ).1)
  exact nonempty_cokernel_iso_of_pencil
    hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 q φ hφ l P hp u hu _
    (sub_ne_zero.2 (fibreEnd_ne_smul hQ φ q h hF b₀ h₀ l y₀)) huW

/-- **The fibres of the eigen-quotient of the pencil are in `Pic⁰`.** Over a `ℂ`-point
`τ = (l, y₀)` of the chart, the restriction of `chartQuot` to `X × {τ}` (along the morphism of
the seesaw) is isomorphic to an invertible `P` with `[P] ∈ Pic⁰(X)`, namely one with a nonzero
`u : P ⟶ K_l` killed by `Y(l) - y₀`. -/
theorem exists_picZero_fibre_chartQuot (hdim : topologicalKrullDim X.left = 2)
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
    (h2 : h0 (curveOf X L t) D = 2)
    (q φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hq : q ≠ 0) (hφ : ∀ c : ℂ, φ ≠ c • q)
    [(lmE _ s).IsQuasicoherent] [(pushedLineBundle L t (K - D)).IsQuasicoherent]
    (hQ : (pushedLineBundle L t (K - D)).IsFiniteType) (h : ∀ l : ℂ, Epi (φ - l • q))
    (b₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily φ q))))
    (f : Polynomial ℂ) (h₀ : b₀ 0 = 1) (hf : b₀ 1 * b₀ 1 = f • (1 : End _))
    (τ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ chartBase f) :
    ∃ (P : X.left.Modules) (_ : Stacks.Ample.IsInvertibleModule X.left P)
      (u : P ⟶ kernel (φ - ptL τ • q)), cls P ∈ Faltings.picZero ℂ X ∧ u ≠ 0 ∧
        u ≫ (fibreEnd hQ φ q h (endLin (R := Polynomial ℂ) _ (b₀ 1)) (ptL τ) -
          ptY τ • 𝟙 (kernel (φ - ptL τ • q))) = 0 ∧
        Nonempty ((Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj
          (chartQuot X f (kernel (pencilFamily φ q)) (endLin (R := Polynomial ℂ) _ (b₀ 1))) ≅
            P) := by
  obtain ⟨P, hP, u, hp, hu, huW, ⟨e⟩⟩ := exists_picZero_cokernel_fibreEnd
    hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 q φ hq hφ hQ h b₀ f h₀ hf
    (ptL τ) (ptY τ) (by rw [pow_two, ptY_mul_self])
  exact ⟨P, hP, u, hp, hu, huW, ⟨pencilFibreIso hQ φ q h _ τ ≪≫ e⟩⟩

/-- The class of the fibre of the eigen-quotient over a `ℂ`-point of the chart is in `Pic⁰`. -/
theorem cls_fibre_chartQuot_mem_picZero (hdim : topologicalKrullDim X.left = 2)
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
    (h2 : h0 (curveOf X L t) D = 2)
    (q φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hq : q ≠ 0) (hφ : ∀ c : ℂ, φ ≠ c • q)
    [(lmE _ s).IsQuasicoherent] [(pushedLineBundle L t (K - D)).IsQuasicoherent]
    (hQ : (pushedLineBundle L t (K - D)).IsFiniteType) (h : ∀ l : ℂ, Epi (φ - l • q))
    (b₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily φ q))))
    (f : Polynomial ℂ) (h₀ : b₀ 0 = 1) (hf : b₀ 1 * b₀ 1 = f • (1 : End _))
    (τ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ chartBase f)
    [Stacks.Ample.IsInvertibleModule X.left
      ((Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj
        (chartQuot X f (kernel (pencilFamily φ q)) (endLin (R := Polynomial ℂ) _ (b₀ 1))))] :
    cls ((Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj
      (chartQuot X f (kernel (pencilFamily φ q)) (endLin (R := Polynomial ℂ) _ (b₀ 1)))) ∈
      Faltings.picZero ℂ X := by
  obtain ⟨P, hP, u, hp, -, -, ⟨e⟩⟩ := exists_picZero_fibre_chartQuot
    hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 q φ hq hφ hQ h b₀ f h₀ hf τ
  rw [KernelsDet.cls_congr e]
  exact hp

/-- **The chart at infinity.** The same for `kernel (pencilFamilyInfty φ q)`, whose fibre at
`l` is `ker(q - l φ)`. -/
theorem exists_picZero_fibre_chartQuot_infty (hdim : topologicalKrullDim X.left = 2)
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
    (h2 : h0 (curveOf X L t) D = 2)
    (q φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hq : q ≠ 0) (hφ : ∀ c : ℂ, φ ≠ c • q)
    [(lmE _ s).IsQuasicoherent] [(pushedLineBundle L t (K - D)).IsQuasicoherent]
    (hQ : (pushedLineBundle L t (K - D)).IsFiniteType) (h' : ∀ l : ℂ, Epi (q - l • φ))
    (b₁ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamilyInfty φ q))))
    (f₁ : Polynomial ℂ) (h₁ : b₁ 0 = 1) (hf₁ : b₁ 1 * b₁ 1 = f₁ • (1 : End _))
    (τ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ chartBase f₁) :
    ∃ (P : X.left.Modules) (_ : Stacks.Ample.IsInvertibleModule X.left P)
      (u : P ⟶ kernel (q - ptL τ • φ)), cls P ∈ Faltings.picZero ℂ X ∧ u ≠ 0 ∧
        u ≫ (fibreEnd hQ q φ h' (endLin (R := Polynomial ℂ) _ (b₁ 1)) (ptL τ) -
          ptY τ • 𝟙 (kernel (q - ptL τ • φ))) = 0 ∧
        Nonempty ((Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).obj
          (chartQuot X f₁ (kernel (pencilFamilyInfty φ q))
            (endLin (R := Polynomial ℂ) _ (b₁ 1))) ≅ P) :=
  exists_picZero_fibre_chartQuot
    hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 φ q
    (swap_hypotheses q φ hq hφ).1 (swap_hypotheses q φ hq hφ).2 hQ h' b₁ f₁ h₁ hf₁ τ

end LM

end AbelianPetri.Spectral.EigenFibreClass
