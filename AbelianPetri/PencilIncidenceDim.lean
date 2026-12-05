/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.PencilIncidence
import AbelianPetri.KernelsPicZero

/-!
# The fibre Betti number of the incidence family is `dim Hom(P_a, ker(φ - l q))`

Continues `PencilIncidence.lean`, where `PencilIncidence.one_le_fibreBetti_iff` gives only
`β₀(a, l) ≥ 1 ↔ Hom(P_a, ker(φ - l q)) ≠ 0`: the fibre Betti number is the dimension of `H⁰` of
the fibre over the residue field `κ = κ((a, l))`, and the two field structures (`κ` and `ℂ`)
were not compared. Here they are, and the inequality becomes an equality.

## Proved here

* `finrank_restrictScalars_comp`: restricting scalars along `g ∘ σ` and along `g`, `σ` a
  bijective ring map of fields, gives the same `finrank`.
* `finrank_cohomologyOverField_comp`: for `e : K ≅ k` and `f : Y → Spec k`,
  `dim_K H^n(Y, F)` computed over `f ≫ Spec e` equals `dim_k H^n(Y, F)` computed over `f` (the
  two cohomology modules have the same underlying group; the scalar maps differ by `e`, through
  `ΓSpecIso_naturality`).
* `finrank_h0_fibre`: `dim_ℂ H⁰(X, K ⊗ (P_a)^∨) = dim_ℂ Hom(P_a, K)`, from the `ℂ`-linear
  `HomCountProof.h0TwistLinearEquiv` and `KernelsPicZero.finrank_hom_linearOverBase` (the Hom set
  carries the `AlgebraicGeometry.modulesLinear` structure).
* `fibreBetti_eq_finrank`: **`β₀(a, l) = dim_ℂ Hom(P_a, ker(φ - l q))`** for the incidence family
  `𝒢` of `PencilIncidence` at every `ℂ`-point `(a, l)` of `X × 𝔸¹`.
* `fibreBetti_eq_finrank_lmE`: the same for the Lazarsfeld–Mukai pencil `E = E_{C,A}`,
  `Q = i_*(A^∨ ⊗ K_C)`, `q ≠ 0`, `φ ∉ ℂ q` (hypotheses of
  `PencilIncidence.isClosed_incidence_lmE`).

## Not proved here

* Anything at non-closed points of `X × 𝔸¹` (only `ℂ`-points are identified).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace AbelianPetri.PencilIncidenceDim

/-- Restricting scalars along `g ∘ σ` and along `g`, for a bijective ring map `σ : K → k` of
fields, gives modules of the same dimension. -/
theorem finrank_restrictScalars_comp {K k S : Type} [Field K] [Field k] [Ring S]
    (σ : K →+* k) (hσ : Function.Bijective σ) (g : k →+* S) (M : ModuleCat.{0} S) :
    Module.finrank K ((ModuleCat.restrictScalars (g.comp σ)).obj M) =
      Module.finrank k ((ModuleCat.restrictScalars g).obj M) := by
  unfold Module.finrank
  congr 1
  refine rank_eq_of_equiv_equiv σ (AddEquiv.refl M) hσ fun r m => ?_
  change (show M from r • m) = (show M from σ r • (show (ModuleCat.restrictScalars g).obj M from m))
  rw [ModuleCat.restrictScalars.smul_def, ModuleCat.restrictScalars.smul_def]
  rfl

/-- **Cohomology over a field does not see an isomorphism of the base field**: for
`e : K ≅ k` and `f : Y → Spec k`, `dim_K H^n(Y, F)` over `f ≫ Spec e` is `dim_k H^n(Y, F)` over
`f`. -/
theorem finrank_cohomologyOverField_comp {k K : Type} [Field k] [Field K] {Y : Scheme.{0}}
    (f : Y ⟶ Spec (.of k)) (e : CommRingCat.of K ≅ CommRingCat.of k) (F : Y.Modules) (n : ℕ) :
    Module.finrank K (cohomologyOverField K (f ≫ Spec.map e.hom) F n) =
      Module.finrank k (cohomologyOverField k f F n) := by
  have hring : (Scheme.ΓSpecIso (.of K)).inv ≫ (f ≫ Spec.map e.hom).appLE ⊤ ⊤ (by simp) =
      e.hom ≫ (Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ (by simp) := by
    simp only [Scheme.Hom.appLE, Scheme.Hom.comp_app]
    have hn := Scheme.ΓSpecIso_naturality e.hom
    rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq] at hn
    change (Scheme.ΓSpecIso _).inv ≫ (Spec.map e.hom).appTop ≫ f.app ⊤ ≫
      Y.presheaf.map (homOfLE le_rfl).op = _
    rw [reassoc_of% hn]
    rfl
  have h := finrank_restrictScalars_comp e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom)
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ (by simp)).hom
    ((SheafOfModules.evaluation Y.ringCatSheaf (Opposite.op (⊤ : Y.Opens))).rightDerived n
      |>.obj F)
  unfold cohomologyOverField
  rw [hring]
  exact h

open PencilIncidence PencilFamily Stacks.AlgebraicGeometry.ReflexiveModules

attribute [local instance] AlgebraicGeometry.modulesLinear

section Incidence

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- **`H⁰` of the twisted fibre counts maps from `P_a`**: `dim_ℂ H⁰(X, K ⊗ (P_a)^∨)` is
`dim_ℂ Hom(P_a, K)`, `P_a = t_a^* L ⊗ L⁻¹` read as the restriction of `𝒫` to the fibre. -/
theorem finrank_h0_fibre (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (l : ℂ) (K : X.left.Modules) :
    Module.finrank ℂ (cohomologyOverField ℂ X.hom
      (tens X.left K (dualSheaf ((Scheme.Modules.pullback (𝟙 X.left)).obj
        ((Scheme.Modules.pullback (incSec a l)).obj (mumfordPull L))))) 0) =
      Module.finrank ℂ (KLVanish.fibreBundle L a ⟶ K) := by
  rw [← KernelsPicZero.finrank_hom_linearOverBase]
  let := Scheme.Modules.linearOverBase X.hom
  have h1 := (h0TwistLinearEquiv (𝟙 X.left) X.hom _ (isFiniteLocallyFree_fibre L a l) K).finrank_eq
  rw [Category.id_comp] at h1
  obtain ⟨eM⟩ := KLVanish.mumfordFibreIso X L a
  let eP : (Scheme.Modules.pullback (incSec a l)).obj (mumfordPull L) ≅
      KLVanish.fibreBundle L a :=
    (Scheme.Modules.pullbackComp (incSec a l) (incM X)).app _ ≪≫
      (Scheme.Modules.pullbackCongr (incSec_incM a l)).app _ ≪≫ eM
  exact h1.trans (Linear.homCongr ℂ eP ((Scheme.Modules.pushforwardId X.left).app K)).finrank_eq

variable {E Q : X.left.Modules} [E.IsCoherent] [Q.IsCoherent]

/-- **The degree-`0` fibre Betti number of `𝒢` at `(a, l)` is `dim_ℂ Hom(P_a, ker(φ - l q))`**
(base change of fibre Betti numbers along the `ℂ`-point, Stacks 0BDN (1), `H⁰` of the fibre over
`κ ≅ ℂ`, and the twist adjunction). -/
theorem fibreBetti_eq_finrank (φ q : E ⟶ Q) (h : ∀ l : ℂ, Epi (φ - l • q))
    (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (l : ℂ) :
    FibreBetti.fibreBetti (incP X) (incFamily L φ q) 0
        ((incPt a l).base (IsLocalRing.closedPoint ℂ)) =
      Module.finrank ℂ (KLVanish.fibreBundle L a ⟶ kernel (φ - l • q)) := by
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
  refine (finrank_cohomologyOverField_comp X.hom e _ 0).trans ?_
  rw [finrank_cohomologyOverField_eq_of_iso ℂ X.hom ((Scheme.Modules.pullbackId X.left).app _ ≪≫
      incFibreIso L hQ.2 φ q h a l)]
  exact finrank_h0_fibre L a l _

end Incidence

section LM

open Stacks.Zeta

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- **The fibre Betti number for the Lazarsfeld–Mukai pencil**: for `E = E_{C,A}`,
`Q = i_*(A^∨ ⊗ K_C)`, `q ≠ 0` and `φ ∉ ℂ q`, `β₀(a, l) = dim_ℂ Hom(P_a, ker(φ - l q))`. -/
theorem fibreBetti_eq_finrank_lmE (hdim : topologicalKrullDim X.left = 2)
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
    (q φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hq : q ≠ 0) (hφ : ∀ c : ℂ, φ ≠ c • q)
    (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (l : ℂ) :
    FibreBetti.fibreBetti (incP X) (incFamily L φ q) 0
        ((incPt a l).base (IsLocalRing.closedPoint ℂ)) =
      Module.finrank ℂ (KLVanish.fibreBundle L a ⟶ kernel (φ - l • q)) := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : (lmE _ s).IsCoherent := KernelsEigen.isCoherent_lmE hdim hamp n hn hh0 hNS t D s hD hs
  have : (pushedLineBundle L t (K - D)).IsCoherent := pushedCoherent X L t (K - D)
  have h : ∀ l : ℂ, Epi (φ - l • q) := fun l => by
    have := (KernelsChiZero.pencil_kernel hdim hamp n hn hh0 hNS t D K hKc s hD hs q φ hq hφ 1
      (-l) (Or.inl one_ne_zero)).1
    rwa [one_smul, neg_smul, ← sub_eq_add_neg] at this
  exact fibreBetti_eq_finrank L φ q h a l

end LM

end AbelianPetri.PencilIncidenceDim
