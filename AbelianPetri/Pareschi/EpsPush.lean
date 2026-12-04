/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Pareschi.EpsSeqZ

/-!
# `π_* A_ε` on `X`: the module `Pε`, `0 → i_*A →m Pε →q i_*A` exact, and the lift `sε`

`Pε = pr_* ι_* A_ε` (`ι : Z → X[ε]`, `pr : X[ε] → X`). `m`, `q` are the pushforwards of
`ε· : A_ε/εA_ε → A_ε` and `A_ε → A_ε/εA_ε`, read through `A_ε/εA_ε ≅ j_* j^* A_ε` and
`pr_* ι_* j_* ≅ i_*`. Pushforward is left exact (a right adjoint), so `m` is mono and
`(m, q)` exact; the sections of `i_*A` lift through `q` because they lift on `Z`
(`EpsSeqZ.surjective_h0_π1`) and `H⁰(X, pr_* ι_* -) = H⁰(Z, -)`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.Algebraization

namespace AbelianPetri
namespace EpsPush

open Sard EpsSeq InfBN EpsSeqZ

/-- `H⁰` onto iff `Γ` onto. -/
theorem surjective_h0_iff_gamma {C : Scheme.{0}} (g : C ⟶ Spec (.of ℂ)) {F G : C.Modules}
    (φ : F ⟶ G) :
    Function.Surjective (cohomologyOverFieldMap ℂ g φ 0).hom ↔
      Function.Surjective (R2.gammaMap g φ) := by
  have h : ∀ a, R2.gammaMap g φ (R2.h0Equiv g F a) =
      R2.h0Equiv g G ((cohomologyOverFieldMap ℂ g φ 0).hom a) :=
    fun a => (R2.h0Equiv_naturality g φ a).symm
  constructor
  · intro hs y
    obtain ⟨a, ha⟩ := hs ((R2.h0Equiv g G).symm y)
    exact ⟨R2.h0Equiv g F a, by rw [h, ha, LinearEquiv.apply_symm_apply]⟩
  · intro hs y
    obtain ⟨x, hx⟩ := hs (R2.h0Equiv g G y)
    refine ⟨(R2.h0Equiv g F).symm x, (R2.h0Equiv g G).injective ?_⟩
    rw [← h, LinearEquiv.apply_symm_apply, hx]

variable {X : Over (Spec (.of ℂ))} {L : X.left.Modules} {t : Γ(L, ⊤)}
  (v : EmbeddedFirstOrder X L t) (Aε : v.Z.Modules)

/-- `pr_* ι_*`. -/
noncomputable abbrev F : v.Z.Modules ⥤ X.left.Modules :=
  Scheme.Modules.pushforward v.ι ⋙ Scheme.Modules.pushforward (pullback.fst X.hom dualStructure)

variable [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
  (D : Stacks.Zeta.ClosedPoint
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)

omit [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme] in
theorem j_ι_fst : (v.j ≫ v.ι) ≫ pullback.fst X.hom dualStructure = curveι L t := by
  rw [Category.assoc]; exact v.compat

/-- `pr_* ι_* j_* N ≅ i_* N`, then `≅ i_* 𝒪_C(D)`. -/
noncomputable def cX (e : (Scheme.Modules.pullback v.j).obj Aε ≅ lineBundle L t D) :
    (F v).obj ((Scheme.Modules.pushforward v.j).obj ((Scheme.Modules.pullback v.j).obj Aε)) ≅
      pushedLineBundle L t D :=
  (Scheme.Modules.pushforward (pullback.fst X.hom dualStructure)).mapIso
      ((Scheme.Modules.pushforwardComp v.j v.ι).app _) ≪≫
    (Scheme.Modules.pushforwardComp (v.j ≫ v.ι) (pullback.fst X.hom dualStructure)).app _ ≪≫
    (Scheme.Modules.pushforwardCongr (j_ι_fst v)).app _ ≪≫
    (Scheme.Modules.pushforward (curveι L t)).mapIso e

variable [Aε.IsQuasicoherent] (e : (Scheme.Modules.pullback v.j).obj Aε ≅ lineBundle L t D)

/-- `m : i_*A → Pε`. -/
noncomputable def mX : pushedLineBundle L t D ⟶ (F v).obj Aε :=
  (cX v Aε D e).inv ≫ (F v).map ((e1 v Aε).inv ≫ mulMap (gε v) Aε)

/-- `q : Pε → i_*A`. -/
noncomputable def qX : (F v).obj Aε ⟶ pushedLineBundle L t D :=
  (F v).map (π1 (gε v) Aε ≫ (e1 v Aε).hom) ≫ (cX v Aε D e).hom

theorem mX_qX : mX v Aε D e ≫ qX v Aε D e = 0 := by
  simp only [mX, qX, Category.assoc, ← Functor.map_comp_assoc, 
    reassoc_of% (mulMap_π1 (gε v) Aε), zero_comp, Functor.map_zero, comp_zero]

omit [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme] in
/-- `0 → A_ε/εA_ε →(ε·) A_ε → A_ε/εA_ε` is exact. -/
theorem exact_mulMap [Flat (gε v)]
    [Stacks.SheafOfModules.IsInvertible v.Z.presheaf v.Z.ringCatSheaf.property Aε] :
    Mono (mulMap (gε v) Aε) ∧
      (ShortComplex.mk (mulMap (gε v) Aε) (π1 (gε v) Aε) (mulMap_π1 _ _)).Exact := by
  have := isIso_mulK (gε v) Aε
  have hk : mulMap (gε v) Aε = mulK (gε v) Aε ≫ kernel.ι (C := v.Z.Modules) (π1 (gε v) Aε) :=
    (kernel.lift_ι _ _ _).symm
  refine ⟨by rw [hk]; infer_instance, ?_⟩
  have hS := ShortComplex.exact_kernel (C := v.Z.Modules) (π1 (gε v) Aε)
  refine (ShortComplex.exact_iff_of_iso ?_).2 hS
  exact ShortComplex.isoMk (asIso (mulK (gε v) Aε)) (Iso.refl _) (Iso.refl _)
    (by simp [hk]) (by simp)

theorem mono_exact [Flat (gε v)]
    [Stacks.SheafOfModules.IsInvertible v.Z.presheaf v.Z.ringCatSheaf.property Aε] :
    Mono (mX v Aε D e) ∧ (ShortComplex.mk _ _ (mX_qX v Aε D e)).Exact := by
  obtain ⟨hm, hex⟩ := exact_mulMap v Aε
  refine ⟨by unfold mX; rw [(F v).map_comp]; infer_instance, ?_⟩
  have hF := hex.map_of_mono_of_preservesKernel (F v) hm inferInstance
  refine (ShortComplex.exact_iff_of_iso ?_).2 hF
  refine ShortComplex.isoMk ((cX v Aε D e).symm ≪≫ (F v).mapIso (e1 v Aε).symm) (Iso.refl _)
    ((cX v Aε D e).symm ≪≫ (F v).mapIso (e1 v Aε).symm) ?_ ?_
  · simp only [mX, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.refl_hom,
      Category.comp_id, ShortComplex.map_f, Category.assoc, Functor.map_comp]
  · simp only [qX, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.refl_hom,
      Category.id_comp, ShortComplex.map_g, Category.assoc, 
      Iso.hom_inv_id_assoc, ← Functor.map_comp, Iso.hom_inv_id, Category.comp_id]

/-- **The sections lift through `q`.** -/
theorem surjective_h0_qX (hA : Stacks.Ample.IsInvertibleModule v.Z Aε)
    (hrank : Module.finrank ℂ (cohomologyOverField ℂ (fZ v) Aε 0) = 2 * h0 (curveOf X L t) D) :
    Function.Surjective (cohomologyOverFieldMap ℂ X.hom (qX v Aε D e) 0).hom := by
  have hZ := (surjective_h0_iff_gamma (fZ v) _).1 (surjective_h0_π1 v Aε D hA e hrank)
  have he : Function.Surjective (R2.gammaMap (fZ v) (e1 v Aε).hom) :=
    (R2.gammaEquiv (fZ v) (e1 v Aε)).surjective
  have hc : Function.Surjective (R2.gammaMap X.hom (cX v Aε D e).hom) :=
    (R2.gammaEquiv X.hom (cX v Aε D e)).surjective
  refine (surjective_h0_iff_gamma X.hom _).2 fun y => ?_
  obtain ⟨y1, rfl⟩ := hc y
  obtain ⟨y2, rfl⟩ := he y1
  obtain ⟨x, rfl⟩ := hZ y2
  exact ⟨x, rfl⟩

end EpsPush
end AbelianPetri
