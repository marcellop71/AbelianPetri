/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.KLFirstOrder

/-!
# The complementary family (`ComplementFamily`), proved

On an atlas `A` take `ℬ` = the invertible module of class `pr_X^*[L] - [𝒜]` on
`𝒞 ×_{𝔸ⁿ} W`.  For `j_W : C_c ⟶ 𝒞 ×_{𝔸ⁿ} W` with `j_W ≫ pr_X = i`, additivity and functoriality
of the pullback of Picard classes give `[j_W^*𝒜] + [j_W^*ℬ] = [i^*L]`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace AbelianPetri
namespace Sard

open InfBN Stacks.Zeta ExceptionalCurveContraction PicTwist

variable {X : Over (Spec (.of ℂ))} {L : X.left.Modules} {n : ℕ}

/-- **Additivity of the pullback of Picard classes, on modules**: if `[𝒜] + [ℬ] = h^*[L]` on `P`
then `[j^*𝒜] + [j^*ℬ] = [(j ≫ h)^*L]`. -/
theorem cls_pullback_add {P Y C : Scheme.{0}} (h : P ⟶ Y) (j : C ⟶ P) (i : C ⟶ Y) (hi : j ≫ h = i)
    (L : Y.Modules) (𝒜 ℬ : P.Modules)
    [Stacks.Ample.IsInvertibleModule Y L] [Stacks.Ample.IsInvertibleModule P 𝒜]
    [Stacks.Ample.IsInvertibleModule P ℬ]
    [Stacks.Ample.IsInvertibleModule C ((Scheme.Modules.pullback j).obj 𝒜)]
    [Stacks.Ample.IsInvertibleModule C ((Scheme.Modules.pullback j).obj ℬ)]
    [Stacks.Ample.IsInvertibleModule C ((Scheme.Modules.pullback i).obj L)]
    (hsum : cls 𝒜 + cls ℬ = Stacks.Picard.schemePullbackClass h (cls L)) :
    cls ((Scheme.Modules.pullback j).obj 𝒜) + cls ((Scheme.Modules.pullback j).obj ℬ) =
      cls ((Scheme.Modules.pullback i).obj L) := by
  rw [← schemePullbackClass_cls j 𝒜, ← schemePullbackClass_cls j ℬ,
    ← Stacks.Picard.schemePullbackClass_add, hsum, Stacks.Picard.schemePullbackClass_comp]
  subst hi
  exact schemePullbackClass_cls _ L

/-- **The complementary family** (proved): `ℬ` of class `pr_X^*[L] - [𝒜]`.  The statement is the
body of `Sard.ComplementFamily X L n` (`ComplementWire.lean` checks this by `exact`). -/
theorem complementFamily_holds [Stacks.Ample.IsInvertibleModule X.left L] :
    ∀ (b : Fin n → Γ(L, ⊤)) (d : ℕ) (A : PicardAtlas X L n b d),
    ∃ (ℬ : (pullback (univQ b) A.p).Modules) (_ : Stacks.Ample.IsInvertibleModule _ ℬ),
      ∀ (c : Fin n → ℂ)
        (jW : (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme ⟶
          pullback (univQ b) A.p),
        jW ≫ pullback.fst (univQ b) A.p ≫ (univCurve b).subschemeι ≫
            pullback.fst X.hom (affStr n) =
          (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subschemeι →
        ∀ (hM : Stacks.SheafOfModules.IsInvertible
            (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme.sheaf.obj
            (Stacks.RegularSectionSequence.zeroScheme X.left L
              (comb X L b c)).subscheme.ringCatSheaf.property
            ((Scheme.Modules.pullback (curveι L (comb X L b c))).obj L)),
          ∃ (h𝒜 : Stacks.SheafOfModules.IsInvertible _ _ ((Scheme.Modules.pullback jW).obj A.𝒜))
            (hℬ : Stacks.SheafOfModules.IsInvertible _ _ ((Scheme.Modules.pullback jW).obj ℬ)),
            Stacks.SheafOfModules.picardClass _ _ _ h𝒜 +
                Stacks.SheafOfModules.picardClass _ _ _ hℬ =
              Stacks.SheafOfModules.picardClass _ _ _ hM := by
  intro b d A
  haveI := A.inv
  let R := Stacks.Picard.picardRepresentative (pullback (univQ b) A.p).toRingedSpace
    (Stacks.Picard.schemePullbackClass (famToX b A.p) (cls L) - cls A.𝒜)
  have hRinv : Stacks.Ample.IsInvertibleModule _ R.obj := R.property
  have hRcls : @cls _ R.obj hRinv =
      Stacks.Picard.schemePullbackClass (famToX b A.p) (cls L) - cls A.𝒜 :=
    Stacks.Picard.classOf_picardRepresentative _ _
  refine ⟨R.obj, hRinv, fun c jW hj hM => ?_⟩
  haveI i1 : Stacks.Ample.IsInvertibleModule _ ((Scheme.Modules.pullback jW).obj A.𝒜) :=
    isInvertible_pullbackObj _ _
  haveI i2 : Stacks.Ample.IsInvertibleModule _ ((Scheme.Modules.pullback jW).obj R.obj) :=
    isInvertible_pullbackObj _ _
  haveI i3 : Stacks.Ample.IsInvertibleModule _
      ((Scheme.Modules.pullback (curveι L (comb X L b c))).obj L) := hM
  refine ⟨i1, i2, ?_⟩
  exact cls_pullback_add (famToX b A.p) jW (curveι L (comb X L b c)) hj L A.𝒜 R.obj
    (by rw [hRcls]; abel)


end Sard
end AbelianPetri
