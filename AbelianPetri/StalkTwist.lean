/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.CurveCut

/-!
# A relation on stalks is a relation of sheaves: `StalkTwistRelation`

Stalks of `M ⊗ N⁻¹` (`TensorStalkRingedSpace.tensorStalkIso_natural`), stalks of `i_*` along a
closed immersion (`stalkPushforward`, zero off the image), and a morphism vanishing on every stalk
is zero (`eq_zero_of_stalkHom`). So `StalkTwistRelation` holds (`stalkTwistRelation`), and with it
`TwistFamily` on every abelian surface (`twistFamily`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.AlgebraicGeometry.ReflexiveModules Stacks.SheafOfModules.SheafHomStalk

set_option synthInstance.maxHeartbeats 200000

namespace AbelianPetri.CanSeq.TwistFam

section Tensor

variable {C : Scheme.{0}}

noncomputable abbrev tens (A G : C.Modules) : C.Modules :=
  ((Stacks.SheafOfModules.Tensor.sheafTensor ⟨C.toRingedSpace.presheaf, C.toRingedSpace.IsSheaf⟩).obj
    A).obj G

noncomputable abbrev tensMap (G : C.Modules) {A B : C.Modules} (f : A ⟶ B) : tens A G ⟶ tens B G :=
  ((Stacks.SheafOfModules.Tensor.sheafTensor ⟨C.toRingedSpace.presheaf,
    C.toRingedSpace.IsSheaf⟩).flip.obj G).map f

open Stacks.SheafOfModules.TensorStalkRingedSpace in
noncomputable def tau (z : C) (A G : C.Modules) :=
  tensorStalkIso C.toRingedSpace z A G

open Stacks.SheafOfModules.TensorStalkRingedSpace in
noncomputable instance grpStalkModule (z : C) (A : C.Modules) :
    Module (Stacks.SheafOfModules.TensorStalkRingedSpace.ringStalk C.toRingedSpace z)
      (grpStalk C.toRingedSpace A.val z) :=
  stalkModule C.toRingedSpace A.val z

open Stacks.SheafOfModules.TensorStalkRingedSpace in
theorem stalkHom_eq_stalkMapL (z : C) {A B : C.Modules} (f : A ⟶ B) (m : modStalk A z) :
    stalkHom f z m = stalkMapL C.toRingedSpace A.val B.val f.val z m := by
  obtain ⟨W, hxW, t, rfl⟩ := exists_germ_eq A m
  exact (stalkHom_germAt f z W hxW t).trans
    (stalkMapL_germ C.toRingedSpace A.val B.val f.val z W hxW t).symm

open Stacks.SheafOfModules.TensorStalkRingedSpace in
theorem tensMap_eq_uncurry (G : C.Modules) {A B : C.Modules} (f : A ⟶ B) :
    tensMap G f = (Functor.uncurry.obj (Stacks.SheafOfModules.Tensor.sheafTensor
      ⟨C.toRingedSpace.presheaf, C.toRingedSpace.IsSheaf⟩)).map
        ((f, 𝟙 G) : (A, G) ⟶ (B, G)) := by
  change _ = ((Stacks.SheafOfModules.Tensor.sheafTensor
      ⟨C.toRingedSpace.presheaf, C.toRingedSpace.IsSheaf⟩).map f).app G ≫
    ((Stacks.SheafOfModules.Tensor.sheafTensor
      ⟨C.toRingedSpace.presheaf, C.toRingedSpace.IsSheaf⟩).obj B).map (𝟙 G)
  erw [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

open Stacks.SheafOfModules.TensorStalkRingedSpace in
theorem tau_stalkHom_tensMap (z : C) (G : C.Modules) {A B : C.Modules} (f : A ⟶ B)
    (w : modStalk (tens A G) z) :
    tau z B G (stalkHom (tensMap G f) z w) =
      TensorProduct.map (stalkMapL C.toRingedSpace A.val B.val f.val z) LinearMap.id
        (tau z A G w) := by
  have hn := LinearMap.congr_fun (tensorStalkIso_natural C.toRingedSpace z A G B G f (𝟙 G)) w
  have hid : stalkMapL C.toRingedSpace G.val G.val (𝟙 G : G ⟶ G).val z = LinearMap.id :=
    LinearMap.ext fun m => by
      obtain ⟨W, hxW, t, rfl⟩ := exists_germ_eq G m
      exact (stalkMapL_germ C.toRingedSpace G.val G.val (𝟙 G : G ⟶ G).val z W hxW t).trans rfl
  rw [stalkHom_eq_stalkMapL, tensMap_eq_uncurry, ← hid]
  exact hn.symm

theorem sum_smul_map_eq_zero {R P Q G : Type*} [CommRing R] [AddCommGroup P] [AddCommGroup Q]
    [AddCommGroup G] [Module R P] [Module R Q] [Module R G] {h : ℕ} (f : Fin h → (P →ₗ[R] Q))
    (c : Fin h → R) (hc : ∀ n, ∑ k, c k • f k n = 0) (x : TensorProduct R P G) :
    ∑ k, c k • TensorProduct.map (f k) LinearMap.id x = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul n g =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply]
    rw [show (∑ k, c k • (f k n ⊗ₜ[R] g)) = (∑ k, c k • f k n) ⊗ₜ[R] g by
      rw [TensorProduct.sum_tmul]
      exact Finset.sum_congr rfl fun k _ => (TensorProduct.smul_tmul' _ _ _)]
    rw [hc n, TensorProduct.zero_tmul]
  | add a b ha hb =>
    simp only [map_add, smul_add, Finset.sum_add_distrib, ha, hb, add_zero]

open Stacks.SheafOfModules.TensorStalkRingedSpace in
theorem sum_smul_tensMap_eq_zero (z : C) (N M G : C.Modules) {h : ℕ} (φ : Fin h → (N ⟶ M))
    (c : Fin h → Stacks.SheafOfModules.SheafHomStalk.ringStalk C.sheaf z)
    (hc : ∀ n : modStalk N z, ∑ k, c k • stalkHom (φ k) z n = 0)
    (w : modStalk (tens N G) z) :
    ∑ k, c k • stalkHom (tensMap G (φ k)) z w = 0 := by
  apply (tau z M G).injective
  have e : ∀ k, tau z M G (c k • stalkHom (tensMap G (φ k)) z w) =
      (show Stacks.SheafOfModules.TensorStalkRingedSpace.ringStalk C.toRingedSpace z from c k) •
        TensorProduct.map (stalkMapL C.toRingedSpace N.val M.val (φ k).val z) LinearMap.id
        (tau z N G w) := fun k =>
    ((tau z M G).map_smul (c k) _).trans (congrArg _ (tau_stalkHom_tensMap z G (φ k) w))
  refine Eq.trans ?_ (map_zero (tau z M G)).symm
  refine (map_sum (tau z M G) _ _).trans ?_
  refine (Finset.sum_congr rfl fun k _ => e k).trans ?_
  refine sum_smul_map_eq_zero
    (R := Stacks.SheafOfModules.TensorStalkRingedSpace.ringStalk C.toRingedSpace z) _
    (fun k => (show Stacks.SheafOfModules.TensorStalkRingedSpace.ringStalk C.toRingedSpace z
      from c k)) (fun n => ?_) _
  refine Eq.trans ?_ (hc n)
  refine Finset.sum_congr rfl fun k _ => ?_
  exact congrArg _ (stalkHom_eq_stalkMapL z (φ k) n).symm

end Tensor

section Zero

variable {X : Scheme.{0}}

theorem eq_zero_of_stalkHom {E F : X.Modules} (f : E ⟶ F)
    (h : ∀ (x : X) (v : modStalk E x), stalkHom f x v = 0) : f = 0 := by
  have hepi : Epi (kernel.ι f) := epi_of_surjective_stalkHom _ fun x v =>
    exists_stalkHom_eq_of_exact (kernel.ι f) f (kernel.condition f)
      (ShortComplex.exact_kernel f) x v (h x v)
  exact (cancel_epi (kernel.ι f)).1 ((kernel.condition f).trans comp_zero.symm)

end Zero

section Push

variable {Y C : Scheme.{0}} (i : C ⟶ Y)

/-- `(i_* A)_{i z} → A_z`. -/
noncomputable def theta (A : C.Modules) (z : C) :
    modStalk ((Scheme.Modules.pushforward i).obj A) (i z) →+ modStalk A z :=
  (TopCat.Presheaf.stalkPushforward Ab.{0} i.base (commVal A).presheaf z).hom

theorem theta_germAt (A : C.Modules) (z : C) (V : Y.Opens) (hV : i z ∈ V)
    (t : Γ((Scheme.Modules.pushforward i).obj A, V)) :
    theta i A z (germAt ((Scheme.Modules.pushforward i).obj A) V (i z) hV t) =
      germAt A (i ⁻¹ᵁ V) z hV t :=
  TopCat.Presheaf.stalkPushforward_germ_apply Ab.{0} i.base (commVal A).presheaf V z hV t

theorem bijective_theta [IsClosedImmersion i] (A : C.Modules) (z : C) :
    Function.Bijective (theta i A z) := by
  have : IsIso (TopCat.Presheaf.stalkPushforward Ab.{0} i.base (commVal A).presheaf z) :=
    TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing Ab.{0}
      i.isClosedEmbedding.isInducing (commVal A).presheaf z
  exact ConcreteCategory.bijective_of_isIso
    (TopCat.Presheaf.stalkPushforward Ab.{0} i.base (commVal A).presheaf z)

theorem theta_stalkHom {A B : C.Modules} (f : A ⟶ B) (z : C)
    (w : modStalk ((Scheme.Modules.pushforward i).obj A) (i z)) :
    theta i B z (stalkHom ((Scheme.Modules.pushforward i).map f) (i z) w) =
      stalkHom f z (theta i A z w) := by
  obtain ⟨V, hV, t, rfl⟩ := exists_germ_eq _ w
  exact (congrArg (theta i B z) (stalkHom_germAt ((Scheme.Modules.pushforward i).map f)
    (i z) V hV t)).trans ((theta_germAt i B z V hV _).trans
      ((stalkHom_germAt f z (i ⁻¹ᵁ V) hV t).symm.trans
        (congrArg (stalkHom f z) (theta_germAt i A z V hV t).symm)))

theorem theta_smul (A : C.Modules) (z : C) (r : ringStalk Y.sheaf (i z))
    (w : modStalk ((Scheme.Modules.pushforward i).obj A) (i z)) :
    theta i A z (r • w) = (show ringStalk C.sheaf z from i.stalkMap z r) • theta i A z w := by
  obtain ⟨V1, h1, a, rfl⟩ := TopCat.Presheaf.exists_germ_eq Y.sheaf.obj r
  obtain ⟨V2, h2, t, rfl⟩ := exists_germ_eq _ w
  let V := V1 ⊓ V2
  have hV : i z ∈ V := mem_inf h1 h2
  let a' : Γ(Y, V) := Y.presheaf.map (homOfLE inf_le_left : V ⟶ V1).op a
  let t' := resLE ((Scheme.Modules.pushforward i).obj A) (inf_le_right : V ≤ V2) t
  have ha : TopCat.Presheaf.germ Y.sheaf.obj V1 (i z) h1 a =
      TopCat.Presheaf.germ Y.sheaf.obj V (i z) hV a' :=
    (TopCat.Presheaf.germ_res_apply Y.sheaf.obj (homOfLE inf_le_left : V ⟶ V1) (i z) hV a).symm
  have ht : germAt ((Scheme.Modules.pushforward i).obj A) V2 (i z) h2 t =
      germAt ((Scheme.Modules.pushforward i).obj A) V (i z) hV t' :=
    (germAt_resLE _ (inf_le_right : V ≤ V2) hV t).symm
  rw [ha, ht]
  have e1 := (germAt_smul ((Scheme.Modules.pushforward i).obj A) hV a' t').symm
  refine (congrArg (theta i A z) e1).trans ?_
  refine (theta_germAt i A z V hV _).trans ?_
  have hs := Scheme.Hom.germ_stalkMap_apply i V z hV a'
  refine (germAt_smul A (show z ∈ i ⁻¹ᵁ V from hV) (i.app V a') t').trans ?_
  exact congrArg₂ (· • ·) hs.symm (theta_germAt i A z V hV t').symm

theorem pushStalk_eq_zero [IsClosedImmersion i] (A : C.Modules) (y : Y)
    (hy : y ∉ Set.range i) (w : modStalk ((Scheme.Modules.pushforward i).obj A) y) : w = 0 := by
  obtain ⟨V, hV, t, rfl⟩ := exists_germ_eq _ w
  let U : Y.Opens := V ⊓ ⟨(Set.range i)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hU : y ∈ U := mem_inf hV hy
  rw [← germAt_resLE _ (inf_le_left : U ≤ V) hU t]
  have h0 : resLE ((Scheme.Modules.pushforward i).obj A) (inf_le_left : U ≤ V) t = 0 := by
    refine eq_zero_of_locally_zero_mod A (V := i ⁻¹ᵁ U) _ fun z hz => ?_
    exact absurd ⟨z, rfl⟩ hz.2
  rw [h0]
  exact germAt_zero _ hU

theorem push_sum_tensMap_eq_zero [IsClosedImmersion i] (N M G : C.Modules) {h : ℕ}
    (φ : Fin h → (N ⟶ M)) (y : Y) (c : Fin h → ringStalk Y.sheaf y)
    (hc : ∀ n : modStalk ((Scheme.Modules.pushforward i).obj N) y,
      ∑ k, c k • stalkHom ((Scheme.Modules.pushforward i).map (φ k)) y n = 0)
    (w : modStalk ((Scheme.Modules.pushforward i).obj (tens N G)) y) :
    ∑ k, c k • stalkHom ((Scheme.Modules.pushforward i).map (tensMap G (φ k))) y w = 0 := by
  by_cases hy : y ∈ Set.range i
  · obtain ⟨z, rfl⟩ := hy
    apply (bijective_theta i (tens M G) z).1
    refine (map_sum (theta i (tens M G) z) _ _).trans (Eq.trans ?_ (map_zero _).symm)
    have e : ∀ k, theta i (tens M G) z
        (c k • stalkHom ((Scheme.Modules.pushforward i).map (tensMap G (φ k))) (i z) w) =
        (show ringStalk C.sheaf z from i.stalkMap z (c k)) •
          stalkHom (tensMap G (φ k)) z (theta i (tens N G) z w) := fun k =>
      (theta_smul i _ z _ _).trans (congrArg _ (theta_stalkHom i _ z w))
    refine (Finset.sum_congr rfl fun k _ => e k).trans ?_
    refine sum_smul_tensMap_eq_zero z N M G φ _ (fun n => ?_) _
    obtain ⟨n', rfl⟩ := (bijective_theta i N z).2 n
    have h1 := congrArg (theta i M z) (hc n')
    rw [map_sum, map_zero] at h1
    refine Eq.trans ?_ h1
    exact Finset.sum_congr rfl fun k _ =>
      ((theta_smul i M z _ _).trans (congrArg _ (theta_stalkHom i (φ k) z n'))).symm
  · exact pushStalk_eq_zero i _ y hy _

end Push

/-- **`StalkTwistRelation` holds.** -/
theorem stalkTwistRelation : StalkTwistRelation := by
  intro Y C i _ N M _ h φ F E g π hπ hyp
  let G := Stacks.SheafOfModules.Invertible.tensorPowerModule N (-1)
  let m0 := (Stacks.SheafOfModules.Invertible.mulNegOneIso C.presheaf C.ringCatSheaf.property N).inv
  have htw : ∀ k, twistSection (φ k) = m0 ≫ tensMap G (φ k) := fun k =>
    Equiv.symm_apply_apply _ _
  have hι : ∀ k, freeι k ≫ twistFamilyMap i φ =
      (unitToPush i ≫ (Scheme.Modules.pushforward i).map m0) ≫
        (Scheme.Modules.pushforward i).map (tensMap G (φ k)) := by
    intro k
    have h1 : freeι k ≫ twistFamilyMap i φ =
        unitToPush i ≫ (Scheme.Modules.pushforward i).map (twistSection (φ k)) :=
      Sigma.ι_comp_desc _ _
    refine h1.trans ?_
    rw [htw k]
    exact (congrArg (unitToPush i ≫ ·) ((Scheme.Modules.pushforward i).map_comp _ _)).trans
      (Category.assoc _ _ _).symm
  apply eq_zero_of_stalkHom
  intro y v
  have hc : ∀ n, ∑ k, coordK y k (stalkHom g y v) •
      stalkHom ((Scheme.Modules.pushforward i).map (φ k)) y n = 0 := by
    intro n
    obtain ⟨ψ, rfl⟩ := surjective_stalkHom π hπ y n
    refine Eq.trans ?_ (hyp y v ψ)
    exact Finset.sum_congr rfl fun k _ => congrArg _ (stalkHom_comp_apply π _ y ψ).symm
  rw [stalkHom_comp_apply, stalk_decomp y (stalkHom g y v), map_sum]
  let w := stalkHom (unitToPush i ≫ (Scheme.Modules.pushforward i).map m0) y (oneGerm Y y)
  refine Eq.trans ?_ (push_sum_tensMap_eq_zero i N M G φ y _ hc w)
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul]
  refine congrArg _ ?_
  refine (stalkHom_comp_apply (freeι k) (twistFamilyMap i φ) y _).symm.trans ?_
  exact (congrArg (fun f => stalkHom f y (oneGerm Y y)) (hι k)).trans
    (stalkHom_comp_apply _ _ y _)

/-- **`TwistFamily` holds** on an abelian surface. -/
theorem twistFamily (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]
    (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] : TwistFamily X L :=
  twistFamily_of_stalkTwistRelation X hdim L stalkTwistRelation

end AbelianPetri.CanSeq.TwistFam
