/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.GaloisData
import MMP.AlgebraicGeometry.SpreadingOut.CountableFieldOfDefinition
import StacksFrontier.AlgebraicGeometry.AmpleEventualGeneration.Affine

/-!
# Galois data from a model over a countable algebraically closed field

`X` a group object over `ℂ`, of finite type, `L` an invertible sheaf on `X`, `b` finitely many
global sections of `L`.

## What is proved

* `exists_galoisData`, `exists_galoisData_ge`: there is a `GaloisData X L b` whose field `k₁` is
  countable and algebraically closed, and contains a prescribed countable subfield of `ℂ`. No
  hypothesis is left.

The proof applies `MMP.FieldOfDefinition.exists_countable_isAlgClosed_model` to the diagram
`X × X ⇶ X` (the two projections and the group law, `Model.diagram`), the sheaves `𝒪_X` and `L`
on `X`, and the homomorphisms `𝒪_X ⟶ L` of the sections `b i`. It returns a countable
algebraically closed `k₀`, schemes `X₀`, `P₀` over `k₀` with `X = X₀ ×_{k₀} ℂ` and
`X × X = P₀ ×_{k₀} ℂ` (cartesian squares, `π`), three morphisms `P₀ ⟶ X₀` under the three given
ones, sheaves `O₀`, `L₀` on `X₀` with `𝒪_X ≅ π^* O₀`, `L ≅ π^* L₀`, and homomorphisms
`O₀ ⟶ L₀` pulling back to the given ones. It does NOT say that `P₀` is `X₀ × X₀`, that `X₀` is a
group, that `O₀` is the structure sheaf of `X₀` or that `L₀` is invertible. None of this is
needed:

* `Twist.twist`: for a cartesian square `Y = Y₀ ×_{k₀} ℂ` and `σ ∈ Aut(ℂ/k₀)`, the morphism
  `𝟙 × Spec σ` of `Y`; it is functorial in `σ` (`twist_one`, `twist_mul`), unique
  (`eq_twist`) and commutes with every morphism that has a model (`twist_natural`). This gives
  `Θ`, `Θ₂` and their compatibility with the projections and the group law.
* `support_of_model`: if `θ` is an endomorphism of `X` over `Spec σ` with `θ ≫ π = π`, then
  `θ^* L ≅ L`, and this isomorphism carries the pull-back of `b i` to `r • b i` for one global
  function `r`, the same for every `i` (`r` appears because `O₀` is only a sheaf with
  `π^* O₀ ≅ 𝒪_X`). Hence `θ` maps the zeros of `∑ σ(cᵢ) bᵢ` into those of `∑ cᵢ bᵢ`.

## What is not proved

* Nothing about further sheaves (the sheaves `ℳ_j` on `X × Σ_j` of the plan, row N23): the
  diagram here contains `X`, `X × X`, `L` and `b` only. Adding objects, sheaves and
  homomorphisms means enlarging `Model.diagram` and the index types `S`, `H` in the proof; the
  three lemmas above apply unchanged.
* The model itself is not exposed: `GaloisData` keeps the automorphisms only.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace AbelianPetri.Spectral

/-! ### The automorphism of a base change attached to an automorphism of `ℂ` -/

namespace Twist

variable {k₀ : Subfield ℂ}

theorem specAut_comp_subtype (σ : ℂ ≃ₐ[k₀] ℂ) :
    specAut σ ≫ Spec.map (CommRingCat.ofHom k₀.subtype) =
      Spec.map (CommRingCat.ofHom k₀.subtype) := by
  rw [specAut, specRing, ← Spec.map_comp]
  congr 1
  ext x
  exact σ.commutes x

variable {Y Y₀ : Scheme.{0}} {s : Y ⟶ Spec (.of ℂ)} {s₀ : Y₀ ⟶ Spec (.of k₀)} {π : Y ⟶ Y₀}
  (h : IsPullback π s s₀ (Spec.map (CommRingCat.ofHom k₀.subtype)))

/-- For `Y = Y₀ ×_{k₀} ℂ` and `σ ∈ Aut(ℂ/k₀)`: the morphism `𝟙 × Spec σ` of `Y`. -/
noncomputable def twist (σ : ℂ ≃ₐ[k₀] ℂ) : Y ⟶ Y :=
  h.lift π (s ≫ specAut σ) (by rw [Category.assoc, specAut_comp_subtype, h.w])

@[reassoc]
theorem twist_fst (σ : ℂ ≃ₐ[k₀] ℂ) : twist h σ ≫ π = π := h.lift_fst _ _ _

@[reassoc]
theorem twist_snd (σ : ℂ ≃ₐ[k₀] ℂ) : twist h σ ≫ s = s ≫ specAut σ := h.lift_snd _ _ _

theorem eq_twist (σ : ℂ ≃ₐ[k₀] ℂ) (θ : Y ⟶ Y) (h1 : θ ≫ π = π)
    (h2 : θ ≫ s = s ≫ specAut σ) : θ = twist h σ :=
  h.hom_ext (by rw [h1, twist_fst]) (by rw [h2, twist_snd])

theorem twist_one : twist h 1 = 𝟙 Y :=
  (eq_twist h 1 (𝟙 Y) (Category.id_comp _)
    (by rw [specAut_one, Category.id_comp, Category.comp_id])).symm

theorem twist_mul (σ τ : ℂ ≃ₐ[k₀] ℂ) : twist h (σ * τ) = twist h σ ≫ twist h τ :=
  (eq_twist h (σ * τ) _ (by rw [Category.assoc, twist_fst, twist_fst])
    (by rw [Category.assoc, twist_snd, twist_snd_assoc, specAut_mul])).symm

/-- The twists commute with every morphism that has a model. -/
theorem twist_natural {Y' Y₀' : Scheme.{0}} {s' : Y' ⟶ Spec (.of ℂ)}
    {s₀' : Y₀' ⟶ Spec (.of k₀)} {π' : Y' ⟶ Y₀'}
    (h' : IsPullback π' s' s₀' (Spec.map (CommRingCat.ofHom k₀.subtype)))
    (f : Y ⟶ Y') (f₀ : Y₀ ⟶ Y₀') (hf : f ≫ π' = π ≫ f₀) (hs : f ≫ s' = s)
    (σ : ℂ ≃ₐ[k₀] ℂ) : twist h σ ≫ f = f ≫ twist h' σ :=
  h'.hom_ext
    (by rw [Category.assoc, hf, twist_fst_assoc, Category.assoc, twist_fst, hf])
    (by rw [Category.assoc, hs, twist_snd, Category.assoc, twist_snd, reassoc_of% hs])

end Twist

/-! ### The diagram -/

namespace Model

instance : CountableCategory (WalkingParallelFamily (Fin 3)) where
  countableObj := by
    have : Finite (WalkingParallelFamily (Fin 3)) :=
      Finite.of_injective (fun x => match x with | .zero => false | .one => true)
        (fun a b h => by cases a <;> cases b <;> simp_all)
    infer_instance
  countableHom a b := by
    have : Countable (Arrow (WalkingParallelFamily (Fin 3))) :=
      Countable.of_equiv _ (WalkingParallelFamily.arrowEquiv (J := Fin 3)).symm
    exact Function.Injective.countable (f := fun f : a ⟶ b => Arrow.mk f)
      (fun f g h => by cases h; rfl)

variable (X : Over (Spec (.of ℂ))) [GrpObj X]

/-- The three morphisms `X × X ⟶ X`: the projections and the group law. -/
noncomputable def arrows : Fin 3 → ((X ⊗ X) ⟶ X) := ![fst X X, snd X X, μ[X]]

/-- The diagram `X × X ⇶ X`. -/
noncomputable def diagram : WalkingParallelFamily (Fin 3) ⥤ Over (Spec (.of ℂ)) :=
  parallelFamily (arrows X)

variable [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]

instance (j : WalkingParallelFamily (Fin 3)) : LocallyOfFiniteType ((diagram X).obj j).hom := by
  cases j
  · change LocallyOfFiniteType (X ⊗ X).hom
    rw [Over.tensorObj_hom]
    infer_instance
  · change LocallyOfFiniteType X.hom
    infer_instance

instance (j : WalkingParallelFamily (Fin 3)) : QuasiCompact ((diagram X).obj j).hom := by
  cases j
  · change QuasiCompact (X ⊗ X).hom
    rw [Over.tensorObj_hom]
    infer_instance
  · change QuasiCompact X.hom
    infer_instance

end Model

/-! ### Sections that have a model -/

universe u

theorem pgs_eq_unit_app {Y Z : Scheme.{u}} (g : Y ⟶ Z) (F : Z.Modules) (s : Γ(F, ⊤)) :
    pullbackGlobalSections g F s =
      ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F).app ⊤ s := by
  change ((Scheme.Modules.pullback g).obj F).presheaf.map (𝟙 (op (⊤ : Y.Opens)))
      (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F).app (⊤ : Z.Opens) s) = _
  exact Functor.map_id_apply _ _ _

theorem pgs_naturality {Y Z : Scheme.{u}} (f : Y ⟶ Z) {F G : Z.Modules} (φ : F ⟶ G)
    (s : Γ(F, ⊤)) :
    Scheme.Modules.Hom.app ((Scheme.Modules.pullback f).map φ) ⊤ (pullbackGlobalSections f F s) =
      pullbackGlobalSections f G (Scheme.Modules.Hom.app φ ⊤ s) := by
  have hn := (Scheme.Modules.pullbackPushforwardAdjunction f).unit.naturality φ
  have h' := congrArg (fun ψ => (Scheme.Modules.Hom.app ψ ⊤) s) hn
  simp only [Scheme.Modules.Hom.comp_app, Functor.comp_map, Functor.id_map,
    Scheme.Modules.pushforward_map_app] at h'
  rw [pgs_eq_unit_app, pgs_eq_unit_app]
  exact h'.symm


/-- The structure sheaf as a module. -/
noncomputable abbrev OX (Y : Scheme.{u}) : Y.Modules := SheafOfModules.unit Y.ringCatSheaf

/-- The homomorphism `𝒪 ⟶ L` of a global section. -/
noncomputable def secHom {Y : Scheme.{u}} (L : Y.Modules) (t : Γ(L, ⊤)) : OX Y ⟶ L :=
  L.unitHomEquiv.symm (Stacks.SheafOfModules.sectionsOfTop L t)

/-- `Z(s) ⊆ Z(r s)`, on supports. -/
theorem support_zeroScheme_le_smul {Y : Scheme.{u}} (L : Y.Modules)
    [Stacks.Ample.IsInvertibleModule Y L] (r : Γ(Y, ⊤)) (s : Γ(L, ⊤)) :
    (Stacks.RegularSectionSequence.zeroScheme Y L s).support ≤
      (Stacks.RegularSectionSequence.zeroScheme Y L (r • s)).support := by
  have hL : Stacks.SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property L :=
    inferInstanceAs (Stacks.SheafOfModules.IsInvertible Y.presheaf _ L)
  have hLag : SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.2 L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).1 hL
  apply Scheme.IdealSheafData.support_antitone
  rw [Scheme.IdealSheafData.le_def]
  intro U
  change (AlgebraicGeometry.zeroScheme Y L (r • s)).ideal U ≤
    (AlgebraicGeometry.zeroScheme Y L s).ideal U
  rw [AlgebraicGeometry.zeroScheme_ideal, AlgebraicGeometry.zeroScheme_ideal, Ideal.span_le]
  rintro a ⟨φ, rfl⟩
  rw [Scheme.Modules.map_smul, map_smul, smul_eq_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨φ, rfl⟩)

section Invariant

open Stacks.AlgebraicGeometry.ReflexiveModules KLVanish DegDiv ExceptionalCurveContraction

variable (X : Over (Spec (.of ℂ))) (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
  {n : ℕ} (b : Fin n → Γ(L, ⊤))

theorem support_of_model (Y₀ : Scheme.{0}) (π : X.left ⟶ Y₀) (W₀ L₀ : Y₀.Modules)
    (aW : OX X.left ≅ (Scheme.Modules.pullback π).obj W₀)
    (aL : L ≅ (Scheme.Modules.pullback π).obj L₀) (ψ : Fin n → (W₀ ⟶ L₀))
    (hyp : ∀ i, secHom L (b i) ≫ aL.hom =
      aW.hom ≫ (Scheme.Modules.pullback π).map (ψ i))
    (θ : X.left ⟶ X.left) (σ : ℂ →+* ℂ) (hθπ : θ ≫ π = π)
    (hθ : θ ≫ X.hom = X.hom ≫ specRing σ) (c : Fin n → ℂ) (x : X.left)
    (hx : x ∈ (Stacks.RegularSectionSequence.zeroScheme X.left L
        (GenericAlg.comb b fun i => σ (c i))).support) :
    θ x ∈ (Stacks.RegularSectionSequence.zeroScheme X.left L (GenericAlg.comb b c)).support := by
  let O : X.left.Modules := OX X.left
  let bh : Fin n → (O ⟶ L) := fun i => secHom L (b i)
  let ν : Scheme.Modules.pullback π ⋙ Scheme.Modules.pullback θ ≅ Scheme.Modules.pullback π :=
    Scheme.Modules.pullbackComp θ π ≪≫ Scheme.Modules.pullbackCongr hθπ
  let EL : (Scheme.Modules.pullback θ).obj L ≅ L :=
    (Scheme.Modules.pullback θ).mapIso aL ≪≫ ν.app L₀ ≪≫ aL.symm
  let EO : (Scheme.Modules.pullback θ).obj O ≅ O :=
    (Scheme.Modules.pullback θ).mapIso aW ≪≫ ν.app W₀ ≪≫ aW.symm
  have hE : ∀ i, (Scheme.Modules.pullback θ).map (bh i) ≫ EL.hom = EO.hom ≫ bh i := by
    intro i
    have h1 : aW.inv ≫ bh i = (Scheme.Modules.pullback π).map (ψ i) ≫ aL.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← hyp i, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    have h2 : (Scheme.Modules.pullback θ).map ((Scheme.Modules.pullback π).map (ψ i)) ≫
        ν.hom.app L₀ = ν.hom.app W₀ ≫ (Scheme.Modules.pullback π).map (ψ i) :=
      ν.hom.naturality (ψ i)
    simp only [EL, EO, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom,
      Category.assoc]
    rw [← Functor.map_comp_assoc, hyp i, Functor.map_comp_assoc, h1, reassoc_of% h2]
  have hM : Stacks.Ample.IsInvertibleModule X.left ((Scheme.Modules.pullback θ).obj L) :=
    isInvertible_pullbackObj _ L
  have hL : Stacks.SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L :=
    inferInstanceAs (Stacks.SheafOfModules.IsInvertible X.left.presheaf _ L)
  -- sections
  let one : X.left.ringCatSheaf.obj.obj (op ⊤) := 1
  let oneO : Γ(O, ⊤) := one
  let r : X.left.ringCatSheaf.obj.obj (op ⊤) :=
    Scheme.Modules.Hom.app EO.hom ⊤ (pullbackGlobalSections θ O oneO)
  let rX : Γ(X.left, ⊤) := r
  have hb1 : ∀ i, Scheme.Modules.Hom.app (bh i) ⊤ oneO = b i := fun i => by
    have h := congrArg (fun t => t.eval (op ⊤)) (L.unitHomEquiv.apply_symm_apply
      (Stacks.SheafOfModules.sectionsOfTop L (b i)))
    exact h.trans (Stacks.SheafOfModules.sectionsOfTop_eval_top L (b i))
  have hkey : ∀ i, Scheme.Modules.Hom.app EL.hom ⊤ (pullbackGlobalSections θ L (b i)) =
      rX • b i := by
    intro i
    have h3 := congrArg (fun ψ => Scheme.Modules.Hom.app ψ ⊤ (pullbackGlobalSections θ O oneO))
      (hE i)
    simp only [Scheme.Modules.Hom.comp_app] at h3
    have h4 : r • one = r := by rw [smul_eq_mul, mul_one]
    have h5 : Scheme.Modules.Hom.app (bh i) ⊤ r = rX • b i := by
      rw [← hb1 i]
      exact (congrArg (Scheme.Modules.Hom.app (bh i) ⊤) h4.symm).trans
        (Scheme.Modules.Hom.app_smul (bh i) rX oneO)
    rw [← h5]
    refine Eq.trans ?_ h3
    exact congrArg (Scheme.Modules.Hom.app EL.hom ⊤)
      ((congrArg (pullbackGlobalSections θ L) (hb1 i).symm).trans
        (pgs_naturality θ (bh i) oneO).symm)
  have hcomb : Scheme.Modules.Hom.app EL.hom ⊤
      (pullbackGlobalSections θ L (GenericAlg.comb b c)) =
      rX • GenericAlg.comb b fun i => σ (c i) := by
    simp only [GenericAlg.comb, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_smul,
      Scheme.Modules.Hom.app_smul, hkey, appTop_scalars X θ σ hθ, smul_comm]
  have hLag : SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.2 L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).1 hL
  have hMag : SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.2
      ((Scheme.Modules.pullback θ).obj L) :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).1 hM
  have hZ : (Stacks.RegularSectionSequence.zeroScheme X.left L (GenericAlg.comb b c)).comap θ =
      Stacks.RegularSectionSequence.zeroScheme X.left L
        (rX • GenericAlg.comb b fun i => σ (c i)) := by
    rw [← hcomb]
    exact (Stacks.Divisors.zeroScheme_pullback θ L (GenericAlg.comb b c)).symm.trans
      (Stacks.Divisors.zeroScheme_congr_iso EL _).symm
  have h6 := support_zeroScheme_le_smul L rX (GenericAlg.comb b fun i => σ (c i)) hx
  rw [← hZ, Scheme.IdealSheafData.support_comap] at h6
  exact h6

end Invariant

open Model in
theorem exists_galoisData_ge (X : Over (Spec (.of ℂ))) [GrpObj X] [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] {n : ℕ}
    (b : Fin n → Γ(L, ⊤)) (k : Subfield ℂ) [Countable k] :
    ∃ G : GaloisData X L b, Countable G.k₁ ∧ IsAlgClosed G.k₁ ∧ k ≤ G.k₁ := by
  classical
  let F := diagram X
  let Pr : ObjectProperty (WalkingParallelFamily (Fin 3)) := fun _ => False
  let g₁ : Spec (.of ℂ) ⟶ Spec (.of k) :=
    Spec.map (CommRingCat.ofHom k.subtype)
  let G : Pr.FullSubcategory ⥤ Over (Spec (.of k)) :=
    (Functor.const _).obj (Over.mk (𝟙 _))
  let ρ₁ : Pr.ι ⋙ F ⋙ Over.map g₁ ⟶ G :=
    { app := fun j => (show False from j.property).elim
      naturality := fun j => (show False from j.property).elim }
  have hρ₁ : ∀ j, IsPullback (ρ₁.app j).left (F.obj j.obj).hom (G.obj j).hom g₁ :=
    fun j => (show False from j.property).elim
  let σ : Bool → WalkingParallelFamily (Fin 3) := fun _ => .one
  let O : X.left.Modules := OX X.left
  let M : ∀ s, (F.obj (σ s)).left.Modules := fun s => bif s then L else O
  have hLq : L.IsQuasicoherent := inferInstance
  have hLf : L.IsFiniteType := Stacks.AmpleEventualGeneration.isFiniteType_of_isInvertibleModule L
  have : ∀ s, (M s).IsQuasicoherent := fun s => by
    cases s
    · exact Stacks.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit _
    · exact hLq
  have : ∀ s, (M s).IsFiniteType := fun s => by
    cases s
    · change (SheafOfModules.unit X.left.ringCatSheaf).IsFiniteType
      infer_instance
    · exact hLf
  let Q : Bool → Prop := fun _ => False
  have hQ : ∀ s, Q s → Pr (σ s) := fun s hs => hs
  obtain ⟨M₁, -⟩ : ∃ _ : ∀ s (hs : Q s), (G.obj ⟨σ s, hQ s hs⟩).left.Modules, True :=
    ⟨fun s hs => hs.elim, trivial⟩
  have : ∀ s (hs : Q s), (M₁ s hs).IsQuasicoherent := fun s hs => hs.elim
  have : ∀ s (hs : Q s), (M₁ s hs).IsFiniteType := fun s hs => hs.elim
  let bh : Fin n → (O ⟶ L) := fun i => secHom L (b i)
  let φ : ∀ i : Fin n, (Scheme.Modules.pullback (𝟙 X.left)).obj O ⟶ L := fun i =>
    (Scheme.Modules.pullbackId X.left).hom.app O ≫ bh i
  obtain ⟨k₀, hc, ha, hk, F₀, π, M₀, α, φ₀, -, -, -, hft, hpb, -, h4, -⟩ :=
    MMP.FieldOfDefinition.exists_countable_isAlgClosed_model F σ M (H := Fin n)
      (fun _ => true) (fun _ => false) (fun _ => 𝟙 _) φ k Pr G ρ₁ hρ₁ Q hQ M₁
      (fun s hs => hs.elim)
  let p : X.left ⟶ (F₀.obj .one).left := (π.app .one).left
  have hpb1 : IsPullback p X.hom (F₀.obj .one).hom
      (Spec.map (CommRingCat.ofHom k₀.subtype)) := hpb .one
  have hpb0 : IsPullback (π.app .zero).left (X ⊗ X).hom (F₀.obj .zero).hom
      (Spec.map (CommRingCat.ofHom k₀.subtype)) := hpb .zero
  have hnat : ∀ i : Fin 3, (arrows X i).left ≫ p =
      (π.app .zero).left ≫ (F₀.map (WalkingParallelFamily.Hom.line i)).left := fun i =>
    congrArg CommaMorphism.left (π.naturality (WalkingParallelFamily.Hom.line i))
  have hΘ₂ : ∀ (i : Fin 3) (τ : ℂ ≃ₐ[k₀] ℂ),
      Twist.twist hpb0 τ ≫ (arrows X i).left = (arrows X i).left ≫ Twist.twist hpb1 τ :=
    fun i τ => Twist.twist_natural hpb0 hpb1 _ _ (hnat i) (Over.w (arrows X i)) τ
  -- the sheaves
  let q : (F₀.obj .one).left ⟶ (F₀.obj .one).left := (F₀.map (𝟙 .one)).left
  have hcg : 𝟙 X.left ≫ p = p ≫ q :=
    congrArg CommaMorphism.left (π.naturality (𝟙 WalkingParallelFamily.one))
  let αL : L ≅ (Scheme.Modules.pullback p).obj (M₀ true) := α true
  let αO : O ≅ (Scheme.Modules.pullback p).obj (M₀ false) := α false
  let W₀ : (F₀.obj .one).left.Modules := (Scheme.Modules.pullback q).obj (M₀ false)
  let cW : (Scheme.Modules.pullback (𝟙 X.left)).obj O ⟶ (Scheme.Modules.pullback p).obj W₀ :=
    (Scheme.Modules.pullback (𝟙 X.left)).map αO.hom ≫
      (Scheme.Modules.pullbackComp (𝟙 X.left) p).hom.app (M₀ false) ≫
      (Scheme.Modules.pullbackCongr hcg).hom.app (M₀ false) ≫
      (Scheme.Modules.pullbackComp p q).inv.app (M₀ false)
  have hcW : IsIso cW := by dsimp only [cW]; infer_instance
  let aW : O ≅ (Scheme.Modules.pullback p).obj W₀ :=
    ((Scheme.Modules.pullbackId X.left).app O).symm ≪≫ asIso cW
  have h4' : ∀ i : Fin n, φ i ≫ αL.hom = cW ≫ (Scheme.Modules.pullback p).map (φ₀ i) :=
    fun i =>
    (h4 i).trans (by simp only [cW, Category.assoc]; rfl)
  have hyp : ∀ i : Fin n, bh i ≫ αL.hom = aW.hom ≫ (Scheme.Modules.pullback p).map (φ₀ i) := by
    intro i
    have h := h4' i
    change ((Scheme.Modules.pullbackId X.left).hom.app O ≫ bh i) ≫ αL.hom = _ at h
    change _ = ((Scheme.Modules.pullbackId X.left).inv.app O ≫ cW) ≫ _
    rw [Category.assoc, ← h, Category.assoc, Iso.inv_hom_id_app_assoc]
  refine ⟨{ k₁ := k₀
            Θ := Twist.twist hpb1
            Θ_hom := Twist.twist_snd hpb1
            Θ_one := Twist.twist_one hpb1
            Θ_mul := Twist.twist_mul hpb1
            Θ₂ := Twist.twist hpb0
            Θ₂_fst := hΘ₂ 0
            Θ₂_snd := hΘ₂ 1
            Θ₂_mul := hΘ₂ 2
            iso := fun τ => ⟨(Scheme.Modules.pullback (Twist.twist hpb1 τ)).mapIso αL ≪≫
              (Scheme.Modules.pullbackComp (Twist.twist hpb1 τ) p).app (M₀ true) ≪≫
              (Scheme.Modules.pullbackCongr (Twist.twist_fst hpb1 τ)).app (M₀ true) ≪≫
              αL.symm⟩
            map_support := fun τ => support_of_model X L b _ p W₀ (M₀ true) aW αL φ₀ hyp
              (Twist.twist hpb1 τ)
              (τ : ℂ →+* ℂ) (Twist.twist_fst hpb1 τ) (Twist.twist_snd hpb1 τ) }, hc, ha, hk⟩

/-- **Galois data exist over a countable algebraically closed field.** -/
theorem exists_galoisData (X : Over (Spec (.of ℂ))) [GrpObj X] [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] {n : ℕ}
    (b : Fin n → Γ(L, ⊤)) : ∃ G : GaloisData X L b, Countable G.k₁ ∧ IsAlgClosed G.k₁ := by
  have hk₁ : Countable (⊥ : Subfield ℂ) := by
    rw [← Subfield.closure_empty, ← Cardinal.mk_le_aleph0_iff]
    exact (Subfield.cardinalMk_closure_le_max _).trans (max_le (by simp) le_rfl)
  obtain ⟨G, h1, h2, -⟩ := exists_galoisData_ge X L b ⊥
  exact ⟨G, h1, h2⟩

end AbelianPetri.Spectral
