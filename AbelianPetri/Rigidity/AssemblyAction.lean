/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Rigidity.AssemblyRigidity

/-!
# The group of a datum acts through the surface

## What is proved

* `exists_stalk_of_comm`: for an integral closed `Z₀ ⊂ X × 𝔸¹`, an isomorphism `u` of `Z₀` and a
  dominant `f : X ⟶ X` with `u ≫ (Z₀ → X) = (Z₀ → X) ≫ f`, the restriction of functions
  `𝒪_{X,γ} → ℂ(Z₀)` intertwines the actions of `f` and `u` on function fields
  (`germ_app_congr`: germs of pullbacks along equal morphisms).
* `actsThroughX`: hypothesis (A) `ActsThroughX X L` of `AssemblyRigidity.lean`. An element of
  `actGroup` is the restriction of an element `famAut τ` of `pmGroup`, `τ = t_k` or `t_k ι`, and
  `famMap τ ≫ famX = famX ≫ τ`.

## What is not proved

Nothing is left of (A).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory TopologicalSpace

namespace AbelianPetri.Rigidity

open PencilFamily DegreeGMinusOne IncidenceScheme IncidenceAction IncidenceRational

section Comm

variable {X : Over (Spec (.of ℂ))} [IsIntegral X.left] (Z₀ : Closeds (fam X))
  [IsIntegral (redSub Z₀)]

/-- The pullback of a section along a morphism, as a rational function: it depends on the
morphism only. -/
theorem germ_app_congr {W Y : Scheme.{0}} [IsIntegral W] {q q' : W ⟶ Y} (h : q = q')
    (V : Y.Opens) (t : Γ(Y, V)) (hq : genericPoint W ∈ q ⁻¹ᵁ V)
    (hq' : genericPoint W ∈ q' ⁻¹ᵁ V) :
    (W.presheaf.germ (q ⁻¹ᵁ V) (genericPoint W) hq).hom ((q.app V).hom t) =
      (W.presheaf.germ (q' ⁻¹ᵁ V) (genericPoint W) hq').hom ((q'.app V).hom t) := by
  subst h
  rfl

/-- **Restriction to `Z₀` intertwines an automorphism of `Z₀` and the automorphism of `X` it
comes from.** If `u : Z₀ ⟶ Z₀` is an isomorphism and `f : X ⟶ X` a dominant morphism with
`u ≫ (Z₀ → X) = (Z₀ → X) ≫ f`, then `f` fixes the image `γ` of the generic point of `Z₀`, maps
`𝒪_{X,γ}` to itself, and `𝒪_{X,γ} → ℂ(Z₀)` intertwines `f` and `u`. -/
theorem exists_stalk_of_comm (u : redSub Z₀ ⟶ redSub Z₀) [IsIso u] (f : X.left ⟶ X.left)
    [IsDominant f] (hcomm : u ≫ toX X Z₀ = toX X Z₀ ≫ f)
    (s : X.left.presheaf.stalk (genPt X Z₀)) :
    ∃ s' : X.left.presheaf.stalk (genPt X Z₀),
      algebraMap _ X.left.functionField s' =
        dominantFunctionFieldMap f (algebraMap _ X.left.functionField s) ∧
      stalkToFF X Z₀ s' = dominantFunctionFieldMap u (stalkToFF X Z₀ s) := by
  have hu : u (genericPoint (redSub Z₀)) = genericPoint (redSub Z₀) :=
    genericPoint_eq_of_isOpenImmersion u
  have hfγ : f (genPt X Z₀) = genPt X Z₀ := by
    change (toX X Z₀ ≫ f) (genericPoint (redSub Z₀)) = _
    rw [← hcomm, Scheme.Hom.comp_apply, hu]
  obtain ⟨V, hV, t, rfl⟩ := X.left.presheaf.exists_germ_eq s
  have hV' : f (genPt X Z₀) ∈ V := hfγ.symm ▸ hV
  have : Nonempty V := ⟨⟨_, hV⟩⟩
  have : Nonempty (f ⁻¹ᵁ V) := ⟨⟨genPt X Z₀, hV'⟩⟩
  refine ⟨(X.left.presheaf.germ (f ⁻¹ᵁ V) (genPt X Z₀) hV').hom ((f.app V).hom t), ?_, ?_⟩
  · have h1 := dominantFunctionFieldMap_germToFunctionField_of_mem f (genPt X Z₀) V hV'
      (f ⁻¹ᵁ V) hV' le_rfl t
    rw [X.left.algebraMap_germ_eq_germToFunctionField hV t, h1, Scheme.Hom.appLE_eq_app]
    exact X.left.algebraMap_germ_eq_germToFunctionField (U := f ⁻¹ᵁ V) hV' _
  · have h2 : stalkToFF X Z₀ ((X.left.presheaf.germ V (genPt X Z₀) hV).hom t) =
        ((redSub Z₀).presheaf.germ (toX X Z₀ ⁻¹ᵁ V) (genericPoint (redSub Z₀)) hV).hom
          (((toX X Z₀).app V).hom t) :=
      Scheme.Hom.germ_stalkMap_apply (toX X Z₀) V (genericPoint (redSub Z₀)) hV t
    have h3 : stalkToFF X Z₀ ((X.left.presheaf.germ (f ⁻¹ᵁ V) (genPt X Z₀) hV').hom
        ((f.app V).hom t)) =
        ((redSub Z₀).presheaf.germ (toX X Z₀ ⁻¹ᵁ (f ⁻¹ᵁ V)) (genericPoint (redSub Z₀)) hV').hom
          (((toX X Z₀).app (f ⁻¹ᵁ V)).hom ((f.app V).hom t)) :=
      Scheme.Hom.germ_stalkMap_apply (toX X Z₀) (f ⁻¹ᵁ V) (genericPoint (redSub Z₀)) hV' _
    have : Nonempty (toX X Z₀ ⁻¹ᵁ V) := ⟨⟨_, hV⟩⟩
    have hVu : u (genericPoint (redSub Z₀)) ∈ toX X Z₀ ⁻¹ᵁ V := hu.symm ▸ hV
    have : Nonempty (u ⁻¹ᵁ (toX X Z₀ ⁻¹ᵁ V)) := ⟨⟨_, hVu⟩⟩
    have h4 := dominantFunctionFieldMap_germToFunctionField_of_mem u
      (genericPoint (redSub Z₀)) (toX X Z₀ ⁻¹ᵁ V) hVu (u ⁻¹ᵁ (toX X Z₀ ⁻¹ᵁ V)) hVu le_rfl
      (((toX X Z₀).app V).hom t)
    have h5 : ((redSub Z₀).presheaf.germ ((toX X Z₀ ≫ f) ⁻¹ᵁ V) (genericPoint (redSub Z₀))
        hV').hom (((toX X Z₀ ≫ f).app V).hom t) =
        ((redSub Z₀).presheaf.germ ((u ≫ toX X Z₀) ⁻¹ᵁ V) (genericPoint (redSub Z₀)) hVu).hom
          (((u ≫ toX X Z₀).app V).hom t) := germ_app_congr hcomm.symm V t hV' hVu
    rw [Scheme.Hom.appLE_eq_app] at h4
    rw [h3, h2]
    exact h5.trans h4.symm

end Comm

section Acts

variable (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- **(A) holds**: the group of a datum acts through `K(L) ⋊ {±1}` on `X`. -/
theorem actsThroughX : ActsThroughX X L := by
  intro Z₀ _ h
  obtain ⟨h, g, rfl⟩ := h
  obtain ⟨τ, hτmem, hτ⟩ : ∃ τ : Aut X,
      (∃ k ∈ klSubgroup X L, τ = transAut X k ∨ τ = transAut X k * invAut X) ∧
      (((g⁻¹ : stab (pmGroup X (klSubgroup X L)).subtype Z₀) :
        pmGroup X (klSubgroup X L)) : Aut (fam X)) = famAut X τ := by
    obtain ⟨k, hk | hk⟩ := ((g⁻¹ : stab (pmGroup X (klSubgroup X L)).subtype Z₀) :
      pmGroup X (klSubgroup X L)).2
    · exact ⟨transAut X k, ⟨k, k.2, Or.inl rfl⟩, hk⟩
    · have ht : transFam X (klSubgroup X L) k = famAut X (transAut X k) := rfl
      refine ⟨transAut X k * invAut X, ⟨k, k.2, Or.inr rfl⟩, hk.trans ?_⟩
      rw [ht, map_mul]
  have e1 := resAut_ι (pmGroup X (klSubgroup X L)).subtype Z₀ g⁻¹
  have e2 : (resAut (pmGroup X (klSubgroup X L)).subtype Z₀ g⁻¹).asIso.hom =
      (resAut (pmGroup X (klSubgroup X L)).subtype Z₀ g).asIso.inv := by
    rw [map_inv]
    rfl
  have e3 : ((pmGroup X (klSubgroup X L)).subtype
      (g⁻¹ : stab (pmGroup X (klSubgroup X L)).subtype Z₀)).asIso.hom =
      famMap X τ.asIso.hom := by
    change ((((g⁻¹ : stab (pmGroup X (klSubgroup X L)).subtype Z₀) :
      pmGroup X (klSubgroup X L)) : Aut (fam X))).asIso.hom = _
    rw [hτ]
    rfl
  have hcomm : (resAut (pmGroup X (klSubgroup X L)).subtype Z₀ g).asIso.inv ≫ toX X Z₀ =
      toX X Z₀ ≫ τ.asIso.hom.left := by
    rw [← e2, ← Category.assoc, e1, e3, Category.assoc, famMap_famX, Category.assoc]
  have hmem : τ.asIso.hom.left ∈ pmMaps X L := by
    obtain ⟨k, hk, rfl | rfl⟩ := hτmem
    · exact ⟨k, hk, Or.inl rfl⟩
    · exact ⟨k, hk, Or.inr rfl⟩
  exact ⟨τ.asIso.hom.left, hmem, inferInstance, fun s ↦
    exists_stalk_of_comm Z₀ _ τ.asIso.hom.left hcomm s⟩

end Acts

end AbelianPetri.Rigidity
