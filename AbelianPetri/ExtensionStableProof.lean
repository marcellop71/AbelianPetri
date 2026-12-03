/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.MinimalExtension

/-!
# `ExtensionStable` is proved

`extSplitOff`: every extension `0 → 𝒪^m → F → E → 0` is `F ≅ 𝒪^k ⊞ F''` with `F''` a minimal
extension of `E` by `𝒪^{m-k}`, and `k < m` when it does not split (maps only: a nonzero
endomorphism of `𝒪_X` is an isomorphism since `Γ(X, 𝒪_X) = ℂ`; split one `𝒪` off at a time).
With `minimalExtensionStable` and `lmStability_of`, `ExtensionStable` follows
(`extensionStable_of`, `extensionStable`): the claim Proposizione 3.15 takes from 2.3, whose
proof there needs distinct summands, holds for summands all `𝒪_X`. `SurfaceBackground46`,
`mainTheorem_of_46`: the theorem from 6 named statements.
-/


/-!
# `ExtSplitOff` and `extensionStable_of`, proved (agent `extsplit`)

* `ExtSplit.splitStep` (any abelian category): if `f : P → F` with `P ≅ A ⊞ B` has `r : F → B`
  restricting to the second projection, then `F ≅ B ⊞ ker r`, `0 → A → ker r → E → 0` is short
  exact, and a splitting of the smaller sequence gives one of the original.
* `ExtSplit.isIso_of_ne_zero`: `End(𝒪_X) = Γ(X, 𝒪_X) = ℂ` is a field (`X` proper integral over ℂ).
* `ExtSplit.exists_coord`: a nonzero `𝒪^m → 𝒪` is invertible on a summand `𝒪` of `𝒪^m ≅ 𝒪^{m-1} ⊞ 𝒪`.
* `TriagePlan.extSplitOff : ExtSplitOff X`, by strong induction on `m`.
* `TriagePlan.extensionStable_of` (with the extra hypothesis `hamp`, needed for
  `c₁(E_{C,A})·H = 2χ(L)`): `ExtensionStable` from `LMStability`, `ExtSplitOff`,
  `MinimalExtensionStable` (the latter is a hypothesis: agent `extmin`).
-/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace AbelianPetri
namespace ExtSplit
section Abstract
variable {C : Type*} [Category C]

/-- Change of a biproduct decomposition so that the second projection is a given retraction. -/
theorem exists_iso_snd [Preadditive C] [HasBinaryBiproducts C] {P A B : C} (σ : P ≅ A ⊞ B)
    (q : P ⟶ B) (hq : biprod.inr ≫ σ.inv ≫ q = 𝟙 B) :
    ∃ θ : P ≅ A ⊞ B, θ.hom ≫ biprod.snd = q := by
  let c : A ⟶ B := biprod.inl ≫ σ.inv ≫ q
  have hc : biprod.inl ≫ σ.inv ≫ q = c := rfl
  have hQ : σ.inv ≫ q = biprod.fst ≫ c + biprod.snd := by
    apply biprod.hom_ext' <;> simp [hc, hq]
  let τ : A ⊞ B ≅ A ⊞ B :=
    { hom := biprod.lift biprod.fst (σ.inv ≫ q)
      inv := biprod.lift biprod.fst (biprod.snd - biprod.fst ≫ c)
      hom_inv_id := by
        ext <;> simp [hQ, Preadditive.comp_sub, Preadditive.sub_comp]
      inv_hom_id := by
        ext <;> simp [hQ, Preadditive.comp_sub, Preadditive.sub_comp] }
  exact ⟨σ ≪≫ τ, by simp [τ]⟩

/-- **The splitting step**: if `f : P → F` (with `P ≅ A ⊞ B`) is followed by `r : F → B`
restricting to the second projection, then `F ≅ B ⊞ ker r` and `0 → A → ker r → E → 0`. -/
theorem splitStep [Abelian C] {P A B F E : C} (f : P ⟶ F) (g : F ⟶ E) (w : f ≫ g = 0)
    (hS : (ShortComplex.mk f g w).ShortExact) (θ : P ≅ A ⊞ B) (r : F ⟶ B)
    (hr : f ≫ r = θ.hom ≫ biprod.snd) :
    ∃ (F' : C) (f' : A ⟶ F') (g' : F' ⟶ E) (w' : f' ≫ g' = 0),
      (ShortComplex.mk f' g' w').ShortExact ∧ Nonempty (F ≅ B ⊞ F') ∧
      (IsEmpty (ShortComplex.mk f g w).Splitting →
        IsEmpty (ShortComplex.mk f' g' w').Splitting) := by
  have hfm : Mono f := hS.mono_f
  have hge : Epi g := hS.epi_g
  let u : B ⟶ F := biprod.inr ≫ θ.inv ≫ f
  have hu : u ≫ r = 𝟙 B := by simp [u, hr]
  have hf0 : (biprod.inl ≫ θ.inv ≫ f) ≫ r = 0 := by simp [hr]
  let f' : A ⟶ kernel r := kernel.lift r (biprod.inl ≫ θ.inv ≫ f) hf0
  have hf' : f' ≫ kernel.ι r = biprod.inl ≫ θ.inv ≫ f := kernel.lift_ι _ _ _
  let g' : kernel r ⟶ E := kernel.ι r ≫ g
  have w' : f' ≫ g' = 0 := by
    simp only [g']; rw [reassoc_of% hf', w, comp_zero, comp_zero]
  let e : F ⟶ kernel r := kernel.lift r (𝟙 F - r ≫ u) (by
    rw [Preadditive.sub_comp, Category.assoc, hu]; simp)
  have he : e ≫ kernel.ι r = 𝟙 F - r ≫ u := kernel.lift_ι _ _ _
  have hug : u ≫ g = 0 := by simp [u, w]
  have hg : e ≫ g' = g := by
    simp only [g']; rw [reassoc_of% he, Preadditive.sub_comp, Category.assoc, hug]; simp
  have hmono : Mono f' := by
    have : Mono (f' ≫ kernel.ι r) := by rw [hf']; infer_instance
    exact mono_of_mono _ (kernel.ι r)
  have hepi : Epi g' := epi_of_epi_fac hg
  have hex : (ShortComplex.mk f' g' w').Exact := by
    apply ShortComplex.exact_of_f_is_kernel
    refine KernelFork.IsLimit.ofι' (f := g') f' w' (fun {T} k hk => ?_)
    have hk' : (k ≫ kernel.ι r) ≫ g = 0 := by rw [Category.assoc]; exact hk
    let y : T ⟶ P := hS.exact.lift (S := ShortComplex.mk f g w) (k ≫ kernel.ι r) hk'
    have hy : y ≫ f = k ≫ kernel.ι r := hS.exact.lift_f _ _
    have h1 : y ≫ θ.hom ≫ biprod.snd = 0 := by
      rw [← hr, ← Category.assoc, hy, Category.assoc, kernel.condition, comp_zero]
    refine ⟨y ≫ θ.hom ≫ biprod.fst, ?_⟩
    apply (cancel_mono (kernel.ι r)).1
    rw [Category.assoc, hf', ← hy]
    have : y ≫ f = y ≫ θ.hom ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫
        θ.inv ≫ f := by rw [biprod.total]; simp
    rw [this, Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add]
    simp only [Category.assoc] at h1 ⊢
    rw [reassoc_of% h1, zero_comp, add_zero]
  refine ⟨kernel r, f', g', w', ShortComplex.ShortExact.mk' hex hmono hepi, ⟨?_⟩, ?_⟩
  · refine
      { hom := biprod.lift r e
        inv := biprod.desc u (kernel.ι r)
        hom_inv_id := by rw [biprod.lift_desc, he]; abel
        inv_hom_id := ?_ }
    apply biprod.hom_ext'
    · apply biprod.hom_ext
      · simp [hu]
      · simp only [biprod.inl_desc_assoc, biprod.lift_snd, Category.assoc, biprod.inl_snd]
        apply (cancel_mono (kernel.ι r)).1
        rw [Category.assoc, he]; simp [Preadditive.comp_sub, reassoc_of% hu]
    · apply biprod.hom_ext
      · simp
      · simp only [biprod.inr_desc_assoc, biprod.lift_snd, Category.assoc, biprod.inr_snd]
        apply (cancel_mono (kernel.ι r)).1
        rw [Category.assoc, he]; simp [Preadditive.comp_sub]
  · intro hne
    refine ⟨fun s' => hne.false ?_⟩
    exact ShortComplex.Splitting.ofExactOfSection _ hS.exact (s'.s ≫ kernel.ι r)
      (by simpa [g'] using s'.s_g) hfm

end Abstract
/-- Two morphisms out of `𝒪_Y` agree once they agree on `1` over `⊤`. -/
theorem unit_hom_ext {Y : Scheme.{0}} {M : Y.Modules} (φ ψ : structureModule Y ⟶ M)
    (h : (φ.val.app (op ⊤)).hom (1 : Y.ringCatSheaf.obj.obj (op ⊤)) =
      (ψ.val.app (op ⊤)).hom (1 : Y.ringCatSheaf.obj.obj (op ⊤))) : φ = ψ := by
  apply (SheafOfModules.unitHomEquiv _).injective
  apply Subtype.ext
  funext U
  have g : op (⊤ : Y.Opens) ⟶ U := (homOfLE (le_top : U.unop ≤ ⊤)).op
  rw [← ((SheafOfModules.unitHomEquiv _) φ).2 g, ← ((SheafOfModules.unitHomEquiv _) ψ).2 g]
  congr 1

variable (X : Over (Spec (.of ℂ))) [IsProper X.hom] [IsIntegral X.left]

theorem isField_top : IsField Γ(X.left, ⊤) := by
  have hiso : IsIso ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ X.hom.appTop) :=
    isIso_globalSections_of_isAlgClosed ℂ X.hom
  have hbij := ConcreteCategory.bijective_of_isIso ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ X.hom.appTop)
  let e := RingEquiv.ofBijective ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ X.hom.appTop).hom hbij
  exact MulEquiv.isField (Field.toIsField ℂ) e.symm.toMulEquiv

theorem not_isZero_structureModule : ¬ IsZero (structureModule X.left) := by
  intro hZ
  have h := congrArg (fun φ : structureModule X.left ⟶ structureModule X.left =>
    (φ.val.app (op ⊤)).hom (1 : X.left.ringCatSheaf.obj.obj (op ⊤))) (hZ.eq_of_src (𝟙 _) 0)
  have h1 : (1 : Γ(X.left, ⊤)) = 0 := h
  exact (isField_top X).nontrivial.exists_pair_ne.elim fun a ha => by
    obtain ⟨b, hb⟩ := ha
    exact hb (by rw [← one_mul a, ← one_mul b, h1, zero_mul, zero_mul])

/-- **`End(𝒪_X) = Γ(X, 𝒪_X)` is a field**: a nonzero endomorphism of `𝒪_X` is an isomorphism. -/
theorem isIso_of_ne_zero (φ : structureModule X.left ⟶ structureModule X.left) (hφ : φ ≠ 0) :
    IsIso φ := by
  let α : Γ(X.left, ⊤) := (φ.val.app (op ⊤)).hom (1 : X.left.ringCatSheaf.obj.obj (op ⊤))
  have hα : α ≠ 0 := fun h => hφ (unit_hom_ext φ 0 h)
  obtain ⟨β, hβ⟩ := (isField_top X).mul_inv_cancel hα
  let ψ : structureModule X.left ⟶ structureModule X.left :=
    (structureModule X.left).unitHomEquiv.symm (sectionOfGlobalValue _ β)
  have hψ : (ψ.val.app (op ⊤)).hom (1 : X.left.ringCatSheaf.obj.obj (op ⊤)) = β := by
    have e2 := congrArg (fun σ : (structureModule X.left).sections => σ.val (op ⊤))
      ((structureModule X.left).unitHomEquiv.apply_symm_apply (sectionOfGlobalValue _ β))
    exact e2.trans (sectionOfGlobalValue_eval_top (structureModule X.left) β)
  let one : X.left.ringCatSheaf.obj.obj (op ⊤) := 1
  have hc : ∀ a b : structureModule X.left ⟶ structureModule X.left,
      ((a ≫ b).val.app (op ⊤)).hom one = (b.val.app (op ⊤)).hom ((a.val.app (op ⊤)).hom one) :=
    fun _ _ => rfl
  have hid : (SheafOfModules.Hom.val (𝟙 (structureModule X.left)) |>.app (op ⊤)).hom one = one := rfl
  refine ⟨ψ, unit_hom_ext _ _ ?_, unit_hom_ext _ _ ?_⟩
  · rw [hc, hid]
    refine (unit_app_eq_smul ψ α).trans ?_
    erw [hψ]
    exact hβ
  · rw [hc, hid]
    erw [hψ]
    refine (unit_app_eq_smul φ β).trans ?_
    change β * α = 1
    rw [mul_comm]; exact hβ


/-- **A nonzero `q : 𝒪^m → 𝒪` has an invertible coordinate**: `m = m' + 1` and
`𝒪^m ≅ 𝒪^{m'} ⊞ 𝒪` with `q` invertible on the second summand. -/
theorem exists_coord : ∀ (m : ℕ) (q : trivialSheaf X.left m ⟶ structureModule X.left), q ≠ 0 →
    ∃ m', m = m' + 1 ∧ ∃ θ : trivialSheaf X.left m ≅ trivialSheaf X.left m' ⊞ structureModule X.left,
      IsIso (biprod.inr ≫ θ.inv ≫ q)
  | 0, q, hq => (hq ((isZero_trivialSheaf_zero _).eq_of_src _ _)).elim
  | k + 1, q, hq => by
    let e := trivialSheafSuccIso X.left k
    by_cases h1 : biprod.inl ≫ e.inv ≫ q = 0
    · have h2 : biprod.inr ≫ e.inv ≫ q ≠ 0 := by
        intro h2
        apply hq
        have h3 : e.inv ≫ q = 0 := biprod.hom_ext' _ _ (by simpa using h1) (by simpa using h2)
        simpa using (e.hom ≫= h3)
      obtain ⟨k', rfl, θ', hθ'⟩ := exists_coord k _ h2
      refine ⟨k' + 1, rfl, e ≪≫ biprod.mapIso (Iso.refl _) θ' ≪≫ (biprod.associator _ _ _).symm ≪≫
        biprod.mapIso (trivialSheafSuccIso X.left k').symm (Iso.refl _), ?_⟩
      convert hθ' using 1
      simp [biprod.associator, biprod.lift_eq, Preadditive.add_comp, Preadditive.comp_add]
    · refine ⟨k, rfl, e ≪≫ biprod.braiding _ _, ?_⟩
      have : IsIso (biprod.inl ≫ e.inv ≫ q) := isIso_of_ne_zero X _ h1
      convert this using 1
      simp [e, biprod.lift_eq, Preadditive.add_comp, Preadditive.comp_add]

omit [IsProper X.hom] [IsIntegral X.left] in
theorem epi_proj (j : ℕ) :
    Epi ((trivialSheafSuccIso X.left j).hom ≫ (biprod.fst : _ ⟶ structureModule X.left)) := by
  exact epi_of_epi_fac (f := biprod.inl ≫ (trivialSheafSuccIso X.left j).inv)
    (h := 𝟙 (structureModule X.left)) (by simp)


end ExtSplit

namespace ExtSplit

open ExtMin (IsMinimalExtension MinimalExtensionStable)

section Surface

variable (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X] [IsIntegral X.left]
  (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]

/-- Splitting off the trivial part of an extension by `𝒪^m`. -/
def ExtSplitOff : Prop :=
  ∀ (E F : X.left.Modules) (m : ℕ) (f : trivialSheaf X.left m ⟶ F) (g : F ⟶ E) (w : f ≫ g = 0),
    (ShortComplex.mk f g w).ShortExact →
    ∃ k ≤ m, ∃ (F'' : X.left.Modules) (f'' : trivialSheaf X.left (m - k) ⟶ F'') (g'' : F'' ⟶ E)
      (w'' : f'' ≫ g'' = 0), (ShortComplex.mk f'' g'' w'').ShortExact ∧
      IsMinimalExtension X f'' ∧ Nonempty (F ≅ trivialSheaf X.left k ⊞ F'') ∧
      (IsEmpty (ShortComplex.mk f g w).Splitting → k < m)

theorem extSplitOff_aux (E : X.left.Modules) : ∀ (m : ℕ) (F : X.left.Modules)
    (f : trivialSheaf X.left m ⟶ F) (g : F ⟶ E) (w : f ≫ g = 0),
    (ShortComplex.mk f g w).ShortExact →
    ∃ k ≤ m, ∃ (F'' : X.left.Modules) (f'' : trivialSheaf X.left (m - k) ⟶ F'') (g'' : F'' ⟶ E)
      (w'' : f'' ≫ g'' = 0), (ShortComplex.mk f'' g'' w'').ShortExact ∧
      IsMinimalExtension X f'' ∧ Nonempty (F ≅ trivialSheaf X.left k ⊞ F'') ∧
      (IsEmpty (ShortComplex.mk f g w).Splitting → k < m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro F f g w hS
  by_cases hmin : IsMinimalExtension X f
  · refine ⟨0, Nat.zero_le _, F, f, g, w, hS, hmin,
      ⟨isoZeroBiprod (isZero_trivialSheaf_zero _)⟩, fun hne => ?_⟩
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      exfalso
      have hf0 : f = 0 := (isZero_trivialSheaf_zero _).eq_of_src _ _
      have hgm : Mono g := hS.exact.mono_g hf0
      have hge : Epi g := hS.epi_g
      have : IsIso g := isIso_of_mono_of_epi g
      exact hne.false (ShortComplex.Splitting.ofExactOfSection _ hS.exact (inv g)
        (IsIso.inv_hom_id g) hS.mono_f)
    · exact h0
  · simp only [IsMinimalExtension, not_forall, not_not] at hmin
    obtain ⟨j, hj, p, hp, r, hfr⟩ := hmin
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    let π₀ : trivialSheaf X.left (j' + 1) ⟶ structureModule X.left :=
      (trivialSheafSuccIso X.left j').hom ≫ biprod.fst
    have hπ : Epi π₀ := ExtSplit.epi_proj X j'
    let q := p ≫ π₀
    have hq : q ≠ 0 := by
      intro h
      have hqe : Epi q := @epi_comp _ _ _ _ _ p hp π₀ hπ
      exact ExtSplit.not_isZero_structureModule X ((IsZero.iff_id_eq_zero _).2
        ((cancel_epi q).1 (by rw [h, zero_comp, zero_comp])))
    obtain ⟨m', rfl, θ₀, hiso⟩ := ExtSplit.exists_coord X m q hq
    let u := biprod.inr ≫ θ₀.inv ≫ q
    have hq' : biprod.inr ≫ θ₀.inv ≫ (q ≫ inv u) = 𝟙 _ := by
      rw [← Category.assoc, ← Category.assoc]
      exact IsIso.hom_inv_id u
    obtain ⟨θ, hθ⟩ := ExtSplit.exists_iso_snd θ₀ (q ≫ inv u) hq'
    obtain ⟨F', f', g', w', hS', ⟨eF⟩, hsplit⟩ :=
      ExtSplit.splitStep f g w hS θ (r ≫ π₀ ≫ inv u) (by
        rw [hθ, reassoc_of% hfr]; simp only [q, Category.assoc])
    obtain ⟨k', hk', F'', f'', g'', w'', hS'', hmin'', ⟨eF'⟩, hlt⟩ :=
      ih m' (by omega) F' f' g' w' hS'
    refine ⟨k' + 1, by omega, ?_⟩
    rw [show m' + 1 - (k' + 1) = m' - k' by omega]
    exact ⟨F'', f'', g'', w'', hS'', hmin'',
      ⟨eF ≪≫ biprod.mapIso (Iso.refl _) eF' ≪≫ (biprod.associator _ _ _).symm ≪≫
        biprod.mapIso (trivialSheafSuccIso X.left k').symm (Iso.refl _)⟩,
      fun hne => by have := hlt (hsplit hne); omega⟩

/-- **`ExtSplitOff`, proved.** -/
theorem extSplitOff : ExtSplitOff X := fun E F m f g w hS => extSplitOff_aux X E m F f g w hS

variable {X L} in
/-- **`ExtensionStable` from `ExtSplitOff`, `MinimalExtensionStable` and `LMStability`.**
(`hamp` is needed for `c₁(E_{C,A})·H = H² = 2χ(L)`.) -/
theorem extensionStable_of (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (hLM : LMStability X L)
    (hS : ExtSplitOff X) (hM : MinimalExtensionStable X L) : ExtensionStable X L := by
  intro t _ _ _ _ D s hD hs _ m F f g w hSE hne
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  obtain ⟨k, hk, F'', f'', g'', w'', hS'', hmin, hiso, hlt⟩ := hS (lmE _ s) F m f g w hSE
  have hkm := hlt hne
  refine ⟨k, hkm, F'', hiso, ?_⟩
  have hO := chiStructureZero X hdim L hamp
  have hpos : 0 ≤ chi X L := by rw [chi_eq_h0 X hdim L hamp]; positivity
  have hn : chi X L = ((chi X L).toNat : ℕ) := (Int.toNat_of_nonneg hpos).symm
  obtain ⟨-, hdeg1, -⟩ := lmDual_invariants X hdim L hamp _ hn t D s hs.1
  have hfree := isFiniteLocallyFree_lmDual_of_isLMData hdim L t D s hs
  obtain ⟨-, hdeg2, -⟩ := lmE_invariants X hdim L hamp hO t s hfree
  have hdeg : degH X L (lmE _ s) = 2 * chi X L := by rw [hdeg2, hdeg1, ← hn]; ring
  exact hM (lmE _ s) (hLM t D s hD hs) hdeg (m - k) (by omega) F'' f'' g'' w'' hS'' hmin

end Surface

end ExtSplit

/-- **`ExtensionStable` on the abelian surface** with `Pic X = ℤ[L] + Pic⁰ X`. -/
theorem extensionStable (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]
    (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L)
    (n : ℕ) (hn : 2 ≤ n) (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) :
    ExtensionStable X L := by
  have : IsProper X.hom := inferInstance
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : Smooth X.hom := smooth_hom X
  have : IsNormal X.left := isNormal_of_smooth_over_field X.hom
  have hpos : 0 < chi X L := by
    rw [chi_eq_h0 X hdim L hamp, hh0]
    exact_mod_cast (by omega : 0 < n)
  have hdiv := degreeDivisible X hdim L hamp n hn hh0 hNS
  exact ExtSplit.extensionStable_of hdim hamp
    (lmStability_of X hdim L hamp hpos hdiv
      (flatInTrivial hdim hamp (chiStructureZero X hdim L hamp)))
    (ExtSplit.extSplitOff X) (ExtMin.minimalExtensionStable hdim hamp hpos hdiv)

/-- The 6 named statements left: `SurfaceBackground45` without `ExtensionStable`. -/
def SurfaceBackground46 (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ) : Prop :=
  BogomolovSemistable X L ∧ MukaiKernelHomogeneous X L ∧ CanonicalMap X L ∧ Prop314 X L ∧
    Prop315 X L ∧ InfinitesimalCriterion X L n

/-- **The thesis's theorem from 6 named statements.** -/
theorem mainTheorem_of_46
    (hX : ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
      topologicalKrullDim X.left = 2 →
      ∀ (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L],
      Scheme.Modules.IsAmple X.left L →
      ∀ n : ℕ, 2 ≤ n → Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n →
      (∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) →
      SurfaceBackground46 X L n) :
    MainTheorem :=
  mainTheorem_of_45 fun X _ _ hdim L _ hamp n hn hh0 hNS => by
    obtain ⟨hBog, hM, hcan, h314, h315, h1⟩ := hX X hdim L hamp n hn hh0 hNS
    exact ⟨hBog, hM, hcan, h314, extensionStable X hdim L hamp n hn hh0 hNS, h315, h1⟩

end AbelianPetri
