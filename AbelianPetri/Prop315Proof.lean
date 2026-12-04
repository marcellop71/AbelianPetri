/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.CanonicalMapProof
import StacksFrontier.Deformation.Examples.Geometric.SchemeMorphismsFiniteDimensionalDerivations

/-!
# Proposizione 3.15 and `hom = 1`, without Mukai

`tower`: let `T` be μ_H-stable with `c₁(T)·H = 2χ(L)`, `χ(T) > 0`, `a : T → S` an epimorphism with
kernel `𝒪^m` and `b : T → S` any map; then `b = c • a`. Pull `a` back along `b`: an extension of
`T` by `𝒪^m`. If it splits, `b = e ≫ a` and `e` is a scalar (`T` simple, `End T`
finite-dimensional). If not, it contains a minimal extension `T'` of `T` by `𝒪^{m'}`, `m' ≥ 1`
(`splitOffι`), μ_H-stable by `minimalExtensionStable`, with `λ(T') = λ(T) - m'χ(T)`; recurse on the
two maps `T' → T` and descend the scalar. Bogomolov (`λ ≥ 0`) stops the recursion.

With `CanonicalSequence` (the canonical map is onto with kernel `𝒪^h`, the dual of the LM
sequence), every `φ : E → i_*(A^∨ ⊗ K_C)` is a multiple of it: `Prop315` holds as stated
(`prop315_of_canonicalSequence`, its hypotheses `ExtensionStable`, homogeneity and unipotence
unused) and `hom = 1` directly (`homIsOne_of_canonicalSequence`), so `MukaiKernelHomogeneous`,
`Prop314` and `Prop315` are not needed. `mainTheorem_of_p315`, `mainTheorem_of_48`: the theorem
from 3 named statements.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AbelianPetri
namespace P315

section Abstract
variable {C : Type*} [Category C] [Abelian C]

theorem ses_congr_g {A B D : C} (f : A ⟶ B) (g g' : B ⟶ D) (w : f ≫ g = 0) (h : g = g')
    (hS : (ShortComplex.mk f g w).ShortExact) :
    (ShortComplex.mk f g' (h ▸ w)).ShortExact := by
  subst h; exact hS

/-- The pullback of `a` (an epi with kernel `f`) along any `b` is again an extension by `N`. -/
theorem pullback_shortExact {N T S : C} (f : N ⟶ T) (a : T ⟶ S) (w : f ≫ a = 0)
    (hS : (ShortComplex.mk f a w).ShortExact) (b : T ⟶ S) :
    ∃ (k : N ⟶ pullback b a) (wk : k ≫ pullback.fst b a = 0),
      k ≫ pullback.snd b a = f ∧ (ShortComplex.mk k (pullback.fst b a) wk).ShortExact := by
  have ha : Epi a := hS.epi_g
  have hf : Mono f := hS.mono_f
  let k : N ⟶ pullback b a := pullback.lift (0 : N ⟶ T) f (by rw [zero_comp, w])
  have hk1 : k ≫ pullback.fst b a = 0 := pullback.lift_fst _ _ _
  have hk2 : k ≫ pullback.snd b a = f := pullback.lift_snd _ _ _
  have hmono : Mono k := mono_of_mono_fac hk2
  have hepi : Epi (pullback.fst b a) := Abelian.epi_pullback_of_epi_g b a
  have hex : (ShortComplex.mk k (pullback.fst b a) hk1).Exact := by
    apply ShortComplex.exact_of_f_is_kernel
    refine KernelFork.IsLimit.ofι' (f := pullback.fst b a) k hk1 (fun {W} k' hk' => ?_)
    have h0 : (k' ≫ pullback.snd b a) ≫ a = 0 := by
      rw [Category.assoc, ← pullback.condition, ← Category.assoc, hk', zero_comp]
    let l : W ⟶ N := hS.exact.lift (S := ShortComplex.mk f a w) (k' ≫ pullback.snd b a) h0
    have hl : l ≫ f = k' ≫ pullback.snd b a := hS.exact.lift_f _ _
    refine ⟨l, ?_⟩
    apply pullback.hom_ext
    · rw [Category.assoc, hk1, comp_zero, hk']
    · rw [Category.assoc, hk2, hl]
  exact ⟨k, hk1, hk2, ShortComplex.ShortExact.mk' hex hmono hepi⟩

/-- A splitting of the pulled-back extension factors `b` through `a`. -/
theorem factor_of_splitting {N T S : C} (b a : T ⟶ S) (k : N ⟶ pullback b a)
    (wk : k ≫ pullback.fst b a = 0) (σ : (ShortComplex.mk k (pullback.fst b a) wk).Splitting) :
    ∃ e : T ⟶ T, e ≫ a = b := by
  refine ⟨σ.s ≫ pullback.snd b a, ?_⟩
  have h1 : σ.s ≫ pullback.fst b a = 𝟙 T := σ.s_g
  rw [Category.assoc, ← pullback.condition, ← Category.assoc, h1, Category.id_comp]

/-- The splitting step of `ExtSplit.splitStep`, keeping the inclusion `ker r ⟶ F`. -/
theorem splitStepι {P A B F E : C} (f : P ⟶ F) (g : F ⟶ E) (w : f ≫ g = 0)
    (hS : (ShortComplex.mk f g w).ShortExact) (θ : P ≅ A ⊞ B) (r : F ⟶ B)
    (hr : f ≫ r = θ.hom ≫ biprod.snd) :
    ∃ (f' : A ⟶ kernel r) (w' : f' ≫ (kernel.ι r ≫ g) = 0),
      (ShortComplex.mk f' (kernel.ι r ≫ g) w').ShortExact := by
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
  exact ⟨f', w', ShortComplex.ShortExact.mk' hex hmono hepi⟩

/-- Proportionality descends along an epi: if `a' ≫ b = b' ≫ a` and `b' = c • a'`, then
`b = c • a`. -/
theorem descend_smul {R : Type*} [CommRing R] [Linear R C] {T' T S : C} (a' b' : T' ⟶ T)
    (a b : T ⟶ S) [Epi a'] (h : a' ≫ b = b' ≫ a) (c : R) (hc : b' = c • a') : b = c • a := by
  apply (cancel_epi a').1
  rw [h, hc, Linear.smul_comp, Linear.comp_smul]

end Abstract


section Split
variable (X : Over (Spec (.of ℂ))) [IsProper X.hom] [IsIntegral X.left]

set_option synthInstance.maxHeartbeats 200000 in
-- instance search for limits in the module category is long in this proof
/-- **`ExtSplitOff` keeping the inclusion**: every extension `0 → 𝒪^m → F → E → 0` contains a
minimal extension `0 → 𝒪^{m'} → F'' → E → 0` through a map `ι : F'' ⟶ F` over `E`. -/
theorem splitOffι (E : X.left.Modules) : ∀ (m : ℕ) (F : X.left.Modules)
    (f : trivialSheaf X.left m ⟶ F) (g : F ⟶ E) (w : f ≫ g = 0),
    (ShortComplex.mk f g w).ShortExact →
    ∃ (m' : ℕ) (F'' : X.left.Modules) (f'' : trivialSheaf X.left m' ⟶ F'') (ι : F'' ⟶ F)
      (w'' : f'' ≫ (ι ≫ g) = 0), (ShortComplex.mk f'' (ι ≫ g) w'').ShortExact ∧
      ExtMin.IsMinimalExtension X f'' := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro F f g w hS
  by_cases hmin : ExtMin.IsMinimalExtension X f
  · exact ⟨m, F, f, 𝟙 F, _, ses_congr_g f g (𝟙 F ≫ g) w (Category.id_comp g).symm hS, hmin⟩
  · simp only [ExtMin.IsMinimalExtension, not_forall, not_not] at hmin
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
    obtain ⟨f', w', hS'⟩ := splitStepι f g w hS θ (r ≫ π₀ ≫ inv u) (by
        rw [hθ, reassoc_of% hfr]; simp only [q, Category.assoc])
    obtain ⟨m'', F'', f'', ι', w'', hS'', hmin''⟩ := ih m' (by omega) _ f' _ w' hS'
    exact ⟨m'', F'', f'', ι' ≫ kernel.ι _, _,
      ses_congr_g _ _ _ w'' (Category.assoc _ _ _).symm hS'', hmin''⟩

end Split

attribute [local instance] AlgebraicGeometry.modulesLinear

section Tower

variable {X : Over (Spec (.of ℂ))} [IsIntegral X.left] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L] [IsProper X.hom] [IsLocallyNoetherian X.left]

omit [IsLocallyNoetherian X.left] in
/-- **A μ_H-stable sheaf has only scalar endomorphisms** (`End T` is a finite-dimensional
division algebra over `ℂ`). -/
theorem scalar_of_simple (hs : StableIsSimple X L) {T : X.left.Modules} (hT : IsMuStable X L T)
    (e : T ⟶ T) : ∃ c : ℂ, e = c • 𝟙 T := by
  by_cases h1 : (𝟙 T : T ⟶ T) = 0
  · refine ⟨0, ?_⟩
    rw [zero_smul]
    calc e = e ≫ 𝟙 T := (Category.comp_id e).symm
      _ = 0 := by rw [h1, comp_zero]
  · have : FiniteDimensional ℂ (T ⟶ T) :=
      Deformation.Examples.finiteDimensional_hom_of_isCoherent_of_isProper X T T hT.1 hT.1
    have : FiniteDimensional ℂ (End T) := (End.linearEquiv (R := ℂ)).symm.finiteDimensional
    have : Nontrivial (End T) := ⟨⟨1, 0, fun h => h1 (congrArg End.asHom h)⟩⟩
    have hfr : Module.finrank ℂ (End T) = 1 :=
      finrank_eq_one_of_units (K := ℂ) fun a ha => by
        rw [CategoryTheory.isUnit_iff_isIso]
        exact hs T hT a.asHom fun h => ha (End.ext h)
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (1 : End T) one_ne_zero).1 hfr (End.of e)
    refine ⟨c, ?_⟩
    have := congrArg End.asHom hc
    rw [End.smul_asHom] at this
    exact this.symm

/-- Rank, degree and `χ` of an extension by `𝒪^m`. -/
theorem extension_invariants (hO : ChiStructureZero X) {m : ℕ} {T' T : X.left.Modules}
    (f : trivialSheaf X.left m ⟶ T') (a : T' ⟶ T) (w : f ≫ a = 0)
    (hS : (ShortComplex.mk f a w).ShortExact) (hT' : T'.IsCoherent) (hT : T.IsCoherent) :
    rk X T' = m + rk X T ∧ degH X L T' = degH X L T ∧ chi X T' = chi X T := by
  have hOc := trivialSheaf_isCoherent X.left m
  obtain ⟨hrk, hdeg⟩ := ExtMin.ses_given L hS hOc hT' hT
  change rk X T' = rk X (trivialSheaf X.left m) + rk X T at hrk
  change degH X L T' = degH X L (trivialSheaf X.left m) + degH X L T at hdeg
  have hchi := chi_add_of_shortExact hS hOc hT' hT
  change chi X T' = chi X (trivialSheaf X.left m) + chi X T at hchi
  rw [rk_trivialSheaf] at hrk
  rw [trivialDegreeZero_of L hO m, zero_add] at hdeg
  rw [chi_trivialSheaf, hO, mul_zero, zero_add] at hchi
  exact ⟨hrk, hdeg, hchi⟩

/-- **The tower (Proposizione 3.15, corrected).** Let `T` be μ_H-stable with `c₁(T)·H = H²`
and `χ(T) > 0`, `a : T → S` an epimorphism whose kernel is `𝒪^m`, and `b : T → S` any map. Then
`b` is a multiple of `a`. Pull `a` back along `b`: if the extension of `T` by `𝒪^m` splits, `b`
factors through `a` by an endomorphism of `T`, a scalar; if not, it contains a minimal
extension `T'` (stable, `λ(T') = λ(T) - m' χ(T)` with `m' ≥ 1`) and two maps `T' → T` to which
the same applies; Bogomolov stops the descent. -/
theorem tower (hBog : BogomolovSemistable X L) (hMin : ExtMin.MinimalExtensionStable X L)
    (hs : StableIsSimple X L) (hO : ChiStructureZero X) :
    ∀ (k : ℕ) (T S : X.left.Modules), IsMuStable X L T → degH X L T = 2 * chi X L →
      0 < chi X T → lam X L T < k * chi X T →
      ∀ (m : ℕ) (f : trivialSheaf X.left m ⟶ T) (a : T ⟶ S) (w : f ≫ a = 0),
        (ShortComplex.mk f a w).ShortExact → ∀ b : T ⟶ S, ∃ c : ℂ, b = c • a := by
  intro k
  induction k with
  | zero =>
    intro T S hT _ _ hlam
    have := hBog T hT.isMuSemistable
    push_cast at hlam
    linarith
  | succ k ih =>
    intro T S hT hdeg hχ hlam m f a w hS b
    obtain ⟨κ, wκ, -, hP⟩ := pullback_shortExact f a w hS b
    by_cases hsplit : Nonempty (ShortComplex.mk κ (pullback.fst b a) wκ).Splitting
    · obtain ⟨σ⟩ := hsplit
      obtain ⟨e, he⟩ := factor_of_splitting b a κ wκ σ
      obtain ⟨c, hc⟩ := scalar_of_simple hs hT e
      exact ⟨c, by rw [← he, hc, Linear.smul_comp, Category.id_comp]⟩
    · have hne : IsEmpty (ShortComplex.mk κ (pullback.fst b a) wκ).Splitting :=
        not_nonempty_iff.1 hsplit
      obtain ⟨m', T', f', ι, w', hS', hmin⟩ :=
        splitOffι X T m (pullback b a) κ (pullback.fst b a) wκ hP
      have hm' : 0 < m' := by
        rcases Nat.eq_zero_or_pos m' with h0 | h0
        · exfalso
          subst h0
          have hf0 : f' = 0 := (isZero_trivialSheaf_zero _).eq_of_src _ _
          have hgm : Mono (ι ≫ pullback.fst b a) := hS'.exact.mono_g hf0
          have hge : Epi (ι ≫ pullback.fst b a) := hS'.epi_g
          have : IsIso (ι ≫ pullback.fst b a) := isIso_of_mono_of_epi _
          exact hne.false (ShortComplex.Splitting.ofExactOfSection _ hP.exact
            (inv (ι ≫ pullback.fst b a) ≫ ι) (by simp) hP.mono_f)
        · exact h0
      have hT' : IsMuStable X L T' :=
        hMin T hT hdeg m' hm' T' f' (ι ≫ pullback.fst b a) w' hS' hmin
      obtain ⟨hrk, hdeg', hchi⟩ := extension_invariants (L := L) hO f' _ w' hS' hT'.1 hT.1
      have hlamT' : lam X L T' = lam X L T - m' * chi X T := by
        unfold lam; rw [hrk, hdeg', hchi]; push_cast; ring
      have hlam' : lam X L T' < k * chi X T' := by
        rw [hlamT', hchi]
        have h1 : (1 : ℚ) ≤ m' := by exact_mod_cast hm'
        have h2 : (0 : ℚ) < chi X T := by exact_mod_cast hχ
        push_cast at hlam ⊢
        nlinarith
      obtain ⟨c, hc⟩ := ih T' T hT' (hdeg'.trans hdeg) (hchi ▸ hχ) hlam' m' f'
        (ι ≫ pullback.fst b a) w' hS' (ι ≫ pullback.snd b a)
      have : Epi (ι ≫ pullback.fst b a) := hS'.epi_g
      exact ⟨c, descend_smul (ι ≫ pullback.fst b a) (ι ≫ pullback.snd b a) a b
        (by rw [Category.assoc, Category.assoc, pullback.condition]) c hc⟩

/-- **Proposizione 3.15, core**: with `E` stable, `c₁(E)·H = H²`, `χ(E) > 0` and a short exact
`0 → 𝒪^m → E → Q → 0`, every `φ : E → Q` is a multiple of the quotient map. -/
theorem smul_of_canonicalSequence (hBog : BogomolovSemistable X L)
    (hMin : ExtMin.MinimalExtensionStable X L) (hs : StableIsSimple X L) (hO : ChiStructureZero X)
    {E Q : X.left.Modules} (hE : IsMuStable X L E) (hdeg : degH X L E = 2 * chi X L)
    (hχ : 0 < chi X E) {m : ℕ} (ι : trivialSheaf X.left m ⟶ E) (can : E ⟶ Q) (w : ι ≫ can = 0)
    (hS : (ShortComplex.mk ι can w).ShortExact) (φ : E ⟶ Q) : ∃ c : ℂ, φ = c • can := by
  obtain ⟨k, hk⟩ := exists_nat_gt (lam X L E / chi X E)
  have h2 : (0 : ℚ) < chi X E := by exact_mod_cast hχ
  rw [div_lt_iff₀ h2] at hk
  exact tower hBog hMin hs hO k E Q hE hdeg hχ hk m ι can w hS φ

end Tower


section Defs

open Stacks.Zeta

variable (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- **The canonical sequence** (Costruzione, p. 8: the dual of `0 → E^∨ → H⁰(A) ⊗ 𝒪_X → i_*A → 0`
is `0 → H⁰(A)^∨ ⊗ 𝒪_X → E_{C,A} → 𝓔xt¹(i_*A, 𝒪_X) = i_*(A^∨ ⊗ K_C) → 0`): the canonical map is
onto with kernel a trivial bundle. A strengthening of `CanonicalMap`
(`canonicalMap_of_canonicalSequence`). -/
def CanonicalSequence : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections),
    IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
    IsLMData L t D s →
    ∃ (m : ℕ) (ι : trivialSheaf X.left m ⟶ lmE _ s) (can : lmE _ s ⟶ pushedLineBundle L t (K - D))
      (w : ι ≫ can = 0), (ShortComplex.mk ι can w).ShortExact ∧ can ≠ 0

omit [GrpObj X] [IsIntegral X.left] [Stacks.Ample.IsInvertibleModule X.left L] in
theorem canonicalMap_of_canonicalSequence (h : CanonicalSequence X L) : CanonicalMap X L := by
  intro t _ _ _ _ D K s hKc hD hs
  obtain ⟨m, ι, can, w, hS, hcan⟩ := h t D K s hKc hD hs
  exact ⟨can, hS.epi_g, hcan⟩

/-- The named statements left after `p315`: Bogomolov, the canonical sequence, chapter 1. -/
def SurfaceBackgroundP315 (n : ℕ) : Prop :=
  BogomolovSemistable X L ∧ CanonicalSequence X L ∧ InfinitesimalCriterion X L n

end Defs

section Surface

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

/-- **Every `φ : E_{C,A} → i_*(A^∨ ⊗ K_C)` is a multiple of the canonical map** when
`χ(E_{C,A}) > 0`, from Bogomolov and the canonical sequence alone. -/
theorem factor_of_canonicalSequence (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (hpos : 0 < chi X L) (hdiv : DegreeDivisible X L)
    (hBog : BogomolovSemistable X L) (hcs : CanonicalSequence X L)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : Stacks.Zeta.ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme
      →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hKc : IsCanonicalDivisor (curveOf X L t) K) (hD : IsBasePointFree (curveOf X L t) D)
    (hs : IsLMData L t D s) (hχE : 0 < chi X (lmE _ s)) :
    IsMuStable X L (lmE _ s) ∧ ∃ can : lmE _ s ⟶ pushedLineBundle L t (K - D), can ≠ 0 ∧ Epi can ∧
      ∀ φ : lmE _ s ⟶ pushedLineBundle L t (K - D), ∃ c : ℂ, φ = c • can := by
  have : IsProper X.hom := inferInstance
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : Smooth X.hom := smooth_hom X
  have : IsNormal X.left := isNormal_of_smooth_over_field X.hom
  have hO := chiStructureZero X hdim L hamp
  have hLM := lmStability_of X hdim L hamp hpos hdiv (flatInTrivial hdim hamp hO)
  have hMin := ExtMin.minimalExtensionStable hdim hamp hpos hdiv
  have hsimple := stableIsSimple_of L (monoEndIsIso hdim L hamp)
  have hn : chi X L = ((chi X L).toNat : ℕ) := (Int.toNat_of_nonneg hpos.le).symm
  obtain ⟨hst, hdeg, -, -⟩ := lmStableE_of X hdim L hamp _ hn hLM t D s hD hs
  obtain ⟨m, ι, can, w, hS, hcan0⟩ := hcs t D K s hKc hD hs
  exact ⟨hst, can, hcan0, hS.epi_g,
    fun φ => smul_of_canonicalSequence hBog hMin hsimple hO hst hdeg hχE ι can w hS φ⟩

/-- **`Prop315`, as stated in the project, from `BogomolovSemistable` and `CanonicalSequence`**
(its hypotheses `ExtensionStable`, homogeneity and unipotence of `ker φ` are not used). -/
theorem prop315_of_canonicalSequence (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (hpos : 0 < chi X L) (hdiv : DegreeDivisible X L)
    (hBog : BogomolovSemistable X L) (hcs : CanonicalSequence X L) : Prop315 X L := by
  intro _ t _ _ _ _ D K s hKc hD hs hχE can hcan φ hφ _ _
  obtain ⟨-, can₀, hc0, -, hfac⟩ :=
    factor_of_canonicalSequence hdim hamp hpos hdiv hBog hcs t D K s hKc hD hs hχE
  obtain ⟨c, hc⟩ := hfac φ
  obtain ⟨c', hc'⟩ := hfac can
  have hc'0 : c' ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc'
    subst hc'
    apply hc0
    have h1 : 𝟙 (pushedLineBundle L t (K - D)) = 0 :=
      (cancel_epi (0 : lmE _ s ⟶ pushedLineBundle L t (K - D))).1 (by rw [comp_zero, zero_comp])
    calc can₀ = can₀ ≫ 𝟙 _ := (Category.comp_id can₀).symm
      _ = 0 := by rw [h1, comp_zero]
  have key : φ = ((c / c') • 𝟙 (lmE _ s)) ≫ can := by
    rw [Linear.smul_comp, Category.id_comp, hc', smul_smul, div_mul_cancel₀ c hc'0, hc]
  exact ⟨_, fun h0 => hφ (by rw [key, h0, zero_comp]), key⟩

/-- **Chapter 3's conclusion `HomIsOne` from `BogomolovSemistable` and `CanonicalSequence`**:
no homogeneity (Mukai, Proposizione 3.3), no unipotence (Proposizione 3.14). -/
theorem homIsOne_of_canonicalSequence (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (hBog : BogomolovSemistable X L) (hcs : CanonicalSequence X L) : HomIsOne X L n := by
  intro t _ _ _ _ D K hKc hD _ hdD s hs
  have : IsProper X.hom := inferInstance
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : Smooth X.hom := smooth_hom X
  have : IsNormal X.left := isNormal_of_smooth_over_field X.hom
  have hχ : chi X L = n := by rw [chi_eq_h0 X hdim L hamp, hh0]
  have hpos : 0 < chi X L := by rw [hχ]; exact_mod_cast (by omega : 0 < n)
  have hdiv := degreeDivisible X hdim L hamp n hn hh0 hNS
  have hO := chiStructureZero X hdim L hamp
  have hLM := lmStability_of X hdim L hamp hpos hdiv (flatInTrivial hdim hamp hO)
  obtain ⟨-, -, -, hchiE⟩ := lmStableE_of X hdim L hamp n hχ hLM t D s hD hs
  have hχE : 0 < chi X (lmE _ s) := by rw [hchiE]; linarith
  obtain ⟨hst, can, hc0, -, hfac⟩ :=
    factor_of_canonicalSequence hdim hamp hpos hdiv hBog hcs t D K s hKc hD hs hχE
  have hsimple := stableIsSimple_of L (monoEndIsIso hdim L hamp)
  refine homCount X L hdim t D K s hs can hc0 (fun φ _ => ?_) (fun e he => hsimple _ hst e he)
  obtain ⟨c, hc⟩ := hfac φ
  exact ⟨c • 𝟙 _, by rw [Linear.smul_comp, Category.id_comp, hc]⟩

end Surface

/-- **The thesis's theorem from 3 named statements**: `BogomolovSemistable`,
`CanonicalSequence` (a strengthening of `CanonicalMap`), `InfinitesimalCriterion`.
`MukaiKernelHomogeneous`, `Prop314` and `Prop315` are not needed. -/
theorem mainTheorem_of_p315
    (hX : ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
      topologicalKrullDim X.left = 2 →
      ∀ (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L],
      Scheme.Modules.IsAmple X.left L →
      ∀ n : ℕ, 2 ≤ n → Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n →
      (∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) →
      SurfaceBackgroundP315 X L n) :
    MainTheorem :=
  mainTheorem_of basePointRemoval rrSpaceFinite fun X _ _ hdim L _ hamp n hn hh0 hNS => by
    obtain ⟨hBog, hcs, h1⟩ := hX X hdim L hamp n hn hh0 hNS
    have : IsProper X.hom := inferInstance
    have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
    have : Smooth X.hom := smooth_hom X
    have : IsNormal X.left := isNormal_of_smooth_over_field X.hom
    have hχ : chi X L = n := by rw [chi_eq_h0 X hdim L hamp, hh0]
    have hpos : 0 < chi X L := by rw [hχ]; exact_mod_cast (by omega : 0 < n)
    have hdiv := degreeDivisible X hdim L hamp n hn hh0 hNS
    have hO := chiStructureZero X hdim L hamp
    refine ⟨adjunction_of X hdim L hamp n hO hχ, ?_, hBog, hχ, h1,
      homIsOne_of_canonicalSequence hdim hamp n hn hh0 hNS hBog hcs⟩
    intro t _ _ _ _ D hD
    obtain ⟨-, s, hs⟩ := lmGeneration X L t D hD
    exact ⟨s, hs.1, isMuStable_lmDual X hdim L hamp hpos hdiv (flatInTrivial hdim hamp hO) t D s
      hD hs, lmDual_invariants X hdim L hamp n hχ t D s hs.1⟩

end P315
end AbelianPetri

namespace AbelianPetri

/-- The 3 named statements left: Bogomolov, the canonical sequence, chapter 1. -/
abbrev SurfaceBackground48 (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ) : Prop :=
  P315.SurfaceBackgroundP315 X L n

/-- **The thesis's theorem from 3 named statements** (`P315.mainTheorem_of_p315`). -/
theorem mainTheorem_of_48
    (hX : ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
      topologicalKrullDim X.left = 2 →
      ∀ (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L],
      Scheme.Modules.IsAmple X.left L →
      ∀ n : ℕ, 2 ≤ n → Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n →
      (∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) →
      SurfaceBackground48 X L n) :
    MainTheorem :=
  P315.mainTheorem_of_p315 hX

end AbelianPetri
