/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.CurveNumerics
import AbelianPetri.KLMumford
import AbelianPetri.ZeroDim
import StacksFrontier.AlgebraicGeometry.Cohomology.ZeroDimensionalSupport.Vanishing
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.AsymptoticRiemannRoch

/-!
# The Euler characteristic of a sheaf with finite support counts its points

`X` a proper scheme over `ℂ` (in the application the abelian surface), `Q` a coherent sheaf on
`X` whose support has dimension at most `0`. Used in route T (T6 (iv), T7) of the spectral
argument: `χ(coker u) ≥` the number of points of `K(L) ∪ B_v`, and `χ(𝒦) ≥ 0`.

## Proved here

* `chi_eq_hi_zero_of_supp_le_zero`: `χ(Q) = h⁰(Q)` (Stacks 0AYT (4) in the notation of
  `AbelianPetri.Sheaves`).
* `chi_nonneg_of_supp_le_zero`: `0 ≤ χ(Q)`; `chi_pos_of_supp_le_zero`: `0 < χ(Q)` if `Q ≠ 0`.
* `ncard_le_hi_zero_of_subset_supp`, `ncard_le_chi_of_subset_supp`: **for every set `P` of points
  at which the stalk of `Q` is not zero (`P ⊆ SheafOfModules.supp Q`),
  `(P.ncard : ℤ) ≤ χ(Q)`**. `P` is finite because the support is. `ncard_supp_le_chi` is the
  case `P = supp Q`.
* `chi_add_ncard_le_of_shortExact`: for `0 → A → B → C → 0` coherent with `dim supp C ≤ 0` and
  `P ⊆ supp C`: `χ(A) + |P| ≤ χ(B)` (the form used in T7; additivity itself is
  `AbelianPetri.chi_add_of_shortExact`, Stacks 08AA).
* `supp_dim_le_zero_of_isClosed_points`: a coherent sheaf whose support consists of closed points
  has support of dimension at most `0`, so the hypothesis `hdim` may be replaced by
  "every point of the support is closed". (`CurveNumerics.supp_dim_le_zero_of_degH_eq_zero`
  gives `hdim` directly in T6.)
* `linearIndependent_of_mem_of_notMem`, `Γgerm_smul_eq_zero`, `germKer`: the linear algebra and
  the subspace of global sections with zero germ at a point.

The proof of the count: by Stacks 0AYT (2) (`bijective_suppGermHom_of_supp_le_zero`) there is,
for each `x ∈ P`, a global section whose germ is not zero at `x` and zero at the other points of
the support; the sections with zero germ at a point form a `ℂ`-subspace, so these `|P|` sections
are linearly independent in `H⁰(X, Q)`.

## Not proved here

* The equality `χ(Q) = Σ_x length(Q_x)`: only the lower bound by the number of points
  (multiplicity at least `1` at each) is proved, which is all T7 uses.
* The variant with "fibre `Q ⊗ κ(x) ≠ 0`" in place of "stalk `Q_x ≠ 0`": the two are equivalent
  for a coherent sheaf by Nakayama; the hypothesis here is on stalks, in the form
  `x ∈ SheafOfModules.supp Q`, i.e. `∃ a : Q_x, a ≠ 0`
  (`mem_supp_iff_not_isZero_stalkFunctor` is Stacks' other spelling).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AbelianPetri.Spectral

/-- Vectors `v i` and subspaces `N i` with `v j ∈ N i` for `j ≠ i` and `v i ∉ N i` are linearly
independent. -/
theorem linearIndependent_of_mem_of_notMem {k V ι : Type*} [Field k] [AddCommGroup V]
    [Module k V] (N : ι → Submodule k V) (v : ι → V) (h0 : ∀ i j, j ≠ i → v j ∈ N i)
    (h1 : ∀ i, v i ∉ N i) : LinearIndependent k v := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  by_contra hgi
  refine h1 i ?_
  have hsum : g i • v i = -∑ j ∈ s.erase i, g j • v j := by
    rw [eq_neg_iff_add_eq_zero, Finset.add_sum_erase s (fun j => g j • v j) hi]
    exact hg
  have hmem : g i • v i ∈ N i := by
    rw [hsum]
    exact (N i).neg_mem ((N i).sum_mem fun j hj =>
      (N i).smul_mem _ (h0 i j (Finset.ne_of_mem_erase hj)))
  have := (N i).smul_mem (g i)⁻¹ hmem
  rwa [smul_smul, inv_mul_cancel₀ hgi, one_smul] at this

variable {Y : Scheme.{0}} (g : Y ⟶ Spec (.of ℂ))

/-- A global section with zero germ at `x` keeps a zero germ after multiplication by a function. -/
theorem Γgerm_smul_eq_zero (Q : Y.Modules) (x : Y) (r : Γ(Y, ⊤)) (s : Γ(Q, ⊤))
    (hs : (Scheme.Modules.presheaf Q).Γgerm x s = 0) :
    (Scheme.Modules.presheaf Q).Γgerm x (r • s) = 0 := by
  obtain ⟨V, hxV, hV⟩ : ∃ (V : Y.Opens) (_ : x ∈ V),
      (Scheme.Modules.presheaf Q).map (homOfLE (le_top (a := V))).op s = 0 := by
    have h := TopCat.Presheaf.germ_eq (Scheme.Modules.presheaf Q) x (U := ⊤) (V := ⊤)
      trivial trivial s 0 (by rw [map_zero]; exact hs)
    obtain ⟨W, hxW, i1, i2, hW⟩ := h
    refine ⟨W, hxW, ?_⟩
    rw [map_zero] at hW
    exact hW
  have h₂ := (Scheme.Modules.presheaf Q).Γgerm_res_apply
    (i := homOfLE (le_top (a := V))) x hxV (r • s)
  rw [← h₂]
  have h3 : (Scheme.Modules.presheaf Q).map (homOfLE (le_top (a := V))).op (r • s) = 0 := by
    have := Scheme.Modules.map_smul Q (homOfLE (le_top (a := V))) r s
    rw [this, hV, smul_zero]
  rw [h3, map_zero]

/-- The global sections whose germ at `x` vanishes, as a subspace. -/
noncomputable def germKer (Q : Y.Modules) (x : Y) :
    Submodule ℂ (globalSectionsOverField ℂ g Q) where
  carrier := {s | (Scheme.Modules.presheaf Q).Γgerm x (show Γ(Q, ⊤) from s) = 0}
  add_mem' {a b} ha hb := by
    change (Scheme.Modules.presheaf Q).Γgerm x ((show Γ(Q, ⊤) from a) + (show Γ(Q, ⊤) from b)) = 0
    rw [map_add, show _ = _ from ha, show _ = _ from hb, add_zero]
  zero_mem' := map_zero _
  smul_mem' c a ha := Γgerm_smul_eq_zero Q x _ _ ha


variable {X : Over (Spec (.of ℂ))} [IsProper X.hom]

/-- **`χ(Q) = h⁰(Q)`** for `Q` coherent with support of dimension at most `0` (Stacks 0AYT (4)). -/
theorem chi_eq_hi_zero_of_supp_le_zero {Q : X.left.Modules} (hQ : Q.IsCoherent)
    (hdim : topologicalKrullDim (SheafOfModules.supp Q) ≤ 0) : chi X Q = (hi X Q 0 : ℤ) :=
  have := hQ
  eulerCharacteristic_eq_finrank_cohomologyOverField_zero_of_supp_le_zero ℂ X.hom Q hdim

/-- `χ ≥ 0` for a coherent sheaf with support of dimension at most `0`. -/
theorem chi_nonneg_of_supp_le_zero {Q : X.left.Modules} (hQ : Q.IsCoherent)
    (hdim : topologicalKrullDim (SheafOfModules.supp Q) ≤ 0) : 0 ≤ chi X Q := by
  rw [chi_eq_hi_zero_of_supp_le_zero hQ hdim]
  exact Int.natCast_nonneg _

/-- **`h⁰(Q)` is at least the number of points of the support**: for `Q` coherent with support of
dimension at most `0` and `P` a set of points where the stalk of `Q` is not zero,
`|P| ≤ h⁰(Q)`. -/
theorem ncard_le_hi_zero_of_subset_supp {Q : X.left.Modules} (hQ : Q.IsCoherent)
    (hdim : topologicalKrullDim (SheafOfModules.supp Q) ≤ 0) (P : Set X.left)
    (hP : P ⊆ SheafOfModules.supp Q) : P.ncard ≤ hi X Q 0 := by
  classical
  have := hQ
  have hfin : P.Finite := (finite_supp_of_supp_le_zero ℂ X.hom Q hdim).subset hP
  have := hfin.fintype
  have hbij := bijective_suppGermHom_of_supp_le_zero ℂ X.hom Q hdim
  -- a section with nonzero germ at `x` and zero germ at the other points of the support
  have hex : ∀ x : P, ∃ s : Γ(Q, ⊤), (Scheme.Modules.presheaf Q).Γgerm x.1 s ≠ 0 ∧
      ∀ y ∈ SheafOfModules.supp Q, y ≠ x.1 → (Scheme.Modules.presheaf Q).Γgerm y s = 0 := by
    intro x
    obtain ⟨a, ha⟩ := hP x.2
    obtain ⟨s, hs⟩ := hbij.2 (Pi.single (⟨x.1, hP x.2⟩ : ↥(SheafOfModules.supp Q)) a)
    let i₀ : ↥(SheafOfModules.supp Q) := ⟨x.1, hP x.2⟩
    refine ⟨s, fun h => ha ?_, fun y hy hne => ?_⟩
    · have e : (Pi.single i₀ a : ∀ z : ↥(SheafOfModules.supp Q),
          (Scheme.Modules.presheaf Q).stalk z.1) i₀ = a := Pi.single_eq_same _ _
      exact e.symm.trans ((congrFun hs i₀).symm.trans h)
    · have e : (Pi.single i₀ a : ∀ z : ↥(SheafOfModules.supp Q),
          (Scheme.Modules.presheaf Q).stalk z.1) ⟨y, hy⟩ = 0 :=
        Pi.single_eq_of_ne (fun h => hne (congrArg Subtype.val h)) _
      exact (congrFun hs ⟨y, hy⟩).trans e
  choose s hs1 hs0 using hex
  let v : P → ↑(globalSectionsOverField ℂ X.hom Q) := s
  have hli : LinearIndependent ℂ v :=
    linearIndependent_of_mem_of_notMem (fun x : P => germKer X.hom Q x.1) v
      (fun x y hyx => hs0 y x.1 (hP x.2) fun h => hyx (Subtype.ext h.symm)) (fun x => hs1 x)
  have hfd : FiniteDimensional ℂ (cohomologyOverField ℂ X.hom Q 0) :=
    finiteDimensional_cohomologyOverField_of_isProper ℂ X.hom Q 0
  have : FiniteDimensional ℂ (globalSectionsOverField ℂ X.hom Q) :=
    Module.Finite.equiv (cohomologyOverFieldZeroIso ℂ X.hom Q).toLinearEquiv
  have h := hli.fintype_card_le_finrank
  rw [finrank_globalSectionsOverField] at h
  have hc : P.ncard = Fintype.card P := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  rw [hc]
  exact h

/-- **`χ(Q)` is at least the number of points of the support** (plan J v3, §7 flag 4): for `Q`
coherent with support of dimension at most `0` and `P` a set of points where the stalk of `Q` is
not zero, `|P| ≤ χ(Q)`. -/
theorem ncard_le_chi_of_subset_supp {Q : X.left.Modules} (hQ : Q.IsCoherent)
    (hdim : topologicalKrullDim (SheafOfModules.supp Q) ≤ 0) (P : Set X.left)
    (hP : P ⊆ SheafOfModules.supp Q) : (P.ncard : ℤ) ≤ chi X Q := by
  rw [chi_eq_hi_zero_of_supp_le_zero hQ hdim]
  exact_mod_cast ncard_le_hi_zero_of_subset_supp hQ hdim P hP

/-- `|supp Q| ≤ χ(Q)`. -/
theorem ncard_supp_le_chi {Q : X.left.Modules} (hQ : Q.IsCoherent)
    (hdim : topologicalKrullDim (SheafOfModules.supp Q) ≤ 0) :
    ((SheafOfModules.supp Q).ncard : ℤ) ≤ chi X Q :=
  ncard_le_chi_of_subset_supp hQ hdim _ subset_rfl

/-- `χ(Q) > 0` for `Q ≠ 0` coherent with support of dimension at most `0`. -/
theorem chi_pos_of_supp_le_zero {Q : X.left.Modules} (hQ : Q.IsCoherent)
    (hdim : topologicalKrullDim (SheafOfModules.supp Q) ≤ 0) (hne : ¬ IsZero Q) :
    0 < chi X Q := by
  obtain ⟨x, hx⟩ : (SheafOfModules.supp Q).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    exact fun h => hne (KL.isZero_of_supp_eq_empty Q h)
  have := ncard_le_chi_of_subset_supp hQ hdim {x} (Set.singleton_subset_iff.2 hx)
  rw [Set.ncard_singleton] at this
  omega

/-- The form used in T7: in `0 → A → B → C → 0` with `C` of finite support, nonzero at the
points of `P`: `χ(A) + |P| ≤ χ(B)`. -/
theorem chi_add_ncard_le_of_shortExact {S : ShortComplex X.left.Modules} (hS : S.ShortExact)
    (h₁ : S.X₁.IsCoherent) (h₂ : S.X₂.IsCoherent) (h₃ : S.X₃.IsCoherent)
    (hdim : topologicalKrullDim (SheafOfModules.supp S.X₃) ≤ 0) (P : Set X.left)
    (hP : P ⊆ SheafOfModules.supp S.X₃) : chi X S.X₁ + (P.ncard : ℤ) ≤ chi X S.X₂ := by
  rw [chi_add_of_shortExact hS h₁ h₂ h₃]
  have := ncard_le_chi_of_subset_supp h₃ hdim P hP
  omega

/-- A coherent sheaf whose support consists of closed points has support of dimension at most
`0`. -/
theorem supp_dim_le_zero_of_isClosed_points {Q : X.left.Modules} (hQ : Q.IsCoherent)
    (hcl : ∀ x ∈ SheafOfModules.supp Q, IsClosed ({x} : Set X.left)) :
    topologicalKrullDim (SheafOfModules.supp Q) ≤ 0 := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hc := Stacks.AlgebraicGeometry.DevissageNoetherian.isClosed_supp_of_isCoherent Q hQ
  have : QuasiSober ↥(SheafOfModules.supp Q) := hc.isClosedEmbedding_subtypeVal.quasiSober
  have : T1Space ↥(SheafOfModules.supp Q) := ⟨fun z => by
    have h : ({z} : Set ↥(SheafOfModules.supp Q)) = Subtype.val ⁻¹' {z.1} := by
      ext w
      simp only [Set.mem_singleton_iff, Set.mem_preimage]
      exact ⟨fun h => h ▸ rfl, fun h => Subtype.ext h⟩
    rw [h]
    exact (hcl _ z.2).preimage continuous_subtype_val⟩
  exact Stacks.Topology.Dimension.topologicalKrullDim_le_zero_of_quasiSober_of_t1Space
    (S := ↥(SheafOfModules.supp Q))

end AbelianPetri.Spectral
