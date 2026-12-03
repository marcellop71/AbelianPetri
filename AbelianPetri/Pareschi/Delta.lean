/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.KLReduced

/-!
# The canonical connecting map on `cohomologyOverField`, with naturality

`exists_cohomologyOverField_longExactSequence` only gives *some* `d` with exactness. A clause such
as `LinearVanishing c d α` is about a particular `d`, and an arbitrary exact `d` need not satisfy
it (compose `d` with an automorphism of `H¹` fixing `im d`). `conn hS n` is the `δ` of the
`δ`-functor of right derived global sections, read over `k`: it is exact (`exact_conn`) and natural
in the short exact sequence (`conn_naturality`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

attribute [local instance] HasDerivedCategory.standard

namespace AbelianPetri
namespace Delta

variable (k : Type) [Field k] {Y : Scheme.{0}} (f : Y ⟶ Spec (.of k))

/-- The `δ`-functor `Rⁿ Γ(Y, -)` (Stacks 010Q). -/
noncomputable abbrev deltaE (Y : Scheme.{0}) :=
  Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives (moduleGlobalSections Y)

/-- The canonical connecting map `Hⁿ(S.X₃) ⟶ Hⁿ⁺¹(S.X₁)` over `k`. -/
noncomputable def conn {S : ShortComplex Y.Modules} (hS : S.ShortExact) (n : ℕ) :
    cohomologyOverField k f S.X₃ n ⟶ cohomologyOverField k f S.X₁ (n + 1) :=
  (ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ (by simp)).hom).map
    ((deltaE Y).δ hS n)

theorem map_eq {F G : Y.Modules} (φ : F ⟶ G) (n : ℕ) : cohomologyOverFieldMap k f φ n =
    (ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ (by simp)).hom).map
      (((deltaE Y).functor n).map φ) := by
  unfold cohomologyOverFieldMap
  rfl

theorem exact_conn {S : ShortComplex Y.Modules} (hS : S.ShortExact) (n : ℕ) :
    Function.Exact (cohomologyOverFieldMap k f S.g n) (conn k f hS n) := by
  have h := LinearMap.exact_iff.2 ((deltaE Y).exact_δ₁ hS n).moduleCat_range_eq_ker.symm
  rw [map_eq]
  exact h

theorem conn_naturality {S T : ShortComplex Y.Modules} (hS : S.ShortExact) (hT : T.ShortExact)
    (φ : S ⟶ T) (n : ℕ) :
    cohomologyOverFieldMap k f φ.τ₃ n ≫ conn k f hT n =
      conn k f hS n ≫ cohomologyOverFieldMap k f φ.τ₁ (n + 1) := by
  let R := ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ (by simp)).hom
  have h := (R.map_comp _ _).symm.trans
    ((congrArg R.map ((deltaE Y).δ_naturality hS hT φ n)).trans (R.map_comp _ _))
  rw [map_eq, map_eq]
  exact h

theorem conn_naturality_apply {S T : ShortComplex Y.Modules} (hS : S.ShortExact)
    (hT : T.ShortExact) (φ : S ⟶ T) (n : ℕ) (x : cohomologyOverField k f S.X₃ n) :
    conn k f hT n (cohomologyOverFieldMap k f φ.τ₃ n x) =
      cohomologyOverFieldMap k f φ.τ₁ (n + 1) (conn k f hS n x) :=
  congrArg (fun g => g.hom x) (conn_naturality k f hS hT φ n)

end Delta
end AbelianPetri
