import AbelianPetri.KernelsEigen
import AbelianPetri.MinimalExtension
import AbelianPetri.StableSimple
import AbelianPetri.TorsionDegree
import AbelianPetri.FlatInTrivialProof

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Zeta

namespace AbelianPetri
namespace KernelsPicZero

open Stacks.AlgebraicGeometry.ReflexiveModules

theorem exists_comp_eq_of_adjunction' {C D : Type*} [Category C] [Category D] {F : C ⥤ D}
    {G : D ⥤ C} (adj : F ⊣ G) {I A M : C} (i : I ⟶ A) [IsIso (F.map i)]
    [IsIso (adj.unit.app M)] (φ : I ⟶ M) : ∃ ψ : A ⟶ M, i ≫ ψ = φ := by
  refine ⟨adj.unit.app A ≫ G.map (inv (F.map i) ≫ F.map φ) ≫ inv (adj.unit.app M), ?_⟩
  rw [← cancel_mono (adj.unit.app M)]
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  calc i ≫ adj.unit.app A ≫ G.map (inv (F.map i) ≫ F.map φ)
      = adj.unit.app I ≫ G.map (F.map i) ≫ G.map (inv (F.map i) ≫ F.map φ) := by
        rw [← Category.assoc, ← Category.assoc]
        congr 1
        exact adj.unit.naturality i
    _ = adj.unit.app I ≫ G.map (F.map φ) := by rw [← G.map_comp, IsIso.hom_inv_id_assoc]
    _ = φ ≫ adj.unit.app M := adj.unit_naturality φ

theorem exists_extend_invertible {Y : Scheme.{0}} [IsLocallyNoetherian Y] [IsNormal Y]
    {I A M : Y.Modules} (hA : A.IsCoherent) (i : I ⟶ A) [Mono i]
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 M]
    (h2 : ∀ x ∈ SheafOfModules.supp (cokernel i),
      (2 : WithBot ℕ∞) ≤ ringKrullDim (Y.presheaf.stalk x))
    (φ : I ⟶ M) : ∃ ψ : A ⟶ M, i ≫ ψ = φ := by
  have hft : A.IsFiniteType :=
    (@Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent _ A hA).2
  have hcl := Scheme.Modules.isClosed_supp_cokernel i hft
  let U : Y.Opens := ⟨(SheafOfModules.supp (cokernel i))ᶜ, hcl.isOpen_compl⟩
  have hMc : M.IsCoherent := Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible Y M
  have hunit : IsIso ((Scheme.Modules.pullbackPushforwardAdjunction U.ι).unit.app M) := by
    refine AlgebraicGeometry.isIso_unit_restrict_pushforward_of_depth_ge_two Y M U ?_
    intro x hx
    have hx' : x ∈ SheafOfModules.supp (cokernel i) := by
      by_contra h; exact hx h
    intro Mx
    obtain ⟨e⟩ := Stacks.InvertibleStalk.nonempty_linearEquiv_stalk M x
    have key := AlgebraicGeometry.VectorBundleCodimensionOne.two_le_depth_stalk_of_isNormal x
      (by have := h2 x hx'; exact_mod_cast this)
    rwa [← Module.depth_eq_depth_of_linearEquiv _ e] at key
  have hres := isIso_restrict_of_notMem_supp i U (fun x hx => hx)
  have hpb : IsIso ((Scheme.Modules.pullback U.ι).map i) := by
    have hn := (Scheme.Modules.restrictFunctorIsoPullback U.ι).hom.naturality i
    have : IsIso ((Scheme.Modules.restrictFunctor U.ι).map i ≫
        (Scheme.Modules.restrictFunctorIsoPullback U.ι).hom.app _) := inferInstance
    rw [hn] at this
    exact IsIso.of_isIso_comp_left ((Scheme.Modules.restrictFunctorIsoPullback U.ι).hom.app _) _
  exact exists_comp_eq_of_adjunction' (Scheme.Modules.pullbackPushforwardAdjunction U.ι) i φ

section Basic

variable {X : Over (Spec (.of ℂ))}

theorem invertible_basics [IsIntegral X.left] [IsLocallyNoetherian X.left] (P : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left P] :
    P.IsCoherent ∧ IsTorsionFree P ∧ rk X P = 1 := by
  have hPag : SheafOfModules.IsInvertible X.left.presheaf X.left.ringCatSheaf.2 P := inferInstance
  have hPst : Stacks.SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property P :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ P).2 hPag
  haveI hP1 : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} P 1 :=
    (Stacks.SheafOfModules.Scheme.isInvertible_iff_isFiniteLocallyFreeOfRank_one X.left P).1 hPst
  haveI hPf : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} P :=
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree.{0, 0, 0} P 1
  exact ⟨Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible X.left P,
    isTorsionFree_of_isReflexive _ (isReflexive_of_isFiniteLocallyFree P), ChiEnd.rk_of_rank P 1⟩

theorem mono_of_ne_zero_of_rk_one [IsIntegral X.left] [IsLocallyNoetherian X.left]
    {P F : X.left.Modules} (hPc : P.IsCoherent) (hPtf : IsTorsionFree P) (hP1 : rk X P = 1)
    (hFc : F.IsCoherent) (hFtf : IsTorsionFree F) (u : P ⟶ F) (hu : u ≠ 0) : Mono u := by
  have hK : (kernel u).IsCoherent := @SheafOfModules.kernel_isCoherent _ _ _ _ _ hPc hFc u
  let S : ShortComplex X.left.Modules :=
    ShortComplex.mk (kernel.ι u) (Abelian.coimage.π u) (cokernel.condition _)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel (kernel.ι u) }
  have hIc : (Abelian.coimage u).IsCoherent :=
    @SheafOfModules.cokernel_isCoherent _ _ _ _ _ hK hPc (kernel.ι u)
  have hrk := rankAdditive X S hS hK hPc hIc
  change rk X P = rk X (kernel u) + rk X (Abelian.coimage u) at hrk
  by_cases hK0 : rk X (kernel u) = 0
  · have hz := isZero_of_mono_torsionFree X hPtf (kernel.ι u) hK hK0
    exact Preadditive.mono_of_kernel_zero (hz.eq_of_src _ _)
  · exfalso
    let ι : Abelian.coimage u ⟶ F := Abelian.coimageImageComparison u ≫ Abelian.image.ι u
    have hfac : Abelian.coimage.π u ≫ ι = u := Abelian.coimage_image_factorisation u
    have h0 := ExtMin.eq_zero_of_rk_zero ι hIc (by omega) hFc hFtf
    exact hu (by rw [← hfac, h0, comp_zero])

end Basic

end KernelsPicZero
end AbelianPetri
