/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Pareschi.TwistAsm

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

noncomputable local instance twisteModulesMonoidal (X : Scheme.{0}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

noncomputable local instance twisteModulesSymmetric (X : Scheme.{0}) : SymmetricCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorSymmetric X.sheaf.obj X.ringCatSheaf.property

namespace AbelianPetri
namespace TwistProof

theorem epi_whiskerRight {Y : Scheme.{0}} (A : Y.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property A]
    {M N : Y.Modules} (f : M ⟶ N) [Epi f] : Epi (f ▷ A) := by
  haveI := AbelianPetri.Tor.isEquivalence_tensorRight A
  haveI : (tensorRight A).PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_adjunction (tensorRight A).asEquivalence.toAdjunction
  exact (tensorRight A).map_epi f

/-- Tensoring with an invertible module on the left preserves epimorphisms. -/
theorem epi_whiskerLeft {Y : Scheme.{0}} (A : Y.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property A]
    {M N : Y.Modules} (f : M ⟶ N) [Epi f] : Epi (A ◁ f) := by
  haveI := AlgebraicGeometry.isEquivalence_tensorLeft Y A
  haveI : (tensorLeft A).PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_adjunction (tensorLeft A).asEquivalence.toAdjunction
  exact (tensorLeft A).map_epi f

end TwistProof
end AbelianPetri
