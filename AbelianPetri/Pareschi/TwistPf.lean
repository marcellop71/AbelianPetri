/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Pushforward along three composable morphisms

`pushforward_three`: the two identifications `p_* ι_* j_* N ≅ i_* N` built from
`Scheme.Modules.pushforwardComp` and `Scheme.Modules.pushforwardCongr` agree.
-/

open AlgebraicGeometry CategoryTheory

namespace AbelianPetri
namespace TwistProof

/-- The two identifications `p_* ι_* j_* N ≅ i_* N` agree. -/
theorem pushforward_three {C Z X' W : Scheme.{0}} (j : C ⟶ Z) (ι : Z ⟶ X') (p : X' ⟶ W)
    (g : Z ⟶ W) (i : C ⟶ W) (h1 : ι ≫ p = g) (h2 : j ≫ g = i) (h3 : (j ≫ ι) ≫ p = i)
    (N : C.Modules) :
    (Scheme.Modules.pushforward p).map ((Scheme.Modules.pushforwardComp j ι).hom.app N) ≫
        (Scheme.Modules.pushforwardComp (j ≫ ι) p).hom.app N ≫
        (Scheme.Modules.pushforwardCongr h3).hom.app N =
      ((Scheme.Modules.pushforwardComp ι p).hom.app ((Scheme.Modules.pushforward j).obj N) ≫
        (Scheme.Modules.pushforwardCongr h1).hom.app ((Scheme.Modules.pushforward j).obj N)) ≫
        (Scheme.Modules.pushforwardComp j g).hom.app N ≫
        (Scheme.Modules.pushforwardCongr h2).hom.app N := by
  subst h1
  subst h2
  ext U x
  simp only [Scheme.Modules.pushforward_obj_obj, Scheme.Hom.comp_base,
    TopologicalSpace.Opens.map_comp_obj, Functor.comp_obj, Scheme.Modules.Hom.comp_app,
    Scheme.Modules.pushforward_map_app, Scheme.Modules.pushforwardComp_hom_app_app,
    Scheme.Modules.pushforwardCongr_hom_app_app, Category.id_comp, Category.assoc,
    Scheme.Modules.pushforward_obj_presheaf_map, AddCommGrpCat.hom_comp]
  have key : ∀ {a b c : C.Opensᵒᵖ} (f : a ⟶ c) (u : a ⟶ b) (w : b ⟶ c),
      N.presheaf.map f = N.presheaf.map u ≫ N.presheaf.map w := fun f u w =>
    (congrArg N.presheaf.map (Subsingleton.elim _ _)).trans (N.presheaf.map_comp _ _)
  exact congrFun (congrArg (fun φ => ⇑(AddCommGrpCat.Hom.hom φ)) (key _ _ _)) x

end TwistProof
end AbelianPetri
