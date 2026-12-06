import MumfordUpstream.CochainLastTermNormalization

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open CategoryTheory

/-- Precompose an ordinary coefficient by the image of a module morphism. -/
def precomposeExteriorCoefficient {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {A B : C} {T : D} (f : A ⟶ B) (m : F.obj B ⟶ T) : F.obj A ⟶ T := F.map f ≫ m

theorem precomposeExteriorCoefficient_square {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {A B E Z : C} {T : D} (r : A ⟶ B) (s : B ⟶ Z) (v : A ⟶ E) (t : E ⟶ Z)
    (u : F.obj Z ⟶ T) (h : r ≫ s = v ≫ t) :
    precomposeExteriorCoefficient F v (precomposeExteriorCoefficient F t u) =
      precomposeExteriorCoefficient F r (precomposeExteriorCoefficient F s u) := by
  unfold precomposeExteriorCoefficient
  exact (functorMapSquare_postcomp F r s v t u (F.map t ≫ u) h rfl).symm

#print axioms precomposeExteriorCoefficient_square

end MumfordUpstream.AlgebraicExteriorModuleSheaf
