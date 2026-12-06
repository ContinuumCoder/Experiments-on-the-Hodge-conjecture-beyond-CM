import MumfordUpstream.ExteriorCoefficientPrecomposition

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open CategoryTheory

theorem precomposeExteriorCoefficient_squareOf {C D : Type*} [Category C] [Category D]
    {A B E Z : C} {r : A ⟶ B} {s : B ⟶ Z} {v : A ⟶ E} {t : E ⟶ Z}
    (h : r ≫ s = v ≫ t) (F : C ⥤ D) {T : D} (u : F.obj Z ⟶ T) :
    precomposeExteriorCoefficient F v (precomposeExteriorCoefficient F t u) =
      precomposeExteriorCoefficient F r (precomposeExteriorCoefficient F s u) :=
  precomposeExteriorCoefficient_square F r s v t u h

#print axioms precomposeExteriorCoefficient_squareOf

end MumfordUpstream.AlgebraicExteriorModuleSheaf
