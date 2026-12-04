import Mumford.DeligneIntersectionBoundary

/-! # The homology of the bounded-below right derived functor is homological -/

namespace MumfordUpstream.DerivedHomologicalFunctor

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

noncomputable section

/-- The usual cohomological functor of a right derived functor,
with the standard derived-category shift comparison fixed. -/
theorem rightDerivedHomology_isHomological {C D : Type*} [Category C] [Abelian C] [Category D] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
    (F : C ⥤ D) [F.Additive] (n : ℤ) :
    (F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D n).IsHomological := inferInstance

/-- The derived image triangle, using the same shift comparison, viewed in the full derived category. -/
def rightDerivedMapTriangle {C D : Type*} [Category C] [Abelian C] [Category D] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
    (F : C ⥤ D) [F.Additive] (T : Triangle (DerivedCategory.Plus C)) : Triangle (DerivedCategory D) :=
  (F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι (C := D)).mapTriangle.obj T

theorem rightDerivedMapTriangle_distinguished {C D : Type*} [Category C] [Abelian C] [Category D] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
    (F : C ⥤ D) [F.Additive] (T : Triangle (DerivedCategory.Plus C)) (h : T ∈ distTriang _) :
    rightDerivedMapTriangle F T ∈ distTriang _ :=
  (F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι (C := D)).map_distinguished _ h

end

end MumfordUpstream.DerivedHomologicalFunctor
