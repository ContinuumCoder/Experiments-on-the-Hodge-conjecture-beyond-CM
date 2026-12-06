import MumfordUpstream.CurveCoverCompactImage

/-! Reflection of parabolic classes through split coefficient inclusions. -/

namespace MumfordUpstream.CurveCoverCompactImage

open CategoryTheory TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open Mumford.CurveSheafLifting

noncomputable section

local instance (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) :=
  HasDerivedCategory.standard _
local instance : HasDerivedCategory (ModuleCat.{0} ℚ) := HasDerivedCategory.standard _

/-- A sheaf-cohomology class is parabolic if its image under a split
coefficient inclusion is parabolic. -/
theorem parabolicImage_comap_eq_of_retraction {S B : TopCat.{0}} (j : S ⟶ B)
    {F G : RationalSheaves S} (a : F ⟶ G) (r : G ⟶ F) (hr : a ≫ r = 𝟙 F) :
    (parabolicImage j G).comap (sheafCohomologyMap a 1).hom = parabolicImage j F := by
  ext x
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨parabolicCohomologyMap j r z, ?_⟩
    have h := ConcreteCategory.congr_hom (parabolicInclusion_naturality j r) z
    change parabolicInclusion j F (parabolicCohomologyMap j r z) =
      sheafCohomologyMap r 1 (parabolicInclusion j G z) at h
    change parabolicInclusion j G z = sheafCohomologyMap a 1 x at hz
    rw [h, hz]
    let H := DerivedCategory.Plus.singleFunctor (RationalSheaves S) 0 ⋙ rationalHypercohomology S 1
    have hcomp : sheafCohomologyMap a 1 ≫ sheafCohomologyMap r 1 = 𝟙 _ := by
      change H.map a ≫ H.map r = 𝟙 _
      rw [← H.map_comp, hr, H.map_id]
    exact ConcreteCategory.congr_hom hcomp x
  · rintro ⟨z, rfl⟩
    exact ⟨parabolicCohomologyMap j a z,
      ConcreteCategory.congr_hom (parabolicInclusion_naturality j a) z⟩

#print axioms parabolicImage_comap_eq_of_retraction

end

end MumfordUpstream.CurveCoverCompactImage
