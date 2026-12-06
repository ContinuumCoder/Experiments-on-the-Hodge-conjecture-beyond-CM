import MumfordUpstream.CurveCoverCompactImage

/-! # Exactness of the parabolic Leray term for split coefficients -/

namespace MumfordUpstream.CurveParabolicKernelLift

open CategoryTheory Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward Mumford.CurveSheafLifting
open MumfordUpstream.CurveCoverCompactImage

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

private abbrev Q := ModuleCat.{0} ℚ
local instance (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) := HasDerivedCategory.standard _
local instance : HasDerivedCategory Q := HasDerivedCategory.standard _
local instance (S : TopCat.{0}) : (rationalGlobalSections S).IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology S) Q).isRightAdjoint
local instance (S : TopCat.{0}) : (rationalGlobalSections S).Additive :=
  Functor.additive_of_preserves_binary_products _

private abbrev H (S : TopCat.{0}) :=
  DerivedCategory.Plus.singleFunctor (RationalSheaves S) 0 ⋙ rationalHypercohomology S 1

local instance (S : TopCat.{0}) : (H S).Additive := by
  change (DerivedCategory.Plus.singleFunctor (RationalSheaves S) 0 ⋙
    (rationalGlobalSections S).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor Q 1).Additive
  infer_instance

/-- A parabolic class killed in a split quotient lifts to a parabolic
class of the actual kernel sheaf. -/
theorem exists_parabolicKernelLift {S B : TopCat.{0}} (j : S ⟶ B)
    {F L : RationalSheaves S} (a : F ⟶ L) (s : L ⟶ F) (hs : s ≫ a = 𝟙 L)
    (x : rationalSheafCohomology S 1 F) (hx : x ∈ parabolicImage j F)
    (hax : sheafCohomologyMap a 1 x = 0) :
    ∃ y ∈ parabolicImage j (kernel a), sheafCohomologyMap (kernel.ι a) 1 y = x := by
  change ((H S).obj F : Type) at x
  let r := kernel.lift a (𝟙 F - a ≫ s) (by
    simp only [Preadditive.sub_comp, Category.id_comp, Category.assoc, hs, Category.comp_id, sub_self])
  let y := sheafCohomologyMap r 1 x
  have hy : y ∈ parabolicImage j (kernel a) := by
    obtain ⟨z, hz⟩ := hx
    refine ⟨parabolicCohomologyMap j r z, ?_⟩
    have hw := ConcreteCategory.congr_hom (parabolicInclusion_naturality j r) z
    change parabolicInclusion j (kernel a) (parabolicCohomologyMap j r z) =
      sheafCohomologyMap r 1 (parabolicInclusion j F z) at hw
    rw [show parabolicInclusion j F z = x from hz] at hw
    exact hw
  refine ⟨y, hy, ?_⟩
  have hr : r ≫ kernel.ι a = 𝟙 F - a ≫ s := kernel.lift_ι _ _ _
  have he := congrArg (H S).map hr
  change (H S).map (r ≫ kernel.ι a) = (H S).map (𝟙 F - a ≫ s) at he
  rw [(H S).map_comp, (H S).map_sub, (H S).map_id, (H S).map_comp] at he
  have he' := ConcreteCategory.congr_hom he x
  change (H S).map (kernel.ι a) ((H S).map r x) = x - (H S).map s ((H S).map a x) at he'
  change (H S).map a x = 0 at hax
  rw [hax] at he'
  change (H S).map (kernel.ι a) ((H S).map r x) = x
  simpa only [map_zero, sub_zero] using he'

/-- A split family of divisor coefficients lifts the parabolic kernel
class of a split quotient. -/
theorem exists_parabolicDivisorCoefficientLift {S B : TopCat.{0}} (j : S ⟶ B)
    {F L V : RationalSheaves S} (a : F ⟶ L) (s : L ⟶ F) (hs : s ≫ a = 𝟙 L)
    (b : V ⟶ kernel a) (r : kernel a ⟶ V) (hr : r ≫ b = 𝟙 _)
    (x : rationalSheafCohomology S 1 F) (hx : x ∈ parabolicImage j F)
    (hax : sheafCohomologyMap a 1 x = 0) :
    ∃ y ∈ parabolicImage j V, sheafCohomologyMap (b ≫ kernel.ι a) 1 y = x := by
  obtain ⟨z, hz, hzx⟩ := exists_parabolicKernelLift j a s hs x hx hax
  rw [← parabolicImage_map_eq_of_rightInverse j b r hr] at hz
  obtain ⟨y, hy, hyz⟩ := hz
  refine ⟨y, hy, ?_⟩
  change (H S).map b y = z at hyz
  change (H S).map (kernel.ι a) z = x at hzx
  change (H S).map (b ≫ kernel.ι a) y = x
  rw [(H S).map_comp]
  change (H S).map (kernel.ι a) ((H S).map b y) = x
  rw [hyz, hzx]

#print axioms exists_parabolicKernelLift
#print axioms exists_parabolicDivisorCoefficientLift

end

end MumfordUpstream.CurveParabolicKernelLift
