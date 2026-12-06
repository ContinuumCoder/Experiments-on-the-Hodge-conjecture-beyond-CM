import MumfordUpstream.CurveCoverCompactImage

/-! Jointly split coefficient maps detect the parabolic subgroup. -/

namespace MumfordUpstream.CurveCoverCompactImage

open CategoryTheory TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward Mumford.CurveSheafLifting
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false

local instance finiteTestsDerived (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) :=
  HasDerivedCategory.standard _
local instance finiteTestsModuleDerived : HasDerivedCategory (ModuleCat.{0} ℚ) := HasDerivedCategory.standard _
local instance finiteTestsGlobalSectionsAdj (S : TopCat.{0}) : (rationalGlobalSections S).IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology S) (ModuleCat.{0} ℚ)).isRightAdjoint
local instance finiteTestsGlobalSectionsAdditive (S : TopCat.{0}) : (rationalGlobalSections S).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- If a coefficient map factors through a finite collection of tests,
its image of a first cohomology class is parabolic whenever each test
image of that class is parabolic. -/
theorem mem_parabolicImage_of_finite_tests {S B : TopCat.{0}} (j : S ⟶ B)
    {I : Type} [Fintype I] {P A : RationalSheaves S} (T : I → RationalSheaves S)
    (b : ∀ i, P ⟶ T i) (r : ∀ i, T i ⟶ A) (q : P ⟶ A) (hr : ∑ i, b i ≫ r i = q)
    (x : rationalSheafCohomology S 1 P)
    (hx : ∀ i, sheafCohomologyMap (b i) 1 x ∈ parabolicImage j (T i)) :
    sheafCohomologyMap q 1 x ∈ parabolicImage j A := by
  classical
  have h (i : I) : sheafCohomologyMap (r i) 1 (sheafCohomologyMap (b i) 1 x) ∈ parabolicImage j A := by
    obtain ⟨y,hy⟩ := hx i
    refine ⟨parabolicCohomologyMap j (r i) y,?_⟩
    have hn := ConcreteCategory.congr_hom (parabolicInclusion_naturality j (r i)) y
    change parabolicInclusion j A (parabolicCohomologyMap j (r i) y) =
      sheafCohomologyMap (r i) 1 (parabolicInclusion j (T i) y) at hn
    exact hn.trans (congrArg (sheafCohomologyMap (r i) 1).hom hy)
  let H := DerivedCategory.Plus.singleFunctor (RationalSheaves S) 0 ⋙ rationalHypercohomology S 1
  let _ : H.Additive := by
    change (DerivedCategory.Plus.singleFunctor (RationalSheaves S) 0 ⋙
      (rationalGlobalSections S).rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} ℚ) 1).Additive
    infer_instance
  have hH : ∑ i, sheafCohomologyMap (b i) 1 ≫ sheafCohomologyMap (r i) 1 = H.map q := by
    change ∑ i, H.map (b i) ≫ H.map (r i) = _
    simp only [← H.map_comp, ← H.map_sum, hr]
  have hsum : ∑ i, sheafCohomologyMap (r i) 1 (sheafCohomologyMap (b i) 1 x) = sheafCohomologyMap q 1 x := by
    have hf := ConcreteCategory.congr_hom hH x
    change (∑ i, sheafCohomologyMap (b i) 1 ≫ sheafCohomologyMap (r i) 1) x = sheafCohomologyMap q 1 x at hf
    simpa only [ModuleCat.hom_sum, LinearMap.sum_apply, ConcreteCategory.comp_apply] using hf
  rw [← hsum]
  exact Submodule.sum_mem _ (fun i _ => h i)

#print axioms mem_parabolicImage_of_finite_tests

end

end MumfordUpstream.CurveCoverCompactImage

