import MumfordUpstream.CurveParabolicKernelLift
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-! # Parabolic lifting through a finite sum of divisor coefficients -/

namespace MumfordUpstream.CurveParabolicFiniteLift

open CategoryTheory Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward Mumford.CurveSheafLifting
open MumfordUpstream.CurveCoverCompactImage MumfordUpstream.CurveParabolicKernelLift

noncomputable section
open scoped BigOperators

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000

private abbrev Q := ModuleCat.{0} ℚ
local instance (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) := HasDerivedCategory.standard _
local instance : HasDerivedCategory Q := HasDerivedCategory.standard _
local instance (S : TopCat.{0}) : HasFiniteBiproducts (RationalSheaves S) :=
  HasFiniteBiproducts.of_hasFiniteProducts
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

/-- A parabolic kernel class is a sum of images from the designated
divisor coefficient systems when their joint surjection splits. -/
theorem exists_parabolicFiniteDivisorLift {S B : TopCat.{0}} (j : S ⟶ B)
    {F L : RationalSheaves S} (a : F ⟶ L) (s : L ⟶ F) (hs : s ≫ a = 𝟙 L)
    {I : Type} [Fintype I] (U : I → RationalSheaves S) (b : ∀ i, U i ⟶ kernel a)
    (r : kernel a ⟶ ⨁ U) (hr : r ≫ biproduct.desc b = 𝟙 _)
    (x : rationalSheafCohomology S 1 F) (hx : x ∈ parabolicImage j F)
    (hax : sheafCohomologyMap a 1 x = 0) :
    ∃ y : ∀ i, rationalSheafCohomology S 1 (U i), (∀ i, y i ∈ parabolicImage j (U i)) ∧
      (∑ i, sheafCohomologyMap (b i ≫ kernel.ι a) 1 (y i)) = x := by
  classical
  obtain ⟨z, hz, hzx⟩ := exists_parabolicDivisorCoefficientLift j a s hs (biproduct.desc b) r hr x hx hax
  let y (i : I) := sheafCohomologyMap (biproduct.π U i) 1 z
  refine ⟨y, ?_, ?_⟩
  · intro i
    obtain ⟨q, hq⟩ := hz
    refine ⟨parabolicCohomologyMap j (biproduct.π U i) q, ?_⟩
    have hn := ConcreteCategory.congr_hom (parabolicInclusion_naturality j (biproduct.π U i)) q
    change parabolicInclusion j (U i) (parabolicCohomologyMap j (biproduct.π U i) q) =
      sheafCohomologyMap (biproduct.π U i) 1 (parabolicInclusion j (⨁ U) q) at hn
    rw [show parabolicInclusion j (⨁ U) q = z from hq] at hn
    exact hn
  · let M := H S
    have hd : (∑ i, biproduct.π U i ≫ b i ≫ kernel.ι a) = biproduct.desc b ≫ kernel.ι a := by
      rw [biproduct.desc_eq, Preadditive.sum_comp]
      simp only [Category.assoc]
    have hM := congrArg M.map hd
    rw [M.map_sum] at hM
    have hQ := ConcreteCategory.congr_hom hM z
    change (∑ i, M.map (biproduct.π U i ≫ b i ≫ kernel.ι a)) z = M.map (biproduct.desc b ≫ kernel.ι a) z at hQ
    rw [show M.map (biproduct.desc b ≫ kernel.ι a) z = x from hzx] at hQ
    simp only [ModuleCat.hom_sum, LinearMap.sum_apply, M.map_comp, ConcreteCategory.comp_apply] at hQ
    change (∑ i, M.map (b i ≫ kernel.ι a) (M.map (biproduct.π U i) z)) = x
    simp only [M.map_comp, ConcreteCategory.comp_apply]
    exact hQ

#print axioms exists_parabolicFiniteDivisorLift

end

end MumfordUpstream.CurveParabolicFiniteLift
