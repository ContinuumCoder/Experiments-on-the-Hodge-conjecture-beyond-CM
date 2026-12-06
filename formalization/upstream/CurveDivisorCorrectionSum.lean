import MumfordUpstream.CurveCompactDivisorGysin
import MumfordUpstream.CurveParabolicFiniteLift

/-! # The finite sum of compact divisor Gysin corrections -/

namespace MumfordUpstream.CurveDivisorCorrectionSum

open CategoryTheory Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open Mumford.CurveLerayShift Mumford.CurveSheafLifting
open Mumford.RationalLerayEdgeNaturality Mumford.SingleDegreeNormalization
open MumfordUpstream.CurveCoverCompactImage MumfordUpstream.CurveCompactParabolicLeray
open MumfordUpstream.CurveCompactDivisorGysin MumfordUpstream.CurveParabolicFiniteLift

noncomputable section
open scoped BigOperators

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

private abbrev Q := ModuleCat.{0} ℚ
local instance (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) := HasDerivedCategory.standard _
local instance : HasDerivedCategory Q := HasDerivedCategory.standard _
local instance (S : TopCat.{0}) : HasFiniteBiproducts (RationalSheaves S) :=
  HasFiniteBiproducts.of_hasFiniteProducts
local instance {S B : TopCat.{0}} (j : S ⟶ B) : (rationalSheafPushforward j).Additive where map_add := rfl

private abbrev D (S : TopCat.{0}) := DerivedCategory.Plus (RationalSheaves S)
private abbrev t (S : TopCat.{0}) := DerivedCategory.Plus.TStructure.t (C := RationalSheaves S)
private abbrev H (S : TopCat.{0}) (n : ℤ) := rationalHypercohomology S n
private abbrev h (S : TopCat.{0}) := DerivedCategory.Plus.homologyFunctor (RationalSheaves S)
private abbrev s (S : TopCat.{0}) := DerivedCategory.Plus.singleFunctor (RationalSheaves S)
private abbrev layer (B S : TopCat.{0}) (j : S ⟶ B) (K : D S) :=
  ((t B).truncLE 2).obj ((derivedRationalPushforward j).obj ((s S 2).obj ((h S 2).obj K)))

/-- If the geometric divisor maps split onto the residual kernel, their
compact degree-three Gysin classes remove the entire remaining open class. -/
theorem exists_compactDivisorGysinSum {S B : TopCat.{0}} (j : S ⟶ B)
    (G : RationalSheaves B ⥤ RationalSheaves S) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (adj : G ⊣ rationalSheafPushforward j) (ha : IsIso adj.counit)
    {L : D S} {F : RationalSheaves S} (a : (h S 4).obj L ⟶ F) (σ : F ⟶ (h S 4).obj L) (hσ : σ ≫ a = 𝟙 F)
    {I : Type} [Fintype I] (P : I → D B) (K : I → D S) (e : ∀ i, G.rightDerivedFunctorPlus.obj (P i) ≅ K i)
    (m : ∀ i, layer B S j (K i) ⟶ P i) (u : ∀ i, (K i)⟦(-2 : ℤ)⟧ ⟶ L)
    (hm : ∀ i, (singleCohomologyIso (RationalSheaves S) 2).inv.app ((h S 2).obj (K i)) ≫
      (h S 2).map (compactDivisorLocalLayer j G adj ha (e i) (m i)) = 𝟙 _)
    (hAff : ∀ i, IsIso ((firstStepToDegreeOne S 2).app (K i)))
    (b : ∀ i, (h S 2).obj (K i) ⟶ kernel a)
    (hb : ∀ i, b i ≫ kernel.ι a = compactDivisorGysinCoefficient j G adj ha (e i) (m i) (u i))
    (r : kernel a ⟶ ⨁ (fun i => (h S 2).obj (K i))) (hr : r ≫ biproduct.desc b = 𝟙 _)
    (hAff₄ : IsIso ((firstStepToDegreeOne S 4).app L))
    (w : (H S 5).obj (((t S).truncLT 5).obj L))
    (hw : (firstStepToDegreeOne S 4).app L w ∈ parabolicImage j ((h S 4).obj L))
    (hw₀ : sheafCohomologyMap a 1 ((firstStepToDegreeOne S 4).app L w) = 0) :
    ∃ z : ∀ i, (H B 3).obj (P i),
      firstStepInclusion L 5 w = ∑ i, shiftedCohomologyMap 2 3 (u i) (derivedRestriction j G adj 3 (e i).hom (z i)) := by
  classical
  let f := (firstStepToDegreeOne S 4).app L
  let g := firstStepInclusion L 5
  obtain ⟨y, hy, hy₁⟩ := exists_parabolicFiniteDivisorLift j a σ hσ
    (fun i => (h S 2).obj (K i)) b r hr (f w) hw hw₀
  have hD (i : I) := compactDivisorGysin_firstLeray j G adj ha (e i) (m i) (u i) (hm i) (hAff i) (y i) (hy i)
  choose z w' hz hw' using hD
  have hc (i : I) : f (w' i) = sheafCohomologyMap (b i ≫ kernel.ι a) 1 (y i) := by
    rw [hb]
    exact hw' i
  have hEq : w = ∑ i, w' i := by
    apply (ConcreteCategory.bijective_of_isIso f).injective
    change f w = f.hom (∑ i, w' i)
    rw [map_sum]
    change f w = ∑ i, f (w' i)
    simp only [hc]
    exact hy₁.symm
  refine ⟨z, ?_⟩
  change g w = _
  rw [hEq]
  change g.hom (∑ i, w' i) = _
  rw [map_sum]
  change (∑ i, g (w' i)) = _
  exact Finset.sum_congr rfl (fun i _ => hz i)

#print axioms exists_compactDivisorGysinSum

end

end MumfordUpstream.CurveDivisorCorrectionSum
