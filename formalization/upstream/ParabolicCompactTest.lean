import MumfordUpstream.CurveCompactCoverAffine
import MumfordUpstream.ParabolicCoefficientReflection

/-! Detect the parabolic first Leray class after a split coefficient
inclusion into families with zero compact edge. -/

namespace MumfordUpstream.ConnectedOpenBetti

open CategoryTheory TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open Mumford.CurveSheafLifting Mumford.RationalLerayEdgeNaturality
open MumfordUpstream.CurveCompactCoverAffine MumfordUpstream.CurveCoverCompactImage
open MumfordUpstream.CurveParabolicLerayShift MumfordUpstream.RationalDirectImageOpenBaseChange

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private abbrev Coeff := ModuleCat.{0} ℚ
private abbrev Op {S : TopCat.{0}} (V : Opens S) := (Opens.toTopCat S).obj V

local instance parabolicCompactTestDerived (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) :=
  HasDerivedCategory.standard _
local instance parabolicCompactTestCoefficientDerived : HasDerivedCategory Coeff := HasDerivedCategory.standard _

private abbrev H (S : TopCat.{0}) (n : ℤ) := rationalHypercohomology S n
private abbrev t (S : TopCat.{0}) := DerivedCategory.Plus.TStructure.t (C := RationalSheaves S)
private abbrev D {X S : TopCat.{0}} (f : X ⟶ S) (V : Opens S) :=
  directImageConstant (restrictedMap f V)
private abbrev R {X S : TopCat.{0}} (f : X ⟶ S) (V : Opens S) :=
  directImageSheafFour (restrictedMap f V)
private abbrev inc {X S : TopCat.{0}} (f : X ⟶ S) (V : Opens S) :=
  ((t (Op V)).truncLEι 4).app (D f V)
private abbrev firstTerm {X S : TopCat.{0}} (f : X ⟶ S) (V : Opens S) :=
  (firstStepToDegreeOne (Op V) 4).app (D f V)

/-- It is enough to test a first-Leray class in a split coefficient
enlargement where its image has a compact lift with zero compact edge. -/
theorem firstTerm_mem_parabolic_of_split_test
    {X Y S : TopCat.{0}} (f : X ⟶ S) (g : Y ⟶ S) (V : Opens S)
    (u : D f V ⟶ D g V) {A : RationalSheaves (Op V)}
    (q : R f V ⟶ A) (b : A ⟶ R g V) (r : R g V ⟶ A)
    (hb : (DerivedCategory.Plus.homologyFunctor (RationalSheaves (Op V)) 4).map u = q ≫ b)
    (hr : b ≫ r = 𝟙 A)
    (x : (H (Op V) 5).obj (((t (Op V)).truncLE 4).obj (D f V)))
    (z : (H S 5).obj (directImageConstant g))
    (hz : lerayEdge g 5 ((hypercohomology_pushforwardIso g 5 (constantRationalComplex Y)).hom z) = 0)
    (hzOpen : (H (Op V) 5).map u ((H (Op V) 5).map (inc f V) x) =
      compactToOpenLerayRestriction g V 5 z) :
    sheafCohomologyMap q 1 (firstTerm f V x) ∈ parabolicImage V.inclusion' A := by
  obtain ⟨y,hy,hp⟩ := compactKernel_mem_parabolicH1_of_zeroCompactEdge g V z hz
  have hp' : firstTerm g V y ∈ parabolicImage V.inclusion' (R g V) := by
    have h := ConcreteCategory.congr_hom (coverLiftDegreeOne_eq_firstStep g V) y
    rw [ConcreteCategory.comp_apply] at h
    exact h ▸ hp
  let m := ((t (Op V)).truncLE 4).map u
  let F := H (Op V) 5
  let A := F.map (inc g V)
  have hA : Function.Injective A := by
    intro a b hab
    apply lerayStepOne_injective (restrictedMap g V) 5
    let e := (hypercohomology_pushforwardIso (restrictedMap g V) 5
      (constantRationalComplex (Opens.toTopCat Y |>.obj ((Opens.map g).obj V)))).hom
    exact congrArg e hab
  have h : F.map m x = y := by
    apply hA
    have hnat : F.map m ≫ A = F.map (inc f V) ≫ F.map u := by
      rw [← F.map_comp, ← F.map_comp]
      exact congrArg F.map (((t (Op V)).truncLEι 4).naturality u)
    exact (ConcreteCategory.congr_hom hnat x).trans (hzOpen.trans hy)
  let Ha := DerivedCategory.Plus.homologyFunctor (RationalSheaves (Op V)) 4
  have hnat := ConcreteCategory.congr_hom (firstStepToDegreeOne_natural 4 u) x
  change firstTerm g V (F.map m x) = sheafCohomologyMap (Ha.map u) 1 (firstTerm f V x) at hnat
  rw [h, hb] at hnat
  let H₁ := DerivedCategory.Plus.singleFunctor (RationalSheaves (Op V)) 0 ⋙ H (Op V) 1
  have hcomp : sheafCohomologyMap (q ≫ b) 1 = sheafCohomologyMap q 1 ≫ sheafCohomologyMap b 1 :=
    H₁.map_comp q b
  rw [hcomp, ConcreteCategory.comp_apply] at hnat
  rw [← parabolicImage_comap_eq_of_retraction V.inclusion' b r hr]
  change sheafCohomologyMap b 1 (sheafCohomologyMap q 1 (firstTerm f V x)) ∈ parabolicImage V.inclusion' (R g V)
  exact hnat ▸ hp'

#print axioms firstTerm_mem_parabolic_of_split_test

end

end MumfordUpstream.ConnectedOpenBetti
