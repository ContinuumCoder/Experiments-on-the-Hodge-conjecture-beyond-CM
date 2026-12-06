import MumfordUpstream.ParabolicCompactBettiTest
import MumfordUpstream.ParabolicFiniteTests
import MumfordUpstream.FiniteMonodromyFactorization

/-! Actual compact Betti pullbacks to finitely many families can jointly
test the first Leray quotient without a splitting of the compact complex. -/

namespace MumfordUpstream.FamilyBettiPullback

open CategoryTheory TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward Mumford.CurveSheafLifting
open Mumford.SimplyConnectedLocalSheaf Mumford.LerayFiberRestriction
open Mumford.RationalLerayEdgeNaturality
open MumfordUpstream.CurveCoverCompactImage MumfordUpstream.RationalDirectImageOpenBaseChange
open MumfordUpstream.CompactPunctureGerms
open OAI.AlgebraicTopology.Cohomology.Singular
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev Op {S : TopCat.{0}} (V : Opens S) := (Opens.toTopCat S).obj V
private abbrev T {X S : TopCat.{0}} (f : X ⟶ S) (V : Opens S) := Op ((Opens.map f).obj V)

local instance (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) := HasDerivedCategory.standard _
local instance : HasDerivedCategory (ModuleCat.{0} ℚ) := HasDerivedCategory.standard _

private abbrev K {X S : TopCat.{0}} (f : X ⟶ S) (V : Opens S) := directImageConstant (restrictedMap f V)
private abbrev H₄ (S : TopCat.{0}) := DerivedCategory.Plus.homologyFunctor (RationalSheaves S) 4
private abbrev L {X S : TopCat.{0}} (f : X ⟶ S) (V : Opens S) := (H₄ (Op V)).obj (K f V)
private abbrev t (S : TopCat.{0}) := DerivedCategory.Plus.TStructure.t (C := RationalSheaves S)
private abbrev H (S : TopCat.{0}) (n : ℤ) := rationalHypercohomology S n

variable {X S : TopCat.{0}} (f : X ⟶ S) (V : Opens S)
  [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
  [LocallyPathConnectedSpace (T f V)] [StronglyLocallyContractibleSpace (T f V)] [MetrizableSpace (T f V)]
  {I : Type} [Fintype I] {Y : I → TopCat.{0}} (g : ∀ i, Y i ⟶ S)
  (a : ∀ i, Y i ⟶ X) (w : ∀ i, a i ≫ f = g i)
  [∀ i, LocallyPathConnectedSpace (Y i)] [∀ i, StronglyLocallyContractibleSpace (Y i)]
  [∀ i, MetrizableSpace (Y i)] [∀ i, LocallyPathConnectedSpace (T (g i) V)]
  [∀ i, StronglyLocallyContractibleSpace (T (g i) V)] [∀ i, MetrizableSpace (T (g i) V)]
  (J : InjectiveResolution (constantRationalSheaf X))
  (J₀ : InjectiveResolution (constantRationalSheaf (T f V)))
  (E : ∀ i, InjectiveResolution (constantRationalSheaf (Y i)))
  (E₀ : ∀ i, InjectiveResolution (constantRationalSheaf (T (g i) V)))

/-- The actual morphism of fourth direct images for one test family. -/
abbrev familyFourthDirectImagePullback (i : I) : L f V ⟶ L (g i) V :=
  (H₄ (Op V)).map (familyRestrictedDerivedPullback (a i) (w i) V J₀ (E₀ i))

include E in
/-- An actual compact Betti class has parabolic image in a prescribed
quotient when the compact tests have no degree-five germs and detect the
kernel of the quotient at one stalk. -/
theorem firstTerm_mem_parabolic_of_joint_compact_betti_pullbacks
    (s : V) (frame : StalkMonodromyFullFaithful (Op V) s)
    {A : RationalSheaves (Op V)} (q : L f V ⟶ A)
    (hF : HasLocalGermBasis (L f V)) (hA : HasLocalGermBasis A)
    (hL : ∀ i, HasLocalGermBasis (L (g i) V))
    (hLFin : ∀ i, (Set.range (frame.representation _ (hL i))).Finite)
    (hAFin : (Set.range (frame.representation _ hA)).Finite)
    (hKer : ∀ x : (rationalStalkFunctor s).obj (L f V),
      (∀ i, (rationalStalkFunctor s).map (familyFourthDirectImagePullback f V g a w J₀ E₀ i) x = 0) →
      (rationalStalkFunctor s).map q x = 0)
    (x : Basic.singularCohomology Q X 5)
    (y : (H (Op V) 5).obj (((t (Op V)).truncLE 4).obj (K f V)))
    (hy : (H (Op V) 5).map (((t (Op V)).truncLEι 4).app (K f V)) y =
      compactToOpenLerayRestriction f V 5 ((absoluteFamilyBettiIso J 5 (f := f)).hom x))
    (hGerms : ∀ i (b : S), bettiNeighborhoodGerm (g i) 5 b
      (Functor.singularCohomologyPullback Q (a i) 5 x) = 0) :
    sheafCohomologyMap q 1 ((firstStepToDegreeOne (Op V) 4).app (K f V) y) ∈
      parabolicImage V.inclusion' A := by
  let b := familyFourthDirectImagePullback f V g a w J₀ E₀
  obtain ⟨r,hr⟩ := exists_localSystem_factorization_of_finite_stalk_tests frame (fun i => L (g i) V)
    hF hL hA b q hLFin hAFin hKer
  apply mem_parabolicImage_of_finite_tests V.inclusion' (fun i => L (g i) V) b r q hr
  intro i
  exact firstTerm_test_mem_parabolic_of_compact_betti_pullback (a i) (w i) V J (E i) J₀ (E₀ i)
    x y hy s.val (hGerms i)

#print axioms firstTerm_mem_parabolic_of_joint_compact_betti_pullbacks

end
end MumfordUpstream.FamilyBettiPullback
