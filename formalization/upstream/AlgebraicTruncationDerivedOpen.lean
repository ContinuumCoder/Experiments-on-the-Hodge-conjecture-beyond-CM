import MumfordUpstream.AlgebraicFilteredBettiOpen
import MumfordUpstream.AlgebraicTruncationAnalyticClass

/-! Derived global sections of the ordinary algebraic truncation
restrict to the actual algebraic truncated class on an open subscheme. -/

namespace MumfordUpstream.AlgebraicTruncationDerivedOpen

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open MumfordUpstream.AlgebraicFilteredBettiOpen
open MumfordUpstream.AlgebraicTruncationAnalyticClass
open MumfordUpstream.ComplexConstantSectionPullback
open MumfordUpstream.ComplexDerivedGlobalRestriction
open MumfordUpstream.ComplexSheafPushforwardComparison
open MumfordUpstream.ExactDerivedPlusFullComparison
open Mumford.DeligneIntersectionComplex
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.FiltrationExtension
open OAI.AlgebraicGeometry.Comparison.Betti.ShiftedHomSquare
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3400000

private abbrev V := ModuleCat.{0} ℂ
private abbrev S := ConstantSheafSections.ComplexSheaves
private abbrev T (Z : Over complexBase) := TopCat.of Z.left
private abbrev Γ (Z : Over complexBase) := sections (T Z)

local instance : HasDerivedCategory.{1} V := HasDerivedCategory.standard _
local instance (Z : TopCat.{0}) : HasDerivedCategory.{1} (S Z) := HasDerivedCategory.standard _
local instance (Z : TopCat.{0}) : (sections Z).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology Z) V).right_adjoint_additive

variable {X Y : Over complexBase} (j : X ⟶ Y) [IsOpenImmersion j.left]
  [IsIntegral X.left] [IsIntegral Y.left] [Smooth X.hom] [Smooth Y.hom]
  [MetrizableSpace (schemeComplexPoints X)] [MetrizableSpace (schemeComplexPoints Y)]

private abbrev f : T X ⟶ T Y := j.left.base
private abbrev L := inverse (f j)
private abbrev adj := TopologicalSheafPullback.sheafImageAdjunction (f j)

/-- The coefficient map is the ordinary pullback of regular differential
forms on the given open immersion. -/
def algebraicTruncationOpenPullback (r : ℕ) :
    (L j).mapCochainComplexPlus.obj (algebraicTruncationPlus Y r) ⟶ algebraicTruncationPlus X r :=
  ⟨Algebraic.TruncatedPullback.algebraicTruncatedPullbackInt j r⟩

def algebraicTruncationOpenDirectMap (r : ℕ) :=
  directAdjointCochainMap (f j) (L j) (adj j) (algebraicTruncationOpenPullback j r)

private theorem transportedAlgebraicTruncation (n r : ℕ) (a : algebraicTruncatedCohomology Y n r) :
    transport (L j).mapDerivedCategory
      (exactFullSingleIso (L j) (sectionsConstantPullbackIso (f j) (L j) (adj j)))
      (fullCochainComparison (L j) (algebraicTruncationOpenPullback j r)) a =
    restrictedTruncation j n r a := by
  rw [fullCochainComparison_eq]
  unfold restrictedTruncation
  rw [Algebraic.TruncatedOpenCohomology.openAlgebraicTruncatedHypercohomologyEquiv_apply]
  simp only [transport,DisjointDerivedHom.inverseImageHypercohomologyMap,LinearMap.coe_mk,
    AddHom.coe_mk,ShiftedHom.map,Functor.map_comp,Category.assoc]
  rfl

/-- Evaluating the algebraic class on the constant section one commutes
with restriction to the actual open, through its direct image. -/
theorem evaluateAlgebraicTruncation_open (n r : ℕ) (a : algebraicTruncatedCohomology Y n r) :
    constantGlobalUnit (T Y) ≫ derivedConstantSectionClass (Γ Y) (algebraicTruncationPlus Y r) n a ≫
      (DerivedCategory.Plus.homologyFunctor V n).map
        (complexGlobalPushforwardMap (f j) (algebraicTruncationOpenDirectMap j r)) =
      constantGlobalUnit (T X) ≫ derivedConstantSectionClass (Γ X) (algebraicTruncationPlus X r) n
        (restrictedTruncation j n r a) := by
  let C := algebraicTruncationPlus Y r
  let d := algebraicTruncationOpenPullback j r
  let u := (L j).rightDerivedFunctorPlusUnit.app C
  let : IsIso u := isIso_rightDerivedUnit_of_exact (L j) C
  have hu : (rightUnitIso (L j)).inv.app C = inv u := by
    apply (cancel_epi u).mp
    exact ((rightUnitIso (L j)).app C).hom_inv_id.trans (IsIso.hom_inv_id u).symm
  have h : (derivedSectionsPullback (f j) (L j) (adj j)).app (DerivedCategory.Plus.Q.obj C) ≫
      (Γ X).rightDerivedFunctorPlus.map (inv u ≫ DerivedCategory.Plus.Q.map d) =
      complexGlobalPushforwardMap (f j) (algebraicTruncationOpenDirectMap j r) :=
    derivedAdjointCochainMap_global (f j) (L j) (adj j) d
  have hd : plusCochainComparison (L j) d = inv u ≫ DerivedCategory.Plus.Q.map d :=
    congrArg (· ≫ DerivedCategory.Plus.Q.map d) hu
  let e := constantGlobalUnit (T Y) ≫ derivedConstantSectionClass (Γ Y) C (n : ℤ) a
  have h' := congrArg (fun g => e ≫ (DerivedCategory.Plus.homologyFunctor V (n : ℤ)).map g)
    ((congrArg (fun g => (derivedSectionsPullback (f j) (L j) (adj j)).app
      (DerivedCategory.Plus.Q.obj C) ≫ (Γ X).rightDerivedFunctorPlus.map g) hd).trans h)
  have hEval := (evaluatePullbackClass (f j) (L j) (adj j) d a).trans
    (congrArg (fun α => constantGlobalUnit (T X) ≫ derivedConstantSectionClass (Γ X)
      (algebraicTruncationPlus X r) n α) (transportedAlgebraicTruncation j n r a))
  simpa only [e,d,C,Category.assoc] using (h'.symm.trans (by
    simpa only [e,d,C,Category.assoc] using hEval))

local instance : HasDerivedCategory.{1} AddCommGrpCat.{0} := HasDerivedCategory.standard _
local instance (Z : TopCat.{0}) : HasDerivedCategory.{1} (TopCat.Sheaf AddCommGrpCat.{0} Z) :=
  HasDerivedCategory.standard _

/-- Forgetting complex coefficients preserves the readout of the
ordinary algebraic truncated class on the actual open. -/
theorem evaluateAlgebraicTruncation_open_underlying (n r : ℕ) (a : algebraicTruncatedCohomology Y n r) :
    (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{0} n).map
      (additiveGlobalPushforwardMap (f j) (algebraicTruncationOpenDirectMap j r))
      ((complexUnderlyingHypercohomologyIso (T Y) (algebraicTruncationPlus Y r) n).hom
        (algebraicTruncationGlobalValue Y n r a)) =
      (complexUnderlyingHypercohomologyIso (T X) (algebraicTruncationPlus X r) n).hom
        (algebraicTruncationGlobalValue X n r (restrictedTruncation j n r a)) := by
  apply complexUnderlyingHypercohomologyIso_pushforward_readout (f j)
    (algebraicTruncationOpenDirectMap j r) n (algebraicTruncationGlobalValue Y n r a)
    (algebraicTruncationGlobalValue X n r (restrictedTruncation j n r a))
  simpa only [algebraicTruncationGlobalValue,ConcreteCategory.comp_apply] using
    ConcreteCategory.congr_hom (evaluateAlgebraicTruncation_open j n r a) (1 : ℂ)

#print axioms evaluateAlgebraicTruncation_open
#print axioms evaluateAlgebraicTruncation_open_underlying

end
end MumfordUpstream.AlgebraicTruncationDerivedOpen
