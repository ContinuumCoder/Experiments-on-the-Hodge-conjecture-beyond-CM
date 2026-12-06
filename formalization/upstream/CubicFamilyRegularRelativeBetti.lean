import MumfordUpstream.CubicRegularAmbientBetti
import MumfordUpstream.CubicFamilyIntrinsicIH
import MumfordUpstream.CubicFamilyDerivedSupportDeck
import MumfordUpstream.CubicFamilyRegularOrientationDeck

/-! Restriction to the actual regular ambient pair preserves the
relative Betti groups in the relevant range, equivariantly. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory Set TopologicalSpace
open Mumford.CubicPlaneConfiguration
open MumfordUpstream.CubicRegularAmbient MumfordUpstream.RelativeSupportPullback
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

private abbrev X := ambientTop
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev P (q : CubicPlaneParameter) : Set X := range (movingSectionAmbientPoint q.rows q.2)
private abbrev V (q : CubicPlaneParameter) := cubicFamilyComplement q
private abbrev U (q : CubicPlaneParameter) := cubicFamilyAmbientRegular q
private abbrev Y (q : CubicPlaneParameter) := cubicFamilyAmbientRegularTop q
private abbrev j (q : CubicPlaneParameter) : Y q ⟶ X := (U q).inclusion'
private abbrev e : X ⟶ X := (TopCat.isoOfHomeo ambientSignHomeomorphism).hom
private abbrev g (q : CubicPlaneParameter) : Y q ⟶ Y q := (TopCat.isoOfHomeo (cubicFamilyAmbientRegularDeck q)).hom
private abbrev W (q : CubicPlaneParameter) : Set (Y q) := j q ⁻¹' (V q : Set X)
private abbrev he (q : CubicPlaneParameter) : MapsTo e (V q : Set X) (V q : Set X) :=
  cubicFamilyAmbientDeck_mapsTo_complement q
private theorem hg (q : CubicPlaneParameter) : MapsTo (g q) (W q) (W q) :=
  fun _ hx => he q hx

def cubicFamilyRelativeBettiRestrict (q : CubicPlaneParameter) (n : ℕ) :=
  relativeSingularCohomologyMap Q (j q) (A := W q) (B := (V q : Set X)) (fun _ hx => hx) n

def cubicFamilyRegularRelativeDeck (q : CubicPlaneParameter) (n : ℕ) :=
  relativeSingularCohomologyMap Q (g q) (hg q) n

/-- In degrees below nine, deleting the two actual singular sections
induces an isomorphism on the relative cohomology of the moving cubic. -/
theorem cubicFamilyRelativeBettiRestrict_isIso (q : CubicPlaneParameter)
    (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) = P q) (n : ℕ) (hn : n < 9) :
    IsIso (cubicFamilyRelativeBettiRestrict q n) := by
  have hPoints : P q ⊆ cubicAnalyticLocus (coefficients q.rows q.2) := by
    intro x hx chart hChart
    exact ((mem_cubicProjectiveJacobianLocus _ x).mp (hJ.symm ▸ hx) chart hChart).1
  have hV : V q ≤ U q := cubicFamilyComplement_le_regular q hPoints
  exact RelativeTripleLift.relativeClass_restrict_isIso_of_support_isZero Q X (fun _ hx => hV hx) n
    (ambientFiniteSupportRelative_isZero (P q) (finite_range _) n (by omega))
    (ambientFiniteSupportRelative_isZero (P q) (finite_range _) (n+1) (by omega))

/-- Restriction commutes with the geometric pullbacks on both
relative Betti groups. -/
theorem cubicFamilyRelativeBettiRestrict_deck (q : CubicPlaneParameter) (n : ℕ) :
    cubicFamilyRelativeDeck q n ≫ cubicFamilyRelativeBettiRestrict q n =
      cubicFamilyRelativeBettiRestrict q n ≫ cubicFamilyRegularRelativeDeck q n := by
  let hj : MapsTo (j q) (W q) (V q : Set X) := fun _ hx => hx
  change relativeSingularCohomologyMap Q e (he q) n ≫ relativeSingularCohomologyMap Q (j q) hj n =
    relativeSingularCohomologyMap Q (j q) hj n ≫ relativeSingularCohomologyMap Q (g q) (hg q) n
  rw [relativeSingularCohomologyMap_comp Q (j q) e hj (he q),
    relativeSingularCohomologyMap_comp Q (g q) (j q) (hg q) hj]
  exact relativeMap_congr (cubicFamilyAmbientRegularDeck_square q) _ _ n

#print axioms cubicFamilyRelativeBettiRestrict_isIso
#print axioms cubicFamilyRelativeBettiRestrict_deck

end
end MumfordUpstream.CubicAmbientTopology
