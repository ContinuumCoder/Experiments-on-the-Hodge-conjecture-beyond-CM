import MumfordUpstream.CubicMovingSaitoGeometry
import MumfordUpstream.CanonicalPointIdealPoleTerms
import MumfordUpstream.GaussianCofiniteCubicFibres

/-! The actual filtered de Rham model on every certified moving cubic,
and its application on the nonempty principal open of the Gaussian family. -/

namespace MumfordUpstream.ProjectiveHypersurfaceFilteredPoles

open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial Set
open Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.CubicDivisorTransition
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicAnalyticJets
open MumfordUpstream.CubicAmbientSeparation
open MumfordUpstream.CubicAlgebraicDivisorGlobal MumfordUpstream.CubicWitnessIrreducible
open MumfordUpstream.FilteredHolomorphicBettiRealization
open MumfordUpstream.SaitoAlgebraicBettiLocalization MumfordUpstream.GaussianCompactCubicChart
open MumfordUpstream.GaussianAuxiliaryCurves
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

private abbrev Compl (q : CubicPlaneParameter) := (Opens.toTopCat ambientTop).obj (movingCubicComplement q)

local instance movingComplementCharts (q : CubicPlaneParameter) : ChartedSpace Model (Compl q) :=
  inferInstanceAs (ChartedSpace AmbientModel (↥(movingCubicComplement q)))

local instance movingComplementManifold (q : CubicPlaneParameter) : IsManifold 𝓘(ℂ, Model) ∞ (Compl q) :=
  inferInstanceAs (IsManifold 𝓘(ℂ, AmbientModel) ∞ (↥(movingCubicComplement q)))

local instance movingComplementMetrizable (q : CubicPlaneParameter) : MetrizableSpace (Compl q) := by
  let : MetrizableSpace CompactAmbient := compactAmbient_metrizableSpace
  change MetrizableSpace (↥(movingCubicComplement q))
  infer_instance

private abbrev JacobianWitness (q : CubicPlaneParameter) :=
  cubicProjectiveJacobianLocus (coefficients q.rows q.2) = movingMarks q

def movingPointIdealPoleTerms (q : CubicPlaneParameter) (hJ : JacobianWitness q) :
    PointIdealPoleTerms ambientTop (movingCubicComplement q) (movingCubicDivisorAtlas q) (movingMarks q) :=
  canonicalPointIdealPoleTerms (movingCubicDivisorAtlas q) (movingCubic_marked_chart_value_derivative q hJ)

/-- The degree-five Betti map from the degree-four filtered terms is
the native holomorphic comparison on the actual moving complement. -/
def movingPointIdealFilteredBettiMap (q : CubicPlaneParameter) (hJ : JacobianWitness q) :=
  ((movingPointIdealPoleTerms q hJ).filteredPresentation (canonicalPointIdealOrdinaryComparison
    ambientTop (movingCubicComplement q) ambientForms_six_isZero)).bettiMap ambientTop (movingCubicComplement q) 5

/-- The retained uniform point-ideal filtered comparison applies to
every actual moving cubic on the certified two-section integral locus. -/
theorem movingCubic_filteredDR_of_point_ideals (q : CertifiedCubicPlaneParameter)
    (hJ : JacobianWitness q.val) [IsReduced (cubicDivisorScheme (coefficients q.val.rows q.val.2))]
    (I : LocalHodgeIdealReadout) (hNewton : NewtonHodgeIdealFormula I) (hCov : HodgeIdealCoordinateInvariance I)
    (L : HodgeFiltrationReadout) (hDR : SaitoPointIdealFilteredDeRham I L) :
    L.onComplement (movingCubicAlgebraicPair q.val) 5 4 = (movingPointIdealFilteredBettiMap q.val hJ).hom.range :=
  hDR (movingCubicAlgebraicPair q.val) (movingCubicAlgebraicPair_smoothProjectiveHypersurface q.val)
    (movingCubicDivisorAtlas q.val) (movingMarks q.val) (movingMarks_finite q.val) (movingMarks_on_divisor q.val hJ)
    (movingCubic_chartEquations q.val) (movingCubic_smoothAwayFromMarks q.val hJ)
    (movingCubic_pointHodgeIdealPattern q I hNewton hCov) (movingPointIdealPoleTerms q.val hJ) ambientForms_six_isZero

/-- The original Gaussian parameter admits one period restriction and
then a finite exceptional set outside which the actual moving models
have their explicit filtered de Rham descriptions. -/
theorem exists_gaussianCofiniteCubicFilteredDeRham
    (I : LocalHodgeIdealReadout) (hNewton : NewtonHodgeIdealFormula I) (hCov : HodgeIdealCoordinateInvariance I)
    (L : HodgeFiltrationReadout) (hDR : SaitoPointIdealFilteredDeRham I L) :
    ∃ r : PeriodBranchRestriction, ∀ t : CubicBranchParameter, r.certifies t →
      ∃ bad : Set ℂ, bad.Finite ∧ ∀ c ∉ bad,
        let q := gaussianCubicParameter t.points c
        c ≠ 0 ∧ Function.Injective t.points ∧ q ∈ certifiedCubicPlaneParameters ∧
          IsIntegral (cubicDivisorScheme (coefficients q.rows q.2)) ∧
          ∃ hJ : JacobianWitness q,
            L.onComplement (movingCubicAlgebraicPair q) 5 4 = (movingPointIdealFilteredBettiMap q hJ).hom.range := by
  obtain ⟨d,hd,hD⟩ := exists_branchIntegralTwoSection_Newton_principalOpen
  obtain ⟨r,hR⟩ := exists_periodBranchRestriction_of_jointPrincipalOpen d hd
  refine ⟨r,fun t ht => ?_⟩
  obtain ⟨bad,hbad,hout⟩ := (hR t ht).2 2 (by decide)
  refine ⟨bad,hbad,fun c hc => ?_⟩
  obtain ⟨hc₀,hP⟩ := hout c hc
  let u : CubicBranchParameter := Sum.elim t.points (fun _ => c ^ 2)
  change eval u d ≠ 0 at hP
  obtain ⟨hp,hC,hJ,hI⟩ := hD u hP
  let hZ := cubicDivisorScheme_isIntegral_of_chartQuotients (coefficients u.rows u.gamma)
    (fun b => chartHomogeneousQuotient_isDomain_of_test _ b (hI b))
  let q : CertifiedCubicPlaneParameter := ⟨u.toPlaneParameter,hC⟩
  let _ : IsIntegral (cubicDivisorScheme (coefficients q.val.rows q.val.2)) := hZ
  exact ⟨hc₀,hp,hC,hZ,hJ,movingCubic_filteredDR_of_point_ideals q hJ I hNewton hCov L hDR⟩

#print axioms movingPointIdealFilteredBettiMap
#print axioms movingCubic_filteredDR_of_point_ideals
#print axioms exists_gaussianCofiniteCubicFilteredDeRham

end
end MumfordUpstream.ProjectiveHypersurfaceFilteredPoles
