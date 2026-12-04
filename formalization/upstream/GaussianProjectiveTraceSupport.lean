import MumfordUpstream.GaussianDeletedFibreCover
import MumfordUpstream.GaussianQuotientRationalConnectivity

/-! Boundary divisors of the actual marked Gaussian model and the
projection to the five degree-one factors. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Set
open Mumford.Betti Mumford.Cubic
open Mumford.Coniveau (geometricConiveau ProjectiveBoundaryLocalizationDegreeFive)
open MumfordUpstream.GaussianAuxiliaryCurves MumfordUpstream.GaussianWeierstrassScheme
open OAI.AlgebraicTopology.Cohomology.Singular
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p)

abbrev GaussianMarkedRestrictionCorrections (g : ℂ[X]) : Prop :=
  ∀ b : Y.odd, ∃ a ∈ geometricConiveau Y.W 2 5,
    Functor.singularCohomologyPullback (ModuleCat.of ℚ ℚ)
      (gaussianPrincipalMarkedInclusion Y g ≫ (gaussianPrincipalTotalOpen Y g).inclusion') 5 (b.val - a) = 0

/-- Resolve the actual omitted fibres, use their marked affine charts
to distinguish the components needing coniveau one, and apply the
projected trace to the corrected classes. -/
theorem gaussianTrace_odd_le_of_projectiveBoundary
    (hp : Function.Injective p) (G : GaussianEquivariantTraceGraph p hp Y)
    (D : CompactSNCBoundary Y.W Y.openChart)
    (fibreResolutions : ClassicalProjectiveCurveFibreResolutions)
    (fano : SmoothQuarticDoubleSolidModel) (ghs : RationalConnectivityFromAffineGeneralFibres)
    (BS : RationalConnectivityConiveauThree) (moving : GeometricConiveauPullback)
    (localization : ProjectiveBoundaryLocalizationDegreeFive) (g : ℂ[X]) (hg : g ≠ 0)
    (corrections : GaussianMarkedRestrictionCorrections Y g)
    (proj : Module.End ℚ ((gaussianCompactBettiProduct p hp).rationalCohomology 5))
    (hAdj : ∀ a b, pairing _ 5 5 G.productDimension (proj a) b = pairing _ 5 5 G.productDimension a (proj b))
    (hRange : proj.range = Submodule.span ℚ (range
      (fiveFactorCup (gaussianCompactFactor p hp) (gaussianCompactFactorProjection p hp)))) :
    Y.odd.map G.trace ≤ geometricConiveau (gaussianCompactBettiProduct p hp) 2 5 ⊔ proj.ker := by
  have hW : Y.W.complexDimension = 5 := by have h := G.quotientDimension; omega
  obtain ⟨V⟩ := exists_gaussianVerticalCover Y fibreResolutions BS g hg hW
    (gaussianActualNonzeroFibre_model_rationallyConnected Y fano ghs hp)
  apply gaussianTrace_odd_le_of_markedCorrections Y g hp G D V moving localization proj proj hAdj _ corrections
  intro a
  rw [← hRange]
  exact LinearMap.mem_range_self proj a

#print axioms gaussianTrace_odd_le_of_projectiveBoundary

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
