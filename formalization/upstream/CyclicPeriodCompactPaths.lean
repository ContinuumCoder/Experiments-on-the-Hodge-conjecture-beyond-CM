import MumfordUpstream.CyclicPeriodCompactAnalytic
import MumfordUpstream.CyclicPeriodUnbranchedComplexPoints
import MumfordUpstream.CyclicPeriodSingularWords
import Mumford.CyclicPeriodPathReversal

/-! The period paths as ordinary singular chains on the proper normalization. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

/-- The very coordinates used in the path integrals are complex points of
the specified open of the proper normalization. -/
def compactPeriodOpenCoordinateHomeomorph :
    unbranchedCover b p ≃ₜ (compactPeriodUnbranchedPointSet b p hp) :=
  (unbranchedCoverSchemeHomeomorph b p).symm.trans
    (compactPeriodUnbranchedPointHomeomorph b p hp)

def compactPeriodPathInclusion :
    TopCat.of (unbranchedCover b p) ⟶ TopCat.of (schemeComplexPoints (compactPeriodOver b p hp)) :=
  TopCat.ofHom ⟨fun x => (compactPeriodOpenCoordinateHomeomorph b p hp x).val,
    continuous_subtype_val.comp (compactPeriodOpenCoordinateHomeomorph b p hp).continuous⟩

theorem compactPeriodPathInclusion_eq_pointMap (x : unbranchedCover b p) :
    compactPeriodPathInclusion b p hp x =
      schemeComplexPoints.map (compactPeriodUnbranchedOpenOver b p hp)
        ((unbranchedCoverSchemeHomeomorph b p).symm x) := rfl

theorem compactPeriodPathInclusion_isOpenEmbedding :
    Topology.IsOpenEmbedding (compactPeriodPathInclusion b p hp) := by
  change Topology.IsOpenEmbedding (fun x => (compactPeriodOpenCoordinateHomeomorph b p hp x).val)
  exact ((compactPeriodUnbranchedPointSet_isOpen b p hp).isOpenEmbedding_subtypeVal).comp
    (compactPeriodOpenCoordinateHomeomorph b p hp).isOpenEmbedding

/-- The actual closed-word chain is a rational singular homology class in
the complex-point space of the algebraic normalization. -/
def compactPeriodWordClass (W : ClosedPeriodWord b p) :
    (Evaluation.singularScalarChains (R := ℚ)
      (TopCat.of (schemeComplexPoints (compactPeriodOver b p hp)))).homology 1 :=
  W.singularClass (compactPeriodPathInclusion b p hp)

#print axioms compactPeriodPathInclusion_isOpenEmbedding
#print axioms compactPeriodWordClass

end

end MumfordUpstream.CyclicPeriodCompactCurve
