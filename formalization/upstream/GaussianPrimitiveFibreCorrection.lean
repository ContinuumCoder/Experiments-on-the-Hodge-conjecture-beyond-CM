import MumfordUpstream.GaussianFibreGysinSelfIntersection
import MumfordUpstream.PrimitiveFibreGysin
import MumfordUpstream.FibreLefschetzRestriction
import MumfordUpstream.CurveMovingDivisorConiveau
import MumfordUpstream.CurveInvariantAmpleClass

/-! The degree-five fibre correction from the primitive pairing on the
compact Gaussian fivefold. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Polynomial
open Mumford.Cubic Mumford.Betti
open Mumford.Coniveau (geometricConiveau)
open Mumford.GeometricCorrespondences (rationalCycleClass_mem_hodge)
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.AbelianModuli
open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily
open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Intrinsic.ChernClasses
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000

private abbrev B := compactPeriodParameterLine

/-- The compact degree-five fibre restriction has an odd lift of
coniveau two. The ample cup class restricts from degree three by the
middle primitive Hodge–Riemann relation on the total space. -/
theorem exists_gaussianFibreEdgeCorrection_of_primitiveHodgeRiemann
    {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) (g : ℂ[X])
    (hW : Y.W.complexDimension = 5)
    (hR : ∀ (L : HilbertConstruction.Line.Bundles.LineBundle Y.W.carrier), L.IsAmple →
      PrimitiveMiddleHodgeRiemannFive Y.W hW (lineBundleChernClass Y.W.presentation L))
    (hChart : ContractibleProductChartBasis (gaussianPrincipalRestrictedMap Y g))
    (s : schemeComplexPoints B) (hs : schemeComplexPoints.underlying s ∈ (gaussianPrincipalParameterOpen g).opensRange)
    (F : Variety) (hF : F.complexDimension = 4) (e : F.toOver ≅ actualComplexFibre Y.parameter s)
    (hN : geometricConiveau Y.W 1 3 = ⊤)
    (x : Y.W.rationalCohomology 5) (hOdd : pullback Y.sign 5 x = -x) :
    let j := e.hom ≫ complexFibreProjection Y.parameter s
    ∃ y ∈ geometricConiveau Y.W 2 5, pullback Y.sign 5 y = -y ∧ pullback j 5 y = pullback j 5 x := by
  intro j
  let r := complexFibreEnd Y.parameter s Y.sign Y.signParameter
  let dF := e.hom ≫ r ≫ e.inv
  have hr : r ≫ complexFibreProjection Y.parameter s = complexFibreProjection Y.parameter s ≫ Y.sign :=
    Over.OverMorphism.ext (complexFibreEnd_fst Y.parameter s Y.sign Y.signParameter)
  have hj : j ≫ Y.sign = dF ≫ j := by
    unfold dF
    simp only [j, Category.assoc, Iso.inv_hom_id_assoc]
    rw [hr]
  obtain ⟨L, hL, hFixed, hAlg⟩ := exists_invariantAmpleChernClass Y.W Y.sign Y.signSquare
  let c := lineBundleChernClass Y.W.presentation L
  have hc : Y.W.rationalCohomologyInclusion 2 c ∈ Y.W.pureBettiSubspace 1 1 := by
    obtain ⟨α, hα, hPure, _, _⟩ := AmpleChernPositive.ampleChern_positive_representative Y.W L hL
    exact (Y.W.isRationalHodgeClass_iff 1 c).mpr ⟨α,
      (OAI.Analysis.DifferentialForms.Manifold.CovectorAction.hasManifoldBidegree_iff_tangentBidegree _).mp
        hPure, hα⟩
  have hPrim (b : F.rationalCohomology 3) :
      OAI.AlgebraicTopology.Products.CupCohomology.singularCohomologyCup (R := ℚ)
        (TopCat.of Y.W.analyticSpace) 5 2 (pushforward j 3 5 5 (by omega) (by omega) b) c = 0 →
      pushforward j 3 5 5 (by omega) (by omega) b = 0 :=
    pushforward_three_eq_zero_of_primitive_of_fibreSelfIntersection hW hF j c hc (hR L hL) b
      (gaussianFibre_pullback_pushforward_eq_zero Y g hChart s hs F e 3 5 5 (by omega) (by omega) b)
  obtain ⟨a, ha⟩ := exists_lefschetzLift_of_noPrimitiveGysinImage hW hF j c hPrim x
  have hCup (v : Y.W.rationalCohomology 3) : cupAmple Y.W c v ∈ geometricConiveau Y.W 2 5 :=
    cup_algebraicDivisor_mem_coniveau_two c hAlg (by rw [hN]; exact Submodule.mem_top)
  exact exists_oddConiveauTwo_lift_of_lefschetzRestriction j Y.sign dF Y.signSquare hj c hFixed
    hCup x hOdd a ha

#print axioms exists_gaussianFibreEdgeCorrection_of_primitiveHodgeRiemann

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
