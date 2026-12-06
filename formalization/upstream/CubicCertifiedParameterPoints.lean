import MumfordUpstream.CubicCertifiedParameterRing
import OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

/-! The specified scalar configurations map continuously to the analytic points of the coefficient scheme. -/

namespace MumfordUpstream.CubicAmbientTopology

open AlgebraicGeometry CategoryTheory
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

def certifiedParameterPoint (q : CertifiedCubicPlaneParameter) :
    schemeComplexPoints (affineSchemeOver ℂ CertifiedFrameRing) :=
  affineSchemePointHomeomorph CertifiedFrameRing (certifiedFrameEvalAlg q)

theorem continuous_certifiedParameterPoint : Continuous certifiedParameterPoint := by
  apply (affineSchemePointHomeomorph CertifiedFrameRing).continuous.comp
  apply (affineComplexPoints.continuous_iff _).mpr
  exact certifiedFrameEval_continuous

theorem continuous_certifiedParameterPoint_underlying :
    Continuous (schemeComplexPoints.underlying ∘ certifiedParameterPoint) :=
  schemeComplexPoints.continuous_underlying.comp continuous_certifiedParameterPoint

/-- Read the seventeen original affine coordinates from an analytic character. -/
def certifiedParameterReadout (x : schemeComplexPoints (affineSchemeOver ℂ CertifiedFrameRing)) : CubicPlaneParameter :=
  let e := (affineSchemePointHomeomorph CertifiedFrameRing).symm x
  (fun i j => e (certifiedFrameCoordinate (.inl (i,j))), e (certifiedFrameCoordinate (.inr ())))

theorem continuous_certifiedParameterReadout : Continuous certifiedParameterReadout := by
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (affineComplexPoints.continuous_eval (certifiedFrameCoordinate (.inl (i,j)))).comp
      (affineSchemePointHomeomorph CertifiedFrameRing).symm.continuous
  · exact (affineComplexPoints.continuous_eval (certifiedFrameCoordinate (.inr ()))).comp
      (affineSchemePointHomeomorph CertifiedFrameRing).symm.continuous

@[simp] theorem certifiedParameterReadout_point (q : CertifiedCubicPlaneParameter) :
    certifiedParameterReadout (certifiedParameterPoint q) = q.val := by
  unfold certifiedParameterReadout certifiedParameterPoint
  rw [Homeomorph.symm_apply_apply]
  apply Prod.ext
  · funext i j
    exact certifiedFrameEval_coordinate q (.inl (i,j))
  · exact certifiedFrameEval_coordinate q (.inr ())

#print axioms continuous_certifiedParameterPoint
#print axioms continuous_certifiedParameterPoint_underlying
#print axioms continuous_certifiedParameterReadout
#print axioms certifiedParameterReadout_point

end
end MumfordUpstream.CubicAmbientTopology
