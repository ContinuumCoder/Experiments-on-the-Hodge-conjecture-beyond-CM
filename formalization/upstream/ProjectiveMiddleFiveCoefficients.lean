import MumfordUpstream.PureClosedTwistedNative
import MumfordUpstream.WedgeFiveTwoComm
import MumfordUpstream.PointwisePrimitiveMiddleFive
import MumfordUpstream.ProjectiveMetricWedge
import MumfordUpstream.NativePureHarmonicClass
import MumfordUpstream.PrimitiveMiddleAmpleReduction

/-! Kähler wedge and Hodge purity in degree-five metric coordinates. -/

namespace Mumford.Betti

open CategoryTheory
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.Conjugation.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.KahlerProjective.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.OrthonormalKahlerForm.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.ProjectiveCurvatureIntegration.CM.Construction
open OAI.AlgebraicTopology.Kunneth.CovectorWedge.Constructions
open OAI.AlgebraicTopology.Kunneth.ManifoldWedge.Constructions
open OAI.AlgebraicTopology.Kunneth.ProjectiveCupPurity.Constructions
open OAI.AlgebraicTopology.Products.CupCohomology
open OAI.Analysis.DifferentialForms.Manifold.Algebra
open OAI.Analysis.DifferentialForms.Manifold.Bidegree
open OAI.Analysis.DifferentialForms.Manifold.ManifoldDeRham
open OAI.Analysis.HodgeTheory.Decomposition.AdjointAlgebra.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.Core.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.MetricFiber.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.ProjectiveFormMetric.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.SmoothHarmonic.Constructions
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Line.Bundles
open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Intrinsic.ChernClasses

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6500
set_option maxHeartbeats 4400000

def rotationCharacter {n : ℕ} (i : Bidegree n) : ℂ :=
  Complex.I ^ i.val.1 * (-Complex.I) ^ i.val.2

theorem rotationCharacter_ne_zero {n : ℕ} (i : Bidegree n) :
    rotationCharacter i ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) (pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero))

theorem metricCoordinate_pureRotation (X : Variety) (n : ℕ) (i : Bidegree n)
    (a : ProjectiveForms X n) (ha : a ∈ projectivePureForms X n i)
    (e : OpenPartialHomeomorph X.analyticSpace X.analyticModel)
    (he : e ∈ atlas X.analyticModel X.analyticSpace) (y : X.analyticModel) (hy : y ∈ e.target)
    (v : Fin n → ProjectiveMetricFiber X e he y hy) :
    let A := metricCoordinateForm X e he y hy n (a.val.inChart e y)
    A (fun j => Complex.I • v j) = rotationCharacter i * A v := by
  rcases i with ⟨⟨p,q⟩,hpq⟩
  change p+q=n at hpq
  subst n
  have h := (mem_projectivePureForms_chart X (p+q) ⟨(p,q),rfl⟩ a).mp ha e he y hy
  change HasBidegree X.analyticModel p q (a.val.inChart e y) at h
  let F := projectiveMetricFiberEquiv X e he y hy
  have hI := h (Units.mk0 Complex.I Complex.I_ne_zero) (fun j => F (v j))
  change a.val.inChart e y (fun j => F (Complex.I • v j)) =
    rotationCharacter (⟨(p,q),rfl⟩ : Bidegree (p+q)) * a.val.inChart e y (fun j => F (v j))
  simpa only [map_smul, rotationCharacter, bidegreeCharacter, Units.val_mk0, Complex.star_def,
    Complex.conj_I] using hI

theorem metricCoordinate_conjugate (X : Variety) (n : ℕ)
    (a : manifoldClosedForms X.analyticModel X.analyticSpace n)
    (e : OpenPartialHomeomorph X.analyticSpace X.analyticModel)
    (he : e ∈ atlas X.analyticModel X.analyticSpace) (y : X.analyticModel) (hy : y ∈ e.target)
    (v : Fin n → ProjectiveMetricFiber X e he y hy) :
    metricCoordinateForm X e he y hy n ((conjugateClosedForm a).val.val.inChart e y) v =
      star (metricCoordinateForm X e he y hy n (a.val.val.inChart e y) v) := by
  change (conjugateRawForm a.val.val).inChart e y _ = _
  rw [conjugateRawForm_inChart]
  rfl

theorem metricCoordinate_wedge_fubiniStudy_zero (X : Variety)
    (a : ProjectiveForms X 5) (hW : manifoldWedge (p := 5) (q := 2) a (fubiniStudyClosedForm X).val = 0)
    (e : OpenPartialHomeomorph X.analyticSpace X.analyticModel)
    (he : e ∈ atlas X.analyticModel X.analyticSpace) (y : X.analyticModel) (hy : y ∈ e.target) :
    covectorWedge (p := 2) (q := 5) (projectiveMetricKahlerCovector X e he y hy)
      (metricCoordinateForm X e he y hy 5 (a.val.inChart e y)) = 0 := by
  rw [← covectorWedge_five_two_comm (metricCoordinateForm X e he y hy 5 (a.val.inChart e y))]
  have h := congrArg (fun f : ProjectiveForms X 7 =>
    metricCoordinateForm X e he y hy 7 (f.val.inChart e y)) hW
  change metricCoordinateForm X e he y hy (5+2)
      ((rawManifoldWedge (p := 5) (q := 2) a.val (fubiniStudyClosedForm X).val.val).inChart e y) =
    metricCoordinateForm X e he y hy 7 ((0 : RawManifoldForm X.analyticModel X.analyticSpace 7).inChart e y) at h
  rw [rawManifoldWedge_inChart, RawManifoldForm.inChart_zero] at h
  change metricCoordinateForm X e he y hy (5+2)
      (covectorWedge (a.val.inChart e y) ((fubiniStudyClosedForm X).val.val.inChart e y)) =
    metricCoordinateForm X e he y hy 7 0 at h
  rw [metricCoordinateForm_zero, metricCoordinateForm_covectorWedge X e he y hy 5 2] at h
  exact h


#print axioms metricCoordinate_pureRotation
#print axioms metricCoordinate_conjugate
#print axioms metricCoordinate_wedge_fubiniStudy_zero

end
end Mumford.Betti
