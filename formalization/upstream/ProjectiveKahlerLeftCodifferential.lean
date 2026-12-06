import MumfordUpstream.ProjectiveKahlerLeftWedge
import MumfordUpstream.CurveLefschetzExteriorSymbols
import OAI.AlgebraicTopology.Kunneth.ManifoldWedge
import OAI.Analysis.HodgeTheory.Decomposition.ChartCoefficientFaithful
import OAI.Analysis.HodgeTheory.Decomposition.ProjectiveKahlerCommutator

/-! The codifferential of the wedge with the projective Kähler form,
computed by the genuine covariant metric trace in a projective chart. -/

namespace Mumford.Betti

open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.EuclideanMetric.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.KahlerFormParallel.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.ProjectiveCurvatureIntegration.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.VarietyMetric.CM.Construction
open OAI.AlgebraicTopology.Kunneth.CovectorWedge.Constructions
open OAI.AlgebraicTopology.Kunneth.ManifoldWedge.Constructions
open OAI.AlgebraicTopology.Kunneth.WedgeAlgebra.Constructions
open OAI.Analysis.DifferentialForms.Manifold.Algebra
open OAI.Analysis.DifferentialForms.Manifold.Basic
open OAI.Analysis.HodgeTheory.Decomposition.AdjointAlgebra.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.ChartCoefficientFaithful.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.CovectorSymbolAction.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.EuclideanForms.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.KoszulConnection.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.ProjectiveKahlerCommutator.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.ProjectiveConnection.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.ProjectiveCovariantCodifferential.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.ProjectiveCovectorConnection.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.SymbolDifferential.Constructions

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2500
set_option maxHeartbeats 2300000

private def leftWedgeTraceTerm (X : Variety)
    (e : OpenPartialHomeomorph X.analyticSpace X.analyticModel) (n : ℕ)
    (a : SmoothManifoldForm X.analyticModel X.analyticSpace (n + 1)) (z : varietyEuclideanModel X)
    (i : Fin (Module.finrank ℝ (varietyEuclideanModel X))) :
    FormValue (varietyEuclideanModel X) n :=
  exteriorContraction n
    (bilinearMetricSharp (varietyEuclideanMetric X e z)
      ((stdOrthonormalBasis ℝ (varietyEuclideanModel X)).toBasis.coord i).toContinuousLinearMap)
    (projectiveFormCovariantDerivative X e (n + 1) a z
      (stdOrthonormalBasis ℝ (varietyEuclideanModel X) i))

private theorem euclideanChartForm_codifferential_eq_trace (X : Variety)
    [MeasurableSpace X.analyticSpace] [BorelSpace X.analyticSpace]
    (e : OpenPartialHomeomorph X.analyticSpace X.analyticModel) (he : e ∈ atlas X.analyticModel X.analyticSpace)
    (n : ℕ) (a : SmoothManifoldForm X.analyticModel X.analyticSpace (n + 1))
    {z : varietyEuclideanModel X} (hz : z ∈ varietyEuclideanDomain X e) :
    euclideanChartForm X e n (projectiveCodifferential X n a).val z =
      -(∑ i, leftWedgeTraceTerm X e n a z i) :=
  projectiveCodifferential_covariant X e he n a (z := z) hz

theorem projectiveCodifferential_fubiniStudyLeftWedge_chart (X : Variety)
    [mX : MeasurableSpace X.analyticSpace] [bX : BorelSpace X.analyticSpace]
    (e : OpenPartialHomeomorph X.analyticSpace X.analyticModel) (he : e ∈ atlas X.analyticModel X.analyticSpace)
    (n : ℕ) (a : SmoothManifoldForm X.analyticModel X.analyticSpace (n+1))
    {z : varietyEuclideanModel X} (hz : z ∈ varietyEuclideanDomain X e) :
    euclideanChartForm X e (n+2) (projectiveCodifferential X (n+2) (fubiniStudyLeftWedge X a)).val z =
      covectorDegreeCast (Nat.add_comm 2 n)
        (covectorWedge (euclideanChartForm X e 2 (fubiniStudyClosedForm X).val.val z)
          (euclideanChartForm X e n (projectiveCodifferential X n a).val z)) -
      twistedExteriorDerivative (n+1) (ContinuousLinearMap.lsmul ℝ ℂ Complex.I)
        (euclideanChartForm X e (n+1) a.val) z := by
  let E := varietyEuclideanModel X
  let I := Fin (Module.finrank ℝ E)
  let B : Module.Basis I ℝ E := (stdOrthonormalBasis ℝ E).toBasis
  let g := varietyEuclideanMetric X e z
  let kform := euclideanChartForm X e 2 (fubiniStudyClosedForm X).val.val z
  let J : E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℂ Complex.I
  let η (i : I) : E →L[ℝ] ℝ := (B.coord i).toContinuousLinearMap
  let u (i : I) : E := bilinearMetricSharp g (η i)
  let D : E →L[ℝ] FormValue E (n+1) := projectiveFormCovariantDerivative X e (n+1) a z
  have hk (v : Fin 2 → E) : (kform v).im = 0 :=
    varietyFubiniStudyForm_real_inChart X e he hz (fun i => varietyEuclideanCoordinates X (v i))
  have hη (i : I) : realTwoFormContraction kform (u i) = -(η i).comp J := by
    ext v
    rw [realTwoFormContraction_eval, real_twoForm_metric_recover kform (u i) v (hk _)]
    change -(g (u i) (J v)) = -η i (J v)
    rw [bilinearMetricSharp_pair g (varietyEuclideanMetric_positive X e he hz)]
  let L : FormValue E n →ₗ[ℝ] FormValue E (n+2) :=
    { toFun b := covectorDegreeCast (Nat.add_comm 2 n) (covectorWedge kform b)
      map_add' b c := by rw [covectorWedge_add_right]; ext v; simp [covectorDegreeCast_apply]
      map_smul' c b := by
        rw [show covectorWedge kform (c • b) = (c : ℂ) • covectorWedge kform b from
          covectorWedge_smul_right (c : ℂ) kform b]
        ext v
        simp only [covectorDegreeCast_apply, ContinuousAlternatingMap.smul_apply, RingHom.id_apply, Complex.real_smul] <;> rfl }
  let w := fubiniStudyLeftWedge X a
  let A := leftWedgeTraceTerm X e (n+2) w z
  let C := leftWedgeTraceTerm X e n a z
  let K (i : I) : FormValue E (n+2) := exteriorDifferentialSymbol (n+1) ((η i).comp J) (D (B i))
  have hPoint (i : I) : A i = L (C i) - K i := by
    dsimp only [A,C,K,leftWedgeTraceTerm]
    rw [projectiveCovariantDerivative_fubiniStudyLeftWedge X e he (n+1) a hz]
    change exteriorContraction (n+2) (u i)
      (covectorDegreeCast (Nat.add_comm 2 (n+1)) (covectorWedge kform (D (B i)))) =
      L (exteriorContraction n (u i) (D (B i))) - exteriorDifferentialSymbol (n+1) ((η i).comp J) (D (B i))
    have h := exteriorContraction_castWedge_realTwoForm B (u i) n (D (B i)) kform hk
    rw [hη i] at h
    change _ = L _ + (exteriorSymbolBilinear (n+1)).flip (D (B i)) (-((η i).comp J)) at h
    rw [map_neg, ← sub_eq_add_neg] at h
    exact h
  have hδw := @euclideanChartForm_codifferential_eq_trace X mX bX e he (n+2) w z hz
  have hδa := @euclideanChartForm_codifferential_eq_trace X mX bX e he n a z hz
  have ht : twistedExteriorDerivative (n+1) J (euclideanChartForm X e (n+1) a.val) z = -(∑ i, K i) := by
    dsimp only [K,D,η,projectiveFormCovariantDerivative]
    exact twistedExteriorDerivative_covariant B (n+1) J (projectiveConnectionCoefficient X e)
      (euclideanChartForm X e (n+1) a.val) z (projectiveConnectionCoefficient_twisted_symmetric X e he hz)
  calc
    _ = -(∑ i, A i) := hδw
    _ = -(∑ i, (L (C i) - K i)) := congrArg Neg.neg (Finset.sum_congr rfl fun i _ => hPoint i)
    _ = L (-(∑ i, C i)) - -(∑ i, K i) := by
      rw [Finset.sum_sub_distrib, ← map_sum L, map_neg]
      abel
    _ = _ := congrArg₂ (fun b d => L b - d) hδa.symm ht.symm

#print axioms projectiveCodifferential_fubiniStudyLeftWedge_chart

end
end Mumford.Betti
