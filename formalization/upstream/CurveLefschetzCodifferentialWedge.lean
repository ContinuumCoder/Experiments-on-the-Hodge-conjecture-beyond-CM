import MumfordUpstream.CurveLefschetzCovariantWedge
import MumfordUpstream.CurveLefschetzExteriorSymbols
import MumfordUpstream.CurveLefschetzTwistedDerivative
import OAI.AlgebraicTopology.Kunneth.ManifoldWedge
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

private def projectiveCovariantTraceTerm (X : Variety)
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
      -(∑ i, projectiveCovariantTraceTerm X e n a z i) :=
  projectiveCodifferential_covariant X e he n a (z := z) hz

theorem projectiveCodifferential_wedge_fubiniStudy_chart (X : Variety)
    [mX : MeasurableSpace X.analyticSpace] [bX : BorelSpace X.analyticSpace]
    (e : OpenPartialHomeomorph X.analyticSpace X.analyticModel) (he : e ∈ atlas X.analyticModel X.analyticSpace)
    (a : SmoothManifoldForm X.analyticModel X.analyticSpace 3)
    {z : varietyEuclideanModel X} (hz : z ∈ varietyEuclideanDomain X e) :
    euclideanChartForm X e 4 (projectiveCodifferential X 4
        (manifoldWedge (p := 3) (q := 2) a (fubiniStudyClosedForm X).val)).val z =
      covectorWedge (p := 2) (q := 2) (euclideanChartForm X e 2 (fubiniStudyClosedForm X).val.val z)
        (euclideanChartForm X e 2 (projectiveCodifferential X 2 a).val z) -
      twistedExteriorDerivative 3 (ContinuousLinearMap.lsmul ℝ ℂ Complex.I) (euclideanChartForm X e 3 a.val) z := by
  let E := varietyEuclideanModel X
  let I := Fin (Module.finrank ℝ E)
  let b := stdOrthonormalBasis ℝ E
  let B : Module.Basis I ℝ E := b.toBasis
  let g := varietyEuclideanMetric X e z
  let kform := euclideanChartForm X e 2 (fubiniStudyClosedForm X).val.val z
  let J : E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℂ Complex.I
  have hk (v : Fin 2 → E) : (kform v).im = 0 :=
    varietyFubiniStudyForm_real_inChart X e he hz (fun i => varietyEuclideanCoordinates X (v i))
  let D : E →L[ℝ] FormValue E 3 := projectiveFormCovariantDerivative X e 3 a z
  let η (i : I) : E →L[ℝ] ℝ := (B.coord i).toContinuousLinearMap
  let u (i : I) : E := bilinearMetricSharp g (η i)
  let L : FormValue E 2 →ₗ[ℝ] FormValue E 4 :=
    { toFun b := covectorWedge (p := 2) (q := 2) kform b
      map_add' b c := covectorWedge_add_right kform b c
      map_smul' c b := covectorWedge_smul_right (c : ℂ) kform b }
  have hη (i : I) : realTwoFormContraction kform (u i) = -(η i).comp J := by
    ext v
    rw [realTwoFormContraction_eval, real_twoForm_metric_recover kform (u i) v (hk _)]
    change -(g (u i) (J v)) = -η i (J v)
    rw [bilinearMetricSharp_pair g (varietyEuclideanMetric_positive X e he hz)]
  let w := manifoldWedge (p := 3) (q := 2) a (fubiniStudyClosedForm X).val
  let A := projectiveCovariantTraceTerm X e 4 w z
  let C := projectiveCovariantTraceTerm X e 2 a z
  let K (i : I) : FormValue E 4 := exteriorDifferentialSymbol 3 ((η i).comp J) (D (B i))
  have hPoint (i : I) : A i = L (C i) - K i := by
    dsimp only [A, C, K, projectiveCovariantTraceTerm]
    rw [projectiveCovariantDerivative_wedge_fubiniStudy X e he 3 a hz]
    have h := exteriorContraction_wedge_realTwoForm B (u i) (D (B i)) kform hk
    rw [hη i] at h
    change _ = L _ + (exteriorSymbolBilinear 3).flip (D (B i)) (-((η i).comp J)) at h
    rw [map_neg, ← sub_eq_add_neg] at h
    have hU : bilinearMetricSharp (varietyEuclideanMetric X e z)
        ((stdOrthonormalBasis ℝ (varietyEuclideanModel X)).toBasis.coord i).toContinuousLinearMap = u i := rfl
    have hkform : euclideanChartForm X e 2 (fubiniStudyClosedForm X).val.val z = kform := rfl
    have hBasis : (stdOrthonormalBasis ℝ (varietyEuclideanModel X)) i = B i := rfl
    have hDer : projectiveFormCovariantDerivative X e 3 a z (B i) = D (B i) := rfl
    have hK : (exteriorSymbolBilinear 3).flip (D (B i)) ((η i).comp J) =
        exteriorDifferentialSymbol 3 ((η i).comp J) (D (B i)) := rfl
    rw [hK] at h
    simp only [hU, hkform, hBasis, hDer]
    exact h
  have hδw := @euclideanChartForm_codifferential_eq_trace X mX bX e he 4 w z hz
  have hδa := @euclideanChartForm_codifferential_eq_trace X mX bX e he 2 a z hz
  have ht : twistedExteriorDerivative 3 J (euclideanChartForm X e 3 a.val) z = -(∑ i, K i) := by
    dsimp only [K, D, η, projectiveFormCovariantDerivative]
    exact twistedExteriorDerivative_covariant B 3 J (projectiveConnectionCoefficient X e)
      (euclideanChartForm X e 3 a.val) z (projectiveConnectionCoefficient_twisted_symmetric X e he hz)
  calc
    _ = -(∑ i, A i) := hδw
    _ = -(∑ i, (L (C i) - K i)) := congrArg Neg.neg (Finset.sum_congr rfl fun i _ => hPoint i)
    _ = L (-(∑ i, C i)) - -(∑ i, K i) := by
      rw [Finset.sum_sub_distrib, ← map_sum L, map_neg]
      abel
    _ = _ := congrArg₂ (fun b d => L b - d) hδa.symm ht.symm

#print axioms projectiveCodifferential_wedge_fubiniStudy_chart

end
end Mumford.Betti
