import MumfordUpstream.RelativeAnalyticChart
import MumfordUpstream.RelativeNewtonWhitneyCriterion
import MumfordUpstream.CubicLineAffineChartAnalytic

/-! Actual analytic coordinates for the two singular sections in the
compact cubic family. -/

namespace MumfordUpstream.CubicAmbientTopology

open Set MvPolynomial
open Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.PolynomialQuotientsOn
open MumfordUpstream.CubicAnalyticJets

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

/-- A common analytic chart along a moving marked section, with a
literal equation for its zero set and an analytic relative inverse. -/
structure RelativeCubicNewtonChart (q : CubicBranchParameter) (S : Set ℂ) (j : Fin 2) where
  equation : MvPolynomial NewtonVariable (Polynomial ℂ)
  coordinate : ℂ × Coordinates 5 → Coordinates 5
  scalar : Polynomial ℂ
  analytic (s : S) (x : Coordinates 5) : AnalyticAt ℂ coordinate (s.val,x)
  scalar_ne (s : S) : scalar.eval s.val ≠ 0
  center (s : S) : coordinate (s.val,0) =
    actualFramedCenter (branchLineFromWitness q s.val).rows (branchLineFromWitness q s.val).gamma j
  formula (s : S) (x : Coordinates 5) :
    eval (x ∘ newtonAnalyticIndex) (equation.map (Polynomial.evalRingHom s.val)) =
      scalar.eval s.val * cubicAnalyticEquation
        (coefficients (branchLineFromWitness q s.val).rows (branchLineFromWitness q s.val).gamma)
        finiteEChart (witnessAffineToAmbientModel (coordinate (s.val,x)))
  inverse (s : S) : ∃ U : OpenPartialHomeomorph (ℂ × Coordinates 5) (ℂ × Coordinates 5),
    (s.val,0) ∈ U.source ∧ (U : ℂ × Coordinates 5 → ℂ × Coordinates 5) = (fun w => (w.1,coordinate w)) ∧
      AnalyticAt ℂ (U.symm : ℂ × Coordinates 5 → ℂ × Coordinates 5) (s.val,coordinate (s.val,0))

theorem RelativeCubicNewtonChart.equation_zero_iff {q : CubicBranchParameter} {S : Set ℂ} {j : Fin 2}
    (K : RelativeCubicNewtonChart q S j) (s : S) (x : Coordinates 5) :
    eval (x ∘ newtonAnalyticIndex) (K.equation.map (Polynomial.evalRingHom s.val)) = 0 ↔
      ambientChartParametrization finiteEChart (witnessAffineToAmbientModel (K.coordinate (s.val,x))) ∈
        cubicAnalyticLocus (coefficients (branchLineFromWitness q s.val).rows (branchLineFromWitness q s.val).gamma) := by
  rw [K.formula, cubicAnalyticLocus_chart, mul_eq_zero, or_iff_right (K.scalar_ne s)]

theorem branchLine_has_relativeCubicNewtonChart_withCertificate
    (classical : EyralOkaIsolatedNewtonWhitneyB)
    {S : Set ℂ} (hS : IsOpen S) (q : CubicBranchParameter)
    (hGood : ∀ s ∈ S, Function.Injective (branchLineFromWitness q s).points ∧
      (branchLineFromWitness q s).toPlaneParameter ∈ certifiedCubicPlaneParameters)
    (j : Fin 2) :
    ∃ K : RelativeCubicNewtonChart q S j,
      PolynomialSectionWhitneyB S K.equation ∧ ConvenientFixedNewtonFamily S K.equation := by
  obtain ⟨D,P,b,hWhitney,_hD3,hD,hP⟩ := branchLine_section_polynomialWhitneyB classical hS q hGood j
  obtain ⟨D',hD',ha⟩ := branchLine_correctionFive_has_analytic_extension q D
  obtain ⟨Φ,hΦa,hΦ⟩ := branchLine_affineFrame_has_analytic_extension q hGood j
  let a (s : S) := branchLineFromWitness q s.val
  let f (w : ℂ × Coordinates 5) := Φ (w.1,correctionFive (D' w.1) w.2)
  have hDeg (s : S) (i : Fin 4) : (D' s.val i).IsHomogeneous 2 := by
    rw [hD']
    intro e he
    apply hD i
    intro hz
    exact he (by rw [coeff_map,hz,map_zero])
  have hZero (s : S) : correctionFive (D' s.val) 0 = 0 := correctionFive_zero _ (hDeg s)
  have hfa (s : S) (x : Coordinates 5) : AnalyticAt ℂ f (s.val,x) :=
    AnalyticAt.comp (g := Φ) (f := fun w : ℂ × Coordinates 5 => (w.1,correctionFive (D' w.1) w.2))
      (hΦa s _) ((analyticAt_fst (p := (s.val,x))).prod (ha s x))
  have hConvenient := convenientFixedNewtonFamily_of_certifiedBoundary P
    (fun s hs => (hP ⟨s,hs⟩).2.1)
  refine ⟨⟨P,f,b,hfa,fun s => (hP s).1,?_,?_,?_⟩,hWhitney,hConvenient⟩
  · intro s
    obtain ⟨h₀,h₁,hA,hdet,hE⟩ := hΦ s
    change Φ (s.val,correctionFive (D' s.val) 0) = _
    rw [hZero,hE,map_zero,add_zero]
  · intro s x
    obtain ⟨_,_,h₀,h₁,hA,hdet,hE⟩ := hP s
    obtain ⟨h₀',h₁',hA',hdet',hΦs⟩ := hΦ s
    rw [hE x]
    congr 2
    change witnessAffineToAmbientModel
      (actualFramedCenter (a s).rows (a s).gamma j +
        movingFrameEquiv (a s).rows (a s).gamma h₀ h₁ hA hdet j
          (correctionFive (fun i => (D i).map (quotientEvaluation a s)) x)) =
      witnessAffineToAmbientModel (Φ (s.val,correctionFive (D' s.val) x))
    rw [hΦs]
    have hDval : D' s.val = fun i => (D i).map (quotientEvaluation a s) := funext (hD' s)
    rw [hDval]
  · intro s
    obtain ⟨h₀,h₁,hA,hdet,hΦs⟩ := hΦ s
    let L := movingFrameEquiv (a s).rows (a s).gamma h₀ h₁ hA hdet j
    let A := actualFramedCenter (a s).rows (a s).gamma j
    have hC : HasFDerivAt (correctionFive (D' s.val))
        (ContinuousLinearMap.id ℂ (Coordinates 5)) 0 :=
      correctionFive_hasFDerivAt (D' s.val) (hDeg s)
    have hL : HasFDerivAt (fun y : Coordinates 5 => A + L y) L.toContinuousLinearMap
        (correctionFive (D' s.val) 0) :=
      L.toContinuousLinearMap.hasFDerivAt.const_add A
    have hF : HasFDerivAt (fun y : Coordinates 5 => f (s.val,y)) L.toContinuousLinearMap 0 := by
      have h := hL.comp (0 : Coordinates 5) hC
      rw [ContinuousLinearMap.comp_id] at h
      apply h.congr_of_eventuallyEq
      filter_upwards with y
      exact hΦs (correctionFive (D' s.val) y)
    exact exists_relativeAnalyticChart_of_fibre_equiv f s.val 0 (hfa s 0) L hF

theorem branchLine_has_relativeCubicNewtonChart
    (classical : EyralOkaIsolatedNewtonWhitneyB)
    {S : Set ℂ} (hS : IsOpen S) (q : CubicBranchParameter)
    (hGood : ∀ s ∈ S, Function.Injective (branchLineFromWitness q s).points ∧
      (branchLineFromWitness q s).toPlaneParameter ∈ certifiedCubicPlaneParameters)
    (j : Fin 2) :
    ∃ K : RelativeCubicNewtonChart q S j, PolynomialSectionWhitneyB S K.equation := by
  obtain ⟨K,h,_⟩ := branchLine_has_relativeCubicNewtonChart_withCertificate classical hS q hGood j
  exact ⟨K,h⟩

#print axioms RelativeCubicNewtonChart.equation_zero_iff
#print axioms branchLine_has_relativeCubicNewtonChart_withCertificate
#print axioms branchLine_has_relativeCubicNewtonChart

end
end MumfordUpstream.CubicAmbientTopology
