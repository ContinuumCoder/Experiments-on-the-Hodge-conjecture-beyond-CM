import MumfordUpstream.ProjectiveLineRationalConnectivity

/-! Maps from a nonempty open of the parameter line extend to the
projective line when their target is proper. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory Set
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open MumfordUpstream.CyclicPeriodCompactCurve
open MumfordUpstream.ProjectiveLineValuationStalks MumfordUpstream.ValuativeCurveMapExtension

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

private abbrev P := compactPeriodParameterLine

theorem extend_parameterOpen {U Y : Over (Spec (.of ℂ))} (j : U ⟶ P)
    [IsOpenImmersion j.left] (hU : Nonempty U.left) [IsProper Y.hom]
    (m : U ⟶ Y) : ∃ f : P ⟶ Y, j ≫ f = m := by
  let _ : IsIntegral P.left := complexProjectiveLine_isIntegral
  let _ : Y.left.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from Y.hom]
    infer_instance
  let O := j.left.opensRange
  let e := j.left.isoOpensRange
  have hE : e.hom ≫ O.ι = j.left := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have hEi : e.inv ≫ j.left = O.ι := by
    calc
      e.inv ≫ j.left = e.inv ≫ (e.hom ≫ O.ι) := congrArg (fun k => e.inv ≫ k) hE.symm
      _ = O.ι := e.inv_hom_id_assoc _
  have hDense : Dense (O : Set P.left) := O.isOpen.dense (by
    obtain ⟨z⟩ := hU
    exact ⟨j.left z, mem_range_self z⟩)
  obtain ⟨F,hF,hBase⟩ := exists_morphism_extending_open P.hom Y.hom valuationRing_stalk O hDense
    (e.inv ≫ m.left) (by rw [Category.assoc, m.w, ← j.w, ← Category.assoc, hEi])
  refine ⟨Over.homMk F hBase, Over.OverMorphism.ext ?_⟩
  change j.left ≫ F = m.left
  rw [← hE, Category.assoc, hF, Iso.hom_inv_id_assoc]

theorem exists_markedRationalCurve_of_parameterOpen {U Y : Over (Spec (.of ℂ))}
    [IsProper Y.hom] (j : U ⟶ P) [IsOpenImmersion j.left] (m : U ⟶ Y)
    (x y : schemeComplexPoints U) (a b : ℂ)
    (ha : x ≫ j = finiteParameterPoint a) (hb : y ≫ j = finiteParameterPoint b) :
    ∃ f : P ⟶ Y, finiteParameterPoint 0 ≫ f = x ≫ m ∧
      reciprocalParameterPoint 0 ≫ f = y ≫ m := by
  obtain ⟨F,hF⟩ := extend_parameterOpen j ⟨x.underlying⟩ m
  obtain ⟨f,hx,hy⟩ := projectiveLine_connectFinite a b
  refine ⟨f ≫ F, ?_, ?_⟩
  · rw [← Category.assoc,hx,← ha,Category.assoc,hF]
  · rw [← Category.assoc,hy,← hb,Category.assoc,hF]

#print axioms exists_markedRationalCurve_of_parameterOpen

end
end Mumford.Betti
