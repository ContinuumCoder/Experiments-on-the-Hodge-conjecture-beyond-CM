import MumfordUpstream.ValuativeCurveMapExtension
import MumfordUpstream.ProjectiveLineValuationStalks
import MumfordUpstream.ComplexProjectiveLineGeometry
import MumfordUpstream.GaussianCompactGraphProjective
import MumfordUpstream.GaussianPrincipalParameterPoints
import MumfordUpstream.ProjectiveRationalConnectedness

/-! The actual parameter line is rationally connected. The map
from zero and infinity to two finite points is the extension of
the fractional linear function on its principal affine chart. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory Filter Set
open Mumford.Coniveau
open MumfordUpstream.CyclicPeriodCompactCurve
open MumfordUpstream.FiniteCoverCompactification
open MumfordUpstream.GaussianAuxiliaryCurves
open MumfordUpstream.GaussianWeierstrassGraphComparison
open MumfordUpstream.ProjectiveLineValuationStalks
open MumfordUpstream.ValuativeCurveMapExtension
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.PiExponent
open scoped Polynomial Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

private abbrev P := compactPeriodParameterLine
private abbrev g : ℂ[X] := Polynomial.X + 1
private abbrev A := Localization.Away g

private local instance : IsOpenImmersion finiteParameterChartOver.left :=
  ProjectiveLine.chartMap_isOpenImmersion ℂ false

def parameterLineVariety : Variety :=
  ⟨{ carrier := P.left
     structureMap := P.hom
     projective := Classical.choice parameterLine_projective
     smooth := complexProjectiveLine_smooth },
   complexProjectiveLine_isIntegral⟩

private abbrev j := gaussianPrincipalParameterOpenOver g
private abbrev W := affineSchemeOver ℂ A
private abbrev ι := algebraMap ℂ[X] A

private def principalFraction (a b : ℂ) : A :=
  (ι (Polynomial.C a + Polynomial.C b * Polynomial.X)) *
    (↑((IsLocalization.Away.algebraMap_isUnit (S := A) g).unit⁻¹) : A)

private theorem principalFraction_mul_denominator (a b : ℂ) :
    principalFraction a b * ι g = ι (Polynomial.C a + Polynomial.C b * Polynomial.X) := by
  let U := (IsLocalization.Away.algebraMap_isUnit (S := A) g).unit
  have hU : (↑U : A) = ι g := (IsLocalization.Away.algebraMap_isUnit (S := A) g).unit_spec
  have h : (↑U⁻¹ : A) * ι g = 1 :=
    (congrArg (fun x : A => (↑U⁻¹ : A) * x) hU.symm).trans U.inv_mul
  rw [principalFraction, mul_assoc, h, mul_one]

private def principalFractionMap (a b : ℂ) : W ⟶ P :=
  affineAlgHomOverSpecEquiv ℂ _ _ (Polynomial.aeval (principalFraction a b)) ≫
    finiteParameterChartOver

private theorem principalFractionMap_at (a b t : ℂ) (ht : t + 1 ≠ 0)
    (z : schemeComplexPoints W) (hz : z ≫ j = finiteParameterPoint t) :
    z ≫ principalFractionMap a b = finiteParameterPoint ((a+b*t)/(t+1)) := by
  obtain ⟨χ,rfl⟩ := (affineSchemePointEquiv A).surjective z
  have hcomp : χ.comp (Algebra.algHom ℂ ℂ[X] A) = Polynomial.aeval t := by
    apply (affineSchemePointEquiv ℂ[X]).injective
    apply (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion finiteParameterChartOver).injective
    change affineSchemePointEquiv ℂ[X] (affineComplexPoints.comap (Algebra.algHom ℂ ℂ[X] A) χ) ≫
      finiteParameterChartOver = finiteParameterPoint t
    rw [affineSchemePointEquiv_comap]
    exact hz
  have hχ (f : ℂ[X]) : χ (ι f) = f.eval t := by
    change (χ.comp (Algebra.algHom ℂ ℂ[X] A)) f = _
    rw [hcomp, Polynomial.aeval_def]
    exact Polynomial.eval₂_id
  have H := congrArg χ (principalFraction_mul_denominator a b)
  rw [map_mul, hχ, hχ] at H
  simp only [g, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_mul] at H
  have hValue : χ (principalFraction a b) = (a+b*t)/(t+1) := (eq_div_iff ht).mpr H
  unfold principalFractionMap finiteParameterPoint
  rw [← Category.assoc, ← affineSchemePointEquiv_comap]
  congr 2
  apply Polynomial.algHom_ext
  change χ (Polynomial.aeval (principalFraction a b) Polynomial.X) = _
  rw [Polynomial.aeval_X, Polynomial.aeval_X, hValue]

private theorem projectiveLine_fractionalLinear (a b : ℂ) : ∃ f : P ⟶ P,
    ∀ t : ℂ, t + 1 ≠ 0 →
      finiteParameterPoint t ≫ f = finiteParameterPoint ((a+b*t)/(t+1)) := by
  let _ : IsIntegral P.left := complexProjectiveLine_isIntegral
  let _ : IsProper P.hom := ProjectiveLine.structureMap_isProper ℂ
  let _ : P.left.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from P.hom]
    infer_instance
  let O := j.left.opensRange
  let e := j.left.isoOpensRange
  have hE : e.hom ≫ O.ι = j.left := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have hEi : e.inv ≫ j.left = O.ι := by
    calc
      e.inv ≫ j.left = e.inv ≫ (e.hom ≫ O.ι) := congrArg (fun k => e.inv ≫ k) hE.symm
      _ = O.ι := e.inv_hom_id_assoc _
  have hDense : Dense (O : Set P.left) := O.isOpen.dense (by
    let z := (gaussianPrincipalParameterHomeomorph g).symm ⟨0, by simp [g]⟩
    exact ⟨j.left z.underlying, mem_range_self z.underlying⟩)
  let m := principalFractionMap a b
  obtain ⟨F,hF,hBase⟩ := exists_morphism_extending_open P.hom P.hom valuationRing_stalk O hDense
    (e.inv ≫ m.left) (by rw [Category.assoc, m.w, ← j.w, ← Category.assoc, hEi])
  let f : P ⟶ P := Over.homMk F hBase
  have hjf : j ≫ f = m := by
    apply Over.OverMorphism.ext
    change j.left ≫ F = m.left
    rw [← hE, Category.assoc, hF, Iso.hom_inv_id_assoc]
  refine ⟨f, fun t ht => ?_⟩
  have ht' : g.eval t ≠ 0 := by simpa [g] using ht
  let z := (gaussianPrincipalParameterHomeomorph g).symm ⟨t,ht'⟩
  have hz : z ≫ j = finiteParameterPoint t := by
    change schemeComplexPoints.map j z = _
    rw [gaussianPrincipalParameterHomeomorph_over,
      (gaussianPrincipalParameterHomeomorph g).apply_symm_apply]
  rw [← hz, Category.assoc, hjf]
  exact principalFractionMap_at a b t ht z hz

set_option maxHeartbeats 6000000 in
theorem projectiveLine_connectFinite (a b : ℂ) : ∃ f : P ⟶ P,
    finiteParameterPoint 0 ≫ f = finiteParameterPoint a ∧
      reciprocalParameterPoint 0 ≫ f = finiteParameterPoint b := by
  let _ := compactPeriodParameterLine_t2Space
  obtain ⟨f,hf⟩ := projectiveLine_fractionalLinear a b
  have hZero := hf 0 (by norm_num)
  simp only [mul_zero, add_zero, zero_add, div_one] at hZero
  refine ⟨f, hZero, ?_⟩
  let μ := 𝓝[≠] (0 : ℂ)
  let G (z : ℂ) := schemeComplexPoints.map f (reciprocalParameterPoint z)
  let H (z : ℂ) := finiteParameterPoint ((a*z+b)/(z+1))
  have hG : Continuous G := (schemeComplexPoints.continuous_map f).comp continuous_reciprocalParameterPoint
  have hH : ContinuousAt H 0 :=
    continuous_finiteParameterPoint.continuousAt.comp
      (((continuous_const.mul continuous_id).add continuous_const).continuousAt.div
        (continuous_id.add continuous_const).continuousAt (by norm_num))
  have hEq : G =ᶠ[μ] H := by
    have h0 : ∀ᶠ z in μ, z ≠ 0 := self_mem_nhdsWithin
    have h1 : ∀ᶠ z : ℂ in μ, z + 1 ≠ 0 := by
      apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
      apply ContinuousAt.eventually_ne
      exacts [(continuous_id.add continuous_const).continuousAt, by norm_num]
    filter_upwards [h0,h1] with z hz h1z
    have hD : z⁻¹ + 1 ≠ 0 := by
      intro he
      apply h1z
      linear_combination z*he - (mul_inv_cancel₀ hz)
    change reciprocalParameterPoint z ≫ f = H z
    rw [← finiteParameterPoint_inv_eq_reciprocal z hz, hf z⁻¹ hD]
    unfold H
    congr 1
    apply (div_eq_div_iff hD h1z).mpr
    linear_combination (b-a)*(inv_mul_cancel₀ hz)
  have hLim : G 0 = H 0 := tendsto_nhds_unique (hG.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((hH.tendsto.mono_left nhdsWithin_le_nhds).congr' hEq.symm)
  change schemeComplexPoints.map f (reciprocalParameterPoint 0) = _
  simpa [G, H] using hLim

/-- The finite standard chart is the nonempty open on which the two
endpoints can be prescribed by a rational curve. -/
theorem parameterLineVariety_rationallyConnected : RationallyConnected parameterLineVariety := by
  let V := finiteParameterChartOver.left.opensRange
  have hV : V ≠ ⊥ := by
    intro h
    have hMem : schemeComplexPoints.underlying (finiteParameterPoint 0) ∈ V := ⟨_,rfl⟩
    rw [h] at hMem
    exact hMem
  have hFinite (x : schemeComplexPoints P) (hx : schemeComplexPoints.underlying x ∈ V) :
      ∃ a : ℂ, finiteParameterPoint a = x := by
    obtain ⟨z,hz⟩ : x ∈ range (schemeComplexPoints.map finiteParameterChartOver) := by
      rw [schemeComplexPoints.range_map_of_isOpenImmersion]
      exact hx
    obtain ⟨χ,rfl⟩ := (affineSchemePointEquiv ℂ[X]).surjective z
    have hχ : Polynomial.aeval (χ Polynomial.X) = χ := Polynomial.algHom_ext (Polynomial.aeval_X _)
    exact ⟨χ Polynomial.X, by simpa only [finiteParameterPoint, hχ] using hz⟩
  refine ⟨V,hV,fun x y hx hy => ?_⟩
  obtain ⟨a,ha⟩ := hFinite x hx
  obtain ⟨b,hb⟩ := hFinite y hy
  obtain ⟨f,hx',hy'⟩ := projectiveLine_connectFinite a b
  exact ⟨f,hx'.trans ha,hy'.trans hb⟩

#print axioms parameterLineVariety_rationallyConnected

end
end Mumford.Betti
