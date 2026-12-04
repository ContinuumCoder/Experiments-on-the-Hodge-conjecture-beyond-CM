import MumfordUpstream.GaussianMarkedAnalyticFibre
import MumfordUpstream.CurveSmoothRelativeProductModel

/-! For a chosen point of a covering curve, its geometric summand in
the relative product is the original smooth Gaussian fibre. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry Polynomial
open Mumford.Betti Mumford.Cubic
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.CurveSmoothRelativeProductModel
open OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction.Construction
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

private abbrev P := compactPeriodParameterLine

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) (g : ℂ[X]) (c : ℂ)
  (hc : schemeComplexPoints.underlying (finiteParameterPoint c) ∈ (gaussianPrincipalParameterOpen g).opensRange)
  (M : GaussianSmoothFibre Y c) {E : Variety} (a : E.toOver ⟶ P)
  (e : schemeComplexPoints E.toOver) (he : schemeComplexPoints.map a e = finiteParameterPoint c)

private abbrev b := Y.parameter
private abbrev U := Y.parameter.left ⁻¹ᵁ (gaussianPrincipalParameterOpen g).opensRange
private abbrev V := relativeProductOpen a (b Y) (U Y g)
private abbrev v := relativeProductOpenInclusion a (b Y) (U Y g)
private abbrev q₁ := relativeFirst a (b Y)
private abbrev q₂ := relativeSecond a (b Y)
private abbrev s := finiteParameterPoint c
private abbrev f := M.F.toOver
private abbrev j := (Over.isoMk M.iso M.above : f Y c M ≅ actualComplexFibre Y.parameter (s c)).hom ≫
  complexFibreProjection Y.parameter (s c)

private def constantCurvePoint : f Y c M ⟶ E.toOver :=
  Over.homMk ((f Y c M).hom ≫ e.left) (by
    rw [Category.assoc,e.w]
    exact Category.comp_id _)

private theorem fibre_projection_over :
    (j Y c M).left ≫ (b Y).left = (f Y c M).hom ≫ (s c).left := by
  change (M.iso.hom ≫ pullback.fst (b Y).left (s c).left) ≫ (b Y).left = _
  rw [Category.assoc,pullback.condition,← Category.assoc,M.above]
  rfl

include he in
private theorem constantCurvePoint_over :
    (constantCurvePoint Y c M e).left ≫ a.left = (j Y c M).left ≫ (b Y).left := by
  rw [fibre_projection_over]
  change ((f Y c M).hom ≫ e.left) ≫ a.left = _
  rw [Category.assoc]
  exact congrArg (fun z : Spec (.of ℂ) ⟶ P.left => (f Y c M).hom ≫ z) (congrArg Over.Hom.left he)

private def compactRelativeSheet : f Y c M ⟶ relativeProduct a (b Y) :=
  Over.homMk (pullback.lift (constantCurvePoint Y c M e).left (j Y c M).left
    (constantCurvePoint_over Y c M a e he)) (by
    change pullback.lift _ _ _ ≫ pullback.snd a.left (b Y).left ≫ Y.W.toOver.hom = (f Y c M).hom
    rw [pullback.lift_snd_assoc]
    exact (j Y c M).w)

theorem compactRelativeSheet_fst :
    compactRelativeSheet Y c M a e he ≫ q₁ Y a = constantCurvePoint Y c M e :=
  Over.OverMorphism.ext (pullback.lift_fst _ _ _)

theorem compactRelativeSheet_snd : compactRelativeSheet Y c M a e he ≫ q₂ Y a = j Y c M :=
  Over.OverMorphism.ext (pullback.lift_snd _ _ _)

include hc in
private theorem compactRelativeSheet_range :
    Set.range (compactRelativeSheet Y c M a e he).left ⊆ Set.range (v Y g a).left := by
  rintro _ ⟨x,rfl⟩
  change _ ∈ Set.range ((q₂ Y a).left ⁻¹ᵁ U Y g).ι
  rw [Scheme.Opens.range_ι]
  change (b Y).left ((q₂ Y a).left ((compactRelativeSheet Y c M a e he).left x)) ∈
    (gaussianPrincipalParameterOpen g).opensRange
  have h := congrArg Over.Hom.left (compactRelativeSheet_snd Y c M a e he)
  rw [show (q₂ Y a).left ((compactRelativeSheet Y c M a e he).left x) = (j Y c M).left x from
    congrArg (fun z : (f Y c M).left ⟶ Y.W.toOver.left => z x) h]
  rw [← Scheme.Hom.comp_apply, fibre_projection_over]
  have hx : (f Y c M).hom x = (⊥ : PrimeSpectrum ℂ) := Subsingleton.elim _ _
  rw [Scheme.Hom.comp_apply,hx]
  exact hc

/-- The actual scheme map of a sheet over the selected parameter, into
the relative product open preserved by the compactification. -/
def gaussianRelativeProductSheet : f Y c M ⟶ V Y g a :=
  Over.homMk (IsOpenImmersion.lift (v Y g a).left (compactRelativeSheet Y c M a e he).left
    (compactRelativeSheet_range Y g c hc M a e he)) (by
      rw [← (v Y g a).w, ← Category.assoc, IsOpenImmersion.lift_fac]
      exact (compactRelativeSheet Y c M a e he).w)

theorem gaussianRelativeProductSheet_inclusion :
    gaussianRelativeProductSheet Y g c hc M a e he ≫ v Y g a = compactRelativeSheet Y c M a e he :=
  Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)

theorem gaussianRelativeProductSheet_fst :
    gaussianRelativeProductSheet Y g c hc M a e he ≫ v Y g a ≫ q₁ Y a = constantCurvePoint Y c M e := by
  rw [← Category.assoc, gaussianRelativeProductSheet_inclusion, compactRelativeSheet_fst]

theorem gaussianRelativeProductSheet_snd :
    gaussianRelativeProductSheet Y g c hc M a e he ≫ v Y g a ≫ q₂ Y a = j Y c M := by
  rw [← Category.assoc,gaussianRelativeProductSheet_inclusion,compactRelativeSheet_snd]

#print axioms gaussianRelativeProductSheet_fst
#print axioms gaussianRelativeProductSheet_snd

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
