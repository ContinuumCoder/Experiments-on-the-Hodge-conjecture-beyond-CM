import MumfordUpstream.GaussianAffineFamilyPoints
import MumfordUpstream.GaussianMarkedAnalyticFibre

/-! The canonical topological fibre readout agrees with the projective
ambient fibre used by the relative Hilbert scheme. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open Mumford.Cubic Mumford.Betti
open Mumford.FiberBettiStalk Mumford.CurveFiberStalk
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) (g : ℂ[X]) (c : ℂ)
    (hc : schemeComplexPoints.underlying (finiteParameterPoint c) ∈ (gaussianPrincipalParameterOpen g).opensRange)
    (F : GaussianSmoothFibre Y c)

private abbrev s := gaussianAnalyticFibreParameter g c hc
private abbrev β := gaussianSmoothFibreAnalyticComparison Y g c hc F
private abbrev X := gaussianAffineTotalOpenHomeomorph Y g

theorem gaussianSmoothFibreHilbertIso_totalProjection :
    F.hilbertFibreIso.hom ≫
      (prod.snd : Over.mk (gaussianFiniteFamilyPoint c) ⨯ gaussianFiniteFamily Y ⟶ gaussianFiniteFamily Y).left ≫
        (gaussianAffineFamilyInclusion Y).left =
      F.iso.hom ≫ pullback.fst Y.parameter.left (finiteParameterPoint c).left := by
  have h := gaussianFiniteFibreIso_totalProjection Y c
  change F.hilbertFibreIso.hom ≫
    ((prod.snd : Over.mk (gaussianFiniteFamilyPoint c) ⨯ gaussianFiniteFamily Y ⟶ gaussianFiniteFamily Y).left ≫
      pullback.fst Y.parameter.left finiteParameterChartOver.left) = _
  rw [← h]
  change (F.iso.hom ≫ (gaussianFiniteFibreIso Y c).inv) ≫
    (gaussianFiniteFibreIso Y c).hom ≫ pullback.fst Y.parameter.left (finiteParameterPoint c).left = _
  rw [Category.assoc,Iso.inv_hom_id_assoc]

/-- The chart homeomorphism and the topological fibre map compose to
the genuine Hilbert ambient projection on complex points. -/
theorem gaussianAffineFibreComparison_inclusion (x : F.F.analyticSpace) :
    ((X Y g).symm ((fiberInclusion (gaussianPrincipalRestrictedMap Y g) (s g c hc)) (β Y g c hc F x))).val.left =
      x.left ≫ F.hilbertFibreIso.hom ≫
        (prod.snd : Over.mk (gaussianFiniteFamilyPoint c) ⨯ gaussianFiniteFamily Y ⟶ gaussianFiniteFamily Y).left := by
  let v := fiberInclusion (gaussianPrincipalRestrictedMap Y g) (s g c hc) (β Y g c hc F x)
  let z := (X Y g).symm v
  let e : F.F.toOver ≅ actualComplexFibre Y.parameter (finiteParameterPoint c) := Over.isoMk F.iso F.above
  have hz : schemeComplexPoints.map (gaussianAffineFamilyInclusion Y) z.val = v.val := by
    rw [← gaussianAffineTotalOpenHomeomorph_val,show (X Y g) z = v from (X Y g).apply_symm_apply v]
  have hβ := ConcreteCategory.congr_hom
    (gaussianCompactFibreHomeomorph_inclusion Y g (finiteParameterPoint c) hc F.F e) x
  have hPoints : v.val = pointsMap (e.hom ≫ complexFibreProjection Y.parameter (finiteParameterPoint c)) x := hβ
  apply (cancel_mono (gaussianAffineFamilyInclusion Y).left).mp
  rw [Category.assoc,Category.assoc,gaussianSmoothFibreHilbertIso_totalProjection]
  have hP := congrArg Over.Hom.left (hz.trans hPoints)
  exact hP

#print axioms gaussianSmoothFibreHilbertIso_totalProjection
#print axioms gaussianAffineFibreComparison_inclusion

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
