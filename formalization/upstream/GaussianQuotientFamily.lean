import MumfordUpstream.GaussianEquivariantCompactification

/-! A chosen equivariant compactification of the actual Weierstrass
family, with its marked open and the original quotient parameter. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits
open Mumford.Cubic Mumford.Betti
open MumfordUpstream.GaussianAuxiliaryCurves MumfordUpstream.GaussianWeierstrassScheme
open MumfordUpstream.GaussianWeierstrassProjective MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private abbrev V (p : IncidenceIndex → ℂ) := affineSchemeOver ℂ (WeierstrassOpenRing p)
private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase

set_option genSizeOf false in
set_option genInjectivity false in
structure EquivariantCompactFamily {U Z B : CS} (j : U ⟶ Z) (s : U ⟶ U) (c : Z ⟶ B) where
  W : Variety
  model : W.toOver ⟶ Z
  openChart : U ⟶ W.toOver
  sign : W.toOver ⟶ W.toOver
  modelProper : IsProper model.left
  chartOpen : IsOpenImmersion openChart.left
  chartModel : openChart ≫ model = j
  modelPullback : IsPullback (𝟙 U.left) openChart.left j.left model.left
  signSquare : sign ≫ sign = 𝟙 _
  chartSign : openChart ≫ sign = s ≫ openChart
  signParameter : sign ≫ model ≫ c = model ≫ c

abbrev GaussianQuotientFamily (p : IncidenceIndex → ℂ) :=
  EquivariantCompactFamily (U := V p) (gaussianWeierstrassProjectiveOpen p)
    (gaussianWeierstrassOddOpen p) (gaussianWeierstrassProjectiveParameter p)

def GaussianQuotientFamily.parameter {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) :
    Y.W.toOver ⟶ compactPeriodParameterLine :=
  Y.model ≫ gaussianWeierstrassProjectiveParameter p

def GaussianQuotientFamily.odd {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) :
    Submodule ℚ (Y.W.rationalCohomology 5) :=
  (pullback Y.sign 5 + LinearMap.id).ker

theorem exists_gaussianQuotientFamily
    (resolve : EquivariantProjectiveResolutionForInvolution) (p : IncidenceIndex → ℂ) :
    Nonempty (GaussianQuotientFamily p) := by
  obtain ⟨W,π,v,r,hπ,hv,h,hPull,hr,hVR,hPar⟩ :=
    exists_gaussianEquivariantQuotient_over_parameter resolve p
  exact ⟨⟨W,π,v,r,hπ,hv,h,hPull,hr,hVR,hPar⟩⟩

#print axioms exists_gaussianQuotientFamily

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
