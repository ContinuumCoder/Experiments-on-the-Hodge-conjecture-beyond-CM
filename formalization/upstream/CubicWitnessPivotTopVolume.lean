import MumfordUpstream.CubicAmbientPivotAnalyticEquation
import MumfordUpstream.TopExteriorVolumeCoordinate

/-! Ordered volume coordinates on every actual ambient affine chart. -/

namespace MumfordUpstream.CubicAmbientTopology

open AlgebraicGeometry CategoryTheory Opposite MvPolynomial KaehlerDifferential
open CubicAlgebraicAmbient CubicCompactPivotChart AlgebraicExteriorModuleSheaf
open OAI.AlgebraicGeometry.Comparison.Betti Open
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

attribute [local instance] Algebraic.Sheaves.sectionAlgebra

private abbrev Z := compactAmbientSchemeOver
private abbrev U (a : AmbientChartIndex) : Z.left.Opens := ambientPivotChart a.1 a.2 ''ᵁ ⊤
private abbrev R (a : AmbientChartIndex) := Γ(Z.left,U a)

private def chartOver (a : AmbientChartIndex) : affineComplexScheme (PivotRing a.2) ⟶ Z :=
  Over.homMk (ambientPivotChart a.1 a.2) (ambientPivotChart_over a.1 a.2)

local instance chartOver_open (a : AmbientChartIndex) : IsOpenImmersion (chartOver a).left :=
  inferInstanceAs (IsOpenImmersion (ambientPivotChart a.1 a.2))

private def chartCoordinateEquiv (a : AmbientChartIndex) : R a ≃ₐ[ℂ] MvPolynomial (PivotCoordinateIndex a.2) ℂ :=
  (ExteriorPresheaf.openImageSectionAlgEquiv (chartOver a) ⊤).trans
    ((affineTopSectionAlgEquiv (PivotRing a.2)).trans (ambientPivotPolynomialEquiv a.2))

def witnessPivotTopVolumeCoordinate (a : AmbientChartIndex) : exteriorForms Z 5 (op (U a)) ≃ₗ[R a] R a :=
  topExteriorVolumeCoordinate ((CubicProjectiveForms.transportedPolynomialKaehlerBasis
    (A := CommAlgCat.of ℂ (R a)) (chartCoordinateEquiv a)).reindex (pivotCoordinateOrder a.2).symm)

#print axioms witnessPivotTopVolumeCoordinate

end
end MumfordUpstream.CubicAmbientTopology
