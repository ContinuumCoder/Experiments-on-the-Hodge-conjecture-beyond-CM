import MumfordUpstream.GaussianEllipticDifferentialOverlap
import MumfordUpstream.GaussianAuxiliarySmoothProjective
import OAI.NumberTheory.PiExponent.Geometry.CurveModelInfinityGenericPoint

/-! The finite and reciprocal charts of the actual auxiliary elliptic curve. -/

namespace MumfordUpstream.GaussianAuxiliaryCurves

open AlgebraicGeometry CategoryTheory Opposite
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.PiExponent OAI.PiExponent.CurveZeroPole OAI.PiExponent.CurveNormalizationModel

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1100000

private abbrev S := compactOver .E₀
private abbrev X := compactCurve .E₀
private abbrev F := CurveField .E₀
private abbrev x := parameter .E₀
private abbrev hx := parameter_transcendental .E₀

/-- The reciprocal chart in the native normalization, over the complex base. -/
def compactEllipticReciprocalOver :
    affineSchemeOver ℂ (AuxiliaryReciprocalRing .E₀) ⟶ S :=
  Over.homMk (infinityChartInclusion x hx) (by
    change infinityChartInclusion x hx ≫ compactStructureMap .E₀ =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (AuxiliaryReciprocalRing .E₀)))
    unfold compactStructureMap compactProjection
    rw [← Category.assoc,infinityChart_projection,Category.assoc,
      ProjectiveLine.chartMap_structureMap,parameterChartProjection,← Spec.map_comp]
    rfl)

def ellipticChartRing : Bool → CommAlgCat ℂ
  | false => CommAlgCat.of ℂ (AffineRing .E₀)
  | true => CommAlgCat.of ℂ (AuxiliaryReciprocalRing .E₀)

def ellipticChartInclusion (i : Bool) : affineSchemeOver ℂ (ellipticChartRing i) ⟶ S :=
  match i with
  | false => compactFiniteChartOver .E₀
  | true => compactEllipticReciprocalOver

instance ellipticChartInclusion_isOpenImmersion (i : Bool) : IsOpenImmersion (ellipticChartInclusion i).left := by
  cases i
  · exact compactFiniteChart_isOpenImmersion .E₀
  · exact infinityChartInclusion_isOpenImmersion x hx

def ellipticChartOpen (i : Bool) : X.Opens :=
  (ellipticChartInclusion i).left ''ᵁ ⊤

theorem ellipticChartOpen_eq_opensRange (i : Bool) :
    ellipticChartOpen i = (ellipticChartInclusion i).left.opensRange :=
  Scheme.Hom.image_top_eq_opensRange _

theorem ellipticChartOpen_covers (z : X) : ∃ i, z ∈ ellipticChartOpen i := by
  rcases parameterCurve_twoChartCover x hx z with h | h
  · refine ⟨false,?_⟩
    rw [ellipticChartOpen_eq_opensRange]
    change z ∈ (compactFiniteChart .E₀).opensRange
    rw [compactFiniteChart_opensRange,compactProjection,parameterCurveProjection_preimage_zero]
    exact h
  · refine ⟨true,?_⟩
    rw [ellipticChartOpen_eq_opensRange]
    exact h

theorem ellipticChartOpen_isAffine (i : Bool) : IsAffineOpen (ellipticChartOpen i) := by
  have h := (Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion (ellipticChartInclusion i).left).mpr
    (isAffineOpen_top (Spec (.of (ellipticChartRing i))))
  exact h

def ellipticChartToField (i : Bool) : ellipticChartRing i →ₐ[ℂ] F :=
  match i with
  | false => (affineEmbedding .E₀).restrictScalars ℂ
  | true => ellipticReciprocalToField

theorem ellipticChartToField_generic (i : Bool) :
    Spec.map (CommRingCat.ofHom (ellipticChartToField i).toRingHom) ≫ (ellipticChartInclusion i).left =
      compactAuxiliaryGenericPoint .E₀ := by
  cases i
  · exact compactFiniteChart_generic .E₀
  · exact (parameterCurveGenericPoint_eq_infinityChart x hx).symm

#print axioms ellipticChartOpen_covers
#print axioms ellipticChartToField_generic

end

end MumfordUpstream.GaussianAuxiliaryCurves
