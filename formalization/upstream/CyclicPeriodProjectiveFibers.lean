import MumfordUpstream.CyclicPeriodProjectivePoints
import OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemeAffineCover
import OAI.AlgebraicGeometry.ComplexPoints.IntegralCharacters
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-! # Finite fibres on the ordinary points of the normalized curve -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Mumford.Cubic Mumford.CyclicPeriodField Set
open OAI.AlgebraicGeometry OAI.PiExponent
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

/-- On a complex scheme the ordinary point is determined by its underlying
scheme point, as a complex character is determined by its kernel. -/
theorem schemeComplexPoints_underlying_injective (X : Over Foundations.Scheme.ProjectiveSpace.complexBase) :
    Function.Injective (schemeComplexPoints.underlying (X := X)) := by
  intro x y h
  obtain ⟨U, hU, ξ, hξ⟩ := schemeComplexPoints.exists_affineOpenPoint_lift X x
  let f := schemeComplexPoints.affineOpenPointMap X U hU
  have hx : x ∈ range f := ⟨ξ, hξ⟩
  have hy : y ∈ range f := by
    change x ∈ range (schemeComplexPoints.affineOpenPointMap X U hU) at hx
    change y ∈ range (schemeComplexPoints.affineOpenPointMap X U hU)
    rw [schemeComplexPoints.range_affineOpenPointMap] at hx ⊢
    change schemeComplexPoints.underlying x ∈ (U : Set X.left) at hx
    change schemeComplexPoints.underlying y ∈ (U : Set X.left)
    rwa [← h]
  obtain ⟨η, hη⟩ := hy
  change f ξ = x at hξ
  rw [← hξ, ← hη] at h ⊢
  change schemeComplexPoints.underlying (schemeComplexPoints.affinePointMap _
    (schemeComplexPoints.affineOpenSchemeMap X U hU) ξ) =
      schemeComplexPoints.underlying (schemeComplexPoints.affinePointMap _
        (schemeComplexPoints.affineOpenSchemeMap X U hU) η) at h
  rw [schemeComplexPoints.underlying_affinePointMap,
    schemeComplexPoints.underlying_affinePointMap] at h
  have hPrime := (schemeComplexPoints.affineOpenSchemeMap X U hU).left.isOpenEmbedding.injective h
  have hChar := ComplexPoints.IntegralCharacters.ClosednessConstruction.character_eq_of_ker_eq ξ η
    (congrArg PrimeSpectrum.asIdeal hPrime)
  exact congrArg f hChar

/-- The projective line carrying the parameter of the cyclic cover. -/
abbrev compactPeriodParameterLine : Over Foundations.Scheme.ProjectiveSpace.complexBase :=
  Over.mk (ProjectiveLine.structureMap ℂ)

/-- The actual relative projection of the normalized curve to the parameter line. -/
def compactPeriodProjectionOver (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :
    compactPeriodOver b p hp ⟶ compactPeriodParameterLine :=
  Over.homMk (compactPeriodProjection b p hp) rfl

/-- The actual finite scheme projection has finite fibres on ordinary complex points. -/
theorem compactPeriodProjection_complexPoints_finite (b : CoverType) (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (x : schemeComplexPoints compactPeriodParameterLine) :
    (schemeComplexPoints.map (compactPeriodProjectionOver b p hp) ⁻¹' {x}).Finite := by
  let π := compactPeriodProjection b p hp
  let f := compactPeriodProjectionOver b p hp
  let : IsFinite π := compactPeriodProjection_isFinite b p hp
  have h := π.finite_preimage_singleton (schemeComplexPoints.underlying x)
  apply (h.preimage (schemeComplexPoints_underlying_injective (compactPeriodOver b p hp)).injOn).subset
  intro y hy
  change schemeComplexPoints.map f y = x at hy
  change π (schemeComplexPoints.underlying y) = schemeComplexPoints.underlying x
  exact congrArg schemeComplexPoints.underlying hy

#print axioms schemeComplexPoints_underlying_injective
#print axioms compactPeriodProjection_complexPoints_finite

end

end MumfordUpstream.CyclicPeriodCompactCurve
