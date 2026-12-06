import MumfordUpstream.CubicWitnessRegularManifold
import MumfordUpstream.CubicRegularAmbient
import MumfordUpstream.IntegralComplexAnalyticOpenPaths
import MumfordUpstream.RationalConstantQuotientScalar
import MumfordUpstream.RationalTopologicalDirectImage

/-! The smooth locus of the fixed cubic is analytically connected. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport
open CubicRegularAmbient
open IntegralComplexAnalyticOpenPaths
open RationalConstantQuotientScalar RationalOrientationSheaf
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.LocalStalkQuasiIso.Constructions
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.ClosedPushforwardExactness.Constructions

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- The fixed smooth algebraic open is integral and nonempty. Its complex
points give the actual smooth locus in the compact witness topology. -/
theorem cubicRegularTop_pathConnected : PathConnectedSpace cubicRegularTop := by
  let X := witnessOriginalRegularOver
  letI : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  have hD : Dense (closedPoints X.left) := dense_iff_closure_eq.mpr closure_closedPoints
  obtain ⟨s⟩ : Nonempty X.left := inferInstance
  obtain ⟨x,_,hx⟩ := hD.inter_open_nonempty Set.univ isOpen_univ ⟨s,mem_univ _⟩
  let a : schemeComplexPoints X := Over.homMk (pointOfClosedPoint X.hom x hx)
    (pointOfClosedPoint_comp X.hom x hx)
  letI : PathConnectedSpace (schemeComplexPoints X) := integralComplexPoints_pathConnected X ⟨a⟩
  exact witnessOriginalRegularPointHomeomorph.symm.pathConnectedSpace

private abbrev L := (rationalSheafPushforward regularCubicInclusion).obj
  (constantRationalSheaf cubicRegularTop)

/-- All automorphisms of the regular support line use a single rational
scalar across the fixed smooth locus. -/
theorem cubicRegularSupport_endomorphism_scalar (f : L ⟶ L) :
    ∃ r : ℚ, f = r • 𝟙 L := by
  let i := regularCubicInclusion
  let b := constantSheafRestriction i
  let : Epi b := moduleSheaf_localQuotient_epi b b (fun x => by
    by_cases h : x ∈ range i
    · obtain ⟨a,rfl⟩ := h
      have hx := constantRestriction_stalk_isIso i
        regularCubicInclusion_isClosedEmbedding.isEmbedding.isInducing a
      exact .inl ⟨hx,hx⟩
    · have hx := closedPushforwardSheaf_stalk_isZero i regularCubicInclusion_isClosedEmbedding
        (constantRationalSheaf cubicRegularTop) x h
      exact .inr ⟨hx,hx⟩)
  let : PathConnectedSpace cubicRegularTop := cubicRegularTop_pathConnected
  exact rationalPushforwardConstant_endomorphism_scalar i f

#print axioms cubicRegularTop_pathConnected
#print axioms cubicRegularSupport_endomorphism_scalar

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
