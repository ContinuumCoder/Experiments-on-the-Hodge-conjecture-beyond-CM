import MumfordUpstream.CyclicPeriodCompactParameterPoints
import OAI.NumberTheory.PiExponent.Geometry.ProjectiveLineReciprocal

/-! # The reciprocal coordinate on the native parameter projective line -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Mumford.Cubic Mumford.CyclicPeriodField Polynomial
open OAI.AlgebraicGeometry OAI.PiExponent
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

/-- The native projective point with the indicated reciprocal coordinate. -/
def reciprocalParameterPoint (s : ℂ) : schemeComplexPoints compactPeriodParameterLine :=
  schemeComplexPoints.map (Over.homMk (ProjectiveLine.chartMap ℂ true)
    (ProjectiveLine.chartMap_structureMap ℂ true)) (affineSchemePointEquiv ℂ[X] (Polynomial.aeval s))

theorem continuous_reciprocalParameterPoint : Continuous reciprocalParameterPoint := by
  apply (schemeComplexPoints.continuous_map _).comp
    ((affineSchemePointHomeomorph ℂ[X]).continuous.comp ?_)
  apply (affineComplexPoints.continuous_iff _).mpr
  intro a
  change Continuous (fun t : ℂ => Polynomial.aeval t a)
  have eval (t : ℂ) : Polynomial.aeval t a = a.eval t := by
    rw [Polynomial.aeval_def]
    exact Polynomial.eval₂_id
  simpa only [eval] using a.continuous

/-- Where both affine charts apply they denote the same native complex point. -/
theorem finiteParameterPoint_inv_eq_reciprocal (s : ℂ) (hs : s ≠ 0) :
    finiteParameterPoint s⁻¹ = reciprocalParameterPoint s := by
  let u : ℂˣ := Units.mk0 s⁻¹ (inv_ne_zero hs)
  let h := LaurentPolynomial.eval₂ (RingHom.id ℂ) u
  have h₀ : h.comp (ProjectiveLine.zeroPolynomialMap ℂ) = (Polynomial.aeval s⁻¹).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [h, LaurentPolynomial.eval₂_C]
    · simp [h, u, LaurentPolynomial.eval₂_T]
  have h₁ : h.comp (ProjectiveLine.infinityPolynomialMap ℂ) = (Polynomial.aeval s).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [h, LaurentPolynomial.eval₂_C]
    · simp [h, u, LaurentPolynomial.eval₂_T]
  apply Over.OverMorphism.ext
  change (affineComplexPointsOverEquiv ℂ[X] (Polynomial.aeval s⁻¹)).left ≫ ProjectiveLine.chartMap ℂ false =
    (affineComplexPointsOverEquiv ℂ[X] (Polynomial.aeval s)).left ≫ ProjectiveLine.chartMap ℂ true
  rw [affineComplexPointsOverEquiv_left, affineComplexPointsOverEquiv_left, ← h₀, ← h₁]
  have hOverlap := congrArg (fun f => Spec.map (CommRingCat.ofHom h) ≫ f)
    (ProjectiveLine.reciprocalChart_compatibility ℂ)
  change Spec.map (CommRingCat.ofHom h) ≫ (Spec.map (CommRingCat.ofHom
    (ProjectiveLine.zeroPolynomialMap ℂ)) ≫ ProjectiveLine.chartMap ℂ false) =
    Spec.map (CommRingCat.ofHom h) ≫ (Spec.map (CommRingCat.ofHom
      (ProjectiveLine.infinityPolynomialMap ℂ)) ≫ ProjectiveLine.chartMap ℂ true) at hOverlap
  simpa only [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp] using hOverlap

/-- The actual compact projection, expressed in the reciprocal variable. -/
theorem compactPeriodProjection_pathInclusion_reciprocal (b : CoverType) (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (z : unbranchedCover b p) (s : ℂ) (hs : s ≠ 0)
    (hz : z.val.1 = s⁻¹) :
    schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (compactPeriodPathInclusion b p hp z) =
      reciprocalParameterPoint s := by
  rw [compactPeriodProjection_pathInclusion, hz, finiteParameterPoint_inv_eq_reciprocal s hs]

#print axioms finiteParameterPoint_inv_eq_reciprocal
#print axioms compactPeriodProjection_pathInclusion_reciprocal

end

end MumfordUpstream.CyclicPeriodCompactCurve
