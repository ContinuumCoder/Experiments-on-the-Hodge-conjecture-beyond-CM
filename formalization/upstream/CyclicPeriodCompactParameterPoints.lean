import MumfordUpstream.CyclicPeriodCompactPaths
import MumfordUpstream.CyclicPeriodProjectiveFibers
import OAI.AlgebraicGeometry.CycleClass.Thom.SeparatedSchemeTopology

/-! # The parameter projection on the ordinary compact curve -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Mumford.Cubic Mumford.CyclicPeriodField Polynomial
open OAI.AlgebraicGeometry OAI.PiExponent
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

theorem compactPeriodParameterLine_t2Space : T2Space (schemeComplexPoints compactPeriodParameterLine) := by
  let : IsProper compactPeriodParameterLine.hom := ProjectiveLine.structureMap_isProper ℂ
  exact CycleClass.Thom.SeparatedSchemeTopology.Constructions.schemePoints_t2 compactPeriodParameterLine

/-- The finite affine parameter chart in the native projective line. -/
def finiteParameterChartOver : affineSchemeOver ℂ ℂ[X] ⟶ compactPeriodParameterLine :=
  Over.homMk (ProjectiveLine.chartMap ℂ false) (ProjectiveLine.chartMap_structureMap ℂ false)

/-- The point with finite coordinate `t` in the native projective parameter line. -/
def finiteParameterPoint (t : ℂ) : schemeComplexPoints compactPeriodParameterLine :=
  schemeComplexPoints.map finiteParameterChartOver (affineSchemePointEquiv ℂ[X] (Polynomial.aeval t))

theorem continuous_finiteParameterPoint : Continuous finiteParameterPoint := by
  apply (schemeComplexPoints.continuous_map finiteParameterChartOver).comp
    ((affineSchemePointHomeomorph ℂ[X]).continuous.comp ?_)
  apply (affineComplexPoints.continuous_iff _).mpr
  intro a
  change Continuous (fun t : ℂ => Polynomial.aeval t a)
  have eval (t : ℂ) : Polynomial.aeval t a = a.eval t := by
    rw [Polynomial.aeval_def]
    exact Polynomial.eval₂_id
  simpa only [eval] using a.continuous

/-- On the specified unbranched affine model of the compact normalization,
the algebraic projection is exactly the parameter of the original periods. -/
theorem compactPeriodProjection_pathInclusion (b : CoverType) (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (z : unbranchedCover b p) :
    schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (compactPeriodPathInclusion b p hp z) =
      finiteParameterPoint z.val.1 := by
  let A := UnbranchedCoverRing b p
  let h := Algebra.algHom ℂ ℂ[X] A
  let e := affineAlgHomOverSpecEquiv ℂ ℂ[X] A h
  let j := compactPeriodUnbranchedOpenOver b p hp
  let k := compactPeriodProjectionOver b p hp
  let E := unbranchedCoverSchemeHomeomorph b p
  let q := E.symm z
  let F := affineSchemePointEquiv A
  let ξ := F.symm q
  have he : j ≫ k = e ≫ finiteParameterChartOver := by
    apply Over.OverMorphism.ext
    exact compactPeriodUnbranchedOpen_over_projection b p hp
  have hq : F ξ = q := F.apply_symm_apply q
  have hξ : affineComplexPoints.comap h ξ = Polynomial.aeval z.val.1 := by
    apply Polynomial.algHom_ext
    rw [Polynomial.aeval_X]
    have ht := congrArg (fun x : unbranchedCover b p => x.val.1) (E.apply_symm_apply z)
    change (unbranchedCoverAffineHomeomorph b p
      ((affineSchemePointHomeomorph (UnbranchedCoverRing b p)).symm q)).val.1 = z.val.1 at ht
    have hχ : (affineSchemePointHomeomorph (UnbranchedCoverRing b p)).symm q = ξ := rfl
    rw [hχ] at ht
    rw [unbranchedCoverAffineHomeomorph_coordinates] at ht
    exact ht
  rw [compactPeriodPathInclusion_eq_pointMap]
  change (q ≫ j) ≫ k = affineSchemePointEquiv ℂ[X] (Polynomial.aeval z.val.1) ≫ finiteParameterChartOver
  rw [Category.assoc, he, ← hq, ← Category.assoc, ← affineSchemePointEquiv_comap, hξ]

#print axioms compactPeriodParameterLine_t2Space
#print axioms compactPeriodProjection_pathInclusion

end

end MumfordUpstream.CyclicPeriodCompactCurve
