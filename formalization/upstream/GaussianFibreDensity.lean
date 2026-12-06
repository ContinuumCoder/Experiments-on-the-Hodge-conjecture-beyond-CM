import MumfordUpstream.GaussianCofiniteProjectiveFibres
import MumfordUpstream.CurveFibreDensity

/-! The original scalar-coordinate Gaussian fibre map satisfies
the general dense-open theorem for dominant curve morphisms. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory
open Mumford.Betti
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.PiExponent
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Dense opens restrict densely to all but finitely many actual scalar
fibres in the Gaussian construction. -/
theorem generalFibreOpenDensity : GeneralFibreOpenDensity := by
  intro U W f hDom i hOpen hDense
  let : IsIntegral W.toOver.left := inferInstanceAs (IsIntegral W.carrier)
  let : IsDominant f.left := hDom
  let : IsOpenImmersion i.left := hOpen
  let : LocallyOfFiniteType W.structureMap := inferInstanceAs (LocallyOfFiniteType W.structureMap)
  let hNoeth : IsLocallyNoetherian W.carrier :=
    LocallyOfFiniteType.isLocallyNoetherian W.structureMap
  let : IsProper W.structureMap := W.presentation.isProper
  let hCompact : CompactSpace W.carrier := QuasiCompact.compactSpace_of_compactSpace W.structureMap
  let : AlgebraicGeometry.IsNoetherian W.toOver.left :=
    { toIsLocallyNoetherian := hNoeth, toCompactSpace := hCompact }
  let j := ProjectiveLine.chartMap ℂ false
  let : IsOpenImmersion j := ProjectiveLine.chartMap_isOpenImmersion ℂ false
  obtain ⟨bad, hFinite, hGeneral⟩ :=
    PrincipalCurveFibre.cofinite_dense_open_in_fibre f.left i.left hDense j
  refine ⟨bad, hFinite, fun c hc => ?_⟩
  have hs : (finiteParameterPoint c).left = PrincipalCurveFibre.polynomialEvalPoint c ≫ j := by
    change (affineSchemePointEquiv ℂ[X] (Polynomial.aeval c)).left ≫ j = _
    rw [affineComplexPointsOverEquiv_left]
    rfl
  change DenseRange (PrincipalCurveFibre.fibreInclusion f.left i.left (finiteParameterPoint c).left)
  rw [hs]
  exact hGeneral c hc

#print axioms generalFibreOpenDensity

end

end MumfordUpstream.GaussianWeierstrassGraphComparison
