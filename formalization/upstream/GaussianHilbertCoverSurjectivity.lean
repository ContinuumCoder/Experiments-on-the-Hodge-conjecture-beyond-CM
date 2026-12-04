import MumfordUpstream.GaussianSurfaceCoversFromHilbert
import MumfordUpstream.PuncturedPlaneLocalSystem
import OAI.AlgebraicGeometry.Foundations.Scheme.ComplexPointExistence

/-! Each completed relative Hilbert multisection has an actual
analytic covering sheet at every point of its principal base open. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory TopologicalSpace Set Polynomial
open Mumford.AffinePunctureCover Mumford.PuncturedPlaneLocalSystem
open MumfordUpstream.CyclicPeriodCompactCurve
open MumfordUpstream.CurveFiniteSurfaceLeray Mumford.FiniteDirectImage
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

theorem gaussianPrincipalAnalyticParameter_pathConnected (g : ℂ[X]) (hg : g ≠ 0) :
    PathConnectedSpace (gaussianPrincipalAnalyticParameter g) := by
  let : Finite {z : ℂ // g.eval z = 0} := finite_gaussianPrincipalParameterExcluded g hg
  obtain ⟨P,⟨e⟩⟩ := exists_gaussianPrincipalAnalyticPuncturedPlane g hg
  let : PathConnectedSpace (puncturedPlane P) := puncturedPlane_pathConnected P
  exact e.symm.surjective.pathConnectedSpace e.symm.continuous

private abbrev CS := Over ProjectiveSpace.complexBase

/-- The analytic covering map is closed and open. Nonemptiness on
scheme points gives an actual complex point by density of closed
points in a complex variety. -/
theorem completedHilbertMultisection_cover_surjective
    {U V : CS} {x : U ⟶ V} {q : V ⟶ compactPeriodParameterLine} {g : ℂ[X]}
    (D : CompletedHilbertMultisection x q g) (hg : g ≠ 0) :
    Function.Surjective ((D.cover hg).ν) := by
  let C := D.cover hg
  let S := TopCat.of (gaussianPrincipalAnalyticParameter g)
  let : PathConnectedSpace S := gaussianPrincipalAnalyticParameter_pathConnected g hg
  let : PreconnectedSpace ((Opens.toTopCat (schemeComplexPointsFunctor.obj compactPeriodParameterLine)).obj
      (gaussianPrincipalAnalyticParameter g)) := inferInstanceAs (PreconnectedSpace S)
  let Ω : D.E.carrier.Opens := D.parameter.left ⁻¹ᵁ (gaussianPrincipalParameterOpen g).opensRange
  let : JacobsonSpace D.E.carrier := LocallyOfFiniteType.jacobsonSpace D.E.structureMap
  have hDense : Dense (closedPoints D.E.carrier) := dense_iff_closure_eq.mpr closure_closedPoints
  have hΩ : Ω.carrier.Nonempty := by
    obtain ⟨x⟩ := D.nonempty
    exact ⟨x.val,x.property⟩
  obtain ⟨y,hyo,hy⟩ := hDense.inter_open_nonempty Ω.carrier Ω.isOpen hΩ
  let e := ComplexPointExistence.complexOverPointsEquivClosedPoints D.E.structureMap
  let z := e.symm ⟨y,hy⟩
  have hz : schemeComplexPoints.underlying z ∈ Ω := by
    have he : (e z).val = y := congrArg Subtype.val (e.apply_symm_apply ⟨y,hy⟩)
    have he' : z.left (IsLocalRing.closedPoint ℂ) = y := he
    change z.left schemeComplexPoints.basePoint ∈ Ω
    rw [show schemeComplexPoints.basePoint = IsLocalRing.closedPoint ℂ from Subsingleton.elim _ _,he']
    exact hyo
  have hν : schemeComplexPoints.map D.parameter z ∈ gaussianPrincipalAnalyticParameter g := by
    rw [gaussianPrincipalAnalyticParameter_eq_schemeAnalyticOpen]
    exact hz
  let z' : C.openCurve := ⟨z,hν⟩
  have hCl : IsClosed (range C.ν) := (finiteCover_isClosedMap C.covering C.finiteFibres).isClosed_range
  have hOp : IsOpen (range C.ν) := C.covering.isOpenMap.isOpen_range
  have hAll : range C.ν = Set.univ := (show IsClopen (range C.ν) from ⟨hCl,hOp⟩).eq_univ
    ⟨C.ν z',Set.mem_range_self z'⟩
  exact Set.range_eq_univ.mp hAll

#print axioms completedHilbertMultisection_cover_surjective

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
