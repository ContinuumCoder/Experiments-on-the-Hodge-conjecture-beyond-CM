import MumfordUpstream.GaussianPrincipalParameterPoints
import MumfordUpstream.CurveFiniteSurfaceCoverSum
import MumfordUpstream.CurveFinitePunctures
import OAI.AlgebraicGeometry.Cycles.Functoriality.Covering

/-! The compactification of a finite étale multisection gives the actual
finite covering and connected puncture data required by parabolic Leray. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory TopologicalSpace Set Polynomial
open Mumford.Betti Mumford.CurveConstantExtension
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.CurveFinitePunctures
open MumfordUpstream.CurveFiniteSurfaceLeray MumfordUpstream.RationalDirectImageOpenBaseChange
open OAI.AlgebraicGeometry.Cycles.Functoriality
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private abbrev B := schemeComplexPointsFunctor.obj compactPeriodParameterLine
private abbrev Etop (E : Variety) := schemeComplexPointsFunctor.obj E.toOver

variable {E : Variety} (νbar : E.toOver ⟶ compactPeriodParameterLine) (g : ℂ[X])

private abbrev q := schemeComplexPointsFunctor.map νbar
private abbrev V : Opens B := gaussianPrincipalAnalyticParameter g
private abbrev U := (Opens.map (q νbar)).obj (V g)
private abbrev ν := restrictedMap (q νbar) (V g)

/-- A finite morphism has finite fibres on genuine complex points,
including above the omitted ramification values. -/
theorem finiteComplexFibresOfFiniteParameterMap (hf : IsFinite νbar.left) (y : B) :
    ((q νbar) ⁻¹' ({y} : Set B)).Finite := by
  let : IsFinite νbar.left := hf
  have h := νbar.left.finite_preimage_singleton (schemeComplexPoints.underlying y)
  apply (h.preimage (schemeComplexPoints_underlying_injective E.toOver).injOn).subset
  intro x hx
  change schemeComplexPoints.map νbar x = y at hx
  exact congrArg schemeComplexPoints.underlying hx

private theorem punctures_finite (hf : IsFinite νbar.left) (hg : g ≠ 0) :
    ((U νbar g : Set (Etop E))ᶜ).Finite := by
  have h := gaussianPrincipalAnalyticParameter_complement_finite g hg
  change ((q νbar) ⁻¹' ((V g : Set B)ᶜ)).Finite
  exact h.preimage' (fun x _ => finiteComplexFibresOfFiniteParameterMap νbar hf x)

private theorem puncturedCover_connectedBasis (hDim : E.complexDimension = 1)
    (hf : IsFinite νbar.left) (hg : g ≠ 0) :
    HasConnectedPreimageBasis (U νbar g).inclusion' := by
  let : T1Space (Etop E) := inferInstanceAs (T1Space E.analyticSpace)
  let : ChartedSpace E.analyticModel (Etop E) := E.analyticSpace_chartedSpace
  let Z := ((U νbar g : Set (Etop E))ᶜ)
  have hZ := punctures_finite νbar g hf hg
  have he : (⟨Zᶜ,hZ.isClosed.isOpen_compl⟩ : Opens (Etop E)) = U νbar g :=
    Opens.ext (compl_compl _)
  have hFinrank : 1 < Module.rank ℝ E.analyticModel := by
    rw [← Module.finrank_eq_rank]
    simp [OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective.IntegralProjectiveVariety.analyticModel,hDim]
  exact he ▸ finitePunctures_hasConnectedPreimageBasis_of_rank hFinrank Z hZ

/-- On a principal open where the actual analytic parameter map is a
local homeomorphism, its compact finite extension supplies every
field of the finite-cover datum used for the surface correction. -/
def compactSurfaceCoverOfParameterMap (hDim : E.complexDimension = 1)
    (hf : IsFinite νbar.left) (hg : g ≠ 0) (hl : IsLocalHomeomorph (ν νbar g)) :
    CompactSurfaceCover (V g) := by
  let : T2Space B := compactPeriodParameterLine_t2Space
  let : T2Space (Etop E) := inferInstanceAs (T2Space E.analyticSpace)
  let : CompactSpace (Etop E) := inferInstanceAs (CompactSpace E.analyticSpace)
  let : T2Space ((Opens.toTopCat (Etop E)).obj (U νbar g)) :=
    (U νbar g).isOpenEmbedding.isEmbedding.t2Space
  have hp : IsProperMap (q νbar) := (q νbar).hom.continuous.isProperMap
  have hr : IsProperMap (ν νbar g) := hp.restrictPreimage (V g : Set B)
  exact
    { openCurve := (Opens.toTopCat (Etop E)).obj (U νbar g)
      compactCurve := Etop E
      i := (U νbar g).inclusion'
      ν := ν νbar g
      νbar := q νbar
      comm := by rfl
      openEmbedding := (U νbar g).isOpenEmbedding
      connectedBasis := puncturedCover_connectedBasis νbar g hDim hf hg
      covering := Covering.Construction.covering_of_proper_localHomeomorph (ν νbar g) hr hl
      finiteFibres := Covering.Construction.finite_fiber_of_proper_localHomeomorph (ν νbar g) hr hl
      closedMap := hp.isClosedMap
      finiteCompactFibres := finiteComplexFibresOfFiniteParameterMap νbar hf }

#print axioms compactSurfaceCoverOfParameterMap

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
