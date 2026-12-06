import MumfordUpstream.GaussianQuarticPencilRationalConnectivity
import MumfordUpstream.GaussianCofiniteProjectiveFibres
import MumfordUpstream.GaussianFixedModelRationalConnectivityFromConic

/-! Rational connectedness of the actual Gaussian compact model and of
every smooth projective model of a nonzero marked fibre. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits Set
open Mumford.Betti Mumford.Cubic
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.GaussianCompactCubicChart
open MumfordUpstream.GaussianAuxiliaryCurves MumfordUpstream.GaussianWeierstrassScheme
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2450000

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p)

private abbrev T (c : ℂ) := actualComplexFibre (Y.openChart ≫ Y.parameter) (finiteParameterPoint c)
private abbrev F (c : ℂ) := complexProjectiveFibre Y.parameter (finiteParameterPoint c)

private def gaussianActualFibreNormalizedIso (c : ℂ) (hc : c ≠ 0) :
    T Y c ≅ affineSchemeOver ℂ (GaussianFixedNormalizedRing p c) := by
  let par := exists_rootParameterCharacter_of_ne_zero c hc
  let r := Classical.choose par
  have hr : rootOriginalCharacter r puncturedParameterCoordinate = c := (Classical.choose_spec par).1
  let Or := Over.mk (pullback.snd _ _ : originalGaussianFibre p r ⟶ Spec (.of ℂ))
  let Nor := affineSchemeOver ℂ (GaussianFixedWeierstrassRing p (rootOriginalCharacter r puncturedParameterCoordinate))
  let e : Or ≅ T Y c := Over.isoMk (gaussianOriginalMarkedFibreIso Y c r hr) (gaussianOriginalMarkedFibreIso_structure Y c r hr)
  let e' : Nor ≅ Or := Over.isoMk (gaussianFixedWeierstrassFibreIso p r) (gaussianFixedWeierstrassFibreIso_structure p r)
  have hC : rootOriginalCharacter r puncturedParameterCoordinate ≠ 0 := hr.symm ▸ hc
  let e'' : Nor ≅ affineSchemeOver ℂ (GaussianFixedNormalizedRing p c) := by
    rw [← hr]
    exact affineIsoOfAlgEquiv (gaussianFixedNormalizedEquiv p _ hC)
  exact e.symm ≪≫ e'.symm ≪≫ e''

theorem gaussianActualNonzeroFibre_model_rationallyConnected_of_conic
    (hp : Function.Injective p) (c : ℂ) (hc : c ≠ 0)
    (W : Variety) (hOpen : CommonNonemptyOpen W.toOver (T Y c)) : RationallyConnected W :=
  gaussianFixedModel_rationallyConnected_of_conic p hp c hc W
    (commonNonemptyOpen_compIso (gaussianActualFibreNormalizedIso Y c hc) hOpen)

/-- The nonzero original fibre has the rationally connected model
calculated from its actual monic quartic fibration. -/
theorem gaussianActualNonzeroFibre_model_rationallyConnected
    (ghs : RationalConnectivityFromAffineGeneralFibres)
    (hp : Function.Injective p) (c : ℂ) (hc : c ≠ 0)
    (W : Variety) (hOpen : CommonNonemptyOpen W.toOver (T Y c)) : RationallyConnected W := by
  let e := gaussianActualFibreNormalizedIso Y c hc
  let i := complexFibreMap Y.parameter (finiteParameterPoint c) Y.openChart
  let : IsSeparated compactPeriodParameterLine.hom :=
    inferInstanceAs (IsSeparated (OAI.PiExponent.ProjectiveLine.structureMap ℂ))
  let P := complexProjectiveFibre_presentation Y.parameter (finiteParameterPoint c)
  let : LocallyOfFinitePresentation (F Y c).hom := P.locallyOfFinitePresentation
  let : IsOpenImmersion i.left := complexFibreMap_isOpenImmersion Y.parameter (finiteParameterPoint c) Y.openChart Y.chartOpen
  have hFT' : LocallyOfFiniteType (T Y c).hom := i.w ▸ inferInstanceAs (LocallyOfFiniteType (i.left ≫ (F Y c).hom))
  let : LocallyOfFiniteType (T Y c).hom := hFT'
  let : IsIso e.inv.left := inferInstanceAs (IsIso ((Over.forget _).map e.inv))
  have hFT : LocallyOfFiniteType (affineSchemeOver ℂ (GaussianFixedNormalizedRing p c)).hom :=
    e.inv.w ▸ inferInstanceAs (LocallyOfFiniteType (e.inv.left ≫ (T Y c).hom))
  exact gaussianFixedModel_rationallyConnected_of_pencils ghs p hp c hc hFT W (commonNonemptyOpen_compIso e hOpen)

/-- Apply rational connectedness over the parameter line to the literal
compact quotient, using the same fixed nonzero model at each good point. -/
theorem gaussianQuotientFamily_rationallyConnected
    (ghs : RationalConnectivityFromAffineGeneralFibres)
    (ghsProper : RationalConnectivityOverProjectiveLine)
    (smooth : GenericSmoothnessOverComplexProjectiveLine) (density : GeneralFibreOpenDensity)
    (smoothReduced : SmoothComplexSchemeIsReduced)
    (hp : Function.Injective p) : RationallyConnected Y.W := by
  obtain ⟨Z,hZ,hSm⟩ := gaussianCofinite_fibre_smooth Y smooth
  obtain ⟨D,hD,hI⟩ := gaussianCofinite_fibre_isIntegral_of_smooth Y density smoothReduced
  apply ghsProper Y.W Y.parameter (gaussianCompactParameter_isDominant Y)
  refine ⟨insert 0 (Z ∪ D),(hZ.union hD).insert 0,fun c hc => ?_⟩
  have hn : c ≠ 0 := fun he => hc (Or.inl he)
  have hs := hSm c (fun h => hc (Or.inr (Or.inl h)))
  have hi := hI c (fun h => hc (Or.inr (Or.inr h))) hs
  let : IsSeparated compactPeriodParameterLine.hom :=
    inferInstanceAs (IsSeparated (OAI.PiExponent.ProjectiveLine.structureMap ℂ))
  let W := complexProjectiveFibre_variety Y.parameter (finiteParameterPoint c) hs hi
  let j : T Y c ⟶ W.toOver := complexFibreMap Y.parameter (finiteParameterPoint c) Y.openChart
  let : IsIntegral (T Y c).left := gaussianFibreOpen_isIntegral Y c hn
  have hj : IsOpenImmersion j.left := complexFibreMap_isOpenImmersion Y.parameter (finiteParameterPoint c) Y.openChart Y.chartOpen
  have hOpen : CommonNonemptyOpen W.toOver (T Y c) := ⟨T Y c,inferInstance,j,𝟙 _,hj,inferInstance⟩
  exact ⟨W,gaussianActualNonzeroFibre_model_rationallyConnected Y ghs hp c hn W hOpen,⟨Iso.refl _⟩⟩

#print axioms gaussianActualNonzeroFibre_model_rationallyConnected
#print axioms gaussianActualNonzeroFibre_model_rationallyConnected_of_conic
#print axioms gaussianQuotientFamily_rationallyConnected

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
