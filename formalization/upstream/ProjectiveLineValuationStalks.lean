import OAI.NumberTheory.PiExponent.Geometry.ProjectiveLineCharts
import OAI.AlgebraicGeometry.NumericalDimension.ProjectiveCurves
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Polynomial.Basic

/-! The stalks of the projective line are the valuation localizations
on its two polynomial charts. -/

namespace MumfordUpstream.ProjectiveLineValuationStalks

open AlgebraicGeometry CategoryTheory Set TopologicalSpace
open OAI.PiExponent.ProjectiveLine

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

attribute [local instance] MvPolynomial.gradedAlgebra

theorem complexProjectiveLine_isIntegral : IsIntegral (projectiveLine ℂ) := by
  change IsIntegral (Proj (MvPolynomial.homogeneousSubmodule Bool ℂ))
  apply OAI.NumericalDimensionOneCurveAux.proj_integral
  intro h
  let x : projectiveLine ℂ := chartMap ℂ false (⊥ : PrimeSpectrum (Polynomial ℂ))
  exact x.not_irrelevant_le (h ▸ bot_le)

local instance : IsIntegral (projectiveLine ℂ) := complexProjectiveLine_isIntegral

theorem valuationRing_stalk (x : projectiveLine ℂ) :
    ValuationRing ((projectiveLine ℂ).presheaf.stalk x) := by
  have hx : x ∈ ⨆ i : Bool, (chartMap ℂ i).opensRange := by
    rw [chartMap_cover]
    trivial
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx
  obtain ⟨p,rfl⟩ : x ∈ range (chartMap ℂ i) := hi
  let z : PrimeSpectrum (Polynomial ℂ) := p
  let A := Localization.AtPrime z.asIdeal
  let _ : IsPrincipalIdealRing (Polynomial ℂ) :=
    @EuclideanDomain.instIsPrincipalIdealRing (Polynomial ℂ) Polynomial.instEuclideanDomain
  let _ : IsPrincipalIdealRing A := inferInstanceAs (IsPrincipalIdealRing (Localization.AtPrime z.asIdeal))
  let _ : ValuationRing A := inferInstanceAs (ValuationRing (Localization.AtPrime z.asIdeal))
  let e₀ : A ≃+* (Spec (.of (Polynomial ℂ))).presheaf.stalk p :=
    (StructureSheaf.stalkIso (Polynomial ℂ) z).toRingEquiv
  let e := e₀.trans (asIso ((chartMap ℂ i).stalkMap p)).commRingCatIsoToRingEquiv.symm
  refine { cond' := ?_ }
  intro a b
  obtain ⟨c,hc⟩ := PreValuationRing.cond' (e.symm a) (e.symm b)
  exact ⟨e c,hc.imp (fun h => by simpa using congrArg e h) (fun h => by simpa using congrArg e h)⟩

#print axioms valuationRing_stalk

end

end MumfordUpstream.ProjectiveLineValuationStalks
