import MumfordUpstream.GaussianOddCoefficientFibre
import MumfordUpstream.GaussianCofiniteTateFibres
import MumfordUpstream.FlatHilbertSurfaceTransport
import MumfordUpstream.GaussianCompactLerayCorrections

/-! A basis of the actual geometric odd quotient supplies a spanning
family in the corresponding image stalk of the compact direct image. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open CategoryTheory Limits TopologicalSpace Polynomial
open Mumford.Betti Mumford.Cubic Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open MumfordUpstream.CurveProjectiveHilbertFamilies
open MumfordUpstream.CurveMarkedOpenLeray
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) (d : ℂ[X])

private abbrev S := TopCat.of (gaussianPrincipalAnalyticParameter d)
private abbrev f := gaussianPrincipalRestrictedMap Y d
private abbrev j := gaussianPrincipalMarkedInclusion Y d
private abbrev δ := gaussianPrincipalRestrictedSign Y d
private abbrev hδ := gaussianPrincipalRestrictedSign_over Y d

abbrev gaussianCompactFourToOdd :
    flatFamilyR4 (f Y d) ⟶ gaussianOddCoefficient Y d :=
  sourceRestrictionImageQuotient (j Y d) (f Y d)
    (𝟙 _ - sourceOverEndomorphism (f Y d) (δ Y d) (hδ Y d))

private abbrev ST {S : TopCat.{0}} (s : S) := rationalStalkFunctor s

theorem gaussianOddStalk_span_of_surfaceBasis
    (c : ℂ) (hc : schemeComplexPoints.underlying (finiteParameterPoint c) ∈
        (gaussianPrincipalParameterOpen d).opensRange)
    (F : GaussianSmoothFibre Y c)
    {I : Type} (t : I → F.F.rationalCohomology 4)
    (ht : Submodule.span ℚ (Set.range (fun i => gaussianActualFibreOddRestriction Y c F (t i))) = ⊤) :
    let s := gaussianAnalyticFibreParameter d c hc
    ∀ (e₀ : (ST s).obj (flatFamilyR4 (f Y d)) ≃ₗ[ℚ] F.F.rationalCohomology 4)
      (e : (ST s).obj (gaussianOddCoefficient Y d) ≃ₗ[ℚ] gaussianActualFibreOddSpace Y c F),
      (∀ x, e ((ST s).map (gaussianCompactFourToOdd Y d) x) =
        gaussianActualFibreOddRestriction Y c F (e₀ x)) →
      Submodule.span ℚ (Set.range (fun i => (ST s).map (gaussianCompactFourToOdd Y d) (e₀.symm (t i)))) = ⊤ := by
  intro s e₀ e he
  let v := fun i => (ST s).map (gaussianCompactFourToOdd Y d) (e₀.symm (t i))
  have hEq : e ∘ v = fun i => gaussianActualFibreOddRestriction Y c F (t i) := by
    funext i
    change e ((ST s).map (gaussianCompactFourToOdd Y d) (e₀.symm (t i))) = _
    rw [he,e₀.apply_symm_apply]
  apply (Submodule.map_injective_of_injective (f := e.toLinearMap) e.injective)
  rw [Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective,Submodule.map_span,← Set.range_comp]
  exact hEq.symm ▸ ht

#print axioms gaussianOddStalk_span_of_surfaceBasis

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
