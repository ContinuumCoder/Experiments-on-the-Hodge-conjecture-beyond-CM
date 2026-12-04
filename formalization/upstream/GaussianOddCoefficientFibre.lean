import MumfordUpstream.GaussianMarkedAnalyticFibre
import MumfordUpstream.CurveOddRestrictionGeometricFibre

/-! The actual odd coefficient of the Gaussian family has the odd
restriction quotient of its specified smooth projective fibre as stalk. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open CategoryTheory Limits TopologicalSpace TopCat.Presheaf Polynomial
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward Mumford.Betti Mumford.Cubic
open Mumford (rationalOddPart oddRestrictionQuotient)
open Mumford.CurveFiberStalk Mumford.FiberBettiStalk
open MumfordUpstream.CurveOddRestrictionGeometricFibre
open MumfordUpstream.CurveDirectImageStalkNaturality MumfordUpstream.CurveMarkedOpenLeray
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

private abbrev R := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ
local instance gaussianOddFibreDerived (S : TopCat.{0}) :
    HasDerivedCategory (RationalSheaves S) := HasDerivedCategory.standard _
private abbrev T {S : TopCat.{0}} (s : S) := TopCat.Sheaf.forget R S ⋙ stalkFunctor R s
private abbrev H4 (S : TopCat.{0}) := DerivedCategory.Plus.homologyFunctor (RationalSheaves S) 4

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) (g : ℂ[X]) (c : ℂ)
  (hc : schemeComplexPoints.underlying (finiteParameterPoint c) ∈ (gaussianPrincipalParameterOpen g).opensRange)
  (M : GaussianSmoothFibre Y c)

private abbrev X := gaussianPrincipalTotalSpace Y g
private abbrev U := (Opens.toTopCat (X Y g)).obj (gaussianPrincipalMarkedOpen Y g)
private abbrev S := (Opens.toTopCat (schemeComplexPointsFunctor.obj compactPeriodParameterLine)).obj
  (gaussianPrincipalAnalyticParameter g)
private abbrev f := gaussianPrincipalRestrictedMap Y g
private abbrev i := gaussianPrincipalMarkedInclusion Y g
private abbrev d := gaussianPrincipalRestrictedSign Y g
private abbrev hd := gaussianPrincipalRestrictedSign_over Y g
private abbrev A := (H4 (S g)).obj (directImageConstant (f Y g))
private abbrev φ := (H4 (S g)).map ((𝟙 _ - sourceOverEndomorphism (f Y g) (d Y g) (hd Y g)) ≫
  sourceRestriction (i Y g) (f Y g))
private abbrev s := gaussianAnalyticFibreParameter g c hc
private abbrev pull {X Y : TopCat.{0}} (v : X ⟶ Y) := (Functor.singularCohomologyPullback Q v 4).hom
private abbrev v := pull (schemeComplexPointsFunctor.map (gaussianSmoothFibreOpen Y c M))
private abbrev δ := pull (schemeComplexPointsFunctor.map (gaussianSmoothFibreSign Y c M))
private abbrev β : TopCat.of M.F.analyticSpace ≅ fiberSpace (f Y g) (s g c hc) :=
  TopCat.isoOfHomeo (gaussianSmoothFibreAnalyticComparison Y g c hc M)

variable [LocallyPathConnectedSpace (X Y g)] [StronglyLocallyContractibleSpace (X Y g)] [MetrizableSpace (X Y g)]
  [LocallyPathConnectedSpace (U Y g)] [StronglyLocallyContractibleSpace (U Y g)] [MetrizableSpace (U Y g)]
  (J : InjectiveResolution (constantRationalSheaf (X Y g))) (I : InjectiveResolution (constantRationalSheaf (U Y g)))

include I in
/-- At the actual parameter, the Lean image factorization agrees with the
odd restriction used to choose the original algebraic surface basis. -/
theorem exists_gaussianOddCoefficientFibreEquiv
    (hX : ContractibleProductChartBasis (f Y g)) (hU : ContractibleProductChartBasis (i Y g ≫ f Y g)) :
    ∃ (e₀ : (T (s g c hc)).obj (A Y g) ≃ₗ[ℚ] M.F.rationalCohomology 4)
      (e : (T (s g c hc)).obj (image (φ Y g)) ≃ₗ[ℚ] ((v Y c M).comp (rationalOddPart (δ Y c M))).range),
      (∀ x, e₀ x =
        Functor.singularCohomologyPullback Q
          (β Y g c hc M).hom 4
          (derivedStalkToFiberBetti (f Y g) J 4 (s g c hc) x)) ∧
      ∀ x, e ((T (s g c hc)).map (factorThruImage (φ Y g)) x) =
        oddRestrictionQuotient (δ Y c M) (v Y c M) (e₀ x) := by
  let γ : schemeComplexPointsFunctor.obj (actualComplexFibre (Y.openChart ≫ Y.parameter) (finiteParameterPoint c)) ≅
      fiberSpace (i Y g ≫ f Y g) (s g c hc) := TopCat.isoOfHomeo (gaussianMarkedFibreAnalyticComparison Y g c hc M)
  let v := schemeComplexPointsFunctor.map (gaussianSmoothFibreOpen Y c M)
  let δ := schemeComplexPointsFunctor.map (gaussianSmoothFibreSign Y c M)
  exact exists_geometricOddImageStalkEquiv (i Y g) (f Y g) (d Y g) (hd Y g) J I (s g c hc) 4 (β Y g c hc M) γ v δ
    (gaussianMarkedFibreAnalyticComparison_inclusion Y g c hc M)
    (gaussianSmoothFibreAnalyticComparison_sign Y g c hc M) hX hU

#print axioms exists_gaussianOddCoefficientFibreEquiv

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
