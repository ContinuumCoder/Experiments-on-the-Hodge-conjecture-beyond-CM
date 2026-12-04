import MumfordUpstream.GaussianCompactLerayCorrections
import MumfordUpstream.GaussianPrincipalMonodromy
import MumfordUpstream.LocalSystemMonodromySection
import MumfordUpstream.GaussianOddCoefficientOpenRestriction
import MumfordUpstream.GaussianHilbertCoverSurjectivity

/-! Apply the finite-cover splitting to the precise coefficient
quotient in the odd Gaussian Leray correction. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open CategoryTheory Limits TopologicalSpace Polynomial
open Mumford.Cubic Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open Mumford.SimplyConnectedLocalSheaf
open MumfordUpstream.CurveFiniteSurfaceLeray
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 3200000

private abbrev B := schemeComplexPointsFunctor.obj compactPeriodParameterLine
private abbrev V (g : ℂ[X]) := (Opens.toTopCat B).obj (gaussianPrincipalAnalyticParameter g)
local instance gaussianSurfaceSplitDerived (X : TopCat.{0}) :
    HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _
local instance gaussianSurfaceSplitBiproducts (X : TopCat.{0}) :
    HasFiniteBiproducts (RationalSheaves X) := HasFiniteBiproducts.of_hasFiniteProducts

abbrev gaussianSurfaceCoefficientSum {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p)
    (g : ℂ[X]) {I : Type} [Fintype I] (C : I → GaussianSurfaceCover g)
    (u : ∀ i, GaussianSurfaceAction Y g (C i)) :
    (⨁ fun i => (C i).coefficient) ⟶ gaussianOddCoefficient Y g :=
  biproduct.desc fun i : I => gaussianSurfaceOddCoefficient Y g (C i) (u i)

theorem gaussianSurfaceCoefficientSplit_of_stalk_transports
    {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) {d g : ℂ[X]}
    (hg : g ≠ 0) (hdg : d ∣ g) (s : V g) [LocallyConnectedSpace (V g)]
    (remove : FundamentalGroupSurjectionAfterFiniteRemoval)
    (frame : StalkMonodromyFullFaithful (V g) s) (finiteMonodromy : FiniteCoverMonodromy s frame)
    {I : Type} [Fintype I] (C : I → GaussianSurfaceCover g)
    (u : ∀ i, GaussianSurfaceAction Y g (C i))
    (hL : HasLocalGermBasis (gaussianOddCoefficient Y g))
    (σ : FundamentalGroup (V d) (gaussianAnalyticParameterInclusion hdg s) →*
      ((rationalStalkFunctor s).obj (gaussianOddCoefficient Y g) ≃ₗ[ℚ]
        (rationalStalkFunctor s).obj (gaussianOddCoefficient Y g)))
    (hRestrict : frame.representation _ hL = σ.comp (FundamentalGroup.map (gaussianAnalyticParameterInclusion hdg) s))
    {J : Type} (v : J → (rationalStalkFunctor s).obj (gaussianOddCoefficient Y g))
    (hSpan : Submodule.span ℚ (Set.range v) = ⊤)
    (hTransport : ∀ i, ∃ k, σ k (v i) ∈ ((rationalStalkFunctor s).map
      (gaussianSurfaceCoefficientSum Y g C u)).hom.range) :
    hasCoefficientSplit Y g C u :=
  exists_joint_section_of_transported_cover_stalk (B := B) (U := gaussianPrincipalAnalyticParameter g)
    s frame finiteMonodromy C hL
    (fun j : I => gaussianSurfaceOddCoefficient Y g (C j) (u j))
    (FundamentalGroup.map (gaussianAnalyticParameterInclusion hdg) s)
    (gaussianAnalyticParameter_fundamentalGroup_surjective remove hg hdg s)
    σ hRestrict v hSpan hTransport

#print axioms gaussianSurfaceCoefficientSplit_of_stalk_transports

/-- The classifying point may lie in the original principal open.
Transported classes on the smaller open are compared with its
coefficient stalk through the native open restriction isomorphism. -/
theorem gaussianSurfaceCoefficientSplit_of_parallel_transports
    {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) {d g : ℂ[X]}
    (hd : d ≠ 0) (hg : g ≠ 0) (hdg : d ∣ g) (s : V g) [LocallyConnectedSpace (V g)]
    (remove : FundamentalGroupSurjectionAfterFiniteRemoval)
    (frame : StalkMonodromyFullFaithful (V g) s) (finiteMonodromy : FiniteCoverMonodromy s frame)
    {I : Type} [Fintype I] (C : I → GaussianSurfaceCover g) (u : ∀ i, GaussianSurfaceAction Y g (C i))
    (hCompact : ContractibleProductChartBasis (gaussianPrincipalRestrictedMap Y g))
    (hMarked : ContractibleProductChartBasis (gaussianPrincipalMarkedInclusion Y g ≫ gaussianPrincipalRestrictedMap Y g)) :
    let t := gaussianPrincipalParameterInclusionOfDvd hdg s
    let L := gaussianOddCoefficient Y d
    let L' := gaussianOddCoefficient Y g
    let e : (rationalStalkFunctor t).obj L ≃ₗ[ℚ] (rationalStalkFunctor s).obj L' :=
      (gaussianOddCoefficientStalkIso Y hdg s).toLinearEquiv
    ∀ (T : LocalSystemPathTransport L) (σ : FundamentalGroup (V d) t →*
      ((rationalStalkFunctor s).obj L' ≃ₗ[ℚ] (rationalStalkFunctor s).obj L')),
      (∀ γ : FundamentalGroup (V d) t, ∀ x, σ γ (e x) = e (T.along γ.toPath x)) →
      frame.representation L' (gaussianOddCoefficient_hasLocalGermBasis Y g hCompact hMarked) =
        σ.comp (FundamentalGroup.map (gaussianAnalyticParameterInclusion hdg) s) →
      ∀ (a : V d) (v : I → (rationalStalkFunctor a).obj L),
        Submodule.span ℚ (Set.range v) = ⊤ →
        ∀ r : I → Path.Homotopic.Quotient a t,
          (∀ i, e (T.along (r i) (v i)) ∈ ((rationalStalkFunctor s).map
            (gaussianSurfaceCoefficientSum Y g C u)).hom.range) →
          hasCoefficientSplit Y g C u := by
  intro t L L' e T σ hσ hRestrict a v hSpan r hSheets
  let : PathConnectedSpace (V d) := gaussianPrincipalAnalyticParameter_pathConnected d hd
  let q : Path.Homotopic.Quotient a t := ⟦PathConnectedSpace.somePath a t⟧
  obtain ⟨w,hw,hTrans⟩ := exists_spanning_stalk_of_parallel_transports T e
    ((rationalStalkFunctor s).map (gaussianSurfaceCoefficientSum Y g C u)).hom σ hσ v hSpan q r hSheets
  exact gaussianSurfaceCoefficientSplit_of_stalk_transports Y hg hdg s remove frame finiteMonodromy C u
    (gaussianOddCoefficient_hasLocalGermBasis Y g hCompact hMarked) σ hRestrict w hw hTrans

#print axioms gaussianSurfaceCoefficientSplit_of_parallel_transports

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
