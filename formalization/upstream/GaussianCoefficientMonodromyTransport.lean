import MumfordUpstream.GaussianOddCoefficientOpenRestriction
import MumfordUpstream.LocalSystemOpenTransport

/-! Monodromy along a smaller Gaussian parameter open is induced from
the original coefficient local system and its actual stalk comparison. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open CategoryTheory TopologicalSpace
open Mumford.Cubic Mumford.DeligneIntersectionComplex Mumford.LocalSystemKernel
open Mumford.SimplyConnectedLocalSheaf
open MumfordUpstream.CurveProjectiveHilbertFamilies MumfordUpstream.CyclicPeriodCompactCurve
open MumfordUpstream.LocalSystemOpenTransport
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open scoped Polynomial

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

private abbrev B := schemeComplexPointsFunctor.obj compactPeriodParameterLine
private abbrev S (c : ℂ[X]) := (Opens.toTopCat B).obj (gaussianPrincipalAnalyticParameter c)
private abbrev ST {S : TopCat.{0}} (s : S) := rationalStalkFunctor s

theorem gaussianPrincipalParameter_locallyPathConnected (c : ℂ[X]) : LocallyPathConnectedSpace (S c) := by
  let h := schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion (gaussianPrincipalParameterOpenOver c)
  let e : S c ≃ₜ {z : ℂ // c.eval z ≠ 0} :=
    h.isEmbedding.toHomeomorph.symm.trans (gaussianPrincipalParameterHomeomorph c)
  have hOpen : IsOpen {z : ℂ | c.eval z ≠ 0} := isOpen_ne_fun c.continuous continuous_const
  let : LocallyPathConnectedSpace {z : ℂ // c.eval z ≠ 0} := hOpen.locallyPathConnectedSpace
  exact e.isOpenEmbedding.locallyPathConnectedSpace

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) {d g : ℂ[X]} (hdg : d ∣ g)

private abbrev j := gaussianPrincipalParameterInclusionOfDvd hdg
private abbrev hj := gaussianPrincipalParameterInclusionOfDvd_isOpenEmbedding hdg
private abbrev L (c : ℂ[X]) := gaussianOddCoefficientImage Y c
private abbrev e := gaussianOddCoefficientOpenRestrictionIso Y hdg

theorem gaussianOddCoefficientLocalSystem (c : ℂ[X])
    (hCompact : ContractibleProductChartBasis (gaussianPrincipalRestrictedMap Y c))
    (hMarked : ContractibleProductChartBasis
      (gaussianPrincipalMarkedInclusion Y c ≫ gaussianPrincipalRestrictedMap Y c)) :
    HasLocalGermBasis (L Y c) := by
  let : LocallyPathConnectedSpace (S c) := gaussianPrincipalParameter_locallyPathConnected c
  exact gaussianOddCoefficient_hasLocalGermBasis Y c hCompact hMarked

variable (Td : LocalSystemPathTransport (L Y d)) (Tg : LocalSystemPathTransport (L Y g))
  (hd : HasLocalGermBasis (L Y d)) (hdT : IsLocalSectionTransport Td) (hgT : IsLocalSectionTransport Tg)

include hd hdT hgT in
theorem gaussianOddCoefficientTransport_open {x y : S g} (q : Path.Homotopic.Quotient x y)
    (a : (ST x).obj (L Y g)) :
    (gaussianOddCoefficientStalkIso Y hdg y).inv (Tg.along q a) =
      Td.along (q.map (j hdg).hom) ((gaussianOddCoefficientStalkIso Y hdg x).inv a) :=
  transport_natural_open (hj hdg) (L Y d) (L Y g) (e Y hdg) hd Td Tg hdT hgT q a

/-- Monodromy of the original local system acting on the actual smaller
coefficient stalk. -/
def gaussianLargerMonodromyOnRestrictedStalk (x : S g) :
    FundamentalGroup (S d) (j hdg x) →* ((ST x).obj (L Y g) ≃ₗ[ℚ] (ST x).obj (L Y g)) :=
  openTransportMonodromyOnStalk (hj hdg) (L Y d) (L Y g) (e Y hdg) Td x

include hd hdT hgT in
theorem gaussianOddCoefficientMonodromy_restriction (x : S g) :
    transportMonodromy Tg x = (gaussianLargerMonodromyOnRestrictedStalk Y hdg Td x).comp
      (FundamentalGroup.map (j hdg).hom x) :=
  transportMonodromy_natural_open (hj hdg) (L Y d) (L Y g) (e Y hdg) hd Td Tg hdT hgT x

include hd hdT hgT in
theorem gaussianOddCoefficientFrame_restriction (x : S g)
    (frame : StalkMonodromyFullFaithful (S g) x) (hg : HasLocalGermBasis (L Y g))
    (hFrame : ∀ p, frame.representation (L Y g) hg p = Tg.along p.toPath) :
    frame.representation (L Y g) hg = (gaussianLargerMonodromyOnRestrictedStalk Y hdg Td x).comp
      (FundamentalGroup.map (j hdg).hom x) := by
  have hs : frame.representation (L Y g) hg = transportMonodromy Tg x := MonoidHom.ext hFrame
  exact hs.trans (gaussianOddCoefficientMonodromy_restriction Y hdg Td Tg hd hdT hgT x)

#print axioms gaussianOddCoefficientTransport_open
#print axioms gaussianOddCoefficientFrame_restriction

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
