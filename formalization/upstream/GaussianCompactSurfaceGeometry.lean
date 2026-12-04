import MumfordUpstream.GaussianHilbertSurfaceCycle
import MumfordUpstream.HilbertComponentPaths
import MumfordUpstream.GaussianRestrictedSchemePoints
import OAI.AlgebraicGeometry.Foundations.Scheme.ComplexPointExistence

/-! The compact surface model has the finite, étale, path-connected
open required by its geometric correspondence action. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits Set TopologicalSpace Polynomial
open Mumford.Betti Mumford.Cubic
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.CurveProjectiveHilbertFamilies
open MumfordUpstream.CurveSmoothRelativeProductModel
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction.Construction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000

private abbrev CS := Over ProjectiveSpace.complexBase
private abbrev S (g : ℂ[X]) := (gaussianPrincipalParameterOpen g).opensRange
private abbrev A {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) (g : ℂ[X]) := Y.parameter.left ⁻¹ᵁ S g

theorem gaussianCompactModel_openNoetherian (R : Variety) (V : R.toOver.left.Opens) :
    IsNoetherian (openSchemeOver R.toOver V).left := by
  let : IsNoetherian R.toOver.left := R.presentation.projective.isNoetherian
  let : IsLocallyNoetherian (openSchemeOver R.toOver V).left :=
    LocallyOfFiniteType.isLocallyNoetherian V.ι
  let : CompactSpace (openSchemeOver R.toOver V).left := QuasiCompact.compactSpace_of_compactSpace V.ι
  exact ⟨⟩

theorem gaussianCompactModel_openMetrizable (R : Variety) (V : R.toOver.left.Opens) :
    MetrizableSpace (schemeComplexPoints (openSchemeOver R.toOver V)) := by
  let : MetrizableSpace (schemeComplexPoints R.toOver) := inferInstanceAs (MetrizableSpace R.analyticSpace)
  exact (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion (openSchemeInclusion R.toOver V)).isEmbedding.metrizableSpace

private theorem analyticOpen_nonempty (R : Variety) (V : R.toOver.left.Opens) (hV : Nonempty V) :
    Nonempty (schemeAnalyticOpen R.toOver V) := by
  let : JacobsonSpace R.carrier := LocallyOfFiniteType.jacobsonSpace R.structureMap
  have hd : Dense (closedPoints R.carrier) := dense_iff_closure_eq.mpr closure_closedPoints
  have hN : V.carrier.Nonempty := by
    obtain ⟨x⟩ := hV
    exact ⟨x.val,x.property⟩
  obtain ⟨y,hy,hCl⟩ := hd.inter_open_nonempty V.carrier V.isOpen hN
  let e := ComplexPointExistence.complexOverPointsEquivClosedPoints R.structureMap
  let z := e.symm ⟨y,hCl⟩
  refine ⟨⟨z,?_⟩⟩
  have hz : (e z).val = y := congrArg Subtype.val (e.apply_symm_apply ⟨y,hCl⟩)
  change z.left (IsLocalRing.closedPoint ℂ) = y at hz
  change z.left schemeComplexPoints.basePoint ∈ V
  rwa [show schemeComplexPoints.basePoint = (IsLocalRing.closedPoint ℂ) from Subsingleton.elim _ _,hz]

/-- Transfer the properties of the literal relative product to the
intrinsic restriction of the compact surface projection. -/
theorem gaussianCompactSurfaceGeometry
    {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) (g : ℂ[X])
    {U V : CS} {r : U ⟶ V} {a : V ⟶ compactPeriodParameterLine}
    (D : CompletedHilbertMultisection r a g) {R : Variety}
    (F : R.toOver ⟶ Y.W.toOver)
    (j : relativeProductOpen D.parameter Y.parameter (A Y g) ⟶ R.toOver)
    (hPB : IsPullback (relativeProductOpenSecond D.parameter Y.parameter (A Y g)).left j.left (A Y g).ι F.left)
    (hSmooth : Smooth (Y.parameter.left ∣_ S g))
    (hIntegral : GeometricallyIntegral (Y.parameter.left ∣_ S g))
    (connected : IntegralComplexAnalyticOpenPathConnected) :
    Nonempty (F.left ⁻¹ᵁ A Y g) ∧ IsFinite (F.left ∣_ A Y g) ∧ Etale (F.left ∣_ A Y g) ∧
      Nonempty (PathConnectedSpace ((Opens.map (pointsMap F)).obj (gaussianPrincipalTotalOpen Y g))) := by
  let : IsSeparated compactPeriodParameterLine.hom :=
    inferInstanceAs (IsSeparated (OAI.PiExponent.ProjectiveLine.structureMap ℂ))
  let : IsFinite D.parameter.left := D.finite
  let : IsFinite (D.parameter.left ∣_ S g) := inferInstance
  let : Etale (D.parameter.left ∣_ S g) := D.etale
  let : Nonempty (D.parameter.left ⁻¹ᵁ S g) := D.nonempty
  let : Smooth (Y.parameter.left ∣_ S g) := hSmooth
  let : GeometricallyIntegral (Y.parameter.left ∣_ S g) := hIntegral
  obtain ⟨hFin,hEt,_,hI⟩ := relativeProductOpen_geometry D.parameter Y.parameter (S g)
  let v := (relativeProductOpenSecond D.parameter Y.parameter (A Y g)).left
  let : IsFinite v := hFin
  let : Etale v := hEt
  let E := compactRestrictionArrowIso F.left (A Y g) v j.left hPB
  let : IsIntegral (relativeProductOpen D.parameter Y.parameter (A Y g)).left := hI
  have hN : Nonempty (F.left ⁻¹ᵁ A Y g) :=
    ⟨E.hom.left (Nonempty.some (inferInstanceAs
      (Nonempty (relativeProductOpen D.parameter Y.parameter (A Y g)).left)))⟩
  obtain ⟨hF,hE⟩ := compactRestriction_finite_etale F.left (A Y g) v j.left hPB
  have hOpen : (Opens.map (pointsMap F)).obj (gaussianPrincipalTotalOpen Y g) =
      schemeAnalyticOpen R.toOver (F.left ⁻¹ᵁ A Y g) := by
    rw [gaussianPrincipalTotalOpen_eq_schemeAnalyticOpen]
    apply Opens.ext
    rw [schemeAnalyticOpen_preimage]
    rfl
  obtain ⟨hConn⟩ := connected R.toOver R.property
    (inferInstanceAs (LocallyOfFiniteType R.structureMap)) _ (analyticOpen_nonempty R _ hN)
  exact ⟨hN,hF,hE,⟨hOpen.symm ▸ hConn⟩⟩

#print axioms gaussianCompactSurfaceGeometry

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
