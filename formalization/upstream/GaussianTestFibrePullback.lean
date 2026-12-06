import MumfordUpstream.ProjectiveTestFamilyStalkReadout
import MumfordUpstream.SurfaceGradedCyclePairing
import MumfordUpstream.FlatHilbertSurfaceTransport
import MumfordUpstream.GaussianMarkedAnalyticFibre
import MumfordUpstream.GaussianFiniteParameterMembership

/-! Vanishing on an actual compact threefold test gives the required
surface pairing on a smooth Gaussian fourfold fibre. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory TopologicalSpace Polynomial
open Mumford.Betti Mumford.Cubic Mumford.DeligneIntersectionComplex
open Mumford.CurveFiberStalk Mumford.FiberBettiStalk
open MumfordUpstream.CurveProjectiveHilbertFamilies MumfordUpstream.CyclicPeriodCompactCurve
open MumfordUpstream.PrincipalCurveFibre MumfordUpstream.ProjectiveSchemeCycleComparison
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Graded.GlobalSpecialization.BundleCycles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.PiExponent

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3400000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev S (g : ℂ[X]) := (gaussianPrincipalParameterOpen g).opensRange
private abbrev V (g : ℂ[X]) := gaussianPrincipalAnalyticParameter g
private abbrev top := schemeComplexPointsFunctor.obj
private abbrev map {X R : Over ProjectiveSpace.complexBase} (a : X ⟶ R) := schemeComplexPointsFunctor.map a
private abbrev Op {X : TopCat.{0}} (U : Opens X) := (Opens.toTopCat X).obj U
local instance gaussianTestFibreSeparated : IsSeparated compactPeriodParameterLine.hom :=
  inferInstanceAs (IsSeparated (ProjectiveLine.structureMap ℂ))

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) (g : ℂ[X])
  (c : ℂ) (hc : schemeComplexPoints.underlying (finiteParameterPoint c) ∈ S g)
  (F : GaussianSmoothFibre Y c)

private abbrev e : F.F.toOver ≅ actualComplexFibre Y.parameter (finiteParameterPoint c) :=
  Over.isoMk F.iso F.above
private abbrev f := gaussianPrincipalRestrictedMap Y g
private abbrev s := gaussianAnalyticFibreParameter g c hc
private abbrev β := gaussianSmoothFibreAnalyticComparison Y g c hc F

private theorem gaussianTestFibreComparison :
    (TopCat.isoOfHomeo (β Y g c hc F)).hom = map (e Y c F).hom ≫
      (projectiveScalarFibreAnalyticIso Y.parameter (V g) (s g c hc)).hom := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  apply Subtype.ext
  change schemeComplexPoints.map ((e Y c F).hom ≫ complexFibreProjection Y.parameter (finiteParameterPoint c)) x =
    schemeComplexPoints.map (complexFibreProjection Y.parameter (finiteParameterPoint c))
      (schemeComplexPoints.map (e Y c F).hom x)
  rw [schemeComplexPoints.map_comp]

private abbrev X := gaussianPrincipalTotalSpace Y g
private abbrev testOpen {R : Variety} (a : R.toOver ⟶ Y.W.toOver) :=
  Op ((Opens.map (map (a ≫ Y.parameter))).obj (V g))

variable [LocallyPathConnectedSpace (X Y g)] [StronglyLocallyContractibleSpace (X Y g)]
  [MetrizableSpace (X Y g)]
  (J : InjectiveResolution (constantRationalSheaf (X Y g)))

abbrev gaussianTestFibreReadout :=
  flatHilbertFibreReadout (f Y g) J (s g c hc) F.F (β Y g c hc F)

variable {I : Type} {R : I → Variety} (a : ∀ i, (R i).toOver ⟶ Y.W.toOver)
  [∀ i, LocallyPathConnectedSpace (testOpen Y g (a i))]
  [∀ i, StronglyLocallyContractibleSpace (testOpen Y g (a i))]
  [∀ i, MetrizableSpace (testOpen Y g (a i))]
  (E : ∀ i, InjectiveResolution (constantRationalSheaf (testOpen Y g (a i))))

/-- Pairing with a Gaussian fibre surface cycle vanishes if its generic
points are covered by tests and the fourth direct-image pullbacks vanish. -/
theorem gaussianTestStalks_pairing_cycle_eq_zero
    (hR : ∀ i, (R i).complexDimension = 3)
    (hDom : ∀ i, IsDominant (a i ≫ Y.parameter).left)
    (hSmooth : ∀ i, Smooth ((a i ≫ Y.parameter).left ∣_ S g))
    (x : directImageStalk (f Y g) 4 (s g c hc))
    (hx : ∀ i, (rationalStalkFunctor (s g c hc)).map
      (projectiveTestFamilyFourthPullback Y.parameter (a i) (V g) J (E i)) x = 0)
    (z : SchemeDimensionCyclePoint F.F.toOver.hom 2 →₀ ℚ)
    (hz : ∀ v ∈ z.support, ∃ i, ((e Y c F).hom ≫
      complexFibreProjection Y.parameter (finiteParameterPoint c)).left v.val ∈ Set.range (a i).left) :
    pairing F.F 4 4 (by rw [F.dimension])
      (GradedAbsoluteClass.BundleCycles.schemeGradedAbsoluteCycleClass F.F.toOver 2 2
        (F.dimension.symm.trans F.F.complexDimension_eq_transcendenceDimension) z)
      (gaussianTestFibreReadout Y g c hc F J x) = 0 := by
  let _ : IsNoetherian F.F.toOver.left := F.F.presentation.projective.isNoetherian
  let _ : MetrizableSpace F.F.analyticSpace := inferInstance
  let u := gaussianTestFibreReadout Y g c hc F J x
  have hZero (i : I) : schemeBettiMap Q 4
      (complexFibreMap Y.parameter (finiteParameterPoint c) (a i) ≫ (e Y c F).inv) u = 0 := by
    have hm := projectiveTestFamily_fibrePullback_eq_zero_of_stalk Y.parameter (a i) (V g)
      (s g c hc) J (E i) (e Y c F) x (hx i)
    rw [← gaussianTestFibreComparison Y g c hc F] at hm
    exact hm
  apply pairing_schemeGradedSurfaceCycle_eq_zero F.F F.dimension z u
  intro D hD
  obtain ⟨i,hi⟩ := hz (surfaceCycleSchemePoint F.F F.dimension D) hD
  have hF := smooth_complexProjectiveFibre_of_restriction (a i ≫ Y.parameter)
    (finiteParameterPoint c) (S g) hc (hSmooth i)
  exact fibre_pairing_surfaceSupport_zero_of_totalRange Y.parameter (a i) (hDom i) (hR i)
    (finiteParameterPoint c) hF F.dimension (e Y c F) D hi u (hZero i)

#print axioms gaussianTestStalks_pairing_cycle_eq_zero

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
