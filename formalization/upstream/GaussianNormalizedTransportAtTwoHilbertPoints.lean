import MumfordUpstream.GaussianNormalizedTransportAtHilbertPoints

/-! Parallel transport between two chosen points of the normalized Hilbert
curve, with their classifying morphisms specified separately. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Mumford.Betti Mumford.Cubic Mumford.DeligneIntersectionComplex
open Mumford.FiberBettiStalk Mumford.CurveFiberStalk
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.CurveProjectiveHilbertFamilies
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction.Construction
open OAI.AlgebraicGeometry.HilbertScheme.Presentations
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

private abbrev A := gaussianAffineParameterLine
private abbrev V (d : ℂ[X]) := (gaussianPrincipalParameterOpen d).opensRange

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) {d g : ℂ[X]}
  {c₀ : ℂ} {F₀ : GaussianSmoothFibre Y c₀} {Z : DimensionCycleSupport F₀.F 2}
  (M : GaussianSurfaceMultisection Y F₀ g Z)

private abbrev W := gaussianPrincipalTotalSpace Y d
private abbrev f := gaussianPrincipalRestrictedMap Y d
private abbrev T := gaussianNormalizedHilbertSource Y M d
private abbrev j := normalizedHilbertClassifyingMap M.hilbertFamily M.component M.multisection d
private abbrev X (b : ℂ) (hb : schemeComplexPoints.underlying (finiteParameterPoint b) ∈ V d) :=
  gaussianAnalyticFibreParameter d b hb

variable [LocallyPathConnectedSpace (W Y (d := d))] [StronglyLocallyContractibleSpace (W Y (d := d))]
  [MetrizableSpace (W Y (d := d))] (J : InjectiveResolution (constantRationalSheaf (W Y (d := d))))

private abbrev read (b : ℂ) (hb : schemeComplexPoints.underlying (finiteParameterPoint b) ∈ V d)
    (Fb : GaussianSmoothFibre Y b) :=
  flatHilbertFibreReadout (f Y (d := d)) J (X (d := d) b hb) Fb.F
    (gaussianSmoothFibreAnalyticComparison Y d b hb Fb)

private abbrev point (b : ℂ) := Over.mk (gaussianFiniteFamilyPoint b)

private abbrev surface (b : ℂ) (Fb : GaussianSmoothFibre Y b)
    (a : point b ⟶ M.hilbertFamily.parameter) :=
  hilbertFibreSurfaceClass (gaussianFiniteFamilyPoint b) Fb.hilbertFibreIso Fb.dimension
    (Hilbert.Functor.pullbackFamily (gaussianFiniteFamily Y) a M.hilbertFamily.universal)

theorem gaussianNormalizedTransportAtTwoHilbertPoints
    (τ : LocalSystemPathTransport (flatFamilyR4 (f Y (d := d)))) (hτ : IsLocalSectionTransport τ)
    (degree : ClassicalProjectiveHilbertDimension)
    (hW : Y.W.complexDimension = 5)
    (hSmooth : Smooth (Y.parameter.left ∣_ V d))
    (hInt : GaussianIntegralPrincipalFibres Y d)
    (hChart : ContractibleProductChartBasis (f Y (d := d)))
    (hProducts : HasBasePreservingProductCharts (f Y (d := d)))
    (hη : genericPoint A.left ∈ Set.range (hilbertCurveMap M.hilbertFamily M.component M.multisection))
    (hFin : IsFinite (hilbertCurveMap M.hilbertFamily M.component M.multisection))
    (c₁ : ℂ) (b₀ : schemeComplexPoints.underlying (finiteParameterPoint c₀) ∈ V d)
    (b₁ : schemeComplexPoints.underlying (finiteParameterPoint c₁) ∈ V d)
    (F₁ : GaussianSmoothFibre Y c₁)
    (s₀ : point c₀ ⟶ T Y M (d := d)) (s₁ : point c₁ ⟶ T Y M (d := d))
    (a₀ : point c₀ ⟶ M.hilbertFamily.parameter) (a₁ : point c₁ ⟶ M.hilbertFamily.parameter)
    (ha₀ : s₀ ≫ j Y M (d := d) = a₀) (ha₁ : s₁ ≫ j Y M (d := d) = a₁)
    (w : directImageStalk (f Y (d := d)) 4 (X c₀ b₀))
    (hw : read Y J c₀ b₀ F₀ w = surface Y M c₀ F₀ a₀) :
    ∃ r : Path.Homotopic.Quotient (X c₀ b₀) (X c₁ b₁),
      read Y J c₁ b₁ F₁ (τ.along r w) = surface Y M c₁ F₁ a₁ := by
  let c : Bool → ℂ := fun e => Bool.rec c₀ c₁ e
  let hc : ∀ e, schemeComplexPoints.underlying (finiteParameterPoint (c e)) ∈ V d :=
    fun e => @Bool.rec (fun e => schemeComplexPoints.underlying (finiteParameterPoint (c e)) ∈ V d) b₀ b₁ e
  let F : ∀ e, GaussianSmoothFibre Y (c e) :=
    fun e => @Bool.rec (fun e => GaussianSmoothFibre Y (c e)) F₀ F₁ e
  let s : ∀ e, point (c e) ⟶ T Y M (d := d) :=
    fun e => @Bool.rec (fun e => point (c e) ⟶ T Y M (d := d)) s₀ s₁ e
  let a : ∀ e, point (c e) ⟶ M.hilbertFamily.parameter :=
    fun e => @Bool.rec (fun e => point (c e) ⟶ M.hilbertFamily.parameter) a₀ a₁ e
  let ha : ∀ e, s e ≫ j Y M (d := d) = a e :=
    fun e => @Bool.rec (fun e => s e ≫ j Y M (d := d) = a e) ha₀ ha₁ e
  exact gaussianNormalizedTransportAtHilbertPoints Y M (d := d)
    J τ hτ degree hW hSmooth hInt hChart hProducts hη hFin c hc F s a ha w hw

#print axioms gaussianNormalizedTransportAtTwoHilbertPoints

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
