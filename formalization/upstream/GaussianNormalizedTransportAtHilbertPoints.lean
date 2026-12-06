import MumfordUpstream.GaussianNormalizedClassTransport
import MumfordUpstream.GaussianSmoothGeometricIntegral
import MumfordUpstream.CyclicPeriodDeckBranchDisk

/-! The normalized Hilbert curve supplies the geometric hypotheses for
transport between two prescribed Hilbert points. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Mumford.Betti Mumford.Cubic Mumford.DeligneIntersectionComplex
open Mumford.FiberBettiStalk Mumford.CurveFiberStalk
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.CurveProjectiveHilbertFamilies
open MumfordUpstream.PointedFiniteCurveNormalization
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction.Construction
open OAI.AlgebraicGeometry.HilbertScheme.Presentations
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

private abbrev A := gaussianAffineParameterLine
private abbrev V (d : ℂ[X]) := (gaussianPrincipalParameterOpen d).opensRange

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) {d g : ℂ[X]}
  {c₀ : ℂ} {F₀ : GaussianSmoothFibre Y c₀} {Z : DimensionCycleSupport F₀.F 2}
  (M : GaussianSurfaceMultisection Y F₀ g Z)

private abbrev W := gaussianPrincipalTotalSpace Y d
private abbrev f := gaussianPrincipalRestrictedMap Y d

private abbrev T := gaussianNormalizedHilbertSource Y M d
private abbrev j := normalizedHilbertClassifyingMap M.hilbertFamily M.component M.multisection d

theorem gaussianNormalizedTransportAtHilbertPoints
    [LocallyPathConnectedSpace (W Y (d := d))] [StronglyLocallyContractibleSpace (W Y (d := d))]
    [MetrizableSpace (W Y (d := d))]
    (J : InjectiveResolution (constantRationalSheaf (W Y (d := d))))
    (τ : LocalSystemPathTransport (flatFamilyR4 (f Y (d := d)))) (hτ : IsLocalSectionTransport τ)
    (degree : ClassicalProjectiveHilbertDimension)
    (hW : Y.W.complexDimension = 5)
    (hSmooth : Smooth (Y.parameter.left ∣_ V d))
    (hInt : GaussianIntegralPrincipalFibres Y d)
    (hChart : ContractibleProductChartBasis (f Y (d := d)))
    (hProducts : HasBasePreservingProductCharts (f Y (d := d)))
    (hη : genericPoint A.left ∈ Set.range (hilbertCurveMap M.hilbertFamily M.component M.multisection))
    (hFin : IsFinite (hilbertCurveMap M.hilbertFamily M.component M.multisection))
    (c : Bool → ℂ) (hc : ∀ e, schemeComplexPoints.underlying (finiteParameterPoint (c e)) ∈ V d)
    (F : ∀ e, GaussianSmoothFibre Y (c e))
    (s : ∀ e, Over.mk (gaussianFiniteFamilyPoint (c e)) ⟶ T Y M (d := d))
    (a : ∀ e, Over.mk (gaussianFiniteFamilyPoint (c e)) ⟶ M.hilbertFamily.parameter)
    (ha : ∀ e, s e ≫ j Y M (d := d) = a e) :
    let x := fun e => gaussianAnalyticFibreParameter d (c e) (hc e)
    let β := fun e => gaussianSmoothFibreAnalyticComparison Y d (c e) (hc e) (F e)
    let γ := fun e => hilbertFibreSurfaceClass (gaussianFiniteFamilyPoint (c e)) (F e).hilbertFibreIso
      (F e).dimension (Hilbert.Functor.pullbackFamily (gaussianFiniteFamily Y) (a e) M.hilbertFamily.universal)
    ∀ w : directImageStalk (f Y (d := d)) 4 (x false),
      flatHilbertFibreReadout (f Y (d := d)) J (x false) (F false).F (β false) w = γ false →
      ∃ r : Path.Homotopic.Quotient (x false) (x true),
        flatHilbertFibreReadout (f Y (d := d)) J (x true) (F true).F (β true) (τ.along r w) = γ true := by
  intro x β γ w hw
  let : IsFinite (hilbertCurveMap M.hilbertFamily M.component M.multisection) := hFin
  obtain ⟨E,i,b,_,hFb,_,_,hPB⟩ := normalizedCurveOverAffine_compactification
    (hilbertCurveMap M.hilbertFamily M.component M.multisection) hη
  let : IsFinite b.left := hFb
  let t₀ := hilbertCurvePoint (gaussianAffinePoint (c false)).w (s false)
  obtain ⟨hTI,hTS,hTN,hTdim⟩ := normalizedHilbertSource_geometry M.hilbertFamily M.component M.multisection
    hη d t₀
  let : IsIntegral (gaussianNormalizedHilbertBase Y M d).left := hTI
  let : Smooth (gaussianNormalizedHilbertBase Y M d).hom := hTS
  let : IsNoetherian (gaussianNormalizedHilbertBase Y M d).left := hTN
  let t₀' := normalizedHilbertPointInCompactOpen Y M d b i hPB t₀
  let C := gaussianNormalizedHilbertCompactAnalyticBase d b
  have hEo : C = schemeAnalyticOpen E.toOver (b.left ⁻¹ᵁ V d) := by
    apply Opens.ext
    ext x
    change (schemeComplexPoints.map b x ∈ gaussianPrincipalAnalyticParameter d) ↔ _
    rw [schemeAnalyticOpen_preimage, ← gaussianPrincipalAnalyticParameter_eq_schemeAnalyticOpen]
    rfl
  let : Nonempty (b.left ⁻¹ᵁ V d) :=
    by
      have ht : t₀'.val ∈ C := t₀'.property
      rw [hEo] at ht
      exact ⟨⟨schemeComplexPoints.underlying t₀'.val, ht⟩⟩
  obtain ⟨y⟩ := (F false).F.complexPoints_nonempty
  let y₀ := gaussianSmoothFibreAnalyticComparison Y d (c false) (hc false) (F false) y
  let z : schemeComplexPoints Y.W.toOver := y₀.val.val
  let : Nonempty (Y.parameter.left ⁻¹ᵁ V d) :=
    by
      have hy : z ∈ gaussianPrincipalTotalOpen Y d := y₀.val.property
      rw [gaussianPrincipalTotalOpen_eq_schemeAnalyticOpen] at hy
      exact ⟨⟨schemeComplexPoints.underlying z, hy⟩⟩
  obtain ⟨hZI,hZS,hZN,hZM,hZdim⟩ := normalizedHilbertAmbient_geometry Y M.hilbertFamily M.component
    M.multisection d b i hPB hη hSmooth hInt
  let : IsIntegral (gaussianNormalizedHilbertTotal Y M d).left := hZI
  let : Smooth (gaussianNormalizedHilbertTotal Y M d).hom := hZS
  let : IsNoetherian (gaussianNormalizedHilbertTotal Y M d).left := hZN
  let : MetrizableSpace (schemeComplexPoints (gaussianNormalizedHilbertTotal Y M d)) := hZM
  have hd : 3 + 2 = TranscendenceDimension.schemeTranscendenceDimension
      (gaussianNormalizedHilbertTotal Y M d).hom := hW.symm.trans hZdim.symm
  have hProjection := normalizedHilbertAmbientProjection_smooth Y M.hilbertFamily M.component
    M.multisection d hSmooth
  exact gaussianNormalizedClassTransport Y M d b i hPB degree hη hTdim hd hProjection
    J τ hτ hChart hProducts c hc F s a ha w hw

#print axioms gaussianNormalizedTransportAtHilbertPoints

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
