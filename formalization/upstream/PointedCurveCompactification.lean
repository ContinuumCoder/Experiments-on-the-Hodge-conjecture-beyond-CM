import MumfordUpstream.PointedFiniteCurveNormalization
import MumfordUpstream.FiniteEtaleCoverCompactification
import MumfordUpstream.GaussianSmoothParameterFamily

/-! The normalized finite multisection is the affine inverse image in
a compact curve, including at the ramification points. -/

namespace MumfordUpstream.PointedFiniteCurveNormalization

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open Mumford.Betti MumfordUpstream.CyclicPeriodCompactCurve
open MumfordUpstream.FiniteCoverCompactification
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula
open OAI.AlgebraicGeometry.CycleClass.Geometric.GenericPoint
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

private abbrev A := affineSchemeOver ℂ ℂ[X]

private instance affineLine_integral : IsIntegral A.left :=
  inferInstanceAs (IsIntegral (Spec (.of ℂ[X])))

abbrev normalizedCurveOverAffine {R : Scheme} [IsIntegral R] (p : R ⟶ A.left) :
    Over A.left :=
  Over.mk (Normalization.Scheme.normalizationMap R ≫ p)

abbrev normalizedCurveOverComplex {R : Scheme} [IsIntegral R] (p : R ⟶ A.left) :
    Over ProjectiveSpace.complexBase :=
  Over.mk ((normalizedCurveOverAffine p).hom ≫ A.hom)

def normalizedCurveToAffine {R : Scheme} [IsIntegral R] (p : R ⟶ A.left) :
    normalizedCurveOverComplex p ⟶ A :=
  Over.homMk (normalizedCurveOverAffine p).hom rfl

theorem normalizedCurveOverAffine_compactification {R : Scheme} [IsIntegral R]
    (p : R ⟶ A.left) [IsFinite p] (hη : genericPoint A.left ∈ Set.range p) :
    ∃ (E : Variety) (i : normalizedCurveOverComplex p ⟶ E.toOver)
      (b : E.toOver ⟶ compactPeriodParameterLine),
      E.complexDimension = 1 ∧ IsFinite b.left ∧ IsOpenImmersion i.left ∧
      i ≫ b = normalizedCurveToAffine p ≫ finiteParameterChartOver ∧
      IsPullback (normalizedCurveToAffine p).left i.left finiteParameterChartOver.left b.left := by
  let N := Normalization.Scheme.normalization R
  let : IsIntegral (normalizedCurveOverComplex p).left :=
    inferInstanceAs (IsIntegral (Normalization.Scheme.normalization R))
  let n := Normalization.Scheme.normalizationMap R
  let a := normalizedCurveToAffine p
  have hG := normalization_finite_curve_geometry p hη
  let : IsFinite n := hG.1
  let : IsFinite a.left := inferInstanceAs (IsFinite (n ≫ p))
  let : Smooth (normalizedCurveOverComplex p).hom := by
    rw [show (normalizedCurveOverComplex p).hom = n ≫ p ≫ A.hom from Category.assoc _ _ _]
    exact hG.2.1.smooth
  let : IsOpenImmersion finiteParameterChartOver.left := OAI.PiExponent.ProjectiveLine.chartMap_isOpenImmersion ℂ false
  have hr : genericPoint A.left ∈ Set.range a.left := by
    obtain ⟨x, hx⟩ := hη
    obtain ⟨y, hy⟩ := Normalization.Scheme.normalizationMap_surjective R x
    exact ⟨y, (congrArg p hy).trans hx⟩
  have ha : a.left (genericPoint N) = genericPoint A.left := by
    have hd : DenseRange a.left := by
      rw [denseRange_iff_closure_range]
      apply Set.eq_univ_of_univ_subset
      rw [← genericPoint_spec A.left]
      exact closure_mono (Set.singleton_subset_iff.mpr hr)
    have h := (genericPoint_spec N).image a.left.continuous
    rw [Set.image_univ, hd.closure_range] at h
    exact h.eq (genericPoint_spec A.left)
  exact finiteSmoothCoverCompactification finiteParameterChartOver a ha

#print axioms normalizedCurveOverAffine_compactification

end
end MumfordUpstream.PointedFiniteCurveNormalization
