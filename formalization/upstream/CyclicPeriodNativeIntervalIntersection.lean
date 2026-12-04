import MumfordUpstream.CyclicPeriodRegularizedInterval
import MumfordUpstream.CyclicPeriodDimension
import MumfordUpstream.DisjointCurveIntersection
import MumfordUpstream.PeriodIntervalOpenSupport

/-! Disjoint parameter neighbourhoods force zero intersection between
the actual rational interval cycles on a compact normalization. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Set TopologicalSpace Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Duality.Poincare

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

private abbrev V := compactPeriodVariety b p hp
private abbrev X := schemePointSpace (compactPeriodOver b p hp)

def compactPeriodCurveDuality :=
  Manifold.compactComplexManifoldPoincareDuality (V (b := b) (p := p) (hp := hp)).complexDimension
    (M := (V (b := b) (p := p) (hp := hp)).analyticSpace) 1 1 (by rw [compactPeriod_complexDimension])

def compactPeriodCurveIntersection (u v : compactPeriodRationalH1 b p hp) : ℚ :=
  Evaluation.singularEvaluation (ModuleCat.of ℚ ℚ) (X (b := b) (p := p) (hp := hp)) 1
    ((compactPeriodCurveDuality b p hp).inv u) v

/-- The rational generators from disjoint base intervals pair to zero
in the canonical intersection form of the same native compact curve. -/
theorem compactPeriodCurveIntersection_eq_zero_of_disjoint_base
    (a c : TopCat.I ⟶ X (b := b) (p := p) (hp := hp))
    (z w : ℂ) (hz : z ^ b.coverDegree = 1) (hw : w ^ b.coverDegree = 1)
    (U V₀ : Opens (schemeComplexPoints compactPeriodParameterLine))
    (hUV : Disjoint (U : Set (schemeComplexPoints compactPeriodParameterLine))
      (V₀ : Set (schemeComplexPoints compactPeriodParameterLine)))
    (ha : ∀ s, schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (a s) ∈ U)
    (hc : ∀ s, schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (c s) ∈ V₀)
    (h₀ : compactPeriodDeckPointMap b p hp z hz (a 0) = a 0)
    (h₁ : compactPeriodDeckPointMap b p hp z hz (a 1) = a 1)
    (k₀ : compactPeriodDeckPointMap b p hp w hw (c 0) = c 0)
    (k₁ : compactPeriodDeckPointMap b p hp w hw (c 1) = c 1) :
    compactPeriodCurveIntersection b p hp
      (ChainRepresentatives.chainClass _ 1 (periodEdgeDifference (R := ℚ) a
        (compactPeriodDeckPointMap b p hp z hz) h₀ h₁))
      (ChainRepresentatives.chainClass _ 1 (periodEdgeDifference (R := ℚ) c
        (compactPeriodDeckPointMap b p hp w hw) k₀ k₁)) = 0 := by
  let Y := (V (b := b) (p := p) (hp := hp)).analyticSpace
  let q := schemeComplexPoints.map (compactPeriodProjectionOver b p hp)
  have hq := schemeComplexPoints.continuous_map (compactPeriodProjectionOver b p hp)
  let A : Opens Y := ⟨q ⁻¹' U, U.isOpen.preimage hq⟩
  let B : Opens Y := ⟨q ⁻¹' V₀, V₀.isOpen.preimage hq⟩
  have hAB : Disjoint (A : Set Y) (B : Set Y) := by
    rw [Set.disjoint_left]
    intro x hx hy
    exact Set.disjoint_left.mp hUV hx hy
  have hD (s : ℂ) (hs : s ^ b.coverDegree = 1)
      (W : Opens (schemeComplexPoints compactPeriodParameterLine)) (x : Y) (hx : q x ∈ W) :
      q (compactPeriodDeckPointMap b p hp s hs x) ∈ W := by
    change schemeComplexPoints.map (compactPeriodProjectionOver b p hp)
      (compactPeriodDeckPointMap b p hp s hs x) ∈ W
    rw [compactPeriodDeckPoint_projection]
    exact hx
  obtain ⟨u,hu⟩ := periodEdgeDifference_in_open_image (K := ℚ) (X := TopCat.of Y) A a
    (compactPeriodDeckPointMap b p hp z hz) (fun s => ha s) (fun x hx => hD z hz U x hx) h₀ h₁
  obtain ⟨v,hv⟩ := periodEdgeDifference_in_open_image (K := ℚ) (X := TopCat.of Y) B c
    (compactPeriodDeckPointMap b p hp w hw) (fun s => hc s) (fun x hx => hD w hw V₀ x hx) k₀ k₁
  have hZero := poincareIntersection_eq_zero_of_disjoint_open
    (V (b := b) (p := p) (hp := hp)).complexDimension
    (by rw [compactPeriod_complexDimension]) (M := Y) A B hAB u v
  exact (congrArg₂ (compactPeriodCurveIntersection b p hp) hu.symm hv.symm).trans hZero

#print axioms compactPeriodCurveIntersection_eq_zero_of_disjoint_base

end

end MumfordUpstream.CyclicPeriodCompactCurve
