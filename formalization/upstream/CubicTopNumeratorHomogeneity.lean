import MumfordUpstream.CubicTopNumeratorSystem
import MumfordUpstream.CubicHomogeneousNumerator

/-! The common transition law determines homogeneous numerator
functions for every moving double pole in the cubic scroll. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory Filter Matrix Set TopologicalSpace
open Mumford.Cubic Mumford.CubicPlaneConfiguration
open MumfordUpstream.CubicProjectiveTopology
open OAI.AlgebraicGeometry.Comparison.Betti
open scoped ContDiff Manifold Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

variable (η : TopChartNumerators) (hTrans : TopChartNumeratorTransition η)

def topNumeratorOnHomogeneousChart (b : Bool) (p : Fin 5) (x : ℂ × Fibre) : ℂ :=
  (-1 : ℂ) ^ p.val * x.2 p *
    chartTopNumeratorValue η (b, p) (normalizedPatchFrame p) (homogeneousChartLift p x)

private theorem topNumeratorOnHomogeneousChart_contDiffOn (b : Bool) (p : Fin 5) :
    ContDiffOn ℂ ∞ (topNumeratorOnHomogeneousChart η b p) {x | x.2 p ≠ 0} := by
  apply ContDiffOn.mul
  · have hp : ContDiff ℂ ∞ (fun t : ℂ × Fibre => t.2 p) :=
      ((ContinuousLinearMap.proj p : Fibre →L[ℂ] ℂ).comp
        (ContinuousLinearMap.snd ℂ ℂ Fibre)).contDiff
    exact ((contDiff_const : ContDiff ℂ ∞ (fun _ : ℂ × Fibre => (-1 : ℂ) ^ p.val)).mul hp).contDiffOn
  · exact (chartTopNumeratorValue_contDiff η (b, p) (normalizedPatchFrame p)).comp_contDiffOn
      (homogeneousChartLift_contDiffOn p ∞)

private theorem topNumeratorOnHomogeneousChart_smul (b : Bool) (p : Fin 5) (h c : ℂ) (v : Fibre) (hc : c ≠ 0) :
    topNumeratorOnHomogeneousChart η b p (h, c • v) = c * topNumeratorOnHomogeneousChart η b p (h, v) := by
  rw [topNumeratorOnHomogeneousChart, topNumeratorOnHomogeneousChart, homogeneousChartLift_smul _ _ _ _ hc]
  change (-1 : ℂ) ^ p.val * (c * v p) * _ = _
  ring

/-- Agreement of two patch expressions for the same homogeneous numerator. -/
def TopHomogeneousNumeratorAgrees (b : Bool) : Prop :=
  ∀ (x : ℂ × Fibre) (p q : Fin 5), x.2 p ≠ 0 → x.2 q ≠ 0 →
    topNumeratorOnHomogeneousChart η b p x = topNumeratorOnHomogeneousChart η b q x

include hTrans in
set_option maxHeartbeats 1600000 in
/-- The actual global double-pole numerator agrees on all projective pivots over either affine base chart. -/
theorem topHomogeneousNumeratorAgrees (b : Bool) : TopHomogeneousNumeratorAgrees η b := by
  intro x p q hp hq
  let v : Fin 4 → Fibre := fun j => Pi.single (p.succAbove j) 1
  let L := Mumford.ProjectiveTopVolume.topVolume x.2 v
  have hL : L ≠ 0 := by
    change Mumford.ProjectiveTopVolume.topVolume x.2 v ≠ 0
    rw [Mumford.ProjectiveTopVolume.topVolume_coordinateTangents_at]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hp
  let xₚ := homogeneousChartLift p x
  let xq := homogeneousChartLift q x
  have h := homogeneousChartLift_sameBase b p q x hp hq
  have he := hTrans (b, p) (b, q) ⟨xₚ, h.1⟩
    (fun j => fderiv ℂ (homogeneousChartLift p) x (homogeneousVolumeTangents v j))
  change chartTopNumeratorValue η (b, q) _ (chartTransition (b, p) (b, q) xₚ) =
    (ambientDefiningFactor (b, p) (b, q) xₚ) ^ 2 * chartTopNumeratorValue η (b, p) _ xₚ at he
  have hr : (fun j => fderiv ℂ (chartTransition (b, p) (b, q)) xₚ
      (fderiv ℂ (homogeneousChartLift p) x (homogeneousVolumeTangents v j))) =
      fun j => fderiv ℂ (homogeneousChartLift q) x (homogeneousVolumeTangents v j) :=
    funext (fun j => homogeneousChartLift_fderiv_sameBase b p q x hp hq (homogeneousVolumeTangents v j))
  rw [hr, show chartTransition (b, p) (b, q) xₚ = xq from h.2,
    chartTopNumeratorValue_top_of_basis η (b, q) (normalizedPatchFrame q),
    chartTopNumeratorValue_top_of_basis η (b, p) (normalizedPatchFrame p),
    determinant_homogeneousChartLift q x v hq, determinant_homogeneousChartLift p x v hp,
    homogeneousChartLift_definingFactor_sameBase b p q x hp] at he
  have ht := congrArg (fun c : ℂ => c * (x.2 q)^6 * L⁻¹) he
  unfold topNumeratorOnHomogeneousChart
  convert ht.symm using 1 <;> field_simp [hp, hq, hL] <;> ring

def gluedTopNumerator (b : Bool) (x : ℂ × Fibre) : ℂ := by
  classical
  exact if h : ∃ p, x.2 p ≠ 0 then topNumeratorOnHomogeneousChart η b (Classical.choose h) x else 0

include hTrans in
theorem gluedTopNumerator_eq_chart (b : Bool)
    (x : ℂ × Fibre) (p : Fin 5) (hp : x.2 p ≠ 0) :
    gluedTopNumerator η b x = topNumeratorOnHomogeneousChart η b p x := by
  unfold gluedTopNumerator
  have hex : ∃ i : Fin 5, x.2 i ≠ 0 := ⟨p, hp⟩
  rw [dite_eq_left hex]
  exact topHomogeneousNumeratorAgrees η hTrans b x (Classical.choose hex) p (Classical.choose_spec hex) hp

private theorem exists_nonzero_pivot (v : Fibre) (hv : v ≠ 0) : ∃ p, v p ≠ 0 := by
  by_contra! h
  exact hv (funext h)

include hTrans in
theorem gluedTopNumerator_differentiableOn (b : Bool) :
    DifferentiableOn ℂ (gluedTopNumerator η b) {x | x.2 ≠ 0} := by
  intro x hx
  obtain ⟨p, hp⟩ := exists_nonzero_pivot x.2 hx
  have hop : IsOpen {y : ℂ × Fibre | y.2 p ≠ 0} :=
    isOpen_ne_fun ((continuous_apply p).comp continuous_snd) continuous_const
  have hd := ((topNumeratorOnHomogeneousChart_contDiffOn η b p x hp).contDiffAt
    (hop.mem_nhds hp)).differentiableAt (by simp)
  apply DifferentiableAt.differentiableWithinAt
  apply hd.congr_of_eventuallyEq
  filter_upwards [hop.mem_nhds hp] with y hy
  exact gluedTopNumerator_eq_chart η hTrans b y p hy

include hTrans in
theorem gluedTopNumerator_smul (b : Bool)
    (h c : ℂ) (v : Fibre) :
    gluedTopNumerator η b (h, c • v) = c * gluedTopNumerator η b (h, v) := by
  have zeroNumerator : gluedTopNumerator η b (h, 0) = 0 := by simp [gluedTopNumerator]
  by_cases hc : c = 0
  · simp [hc, zeroNumerator]
  by_cases hv : v = 0
  · simp [hv, zeroNumerator]
  obtain ⟨p, hp⟩ := exists_nonzero_pivot v hv
  have hp' : (c • v) p ≠ 0 := mul_ne_zero hc hp
  rw [gluedTopNumerator_eq_chart η hTrans b (h, c • v) p hp',
    gluedTopNumerator_eq_chart η hTrans b (h, v) p hp,
    topNumeratorOnHomogeneousChart_smul η b p h c v hc]

include hTrans in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
/-- The two homogeneous numerator functions have the base transition
of the original double-pole form. -/
theorem gluedTopNumerator_baseTransition (k : ℂ) (hk : k ≠ 0) (u : Fibre) :
    gluedTopNumerator η true (k, u) =
      -k * gluedTopNumerator η false (k⁻¹, poleFibreTransition k u) := by
  by_cases hu : u = 0
  · have hz : poleFibreTransition k 0 = 0 := by
      funext i
      fin_cases i <;> simp [poleFibreTransition]
    simp [hu, hz, gluedTopNumerator]
  let x : ℂ × Fibre := (k, u)
  let y := homogeneousBaseChange x
  obtain ⟨p, hp⟩ := exists_nonzero_pivot u hu
  obtain ⟨q, hq⟩ := exists_nonzero_pivot y.2 (poleFibreTransition_ne_zero k hk u hu)
  let v : Fin 4 → Fibre := fun j => Pi.single (p.succAbove j) 1
  let L := Mumford.ProjectiveTopVolume.topVolume u v
  have hL : L ≠ 0 := by
    change Mumford.ProjectiveTopVolume.topVolume u v ≠ 0
    rw [Mumford.ProjectiveTopVolume.topVolume_coordinateTangents_at]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hp
  let xₚ := homogeneousChartLift p x
  let yq := homogeneousChartLift q y
  let first := fderiv ℂ homogeneousBaseChange x (1, 0)
  let w (j : Fin 4) := poleFibreTransition k (v j)
  have h := homogeneousChartLift_changeBase p q x hk hp hq
  have he := hTrans (true, p) (false, q) ⟨xₚ, h.1⟩
    (fun j => fderiv ℂ (homogeneousChartLift p) x (homogeneousVolumeTangents v j))
  change chartTopNumeratorValue η (false, q) _ (chartTransition (true, p) (false, q) xₚ) =
    (ambientDefiningFactor (true, p) (false, q) xₚ) ^ 2 *
      chartTopNumeratorValue η (true, p) _ xₚ at he
  have hT : (fun j => fderiv ℂ homogeneousBaseChange x (homogeneousVolumeTangents v j)) =
      homogeneousVolumeTangentsWithBase first w := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · rfl
    · exact homogeneousBaseChange_fderiv_vertical x hk (v i)
  have hr : (fun j => fderiv ℂ (chartTransition (true, p) (false, q)) xₚ
      (fderiv ℂ (homogeneousChartLift p) x (homogeneousVolumeTangents v j))) =
      fun j => fderiv ℂ (homogeneousChartLift q) y (homogeneousVolumeTangentsWithBase first w j) := by
    funext j
    rw [homogeneousChartLift_fderiv_changeBase p q x hk hp hq,
      congrFun hT j]
  have hb : first.1 = -(k⁻¹ ^ 2) := by
    rw [show first.1 = -(x.1)⁻¹ ^ 2 * ((1, 0) : ℂ × Fibre).1 from homogeneousBaseChange_fderiv_first x _ hk]
    simp [x]
  have hv : Mumford.ProjectiveTopVolume.topVolume y.2 w = k * L := poleFibreTransition_topVolume k hk u v
  rw [hr, show chartTransition (true, p) (false, q) xₚ = yq from h.2,
    chartTopNumeratorValue_top_of_basis η (false, q) (normalizedPatchFrame q),
    chartTopNumeratorValue_top_of_basis η (true, p) (normalizedPatchFrame p),
    determinant_homogeneousChartLiftWithBase q y first w hq, determinant_homogeneousChartLift p x v hp,
    homogeneousChartLift_definingFactor_changeBase p q x hp, hb, hv] at he
  change gluedTopNumerator η true x = -k * gluedTopNumerator η false y
  rw [gluedTopNumerator_eq_chart η hTrans true x p hp, gluedTopNumerator_eq_chart η hTrans false y q hq]
  have ht := congrArg (fun c : ℂ => c * (y.2 q)^6 * k^2 * L⁻¹) he
  change chartTopNumeratorValue η (false, q) (normalizedPatchFrame q) yq *
      (-k⁻¹ ^ 2 * (-1) ^ (q : ℕ) * (y.2 q)⁻¹ ^ 5 * (k * L)) * (y.2 q)^6 * k^2 * L⁻¹ =
    (((y.2 q)⁻¹ * x.2 p) ^ 3 * k⁻¹) ^ 2 *
      (chartTopNumeratorValue η (true, p) (normalizedPatchFrame p) xₚ *
        ((-1) ^ (p : ℕ) * (x.2 p)⁻¹ ^ 5 * L)) * (y.2 q)^6 * k^2 * L⁻¹ at ht
  unfold topNumeratorOnHomogeneousChart
  convert ht.symm using 1 <;> field_simp [show x.2 p ≠ 0 from hp, hq, hk, hL] <;> ring

/-- The two actual numerator functions furnish the analytic data used in the polynomial classification. -/
def topPoleNumeratorCharts : HolomorphicPoleCharts where
  finite := gluedTopNumerator η false
  infinity := gluedTopNumerator η true
  finite_holomorphic := gluedTopNumerator_differentiableOn η hTrans false
  infinity_holomorphic := gluedTopNumerator_differentiableOn η hTrans true
  finite_degreeOne := gluedTopNumerator_smul η hTrans false
  infinity_degreeOne := gluedTopNumerator_smul η hTrans true
  transition := fun k hk u => gluedTopNumerator_baseTransition η hTrans k hk u

#print axioms topPoleNumeratorCharts

end
end MumfordUpstream.CubicAmbientTopology
