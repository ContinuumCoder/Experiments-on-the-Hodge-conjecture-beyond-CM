import MumfordUpstream.CubicAnalyticPoleProjectiveVelocity

/-! # The negative-twist coordinates of the actual analytic simple-pole term -/

namespace MumfordUpstream.CubicAmbientTopology

open Set TopologicalSpace
open MumfordUpstream.CubicProjectiveTopology
open OAI.AlgebraicGeometry.Comparison.Betti

noncomputable section

private theorem sameBaseParametrization (b : Bool) (p q : Fin 5) (x : ℂ × Fibre)
    (hp : x.2 p ≠ 0) (hq : x.2 q ≠ 0) :
    ambientChartParametrization (b, p) (homogeneousChartLift p x) =
      ambientChartParametrization (b, q) (homogeneousChartLift q x) := by
  let v : FibreNonzero := ⟨x.2, fun e => hp (congrFun e p)⟩
  exact (homogeneousChartLift_parametrization (b, p) x.1 v hp).trans
    (homogeneousChartLift_parametrization (b, q) x.1 v hq).symm

private theorem sameBaseParametrization_mem (b : Bool) (p q : Fin 5) (x : ℂ × Fibre)
    (hp : x.2 p ≠ 0) (hq : x.2 q ≠ 0) (W : Opens CompactAmbient)
    (h : ambientChartParametrization (b, p) (homogeneousChartLift p x) ∈ W) :
    homogeneousChartLift q x ∈ chartPreimageOpen (b, q) W := by
  change ambientChartParametrization (b, q) (homogeneousChartLift q x) ∈ W
  rw [← sameBaseParametrization b p q x hp hq]
  exact h

def actualSimplePoleVelocity (b : Bool) (p : Fin 5) (W : Opens CompactAmbient)
    (hW : (W : Set CompactAmbient) ⊆ (ambientAnalyticChart (b, p)).source)
    (z : ambientPoleFormsOnOpen 4 1 ∅ W) (y : chartPreimageOpen (b, p) W) : AmbientModel :=
  (volumeDualSection (normalizedPatchFrame p) (chartPreimageOpen (b, p) W)
    ((localPoleChartLinearEquiv (b, p) W hW 4 1).symm z)).val y

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2100000 in
/-- The actual analytic pole section is expressed on same-base overlaps
by a common base coefficient and a fibre vector modulo the Euler relation. -/
theorem actualSimplePoleVelocity_overlap (b : Bool) (p q : Fin 5) (W : Opens CompactAmbient)
    (hWp : (W : Set CompactAmbient) ⊆ (ambientAnalyticChart (b, p)).source)
    (hWq : (W : Set CompactAmbient) ⊆ (ambientAnalyticChart (b, q)).source)
    (z : ambientPoleFormsOnOpen 4 1 ∅ W) (x : ℂ × Fibre)
    (hp : x.2 p ≠ 0) (hq : x.2 q ≠ 0)
    (hx : ambientChartParametrization (b, p) (homogeneousChartLift p x) ∈ W) :
    let vp := actualSimplePoleVelocity b p W hWp z ⟨homogeneousChartLift p x, hx⟩
    let vq := actualSimplePoleVelocity b q W hWq z
      ⟨homogeneousChartLift q x, sameBaseParametrization_mem b p q x hp hq W hx⟩
    simplePoleBaseCoefficient q x vq = simplePoleBaseCoefficient p x vp ∧
      simplePoleFibreCoefficient q x vq =
        simplePoleFibreCoefficient p x vp - (simplePoleFibreCoefficient p x vp q / x.2 q) • x.2 := by
  dsimp only
  let up := chartPreimageOpen (b, p) W
  let uq := chartPreimageOpen (b, q) W
  let yp : up := ⟨homogeneousChartLift p x, hx⟩
  let yq : uq := ⟨homogeneousChartLift q x, sameBaseParametrization_mem b p q x hp hq W hx⟩
  let ηp := (localPoleChartLinearEquiv (b, p) W hWp 4 1).symm z
  let ηq := (localPoleChartLinearEquiv (b, q) W hWq 4 1).symm z
  let T := chartTransitionDerivativeEquiv b p q x hp hq
  let F := ambientDefiningFactor (b, p) (b, q) yp.val
  have hF : F ≠ 0 :=
    ambientDefiningFactor_ne_zero (b, p) (b, q) yp.val (homogeneousChartLift_sameBase b p q x hp hq).1
  have ht : localTransition (b, q) W hWq (b, p) yp = yq := by
    apply Subtype.ext
    unfold localTransition
    change ambientAnalyticChart (b, q) (ambientChartParametrization (b, p) (homogeneousChartLift p x)) =
      homogeneousChartLift q x
    rw [← ambientAnalyticChart_symm_apply, ← OpenPartialHomeomorph.trans_apply]
    exact (homogeneousChartLift_sameBase b p q x hp hq).2
  have htη : ηp = localNumeratorTransition (b, q) W hWq (b, p) 4 1 ηq :=
    localPoleChartLinearEquiv_transition (b, q) W hWq (b, p) hWp 4 1 z
  have hdet : (normalizedPatchFrame q).det (fun j => T (normalizedPatchFrame p j)) ≠ 0 := by
    change (normalizedPatchFrame q).det
      (fun j => chartTransitionDerivativeEquiv b p q x hp hq (normalizedPatchFrame p j)) ≠ 0
    rw [chartTransitionDerivativeEquiv_det b p q x hp hq]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))) (pow_ne_zero _ (mul_ne_zero (inv_ne_zero hq) hp))
  have hcoeff (t : Fin 4 → AmbientModel) :
      (holomorphicChartCoefficients uq 4 ηq).val yq (fun j => T (t j)) =
        F * (holomorphicChartCoefficients up 4 ηp).val yp t := by
    have he := localNumeratorTransition_evaluation (b, q) W hWq (b, p) 4 1 ηq yp t
    rw [← htη, ht, pow_one] at he
    change (holomorphicChartCoefficients up 4 ηp).val yp t =
      F⁻¹ * (holomorphicChartCoefficients uq 4 ηq).val yq (fun j => T (t j)) at he
    rw [he, ← mul_assoc, mul_inv_cancel₀ hF, one_mul]
  have hv : actualSimplePoleVelocity b q W hWq z yq =
      (F / (normalizedPatchFrame q).det (fun j => T (normalizedPatchFrame p j))) •
        T (actualSimplePoleVelocity b p W hWp z yp) :=
    volumeDualSection_change (normalizedPatchFrame p) (normalizedPatchFrame q) up uq
      ηp ηq yp yq T F hcoeff hdet
  exact simplePoleVelocity_overlap b p q x hp hq _ _ hv

#print axioms actualSimplePoleVelocity_overlap

end

end MumfordUpstream.CubicAmbientTopology
