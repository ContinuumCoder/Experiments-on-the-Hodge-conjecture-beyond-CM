import MumfordUpstream.CubicActualPointPoleMaps
import MumfordUpstream.CubicGlobalPoleDeck

/-! # Averaging preserves the four derivatives at the fixed singular points -/

namespace MumfordUpstream.CubicAmbientTopology

open Set Filter TopologicalSpace
open Mumford.Cubic MumfordUpstream.CubicProjectiveTopology MumfordUpstream.CubicAnalyticJets
open OAI.AlgebraicGeometry.Comparison.Betti OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Topology

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false

private abbrev V := WitnessGlobalDoublePoleForms
private abbrev F := finiteEChart
private abbrev e := normalizedPatchFrame 0
private abbrev U := chartPreimageOpen F ⊤
private abbrev R := (vanishingFormsOnOpen 5 (ambientChartParametrization F ⁻¹' singularSupport) U)
private abbrev σ := globalPoleSign 5 2 singularSupport singularSupport_sign
private abbrev π := oddGlobalPoleProjection 5 2 singularSupport singularSupport_sign

private def chartNumeratorLinear : V →ₗ[ℂ] R where
  toFun := globalChartNumerator F 5 2 singularSupport
  map_add' a b := by
    apply Subtype.ext
    apply affinePoleOnOpen_injective F 5 2 U
    rw [← globalChartNumerator_fraction F 5 2 singularSupport (a + b)]
    change ambientPoleChartPullback F 5 ⊤ U le_rfl (a.val + b.val) =
      affinePoleOnOpen F 5 2 U ((globalChartNumerator F 5 2 singularSupport a).val +
        (globalChartNumerator F 5 2 singularSupport b).val)
    rw [map_add, map_add, ← globalChartNumerator_fraction F 5 2 singularSupport a,
      ← globalChartNumerator_fraction F 5 2 singularSupport b]
  map_smul' c a := by
    apply Subtype.ext
    apply affinePoleOnOpen_injective F 5 2 U
    rw [← globalChartNumerator_fraction F 5 2 singularSupport (c • a)]
    change ambientPoleChartPullback F 5 ⊤ U le_rfl (c • a.val) =
      affinePoleOnOpen F 5 2 U (c • (globalChartNumerator F 5 2 singularSupport a).val)
    rw [map_smul, map_smul, ← globalChartNumerator_fraction F 5 2 singularSupport a]

private def coefficientLinear (x : AmbientModel) : V →ₗ[ℂ] ℂ :=
  let a := Holomorphic.CoefficientMem.formToHolomorphicCoefficients U 5
  let b := R.subtype
  let c : Holomorphic.CoefficientMem.holomorphicOpenCoefficients U 5 →ₗ[ℂ] Basic.FormValue AmbientModel 5 :=
    { toFun := fun f => f.val ⟨x, trivial⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let d : Basic.FormValue AmbientModel 5 →ₗ[ℂ] ℂ :=
    { toFun := fun f => f e
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  d.comp (c.comp (a.comp (b.comp chartNumeratorLinear)))

private theorem modelSign_fixed_witnessChart (x : WitnessAffineCoordinates) (hx : x 4 = 0) :
    modelSign F (witnessAffineToAmbientModel x) = witnessAffineToAmbientModel x := by
  change (modelToPatch 0).symm (patchSign 0 (modelToPatch 0 ((modelToPatch 0).symm (witnessToFinitePatch x)))) =
    (modelToPatch 0).symm (witnessToFinitePatch x)
  rw [ContinuousLinearEquiv.apply_symm_apply]
  apply congrArg (modelToPatch 0).symm
  funext j
  obtain ⟨j, hj⟩ := j
  fin_cases j
  · change 1 * x 0 = x 0
    exact one_mul _
  · exact (hj rfl).elim
  · change fibreSignCoefficient 0 * fibreSignCoefficient 1 * x 1 = x 1
    norm_num [fibreSignCoefficient]
  · change fibreSignCoefficient 0 * fibreSignCoefficient 2 * x 2 = x 2
    norm_num [fibreSignCoefficient]
  · change fibreSignCoefficient 0 * fibreSignCoefficient 3 * x 3 = x 3
    norm_num [fibreSignCoefficient]
  · change fibreSignCoefficient 0 * fibreSignCoefficient 4 * x 4 = x 4
    rw [hx, mul_zero]

private theorem signed_coefficient_on_fixed_hyperplane (a : V) (x : WitnessAffineCoordinates) (hx : x 4 = 0) :
    coefficientLinear (witnessAffineToAmbientModel x) (σ a) =
      -coefficientLinear (witnessAffineToAmbientModel x) a := by
  let y := witnessAffineToAmbientModel x
  have h := globalChartNumeratorValue_signed F 5 2 singularSupport singularSupport_sign a e y
  rw [globalChartNumeratorValue_top_of_basis F 2 singularSupport a e
      (fun i => fderiv ℂ (modelSign F) y (e i)) (modelSign F y),
    show e.det (fun i => fderiv ℂ (modelSign F) y (e i)) = -1 from determinant_fderiv_modelSign_zero false y,
    modelSign_fixed_witnessChart x hx] at h
  have h₁ : (fibreSignCoefficient F.2 ^ 3)⁻¹ ^ 2 = 1 := by norm_num [F, finiteEChart, fibreSignCoefficient]
  change globalChartNumeratorValue F 5 2 singularSupport (σ a) e y =
    -globalChartNumeratorValue F 5 2 singularSupport a e y
  simpa only [h₁, one_mul, mul_neg_one] using h

private theorem averaged_coefficient_on_fixed_hyperplane (a : V) (x : WitnessAffineCoordinates) (hx : x 4 = 0) :
    coefficientLinear (witnessAffineToAmbientModel x) (π a) = coefficientLinear (witnessAffineToAmbientModel x) a := by
  let L := coefficientLinear (witnessAffineToAmbientModel x)
  change L ((1 / 2 : ℂ) • (a - σ a)) = L a
  have h : L (σ a) = -L a := signed_coefficient_on_fixed_hyperplane a x hx
  calc
    _ = (1 / 2 : ℂ) • L (a - σ a) := L.map_smul _ _
    _ = (1 / 2 : ℂ) • (L a - L (σ a)) := congrArg ((1 / 2 : ℂ) • ·) (L.map_sub a (σ a))
    _ = L a := by
      rw [h, sub_neg_eq_add, ← two_smul ℂ, smul_smul]
      norm_num

private def numeratorFunction (a : V) (b : WitnessAffineCoordinates) : WitnessAffineCoordinates → ℂ :=
  fun t => coefficientLinear (witnessAffineToAmbientModel (b + t)) a

private theorem numeratorFunction_differentiable (a : V) (b : WitnessAffineCoordinates) :
    Differentiable ℂ (numeratorFunction a b) :=
  ((globalChartNumeratorValue_contDiff F 5 2 singularSupport a e).differentiable (by simp)).comp
    (witnessAffineToAmbientModel.differentiable.comp ((differentiable_const b).add differentiable_id))

private theorem numeratorGerm_derivative_line (a : V) (b : WitnessAffineCoordinates) (i : Fin 5) :
    coordinateDerivative i (actualPoleNumeratorGerm singularSupport a b) =
      deriv (fun s : ℂ => numeratorFunction a b (s • Pi.single i 1)) 0 := by
  let q : WitnessAffineCoordinates := Pi.single i 1
  let L : ℂ →L[ℂ] WitnessAffineCoordinates := (ContinuousLinearMap.id ℂ ℂ).smulRight q
  have h := ((numeratorFunction_differentiable a b).differentiableAt (x := L 0)).hasFDerivAt.comp 0 L.hasFDerivAt
  change fderiv ℂ (numeratorFunction a b) 0 q = deriv (numeratorFunction a b ∘ L) 0
  rw [h.hasDerivAt.deriv]
  change _ = fderiv ℂ (numeratorFunction a b) (L 0) (L 1)
  rw [map_zero]
  have hL : L 1 = q := by
    change (1 : ℂ) • q = q
    exact one_smul ℂ q
  rw [hL]

private theorem oddProjection_coordinateDerivative (a : V) (b : WitnessAffineCoordinates) (hb : b 4 = 0) (i : Fin 4) :
    coordinateDerivative i.castSucc (actualPoleNumeratorGerm singularSupport (π a) b) =
      coordinateDerivative i.castSucc (actualPoleNumeratorGerm singularSupport a b) := by
  rw [numeratorGerm_derivative_line, numeratorGerm_derivative_line]
  congr 1
  funext t
  let v : WitnessAffineCoordinates := Pi.single i.castSucc 1
  have hv : v (Fin.last 4) = 0 :=
    Pi.single_eq_of_ne (M := fun _ : Fin 5 => ℂ) (Fin.castSucc_ne_last i).symm (1 : ℂ)
  have h : (b + t • v) 4 = 0 := by
    change b 4 + t * v (Fin.last 4) = 0
    rw [hb, hv, mul_zero, add_zero]
  exact averaged_coefficient_on_fixed_hyperplane a _ h

private theorem oddProjection_analyticPointIdeal (a : V) (b : WitnessAffine) (hb : b ∈ witnessAffineSingularPoints)
    (hb' : b.val 4 = 0) (ha : actualPoleNumeratorGerm singularSupport a b.val ∈
      (Ideal.span {coordinate 5 (Fin.last 4)} ⊔ (originIdeal 5) ^ 2)) :
    actualPoleNumeratorGerm singularSupport (π a) b.val ∈
      (Ideal.span {coordinate 5 (Fin.last 4)} ⊔ (originIdeal 5) ^ 2) := by
  apply (mem_analyticPointIdeal_iff _).mpr
  refine ⟨actualPoleNumeratorGerm_mem_originIdeal (π a) b hb, fun i => ?_⟩
  rw [oddProjection_coordinateDerivative a b.val hb']
  exact ((mem_analyticPointIdeal_iff _).mp ha).2 i

/-- Projection onto odd global forms preserves both actual local point-jet kernels. -/
theorem oddGlobalPoleProjection_point_jets (a : V)
    (h₀ : doublePoleJet chartEquation0_ne_zero (actualGlobalFirstPointPole a) = 0)
    (h₁ : doublePoleJet chartEquation1_ne_zero (actualGlobalSecondPointPole a) = 0) :
    doublePoleJet chartEquation0_ne_zero (actualGlobalFirstPointPole (π a)) = 0 ∧
      doublePoleJet chartEquation1_ne_zero (actualGlobalSecondPointPole (π a)) = 0 := by
  constructor
  · exact (doublePoleJet_eq_zero_iff chartEquation0_ne_zero _).mpr
      (oddProjection_analyticPointIdeal a witnessAffinePoint0 (by simp [witnessAffineSingularPoints]) rfl
        ((doublePoleJet_eq_zero_iff chartEquation0_ne_zero _).mp h₀))
  · exact (doublePoleJet_eq_zero_iff chartEquation1_ne_zero _).mpr
      (oddProjection_analyticPointIdeal a witnessAffinePoint1 (by simp [witnessAffineSingularPoints]) rfl
        ((doublePoleJet_eq_zero_iff chartEquation1_ne_zero _).mp h₁))

#print axioms oddGlobalPoleProjection_point_jets

end

end MumfordUpstream.CubicAmbientTopology
