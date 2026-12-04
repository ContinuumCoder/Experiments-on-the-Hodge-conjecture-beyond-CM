import MumfordUpstream.CubicProjectiveFamilyCompactness
import MumfordUpstream.CubicAlgebraicAnalyticEquations
import Mumford.CubicFrameConvergence
import Mathlib.Algebra.MvPolynomial.Funext

/-! The compact Jacobian argument specialized to the actual cubic
coefficient family used for the witness and the moving normal forms. -/

namespace MumfordUpstream.CubicAmbientTopology

open Filter Topology Set MvPolynomial
open Mumford.Cubic
open Mumford.CubicDivisorTransition (CubicCoefficients LinearCoefficients)
open MumfordUpstream.CubicProjectiveTopology MumfordUpstream.CubicRelativePurity
open MumfordUpstream.CubicAlgebraicAnalyticEquations
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveCoordinatesIn.Algebraic.ProjectiveCoordinates

noncomputable section

/-- The three scalar coefficients and the five linear coefficient lists. -/
abbrev CubicCoefficientIndex := Fin 3 ⊕ (Fin 5 × Fin 6)

private def cubicLinearCoefficients {R : Type*} (a : CubicCoefficientIndex → R) (j : Fin 5) :
    LinearCoefficients R :=
  let b (i : Fin 6) := a (.inr (j,i))
  ⟨b 0, b 1, b 2, b 3, b 4, b 5⟩

def cubicCoefficientTuple {R : Type*} (a : CubicCoefficientIndex → R) : CubicCoefficients R :=
  ⟨a (.inl 0), a (.inl 1), a (.inl 2), cubicLinearCoefficients a 0, cubicLinearCoefficients a 1,
    cubicLinearCoefficients a 2, cubicLinearCoefficients a 3, cubicLinearCoefficients a 4⟩

abbrev cubicCoefficientCoordinates {R : Type*} (A : CubicCoefficients R) : CubicCoefficientIndex → R :=
  Mumford.CubicPlaneConfiguration.coefficientCoordinates A

@[simp] theorem cubicCoefficientTuple_coordinates {R : Type*} (A : CubicCoefficients R) :
    cubicCoefficientTuple (cubicCoefficientCoordinates A) = A := by
  cases A
  rfl

private def universalChartPolynomial (b : Bool) :
    MvPolynomial (Fin 6) (MvPolynomial CubicCoefficientIndex ℂ) :=
  let A := (cubicCoefficientTuple (fun i => (X i : MvPolynomial CubicCoefficientIndex ℂ))).map C
  if b then Mumford.CubicDivisorTransition.infinityEquation A (X 0) (X 1) (X 2) (X 3) (X 4) (X 5)
  else Mumford.CubicDivisorTransition.finiteEquation A (X 0) (X 1) (X 2) (X 3) (X 4) (X 5)

private theorem universalChartPolynomial_map (b : Bool) (a : CubicCoefficientIndex → ℂ) :
    MvPolynomial.map (eval a) (universalChartPolynomial b) = cubicAnalyticChartPolynomial (cubicCoefficientTuple a) b := by
  let A := (cubicCoefficientTuple (fun i => (X i : MvPolynomial CubicCoefficientIndex ℂ))).map
    (C : MvPolynomial CubicCoefficientIndex ℂ →+* MvPolynomial (Fin 6) (MvPolynomial CubicCoefficientIndex ℂ))
  let m := MvPolynomial.map (R := MvPolynomial CubicCoefficientIndex ℂ) (σ := Fin 6) (eval a)
  have hm : A.map m = (cubicCoefficientTuple a).map C := by
    simp [A, m, cubicCoefficientTuple, cubicLinearCoefficients, CubicCoefficients.map, LinearCoefficients.map]
  cases b
  · change m (Mumford.CubicDivisorTransition.finiteEquation A (X 0) (X 1) (X 2) (X 3) (X 4) (X 5)) = _
    rw [Mumford.CubicDivisorTransition.map_finiteEquation, hm]
    simp [m, cubicAnalyticChartPolynomial]
  · change m (Mumford.CubicDivisorTransition.infinityEquation A (X 0) (X 1) (X 2) (X 3) (X 4) (X 5)) = _
    rw [Mumford.CubicDivisorTransition.map_infinityEquation, hm]
    simp [m, cubicAnalyticChartPolynomial]

/-- The projective Jacobian locus of the actual cubic. -/
def cubicProjectiveJacobianLocus (A : CubicCoefficients ℂ) : Set CompactAmbient :=
  projectiveFamilyJacobianLocus universalChartPolynomial (cubicCoefficientCoordinates A)

theorem mem_cubicProjectiveJacobianLocus (A : CubicCoefficients ℂ) (z : CompactAmbient) :
    z ∈ cubicProjectiveJacobianLocus A ↔ ∀ a, z ∈ (ambientAnalyticChart a).source →
      let x := ambientAnalyticChart a z
      let u := dehomogenizedLift a.2 (modelToPatch a.2 x)
      eval u (cubicAnalyticChartPolynomial A a.1) = 0 ∧
      ∀ i, eval u (pderiv i (cubicAnalyticChartPolynomial A a.1)) = 0 := by
  simp only [cubicProjectiveJacobianLocus, projectiveFamilyJacobianLocus, mem_setOf_eq,
    evaluateFamilyChart, ← pderiv_map, universalChartPolynomial_map, cubicCoefficientTuple_coordinates]

/-- Convergence of the actual cubic coefficients gives exclusion of
projective critical points away from the chosen reference neighborhood. -/
theorem eventually_cubicJacobians_subset_of_convergentCoefficients
    {T : Type*} {l : Filter T} (A : T → CubicCoefficients ℂ) (A₀ : CubicCoefficients ℂ)
    (hA : Tendsto (fun t => cubicCoefficientCoordinates (A t)) l (𝓝 (cubicCoefficientCoordinates A₀)))
    {U : Set CompactAmbient} (hU : IsOpen U) (h₀ : cubicProjectiveJacobianLocus A₀ ⊆ U) :
    ∀ᶠ t in l, cubicProjectiveJacobianLocus (A t) ⊆ U := by
  exact hA.eventually (eventually_projectiveFamilyJacobianLocus_subset universalChartPolynomial hU h₀)

theorem witness_chartPolynomial_eq (b : Bool) :
    chartPolynomial b = C (150 : ℂ) * cubicAnalyticChartPolynomial witnessCoefficients b := by
  apply MvPolynomial.funext
  intro x
  have hc : (witnessCoefficients.map C).map (eval x) = witnessCoefficients := by
    unfold witnessCoefficients CubicCoefficients.map LinearCoefficients.map
    simp
  rw [map_mul, eval_C]
  cases b
  · rw [show (eval x) (chartPolynomial false) = scaledCubicEquation (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) by
      simp [chartPolynomial, scaledCubicEquation, map_ofNat]]
    change _ = 150 * eval x (Mumford.CubicDivisorTransition.finiteEquation _ _ _ _ _ _ _)
    rw [Mumford.CubicDivisorTransition.map_finiteEquation, hc]
    simpa only [eval_X] using scaledFiniteWitness (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  · rw [show (eval x) (chartPolynomial true) = scaledCubicInfinity (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) by
      simp [chartPolynomial, scaledCubicInfinity, map_ofNat]]
    change _ = 150 * eval x (Mumford.CubicDivisorTransition.infinityEquation _ _ _ _ _ _ _)
    rw [Mumford.CubicDivisorTransition.map_infinityEquation, hc]
    simpa only [eval_X] using scaledInfinityWitness (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

/-- The witness equations in the coefficient family have no projective
critical point beyond the two already checked on the compact witness. -/
theorem witness_cubicProjectiveJacobianLocus_subset :
    cubicProjectiveJacobianLocus witnessCoefficients ⊆ witnessInclusion '' compactWitnessPoints := by
  intro z hz
  obtain ⟨a, ha⟩ := ambientAnalyticCharts_cover z
  have J := (mem_cubicProjectiveJacobianLocus witnessCoefficients z).mp hz a ha
  rw [ambientAnalyticChart_source] at ha
  obtain ⟨x, rfl⟩ := ha
  have hx : ambientAnalyticChart a (ambientChartParametrization a x) = x := by
    rw [← ambientAnalyticChart_symm_apply]
    exact (ambientAnalyticChart a).right_inv (by rw [ambientAnalyticChart_target]; trivial)
  dsimp only at J
  rw [hx] at J
  rcases a with ⟨b,p⟩
  let u := modelToPatch p x
  let h := u (baseCoord p)
  let v := fibreNormalized p u
  have hv : dehomogenizedLift p u = ![h, v.val 0, v.val 1, v.val 2, v.val 3, v.val 4] := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [dehomogenizedLift, h, baseCoord, show (0 : Fin 6) ≠ p.succ from (baseCoord p).property]
    · fin_cases j <;> rfl
  have J' : eval (dehomogenizedLift p u) (chartPolynomial b) = 0 ∧
      ∀ i, eval (dehomogenizedLift p u) (pderiv i (chartPolynomial b)) = 0 := by
    rcases J with ⟨h₀,h₁⟩
    rw [witness_chartPolynomial_eq]
    exact ⟨by rw [map_mul, h₀, mul_zero], fun i => by rw [pderiv_C_mul, map_mul, h₁, mul_zero]⟩
  rw [← compactWitnessJacobianPoints_eq]
  cases b
  · have H : FiniteJacobianVanishing (dehomogenizedLift p u) := by
      refine ⟨?_, J'.2⟩
      simpa [chartPolynomial, scaledCubicEquation, map_ofNat] using
        (show eval (dehomogenizedLift p u) (chartPolynomial false) = 0 from J'.1)
    have hF : finiteEquation h v.val = 0 := by
      rw [hv] at H
      exact H.1
    let a : FiniteChart := ⟨(h, Projectivization.mk' ℂ v), (finiteProjectiveLocus_mk h v).mpr hF⟩
    have ha : finiteChartJacobianPoint a := ⟨v, rfl, by rwa [hv] at H⟩
    refine ⟨finiteChartInclusion a, Or.inl ⟨a,ha,rfl⟩, ?_⟩
    rw [witnessInclusion_finite]
    rfl
  · have H : InfinityJacobianVanishing (dehomogenizedLift p u) := by
      refine ⟨?_, J'.2⟩
      simpa [chartPolynomial, scaledCubicInfinity, map_ofNat] using
        (show eval (dehomogenizedLift p u) (chartPolynomial true) = 0 from J'.1)
    have hF : infinityEquation h v.val = 0 := by
      rw [hv] at H
      exact H.1
    let a : InfinityChart := ⟨(h, Projectivization.mk' ℂ v), (infinityProjectiveLocus_mk h v).mpr hF⟩
    have ha : infinityChartJacobianPoint a := ⟨v, rfl, by rwa [hv] at H⟩
    refine ⟨infinityChartInclusion a, Or.inr ⟨a,ha,rfl⟩, ?_⟩
    rw [witnessInclusion_infinity]
    rfl

/-- The total cubic is closed in the product of the coefficient space
with the compact ambient projective bundle. -/
theorem isClosed_totalCubicAnalyticLocus :
    IsClosed {pair : (CubicCoefficientIndex → ℂ) × CompactAmbient |
      pair.2 ∈ cubicAnalyticLocus (cubicCoefficientTuple pair.1)} := by
  let P (b : Bool) := universalChartPolynomial b * universalChartPolynomial b
  have hMul (F G : MvPolynomial (Fin 6) (MvPolynomial CubicCoefficientIndex ℂ))
      (a : AmbientChartIndex) (x : (CubicCoefficientIndex → ℂ) × AmbientModel) :
      evaluateFamilyChart (F * G) a x = evaluateFamilyChart F a x * evaluateFamilyChart G a x := by
    simp only [evaluateFamilyChart, map_mul]
  have hAdd (F G : MvPolynomial (Fin 6) (MvPolynomial CubicCoefficientIndex ℂ))
      (a : AmbientChartIndex) (x : (CubicCoefficientIndex → ℂ) × AmbientModel) :
      evaluateFamilyChart (F + G) a x = evaluateFamilyChart F a x + evaluateFamilyChart G a x := by
    simp only [evaluateFamilyChart, map_add]
  have hEq : {pair : (CubicCoefficientIndex → ℂ) × CompactAmbient |
      pair.2 ∈ cubicAnalyticLocus (cubicCoefficientTuple pair.1)} =
      {pair | pair.2 ∈ projectiveFamilyJacobianLocus P pair.1} := by
    ext ⟨u,z⟩
    have hEval (a : AmbientChartIndex) :
        evaluateFamilyChart (universalChartPolynomial a.1) a (u, ambientAnalyticChart a z) =
          cubicAnalyticEquation (cubicCoefficientTuple u) a (ambientAnalyticChart a z) := by
      unfold evaluateFamilyChart cubicAnalyticEquation
      rw [universalChartPolynomial_map]
    constructor
    · intro h a ha
      have hz := (hEval a).trans (h a ha)
      refine ⟨?_, fun i => ?_⟩
      · simp only [P, hMul, hz, mul_zero]
      · simp only [P, pderiv_mul, hMul, hAdd, hz, mul_zero, zero_mul, add_zero]
    · intro h a ha
      have hz := (h a ha).1
      change evaluateFamilyChart (universalChartPolynomial a.1 * universalChartPolynomial a.1)
        a (u, ambientAnalyticChart a z) = 0 at hz
      rw [hMul, mul_self_eq_zero] at hz
      exact (hEval a).symm.trans hz
  rw [hEq]
  exact isClosed_projectiveFamilyJacobianLocus P

/-- After every continuous coefficient specialization, the actual analytic
family projection is proper. -/
theorem cubicAnalyticFamily_isProperMap {S : Type*} [TopologicalSpace S]
    (A : S → CubicCoefficients ℂ) (hA : Continuous (fun s => cubicCoefficientCoordinates (A s))) :
    IsProperMap (fun z : {pair : S × CompactAmbient | pair.2 ∈ cubicAnalyticLocus (A pair.1)} => z.val.1) := by
  let f : S × CompactAmbient → (CubicCoefficientIndex → ℂ) × CompactAmbient :=
    Prod.map (fun s => cubicCoefficientCoordinates (A s)) id
  have hf : Continuous f := hA.prodMap continuous_id
  have hSet : (f ⁻¹' {pair | pair.2 ∈ cubicAnalyticLocus (cubicCoefficientTuple pair.1)}) =
      {pair | pair.2 ∈ cubicAnalyticLocus (A pair.1)} := by
    ext ⟨s,z⟩
    change z ∈ cubicAnalyticLocus (cubicCoefficientTuple (cubicCoefficientCoordinates (A s))) ↔
      z ∈ cubicAnalyticLocus (A s)
    rw [cubicCoefficientTuple_coordinates]
  have hClosed : IsClosed {pair : S × CompactAmbient | pair.2 ∈ cubicAnalyticLocus (A pair.1)} := by
    rw [← hSet]
    exact isClosed_totalCubicAnalyticLocus.preimage hf
  let _ : CompactSpace CompactAmbient := compactAmbient_compactSpace
  exact isProperMap_fst_of_compactSpace.restrict hClosed

#print axioms cubicAnalyticFamily_isProperMap
#print axioms mem_cubicProjectiveJacobianLocus
#print axioms eventually_cubicJacobians_subset_of_convergentCoefficients
#print axioms witness_cubicProjectiveJacobianLocus_subset

end

end MumfordUpstream.CubicAmbientTopology
