import MumfordUpstream.CubicWitnessCorrectionPolynomial
import MumfordUpstream.CubicMovingPoleJets
import Mathlib.LinearAlgebra.Determinant

/-! The actual corrected numerator has the same first-jet vanishing
condition. The Jacobian determinant is a holomorphic unit at the point. -/

namespace MumfordUpstream.CubicAnalyticJets

open Filter Matrix MvPolynomial
open Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.CubicDivisorTransition
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexGroups.HolomorphicAlgebraicity.HolomorphicGerms.Constructions.Germs
open scoped Topology

noncomputable section
set_option maxHeartbeats 3300000

variable (P : PlaneRows ℂ) (lam : ℂ)
  (h₀ : P.entries 0 2 ≠ 0) (h₁ : P.entries 1 2 ≠ 0)
  (hA : (coefficients P lam).a5Base ≠ 0)
  (hdet : sectionChartEvaluation P lam h₀ h₁ hA sectionFrameDeterminant ≠ 0)

private theorem correctionPolynomialGerm_comp (j : Fin 2) (D : Fin 4 → BranchPolynomial ℂ)
    (hD : ∀ i, (D i).IsHomogeneous 2) (N : MvPolynomial (Fin 5) ℂ) :
    polynomialGerm 5 (aeval (correctedFiniteCoordinates P lam h₀ h₁ hA hdet j D) N) =
      correctionGermPullback D hD
        (movingFrameGermPullback P lam h₀ h₁ hA hdet j (polynomialGerm 5 N)) := by
  let C := correctedFiniteCoordinates P lam h₀ h₁ hA hdet j D
  let L := movingFrameEquiv P lam h₀ h₁ hA hdet j
  apply Subtype.ext
  rw [correctionGermPullback,GermCoordinateEquiv.AnalyticLocal.holomorphicPullbackAt_val,
    movingFrameGermPullback,GermCoordinateEquiv.AnalyticLocal.holomorphicGermEquivAt_symm_val,
    polynomialGerm_germ,polynomialGerm_germ]
  change ((fun x : Coordinates 5 => eval x (aeval C N)) : Germ (𝓝 (0 : Coordinates 5)) ℂ) =
    ((fun x : Coordinates 5 => eval (L (correctionFive D x)) N) : Germ (𝓝 (0 : Coordinates 5)) ℂ)
  apply congrArg (fun f : Coordinates 5 → ℂ => (f : Germ (𝓝 (0 : Coordinates 5)) ℂ))
  funext x
  rw [← correctedFiniteCoordinates_eval P lam h₀ h₁ hA hdet j D x]
  have h : (aeval x).comp (aeval C) = aeval (polynomialChart C x) := by
    ext i
    simp [polynomialChart,aeval_def]
  exact DFunLike.congr_fun h N

theorem correctedFiniteJacobian_unit (j : Fin 2) (D : Fin 4 → BranchPolynomial ℂ)
    (hD : ∀ i, (D i).IsHomogeneous 2) :
    IsUnit (polynomialGerm 5 (polynomialChartJacobian (correctedFiniteCoordinates P lam h₀ h₁ hA hdet j D))) := by
  rw [← IsLocalRing.notMem_maximalIdeal,← originIdeal_eq_maximalIdeal,mem_originIdeal,polynomialGerm_value,
    polynomialChartJacobian_eval,(correctedFiniteCoordinates_hasFDerivAt P lam h₀ h₁ hA hdet j D hD).fderiv]
  let L := (movingFrameEquiv P lam h₀ h₁ hA hdet j).toLinearEquiv
  have hM : (Matrix.of (fun i k => L (Pi.single k 1) i)) = LinearMap.toMatrix' L.toLinearMap := by
    ext i k
    rfl
  change (Matrix.of (fun i k => L (Pi.single k 1) i)).det ≠ 0
  rw [hM,LinearMap.det_toMatrix',← LinearEquiv.coe_det]
  exact Units.ne_zero _

private theorem mem_ideal_mul_unit_iff {R : Type*} [CommRing R] (I : Ideal R) (p : R)
    {u : R} (hu : IsUnit u) : p * u ∈ I ↔ p ∈ I := by
  rcases hu with ⟨v,rfl⟩
  constructor
  · intro hp
    have h := I.mul_mem_left (↑v⁻¹ : R) hp
    simpa [mul_left_comm,mul_comm,mul_assoc] using h
  · exact I.mul_mem_right _

theorem correctedFinitePoleNumerator_jetIdeal_iff (j : Fin 2) (D : Fin 4 → BranchPolynomial ℂ)
    (hD : ∀ i, (D i).IsHomogeneous 2) (N : MvPolynomial (Fin 5) ℂ) :
    polynomialGerm 5 (polynomialChartPullbackNumerator (correctedFiniteCoordinates P lam h₀ h₁ hA hdet j D) N)
      ∈ analyticPointIdeal ↔ polynomialGerm 5 N ∈ analyticPointIdeal := by
  rw [polynomialChartPullbackNumerator,map_mul,
    mem_ideal_mul_unit_iff analyticPointIdeal _ (correctedFiniteJacobian_unit P lam h₀ h₁ hA hdet j D hD),
    correctionPolynomialGerm_comp P lam h₀ h₁ hA hdet j D hD,
    correctionPullback_mem_jetIdeal_iff D hD,movingFramePullback_mem_jetIdeal_iff]

private theorem eval_origin_coeff {ι : Type*} (M : MvPolynomial ι ℂ) :
    eval (0 : ι → ℂ) M = M.coeff 0 := by rw [eval_zero,constantCoeff_eq]

private theorem eval_origin_pderiv {ι : Type*} [DecidableEq ι] (M : MvPolynomial ι ℂ) (i : ι) :
    eval (0 : ι → ℂ) (pderiv i M) = M.coeff (Finsupp.single i 1) := by
  rw [eval_origin_coeff,coeff_pderiv]
  simp

theorem correctedFinitePoleNumerator_branchJet (j : Fin 2) (D : Fin 4 → BranchPolynomial ℂ)
    (hD : ∀ i, (D i).IsHomogeneous 2) (N : MvPolynomial (Fin 5) ℂ)
    (h₀N : eval (0 : Coordinates 5) N = 0) (hJet : polynomialGerm 5 N ∉ analyticPointIdeal) :
    let M := correctedFinitePoleNumerator P lam h₀ h₁ hA hdet j D N
    M.coeff 0 = 0 ∧
      (M.coeff (Finsupp.single .t 1) ≠ 0 ∨ ∃ a : NewtonAxis, M.coeff (Finsupp.single a.coordinate 1) ≠ 0) := by
  let C := correctedFiniteCoordinates P lam h₀ h₁ hA hdet j D
  let M := polynomialChartPullbackNumerator C N
  let M' := correctedFinitePoleNumerator P lam h₀ h₁ hA hdet j D N
  have h0 : eval (0 : Coordinates 5) M = 0 := by
    rw [polynomialChartPullbackNumerator_eval,correctedFiniteCoordinates_zero P lam h₀ h₁ hA hdet j D hD,
      h₀N,zero_mul]
  have hM : polynomialGerm 5 M ∉ analyticPointIdeal :=
    fun h => hJet ((correctedFinitePoleNumerator_jetIdeal_iff P lam h₀ h₁ hA hdet j D hD N).mp h)
  have h' (i : Fin 5) : M'.coeff (Finsupp.single (correctedCoordinateToNewton i) 1) =
      M.coeff (Finsupp.single i 1) := by
    change (rename correctedCoordinateToNewton M).coeff (Finsupp.single (correctedCoordinateToNewton i) 1) =
      M.coeff (Finsupp.single i 1)
    simpa only [Finsupp.mapDomain_single] using
      MvPolynomial.coeff_rename_mapDomain correctedCoordinateToNewton correctedCoordinateToNewton_injective M
        (Finsupp.single i 1)
  have h0' : M'.coeff 0 = 0 := by
    rw [← eval_origin_coeff]
    change eval (0 : NewtonVariable → ℂ) (rename correctedCoordinateToNewton M) = 0
    rw [eval_rename]
    exact h0
  refine ⟨h0',?_⟩
  by_contra! hn
  apply hM
  apply (polynomialGerm_mem_analyticPointIdeal M).mpr
  refine ⟨h0,fun i => ?_⟩
  rw [eval_origin_pderiv,← h']
  fin_cases i
  · exact hn.2 .p
  · exact hn.2 .q
  · exact hn.2 .r
  · exact hn.1

#print axioms correctedFiniteJacobian_unit
#print axioms correctedFinitePoleNumerator_branchJet

end
end MumfordUpstream.CubicAnalyticJets
