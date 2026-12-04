import MumfordUpstream.CubicNativeMovingGerm
import MumfordUpstream.CubicAnalyticNewton
import MumfordUpstream.CubicAnalyticPoleJetDifferential
import MumfordUpstream.CubicAnalyticPoleQuotient

/-! Analytic numerator conditions along the two moving singular sections. -/

namespace MumfordUpstream.CubicAnalyticJets

open Filter MvPolynomial
open Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.CubicDivisorTransition
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexGroups.HolomorphicAlgebraicity.HolomorphicGerms.Constructions.Germs
open scoped Topology

noncomputable section

local notation "jetIdeal" => analyticPointIdeal

private theorem correctionPullback_value (D : Fin 4 → BranchPolynomial ℂ)
    (hD : ∀ i, (D i).IsHomogeneous 2) (a : OriginGerm 5) :
    valueHom 0 (correctionGermPullback D hD a) = valueHom 0 a := by
  obtain ⟨f, hf, -⟩ := a.property
  change Germ.value (correctionGermPullback D hD a).val = Germ.value a.val
  rw [correctionGermPullback, GermCoordinateEquiv.AnalyticLocal.holomorphicPullbackAt_val, ← hf]
  change f (correctionFive D 0) = f 0
  rw [correctionFive_zero D hD]

private theorem correctionPullback_derivative (D : Fin 4 → BranchPolynomial ℂ)
    (hD : ∀ i, (D i).IsHomogeneous 2) (a : OriginGerm 5) (i : Fin 5) :
    coordinateDerivative i (correctionGermPullback D hD a) = coordinateDerivative i a := by
  obtain ⟨f, hf, U, hU, hu, hd⟩ := a.property
  unfold coordinateDerivative
  rw [correctionGermPullback, GermCoordinateEquiv.AnalyticLocal.holomorphicPullbackAt_val, ← hf]
  change fderiv ℂ (f ∘ correctionFive D) 0 (Pi.single i 1) = fderiv ℂ f 0 (Pi.single i 1)
  have hdf := (hd.differentiableAt (hU.mem_nhds hu)).hasFDerivAt
  have hzero := correctionFive_zero D hD
  have hdf' : HasFDerivAt f (fderiv ℂ f 0) (correctionFive D 0) := by rw [hzero]; exact hdf
  have hc := hdf'.comp 0 (correctionFive_hasFDerivAt D hD)
  rw [hc.fderiv]
  rfl

/-- The quadratic normalization leaves the actual first-jet condition unchanged. -/
theorem correctionPullback_mem_jetIdeal_iff (D : Fin 4 → BranchPolynomial ℂ)
    (hD : ∀ i, (D i).IsHomogeneous 2) (a : OriginGerm 5) :
    correctionGermPullback D hD a ∈ jetIdeal ↔ a ∈ jetIdeal := by
  simp only [mem_analyticPointIdeal_iff, mem_originIdeal, correctionPullback_value, correctionPullback_derivative]

private theorem jetIdeal_map_of_coveringCoordinate (e : OriginGerm 5 ≃+* OriginGerm 5)
    (he : e (coordinate 5 (Fin.last 4)) = coordinate 5 (Fin.last 4)) :
    Ideal.map e.toRingHom jetIdeal = jetIdeal := by
  have h : Ideal.map e.toRingHom (originIdeal 5) = originIdeal 5 := by
    rw [originIdeal_eq_maximalIdeal]
    apply Ideal.ext
    intro x
    obtain ⟨a, rfl⟩ := e.surjective x
    rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
    change (∃ b, b ∈ IsLocalRing.maximalIdeal _ ∧ e b = e a) ↔ ¬ IsUnit (e a)
    rw [isUnit_map_iff e]
    constructor
    · rintro ⟨b, hb, hba⟩
      exact e.injective hba ▸ hb
    · intro ha
      exact ⟨a, ha, rfl⟩
  rw [Ideal.map_sup, Ideal.map_span, Ideal.map_pow, h, Set.image_singleton]
  exact congrArg (fun z => Ideal.span {z} ⊔ (originIdeal 5) ^ 2) he

variable (P : PlaneRows ℂ) (lambdaValue : ℂ)
  (h₀ : P.entries 0 2 ≠ 0) (h₁ : P.entries 1 2 ≠ 0)
  (hA : (coefficients P lambdaValue).a5Base ≠ 0)
  (hdet : sectionChartEvaluation P lambdaValue h₀ h₁ hA sectionFrameDeterminant ≠ 0)

/-- The inverse linear frame preserves the vanishing condition on the four
jets transverse to the covering coordinate. -/
theorem movingFramePullback_mem_jetIdeal_iff (j : Fin 2) (a : OriginGerm 5) :
    movingFrameGermPullback P lambdaValue h₀ h₁ hA hdet j a ∈ jetIdeal ↔ a ∈ jetIdeal := by
  let e := movingFrameGermPullback P lambdaValue h₀ h₁ hA hdet j
  have h := jetIdeal_map_of_coveringCoordinate e (movingFrameGermPullback_coveringCoordinate P lambdaValue h₀ h₁ hA hdet j)
  change e a ∈ jetIdeal ↔ a ∈ jetIdeal
  nth_rw 1 [← h]
  rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
  constructor
  · rintro ⟨b, hb, hba⟩
    exact e.injective hba ▸ hb
  · intro ha
    exact ⟨a, ha, rfl⟩

private theorem unframedMovingEquation_eq_translated (j : Fin 2) :
    unframedMovingEquation P lambdaValue j =
      translatedFiniteEquation (coefficients P lambdaValue) (actualFramedCenter P lambdaValue j) := by
  have hz : actualFramedCenter P lambdaValue j (Fin.last 4) = 0 := by fin_cases j <;> rfl
  unfold unframedMovingEquation translatedFiniteEquation
  dsimp only
  rw [show (4 : Fin 5) = Fin.last 4 from rfl, hz, map_zero, zero_add]

include h₀ hA in
/-- The original translated chart germs lie in the square of the maximal ideal
at both moving sections, before any local normalization. -/
theorem unframedMovingChartGerm_singular (j : Fin 2) :
    unframedMovingChartGerm P lambdaValue j ∈ (originIdeal 5) ^ 2 := by
  have hp : actualFramedCenter P lambdaValue j ∈
      ({0, secondSectionCoordinates (framedSecondSectionRoot P lambdaValue)} : Set (Fin 5 → ℂ)) := by
    fin_cases j <;> simp [actualFramedCenter]
  have h := prescribedMovingPoints_jacobian P lambdaValue h₀ hA _ hp
  rw [unframedMovingChartGerm, unframedMovingEquation_eq_translated]
  apply (mem_originIdeal_sq_iff _).mpr
  exact ⟨by simpa only [mem_originIdeal, polynomialGerm_value] using h.1,
    fun i => by simpa only [polynomialGerm_derivative] using h.2 i⟩

include h₀ hA in
theorem unframedMovingChart_doublePoleNewtonIdeal (j : Fin 2) :
    analyticDoublePoleNewtonIdeal (unframedMovingChartGerm P lambdaValue j) = originIdeal 5 :=
  analyticDoublePoleNewtonIdeal_eq_originIdeal (unframedMovingChartGerm_singular P lambdaValue h₀ hA j)

include h₀ hA in
private theorem unframedMovingChart_branch_mem_cube (j : Fin 2) :
    unframedMovingChartGerm P lambdaValue j - coordinate 5 (Fin.last 4) ^ 2 ∈ (originIdeal 5) ^ 3 := by
  have hroot : (coefficients P lambdaValue).a5 +
      (coefficients P lambdaValue).a5Base * framedSecondSectionRoot P lambdaValue = 0 := by
    unfold framedSecondSectionRoot
    rw [mul_comm, div_mul_cancel₀ _ hA, add_neg_cancel]
  have h : unframedMovingEquation P lambdaValue j - (X (Fin.last 4) : JetPolynomial ℂ) ^ 2 ∈
      (Mumford.Cubic.originIdeal ℂ) ^ 3 := by
    rw [unframedMovingEquation_eq_translated]
    fin_cases j
    · simpa [actualFramedCenter, show Fin.last 4 = (4 : Fin 5) from rfl] using firstSection_branch_mem_cube P lambdaValue
    · simpa [actualFramedCenter, show Fin.last 4 = (4 : Fin 5) from rfl] using
        secondSection_branch_mem_cube P lambdaValue (framedSecondSectionRoot P lambdaValue) h₀ hroot
  have hh := Ideal.mem_map_of_mem (polynomialGerm 5).toRingHom h
  rw [Ideal.map_pow, map_polynomialOriginIdeal] at hh
  simpa only [unframedMovingChartGerm, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_pow,
    show polynomialGerm 5 (X (Fin.last 4)) = coordinate 5 (Fin.last 4) from MvPolynomial.aeval_X _ _] using hh

private theorem derivativeGerm_mem_sq_of_mem_cube (i : Fin 5) {g : OriginGerm 5}
    (hg : g ∈ (originIdeal 5) ^ 3) : derivativeGerm i g ∈ (originIdeal 5) ^ 2 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ] at hg
  refine Submodule.mul_induction_on hg ?_ ?_
  · intro a ha b hb
    rw [derivativeGerm_mul]
    apply Ideal.add_mem
    · exact Ideal.mul_mem_right _ _ ha
    · have hd : derivativeGerm i a ∈ originIdeal 5 := by
        rw [mem_originIdeal, value_derivativeGerm]
        exact ((mem_originIdeal_sq_iff _).mp ha).2 i
      rw [pow_two]
      exact Ideal.mul_mem_mul hb hd
  · intro a b ha hb
    rw [derivativeGerm_add]
    exact Ideal.add_mem _ ha hb

include h₀ hA in
/-- Transverse first derivatives of the quadratic branch term vanish in the
point ideal for every marked parameter. -/
theorem unframedMovingChart_derivative_mem_pointIdeal (j : Fin 2) (i : Fin 5) :
    derivativeGerm i (unframedMovingChartGerm P lambdaValue j) ∈ jetIdeal := by
  let f := unframedMovingChartGerm P lambdaValue j
  let z := coordinate 5 (Fin.last 4)
  have hg := derivativeGerm_mem_sq_of_mem_cube i (unframedMovingChart_branch_mem_cube P lambdaValue h₀ hA j)
  have hz : derivativeGerm i (z ^ 2) ∈ jetIdeal := by
    rw [sq, derivativeGerm_mul]
    have hmem : z ∈ jetIdeal := (le_sup_left : Ideal.span {z} ≤ jetIdeal) (Ideal.subset_span rfl)
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hmem) (Ideal.mul_mem_right _ _ hmem)
  have h : derivativeGerm i (f - z ^ 2) + derivativeGerm i (z ^ 2) = derivativeGerm i f := by
    change analyticCoordinateDerivation i (f - z ^ 2) + analyticCoordinateDerivation i (z ^ 2) = _
    rw [← map_add, sub_add_cancel]
    rfl
  rw [← h]
  exact Ideal.add_mem _ ((le_sup_right : (originIdeal 5) ^ 2 ≤ jetIdeal) hg) hz

theorem unframedMovingChart_derivative_z (j : Fin 2) :
    derivativeGerm (Fin.last 4) (unframedMovingChartGerm P lambdaValue j) =
      2 * coordinate 5 (Fin.last 4) := by
  rw [unframedMovingChartGerm, derivativeGerm_polynomial]
  have h : pderiv (Fin.last 4) (unframedMovingEquation P lambdaValue j) = C (2 : ℂ) * X (Fin.last 4) := by
    simp [unframedMovingEquation, finiteEquation, finiteLinear, CubicCoefficients.map, LinearCoefficients.map,
      smul_eq_mul, Fin.last, map_ofNat]
  rw [h, map_mul, show polynomialGerm 5 (X (Fin.last 4)) = coordinate 5 (Fin.last 4) from aeval_X _ _]
  congr 1
  simpa only [polynomialGerm, aeval_C] using (map_ofNat (algebraMap ℂ (OriginGerm 5)) 2)

theorem unframedMovingChartGerm_ne_zero (j : Fin 2) : unframedMovingChartGerm P lambdaValue j ≠ 0 := by
  intro hf
  have h := unframedMovingChart_derivative_z P lambdaValue j
  rw [hf, show derivativeGerm (Fin.last 4) (0 : OriginGerm 5) = 0 from
    (analyticCoordinateDerivation (Fin.last 4)).map_zero] at h
  have hh := congrArg (coordinateDerivative (Fin.last 4)) h
  have hd₀ : coordinateDerivative (Fin.last 4) (0 : OriginGerm 5) = 0 := by
    simpa using coordinateDerivative_const (Fin.last 4) 0
  rw [hd₀, coordinateDerivative_mul, coordinate_value, coordinateDerivative_coordinate, ite_eq_left rfl,
    zero_mul, mul_one, add_zero, map_ofNat] at hh
  exact (by norm_num : (0 : ℂ) ≠ 2) hh

theorem unframedMovingChart_coveringPole_eq_half_derivative (j : Fin 2) :
    let f := unframedMovingChartGerm P lambdaValue j
    germToMeromorphic (coordinate 5 (Fin.last 4)) / germToMeromorphic f ^ 2 =
      (-1 / 2) * meromorphicDerivative (Fin.last 4) (germToMeromorphic f)⁻¹ :=
  coveringPole_eq_half_derivative (unframedMovingChartGerm_ne_zero P lambdaValue j)
    (unframedMovingChart_derivative_z P lambdaValue j)

include h₀ hA in
theorem unframedMovingChart_simplePoleDerivative_zero_jet (j : Fin 2) (i : Fin 5)
    (a : OriginGerm 5) :
    ∃ p : doublePoleSpace (unframedMovingChartGerm P lambdaValue j),
      p.val = meromorphicDerivative i (germToMeromorphic a / germToMeromorphic (unframedMovingChartGerm P lambdaValue j)) ∧
      doublePoleJet (unframedMovingChartGerm_ne_zero P lambdaValue j) p = 0 :=
  simplePoleDerivative_zero_jet (unframedMovingChartGerm_ne_zero P lambdaValue j)
    (unframedMovingChartGerm_singular P lambdaValue h₀ hA j) i
    (unframedMovingChart_derivative_mem_pointIdeal P lambdaValue h₀ hA j i) a

#print axioms correctionPullback_mem_jetIdeal_iff
#print axioms movingFramePullback_mem_jetIdeal_iff
#print axioms unframedMovingChart_doublePoleNewtonIdeal
#print axioms unframedMovingChart_coveringPole_eq_half_derivative
#print axioms unframedMovingChart_simplePoleDerivative_zero_jet

end

end MumfordUpstream.CubicAnalyticJets
