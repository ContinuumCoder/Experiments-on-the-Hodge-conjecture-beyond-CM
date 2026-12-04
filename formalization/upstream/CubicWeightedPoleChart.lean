import Mumford.CubicMovingPolynomialNormalForm
import Mumford.CubicNewtonVertices

/-! A polynomial identity for the chart obtained by substituting
powers of one radial parameter. Its constant term after division is
the actual compact Newton face at either moving singular section. -/

namespace MumfordUpstream.CubicWeightedPoleChart

open Finset Polynomial Mumford.Cubic

noncomputable section

set_option maxHeartbeats 1500000

variable {K : Type*} [Field K]

private theorem weight_eq_mul_sum {ι : Type*} [Fintype ι] (w : ι → ℕ) (d : ι →₀ ℕ) :
    Finsupp.weight w d = ∑ i, w i * d i := by
  rw [Finsupp.weight_eq_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [Nat.mul_comm]

/-- Divide the pullback by the radial parameter to the face multiplicity.
The formula keeps the quotient polynomial explicit in the face coordinates. -/
def weightedChartQuotient {ι : Type*} [Fintype ι] (w : ι → ℕ) (m : ℕ)
    (v : ι → K) (F : MvPolynomial ι K) : K[X] :=
  ∑ d ∈ F.support, X ^ (Finsupp.weight w d - m) * C (F.coeff d * ∏ i, v i ^ d i)

theorem weightedChartQuotient_spec {ι : Type*} [Fintype ι] (w : ι → ℕ) (m : ℕ)
    (v : ι → K) (F : MvPolynomial ι K)
    (hMin : ∀ d ∈ F.support, m ≤ Finsupp.weight w d) :
    F.eval₂ C (fun i => X ^ w i * C (v i)) = X ^ m * weightedChartQuotient w m v F ∧
      (weightedChartQuotient w m v F).eval 0 =
        MvPolynomial.eval v (MvPolynomial.weightedHomogeneousComponent w m F) := by
  classical
  let c (d : ι →₀ ℕ) := F.coeff d * ∏ i, v i ^ d i
  let P : K[X] := ∑ d ∈ F.support, X ^ (Finsupp.weight w d - m) * C (c d)
  change F.eval₂ C (fun i => X ^ w i * C (v i)) = X ^ m * P ∧ P.eval 0 = _
  refine ⟨?_,?_⟩
  · dsimp only [P]
    rw [MvPolynomial.eval₂_eq', Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    have hProd : (∏ i, (X ^ w i * C (v i)) ^ d i) =
        X ^ Finsupp.weight w d * C (∏ i, v i ^ d i) := by
      rw [weight_eq_mul_sum, ← Finset.prod_pow_eq_pow_sum, map_prod, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [mul_pow, pow_mul, map_pow]
    have hPower : (X : K[X]) ^ m * X ^ (Finsupp.weight w d - m) =
        X ^ Finsupp.weight w d := by
      rw [← pow_add, Nat.add_sub_of_le (hMin d hd)]
    rw [hProd, show C (c d) = C (F.coeff d) * C (∏ i, v i ^ d i) by
      simp only [c, map_mul], ← hPower]
    ring
  · have hTerm (d : ι →₀ ℕ) (hd : d ∈ F.support) :
        (X ^ (Finsupp.weight w d - m) * C (c d)).eval 0 =
          if Finsupp.weight w d = m then c d else 0 := by
      by_cases h : Finsupp.weight w d = m
      · simp [h]
      · have hn : Finsupp.weight w d - m ≠ 0 := by
          have := hMin d hd
          omega
        simp [h, hn]
    dsimp only [P]
    rw [Polynomial.eval_finsetSum, MvPolynomial.weightedHomogeneousComponent_apply]
    simp only [map_sum, MvPolynomial.eval_monomial]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d hd
    have he : d.prod (fun i n => v i ^ n) = ∏ i, v i ^ d i :=
      Finsupp.prod_fintype _ _ (fun i => pow_zero (v i))
    rw [he]
    exact hTerm d hd

/-- The quotient at zero is the evaluation of the weighted initial form. -/
theorem weightedChart_divide {ι : Type*} [Fintype ι] (w : ι → ℕ) (m : ℕ)
    (v : ι → K) (F : MvPolynomial ι K)
    (hMin : ∀ d ∈ F.support, m ≤ Finsupp.weight w d) :
    ∃ P : K[X],
      F.eval₂ C (fun i => X ^ w i * C (v i)) = X ^ m * P ∧
      P.eval 0 = MvPolynomial.eval v (MvPolynomial.weightedHomogeneousComponent w m F) :=
  ⟨_, weightedChartQuotient_spec w m v F hMin⟩

/-- Integral weights for the facet with double weight on (p).
The other two facets are obtained by permuting the first three variables. -/
def firstCompactFacetWeight : NewtonVariable → ℕ
  | .p | .z => 2
  | .q | .r | .t => 1

private theorem firstCompactFacet_supporting :
    NewtonSupportingWeight (fun i => (firstCompactFacetWeight i : ℝ)) 4 := by
  refine ⟨by norm_num, by norm_num [firstCompactFacetWeight], ?_, by norm_num [firstCompactFacetWeight], ?_, ?_⟩
  · norm_num [cubicWeight, firstCompactFacetWeight]
  · intro a
    cases a <;> norm_num [NewtonAxis.coordinate, firstCompactFacetWeight]
  · exact Or.inl (by norm_num [firstCompactFacetWeight])

private theorem firstCompactFacet_weight_cast (d : NewtonVariable →₀ ℕ) :
    Finsupp.weight (fun i => (firstCompactFacetWeight i : ℝ)) d =
      ((Finsupp.weight firstCompactFacetWeight d : ℕ) : ℝ) := by
  rw [Finsupp.weight_eq_sum, Finsupp.weight_eq_sum]
  simp [Nat.cast_sum, nsmul_eq_mul]

/-- The first weighted chart on the actual corrected normal form. The
coordinate of weight one chosen for the radial parameter has value (1)
on the exceptional divisor. -/
theorem compactFirstFacet_dividedEquation (κ δ : K) (f : NewtonAxis → K[X])
    (G : MvPolynomial NewtonVariable K)
    (hG : ∀ d ∈ G.support, d .z = 0 ∧ 5 ≤ ∑ i, d i)
    (v : NewtonVariable → K) :
    let F := normalizedLocalPolynomial κ δ f + G
    ∃ P : K[X],
      F.eval₂ C (fun i => X ^ firstCompactFacetWeight i * C (v i)) = X ^ 4 * P ∧
      P.eval 0 =
        MvPolynomial.eval v
          (compactInitialFace κ δ f (fun i => (firstCompactFacetWeight i : ℝ)) 4) := by
  let F := normalizedLocalPolynomial κ δ f + G
  let w (i : NewtonVariable) : ℝ := firstCompactFacetWeight i
  have hMin (d) (hd : d ∈ F.support) : 4 ≤ Finsupp.weight firstCompactFacetWeight d := by
    by_contra! h
    have hLT : Finsupp.weight w d < 4 := by
      rw [show Finsupp.weight w d = ((Finsupp.weight firstCompactFacetWeight d : ℕ) : ℝ)
        from firstCompactFacet_weight_cast d]
      exact_mod_cast h
    have hz := normalized_with_remainder_component_zero_below firstCompactFacet_supporting hLT κ δ f G hG
    have hC := congrArg (fun Q : MvPolynomial NewtonVariable K => Q.coeff d) hz
    rw [MvPolynomial.coeff_weightedHomogeneousComponent, ite_eq_left rfl] at hC
    exact (MvPolynomial.mem_support_iff.mp hd) hC
  obtain ⟨P, hP, hEval⟩ := weightedChart_divide firstCompactFacetWeight 4 v F hMin
  refine ⟨P, hP, ?_⟩
  have hComp : MvPolynomial.weightedHomogeneousComponent firstCompactFacetWeight 4 F =
      MvPolynomial.weightedHomogeneousComponent w 4 F := by
    ext d
    rw [MvPolynomial.coeff_weightedHomogeneousComponent, MvPolynomial.coeff_weightedHomogeneousComponent,
      show Finsupp.weight w d = ((Finsupp.weight firstCompactFacetWeight d : ℕ) : ℝ)
        from firstCompactFacet_weight_cast d]
    norm_cast
  rw [hEval, hComp, initial_normalizedLocalPolynomial_add_high_degree firstCompactFacet_supporting κ δ f G hG]

#print axioms weightedChart_divide
#print axioms compactFirstFacet_dividedEquation

open Mumford.CubicPlaneConfiguration Mumford.CubicDivisorTransition

/-- At both singular sections on the certified configuration open,
the actual corrected chart pulls back to a fourth power times the
polynomial with the indicated exceptional-facet equation. -/
theorem movingFirstFacet_dividedEquation [CharZero K]
    (T : PlaneRows K) (lam : K)
    (h₀ : T.entries 0 2 ≠ 0) (h₁ : T.entries 1 2 ≠ 0)
    (hA : (coefficients T lam).a5Base ≠ 0)
    (hdet : sectionChartEvaluation T lam h₀ h₁ hA sectionFrameDeterminant ≠ 0)
    (hOpen : NewtonFaceFamily.fieldPoint (framedConfigurationPoint T lam h₀ h₁ hA hdet) ∈
      configurationNewtonFaces.principalOpen)
    (j : Fin 2) :
    ∃ D : Fin 4 → BranchPolynomial K, D 3 = 0 ∧ (∀ i, (D i).IsHomogeneous 2) ∧
      ∀ v : NewtonVariable → K, ∃ P : K[X],
        ((MvPolynomial.X NewtonVariable.z) ^ 2 + MvPolynomial.rename branchToNewton
          (branchCorrection D (actualFramedBranchEquation T lam h₀ h₁ hA hdet j))).eval₂ C
            (fun i => X ^ firstCompactFacetWeight i * C (v i)) = X ^ 4 * P ∧
        let F := configurationNewtonAtPoint T lam h₀ h₁ hA hdet
        P.eval 0 = MvPolynomial.eval v
          (compactInitialFace (F.cubic j) (F.constant j) (F.quartic j)
            (fun i => (firstCompactFacetWeight i : ℝ)) 4) := by
  obtain ⟨D, G, ht, hD, hG, hForm⟩ :=
    actualFramedEquation_normalForm_on_open T lam h₀ h₁ hA hdet hOpen j
  refine ⟨D, ht, hD, fun v => ?_⟩
  rw [hForm]
  exact compactFirstFacet_dividedEquation _ _ _ G hG v

#print axioms movingFirstFacet_dividedEquation

end

end MumfordUpstream.CubicWeightedPoleChart
