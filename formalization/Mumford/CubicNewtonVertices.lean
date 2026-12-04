import Mumford.CubicMovingPolynomialNormalForm

/-! The corrected polynomial has exactly the expected first weight and
the expected coordinate-axis intercepts. -/

namespace Mumford.Cubic

open MvPolynomial
open scoped Polynomial

noncomputable section

private def candidateWeight (w : NewtonVariable → ℝ) : Fin 6 → ℝ :=
  ![2 * w .z, cubicWeight w, 4 * w .t, 4 * w .p, 4 * w .q, 4 * w .r]

/-- The minimum of a weight on the six asserted vertices. -/
def newtonMinimum (w : NewtonVariable → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (candidateWeight w)

theorem newtonMinimum_supporting {w : NewtonVariable → ℝ} (hpos : ∀ i, 0 < w i) :
    NewtonSupportingWeight w (newtonMinimum w) := by
  have hle (i : Fin 6) : newtonMinimum w ≤ candidateWeight w i :=
    Finset.inf'_le _ (Finset.mem_univ i)
  have hp : 0 < newtonMinimum w := by
    apply (Finset.lt_inf'_iff _).2
    intro i _
    fin_cases i
    · change 0 < 2 * w .z
      exact mul_pos (by norm_num) (hpos .z)
    · exact add_pos (add_pos (hpos .p) (hpos .q)) (hpos .r)
    · change 0 < 4 * w .t
      exact mul_pos (by norm_num) (hpos .t)
    · change 0 < 4 * w .p
      exact mul_pos (by norm_num) (hpos .p)
    · change 0 < 4 * w .q
      exact mul_pos (by norm_num) (hpos .q)
    · change 0 < 4 * w .r
      exact mul_pos (by norm_num) (hpos .r)
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (candidateWeight w)
  refine ⟨hp, hle 0, hle 1, hle 2, ?_, ?_⟩
  · intro a
    cases a
    · exact hle 3
    · exact hle 4
    · exact hle 5
  · change newtonMinimum w = candidateWeight w i at hi
    fin_cases i
    · exact Or.inl hi.symm
    · exact Or.inr (Or.inl hi.symm)
    · exact Or.inr (Or.inr (Or.inl hi.symm))
    · exact Or.inr (Or.inr (Or.inr ⟨.p, hi.symm⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨.q, hi.symm⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨.r, hi.symm⟩))

variable {K : Type*} [Field K]

private theorem component_zero_of_weight_lt {w : NewtonVariable → ℝ} {s u : ℝ}
    {g : MvPolynomial NewtonVariable K} (hg : g.IsWeightedHomogeneous w u) (hs : s < u) :
    weightedHomogeneousComponent w s g = 0 := by
  apply weightedHomogeneousComponent_eq_zero'
  intro d hd he
  exact hs.ne (he.symm.trans (hg (mem_support_iff.mp hd)))

private theorem weighted_pow (w : NewtonVariable → ℝ) (j : NewtonVariable) (n : ℕ) :
    ((X j : MvPolynomial NewtonVariable K) ^ n).IsWeightedHomogeneous w ((n : ℝ) * w j) := by
  simpa only [nsmul_eq_mul] using (isWeightedHomogeneous_X (R := K) w j).pow n

private theorem axis_component_zero_below {w : NewtonVariable → ℝ} {m s : ℝ}
    (hw : NewtonSupportingWeight w m) (hs : s < m) (a : NewtonAxis) (f : K[X]) :
    weightedHomogeneousComponent w s (axisQuartic a f) = 0 := by
  have hn (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 4) :
      weightedHomogeneousComponent w s (C (f.coeff n) * X a.coordinate ^ n * X .t ^ (4 - n)) = 0 := by
    apply component_zero_of_weight_lt (((weighted_pow w a.coordinate n).C_mul (f.coeff n)).mul
      (weighted_pow w .t (4 - n)))
    have ha := hw.axisMin a
    have ht := hw.tMin
    interval_cases n <;> norm_num <;> linarith
  have h1 := hn 1 (by decide) (by decide)
  have h2 := hn 2 (by decide) (by decide)
  have h3 := hn 3 (by decide) (by decide)
  have h4 := hn 4 (by decide) (by decide)
  norm_num [pow_one, pow_zero, -MvPolynomial.weightedHomogeneousComponent_C_mul] at h1 h2 h3 h4
  rw [axisQuartic, map_add, map_add, map_add, h1, h2, h3, h4]
  simp

theorem normalized_with_remainder_component_zero_below {w : NewtonVariable → ℝ} {m s : ℝ}
    (hw : NewtonSupportingWeight w m) (hs : s < m) (κ δ : K) (f : NewtonAxis → K[X])
    (G : MvPolynomial NewtonVariable K) (hG : ∀ d ∈ G.support, d .z = 0 ∧ 5 ≤ ∑ i, d i) :
    weightedHomogeneousComponent w s (normalizedLocalPolynomial κ δ f + G) = 0 := by
  have hz : weightedHomogeneousComponent w s ((X .z : MvPolynomial NewtonVariable K) ^ 2) = 0 :=
    component_zero_of_weight_lt (weighted_pow w .z 2) (hs.trans_le hw.zMin)
  have ht : weightedHomogeneousComponent w s (C δ * (X .t : MvPolynomial NewtonVariable K) ^ 4) = 0 :=
    component_zero_of_weight_lt ((weighted_pow w .t 4).C_mul δ) (hs.trans_le hw.tMin)
  have hc : (cubicFaceMonomial κ).IsWeightedHomogeneous w (cubicWeight w) := by
    exact (((isWeightedHomogeneous_X (R := K) w .p).C_mul κ).mul
      (isWeightedHomogeneous_X (R := K) w .q)).mul (isWeightedHomogeneous_X (R := K) w .r)
  have hg : weightedHomogeneousComponent w s G = 0 := by
    apply weightedHomogeneousComponent_eq_zero'
    intro d hd
    exact ne_of_gt (hs.trans (weight_high_total_degree hw d (hG d hd).1 (hG d hd).2))
  simp only [normalizedLocalPolynomial, map_add, map_sum, hz, ht, hg,
    component_zero_of_weight_lt hc (hs.trans_le hw.cubicMin), axis_component_zero_below hw hs,
    Finset.sum_const_zero, add_zero]

/-- Every positive weight has the asserted minimum on the support of the
actual corrected polynomial. -/
theorem normalized_with_remainder_support_minimum [CharZero K] {w : NewtonVariable → ℝ}
    (hw : ∀ i, 0 < w i) (κ δ : K) (f : NewtonAxis → K[X]) (hκ : κ ≠ 0) (ht : QuarticFaceTests δ f)
    (G : MvPolynomial NewtonVariable K) (hG : ∀ d ∈ G.support, d .z = 0 ∧ 5 ≤ ∑ i, d i) :
    let P := normalizedLocalPolynomial κ δ f + G
    (∀ d ∈ P.support, newtonMinimum w ≤ Finsupp.weight w d) ∧
      ∃ d ∈ P.support, Finsupp.weight w d = newtonMinimum w := by
  classical
  let m := newtonMinimum w
  let P := normalizedLocalPolynomial κ δ f + G
  have hMin : NewtonSupportingWeight w m := newtonMinimum_supporting hw
  change (∀ d ∈ P.support, m ≤ Finsupp.weight w d) ∧ _
  constructor
  · intro d hd
    by_contra! h
    have hz := normalized_with_remainder_component_zero_below hMin h κ δ f G hG
    have hcoeff := congrArg (fun Q : MvPolynomial NewtonVariable K => Q.coeff d) hz
    rw [coeff_weightedHomogeneousComponent, ite_eq_left rfl] at hcoeff
    exact (mem_support_iff.mp hd) hcoeff
  · have hne : weightedHomogeneousComponent w m P ≠ 0 := by
      rw [initial_normalizedLocalPolynomial_add_high_degree hMin κ δ f G hG]
      obtain ⟨l, hl⟩ := compactInitialFace_has_nonzero_partial hκ ht hMin (fun _ => 1) (fun _ => one_ne_zero)
      intro h
      simp [h] at hl
    have hS : (weightedHomogeneousComponent w m P).support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, ne_eq, support_eq_empty]
      exact hne
    obtain ⟨d, hd⟩ := hS
    rw [support_weightedHomogeneousComponent, Finset.mem_filter] at hd
    exact ⟨d, hd.1, hd.2⟩

private def axisIsolatingWeight (a j : NewtonVariable) : ℝ := if j = a then 1 else 5

/-- The exponent of the coordinate-axis vertex indexed by a variable. -/
def axisVertexDegree (a : NewtonVariable) : ℕ := if a = .z then 2 else 4

/-- The coefficient of the coordinate-axis vertex in the normal form. -/
def axisVertexCoefficient (δ : K) (f : NewtonAxis → K[X]) : NewtonVariable → K
  | .z => 1
  | .t => δ
  | .p => (f .p).coeff 4
  | .q => (f .q).coeff 4
  | .r => (f .r).coeff 4

private theorem axisIsolatingWeight_supporting (a : NewtonVariable) :
    NewtonSupportingWeight (axisIsolatingWeight a) (axisVertexDegree a : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases a <;> norm_num [axisVertexDegree]
  · cases a <;> norm_num [axisIsolatingWeight, axisVertexDegree]
  · cases a <;> norm_num [axisIsolatingWeight, axisVertexDegree, cubicWeight]
  · cases a <;> norm_num [axisIsolatingWeight, axisVertexDegree]
  · intro b
    cases a <;> cases b <;> norm_num [axisIsolatingWeight, axisVertexDegree, NewtonAxis.coordinate]
  · cases a
    · exact Or.inl (by norm_num [axisIsolatingWeight, axisVertexDegree])
    · exact Or.inr (Or.inr (Or.inl (by norm_num [axisIsolatingWeight, axisVertexDegree])))
    · exact Or.inr (Or.inr (Or.inr ⟨.p, by norm_num [SelectAxis, NewtonAxis.coordinate, axisIsolatingWeight, axisVertexDegree]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨.q, by norm_num [SelectAxis, NewtonAxis.coordinate, axisIsolatingWeight, axisVertexDegree]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨.r, by norm_num [SelectAxis, NewtonAxis.coordinate, axisIsolatingWeight, axisVertexDegree]⟩))

private theorem axis_sum {S : Type*} [AddCommMonoid S] (f : NewtonAxis → S) :
    ∑ a, f a = f .p + f .q + f .r := by
  classical
  have h : (Finset.univ : Finset NewtonAxis) = {.p, .q, .r} := by
    ext a
    cases a <;> simp
  rw [h]
  simp [add_assoc]

private theorem compactInitialFace_axis_isolation (κ δ : K) (f : NewtonAxis → K[X]) (a : NewtonVariable) :
    compactInitialFace κ δ f (axisIsolatingWeight a) (axisVertexDegree a : ℝ) =
      C (axisVertexCoefficient δ f a) * X a ^ (axisVertexDegree a) := by
  classical
  cases a <;> norm_num [compactInitialFace, cubicWeight, axis_sum, axisFace, SelectAxis,
    NewtonAxis.coordinate, axisVertexDegree, axisVertexCoefficient, axisIsolatingWeight]

/-- The actual five axis coefficients are those of the asserted vertices.
In particular the Newton polyhedron is convenient on the certificate open. -/
theorem normalized_with_remainder_axis_coefficient (κ δ : K) (f : NewtonAxis → K[X])
    (G : MvPolynomial NewtonVariable K) (hG : ∀ d ∈ G.support, d .z = 0 ∧ 5 ≤ ∑ i, d i) (a : NewtonVariable) :
    (normalizedLocalPolynomial κ δ f + G).coeff (Finsupp.single a (axisVertexDegree a)) =
      axisVertexCoefficient δ f a := by
  let w := axisIsolatingWeight a
  let d := Finsupp.single a (axisVertexDegree a)
  have hW : Finsupp.weight w d = (axisVertexDegree a : ℝ) := by
    simp [d, w, Finsupp.weight_single, axisIsolatingWeight, nsmul_eq_mul]
  have h := initial_normalizedLocalPolynomial_add_high_degree (axisIsolatingWeight_supporting a) κ δ f G hG
  rw [compactInitialFace_axis_isolation] at h
  have hc := congrArg (fun P : MvPolynomial NewtonVariable K => P.coeff d) h
  rw [coeff_weightedHomogeneousComponent, ite_eq_left hW, C_mul_X_pow_eq_monomial, coeff_monomial, ite_eq_left rfl] at hc
  exact hc

theorem axisVertexCoefficient_ne_zero {δ : K} {f : NewtonAxis → K[X]} (h : QuarticFaceTests δ f)
    (a : NewtonVariable) : axisVertexCoefficient δ f a ≠ 0 := by
  have hf (a : NewtonAxis) : (f a).coeff 4 ≠ 0 := by
    have hd := h.degree a
    have hn : f a ≠ 0 := by
      intro hz
      rw [hz, Polynomial.natDegree_zero] at hd
      omega
    rw [← hd, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hn
  cases a
  · exact one_ne_zero
  · exact h.delta_ne_zero
  · exact hf .p
  · exact hf .q
  · exact hf .r

/-- The exponent of the cubic vertex. -/
def cubicVertex : NewtonVariable →₀ ℕ :=
  Finsupp.single .p 1 + Finsupp.single .q 1 + Finsupp.single .r 1

private def cubicIsolatingWeight : NewtonVariable → ℝ
  | .z | .t => 5
  | .p | .q | .r => 1

private theorem cubicIsolatingWeight_supporting : NewtonSupportingWeight cubicIsolatingWeight 3 := by
  refine ⟨by norm_num, by norm_num [cubicIsolatingWeight], by norm_num [cubicWeight, cubicIsolatingWeight],
    by norm_num [cubicIsolatingWeight], ?_, Or.inr (Or.inl (by norm_num [cubicWeight, cubicIsolatingWeight]))⟩
  intro a
  cases a <;> norm_num [cubicIsolatingWeight, NewtonAxis.coordinate]

theorem normalized_with_remainder_cubic_coefficient (κ δ : K) (f : NewtonAxis → K[X])
    (G : MvPolynomial NewtonVariable K) (hG : ∀ d ∈ G.support, d .z = 0 ∧ 5 ≤ ∑ i, d i) :
    (normalizedLocalPolynomial κ δ f + G).coeff cubicVertex = κ := by
  have h := initial_normalizedLocalPolynomial_add_high_degree cubicIsolatingWeight_supporting κ δ f G hG
  have hface : compactInitialFace κ δ f cubicIsolatingWeight 3 = cubicFaceMonomial κ := by
    classical
    norm_num [compactInitialFace, cubicWeight, axis_sum, axisFace, SelectAxis,
      NewtonAxis.coordinate, cubicIsolatingWeight]
  rw [hface] at h
  have he : (cubicFaceMonomial κ).coeff cubicVertex = κ := by
    simp only [cubicFaceMonomial, MvPolynomial.X, C_mul_monomial, monomial_mul_monomial, mul_one, cubicVertex,
      coeff_monomial, ite_true]
  have hW : Finsupp.weight cubicIsolatingWeight cubicVertex = (3 : ℝ) := by
    norm_num [cubicVertex, Finsupp.weight_single, cubicIsolatingWeight]
  have hc := congrArg (fun P : MvPolynomial NewtonVariable K => P.coeff cubicVertex) h
  rw [coeff_weightedHomogeneousComponent, ite_eq_left hW, he] at hc
  exact hc

#print axioms newtonMinimum_supporting
#print axioms normalized_with_remainder_support_minimum
#print axioms normalized_with_remainder_axis_coefficient
#print axioms normalized_with_remainder_cubic_coefficient

end

end Mumford.Cubic

namespace Mumford.CubicPlaneConfiguration

open Mumford.Cubic Mumford.CubicDivisorTransition

noncomputable section

variable {K : Type*} [Field K] [CharZero K]
  (P : PlaneRows K) (lambdaValue : K)
  (h₀ : P.entries 0 2 ≠ 0) (h₁ : P.entries 1 2 ≠ 0)
  (hA : (coefficients P lambdaValue).a5Base ≠ 0)
  (hdet : sectionChartEvaluation P lambdaValue h₀ h₁ hA sectionFrameDeterminant ≠ 0)

/-- The six vertex coefficients of the actual two corrected equations are
nonzero. The six vertices give the true lowest weight for every strictly
positive weight on the five variables. -/
theorem actualFramedEquation_vertices_on_open
    (hOpen : NewtonFaceFamily.fieldPoint (framedConfigurationPoint P lambdaValue h₀ h₁ hA hdet) ∈
      configurationNewtonFaces.principalOpen) (j : Fin 2) :
    ∃ D : Fin 4 → BranchPolynomial K, D 3 = 0 ∧ (∀ i, (D i).IsHomogeneous 2) ∧
      let E := MvPolynomial.X .z ^ 2 + MvPolynomial.rename branchToNewton
        (branchCorrection D (actualFramedBranchEquation P lambdaValue h₀ h₁ hA hdet j))
      (∀ a, E.coeff (Finsupp.single a (axisVertexDegree a)) ≠ 0) ∧ E.coeff cubicVertex ≠ 0 ∧
      ∀ (w : NewtonVariable → ℝ), (∀ i, 0 < w i) →
        (∀ d ∈ E.support, newtonMinimum w ≤ Finsupp.weight w d) ∧
          ∃ d ∈ E.support, Finsupp.weight w d = newtonMinimum w := by
  let F := configurationNewtonAtPoint P lambdaValue h₀ h₁ hA hdet
  have hCertificate : F.certificate ≠ 0 :=
    (configurationNewtonFaces.fieldPoint_mem_principalOpen (framedConfigurationPoint P lambdaValue h₀ h₁ hA hdet)).mp hOpen
  have hTest : F.cubic j ≠ 0 ∧ QuarticFaceTests (F.constant j) (F.quartic j) :=
    F.quarticFaceTests_of_certificate_ne_zero hCertificate j
  obtain ⟨D, G, hT, hD, hG, hForm⟩ := actualFramedEquation_normalForm_on_open P lambdaValue h₀ h₁ hA hdet hOpen j
  refine ⟨D, hT, hD, ?_⟩
  dsimp only
  rw [hForm]
  refine ⟨fun a => ?_, ?_, fun w hw => ?_⟩
  · rw [normalized_with_remainder_axis_coefficient _ _ _ G hG a]
    exact axisVertexCoefficient_ne_zero hTest.2 a
  · rw [normalized_with_remainder_cubic_coefficient _ _ _ G hG]
    exact hTest.1
  · exact normalized_with_remainder_support_minimum hw _ _ _ hTest.1 hTest.2 G hG

#print axioms actualFramedEquation_vertices_on_open

end

end Mumford.CubicPlaneConfiguration
