import Mumford.GaussianInvariantField
import Mumford.CyclicPeriodCoveringMap
import OAI.AlgebraicGeometry.ComplexPoints.Analytic.ProjectiveCharts
import OAI.AlgebraicGeometry.ComplexPoints.Analytic.ProjectiveCoordinateChanges

/-! The Gaussian parameter on the ordered chart of Section 2.1. -/

namespace MumfordUpstream.GaussianBoundaryParameter

open Mumford.GaussianInvariantField
open Mumford.Cubic Mumford.CyclicPeriodField Set Topology
open OAI.AlgebraicGeometry.ComplexPoints.Analytic
open scoped BigOperators

noncomputable section

variable {k : Type*} [Field k]

/-- The first four incidence planes evaluated on the ordered cubic. -/
def firstIncidenceBlock (t : Fin 3 → k) (p : Fin 4 → k) : k :=
  ∏ j, incidenceValue t (p j)

/-- Changing the order of the roots turns the four incidence evaluations
into factors grouped by the three curve coordinates. The sign cancels. -/
theorem firstIncidenceBlock_eq_ordered (t : Fin 3 → k) (p : Fin 4 → k) :
    firstIncidenceBlock t p = ∏ i, ∏ j, (t i - p j) := by
  unfold firstIncidenceBlock
  simp only [incidenceValue_eq_prod]
  rw [Finset.prod_comm]
  calc
    _ = ∏ i : Fin 3, ∏ j : Fin 4, (-(t i - p j)) := by
      apply Finset.prod_congr rfl
      intro i _
      apply Finset.prod_congr rfl
      intro j _
      ring
    _ = ∏ i : Fin 3, ∏ j : Fin 4, (t i - p j) := by
      apply Finset.prod_congr rfl
      intro i _
      simp only [Fin.prod_univ_four]
      ring

def parameterDenominator (t : Fin 3 → k) (p : Fin 4 → k) (s : k) : k :=
  firstIncidenceBlock t p * s ^ 2 * (s - 1)

/-- The actual fixed-fibre parameter `X_W/(P₄ s²(s−1))` separates into
one factor from each of the five indicated curves. -/
theorem fixedParameter_eq_factorized (t : Fin 3 → k) (p : Fin 4 → k)
    (s : k) (r : Fin 4 → k) (x₀ : k) :
    descendedX r x₀ / parameterDenominator t p s =
      x₀ * (r 3 ^ 2 / (s ^ 2 * (s - 1))) *
        ∏ i : Fin 3, (r i.castSucc ^ 2 / ∏ j, (t i - p j)) := by
  rw [descendedX, rootProduct, parameterDenominator, firstIncidenceBlock_eq_ordered,
    Fin.prod_univ_castSucc, mul_pow, ← Finset.prod_pow, Finset.prod_div_distrib]
  rw [show (Fin.last 3 : Fin 4) = 3 by decide]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem parameterDenominator_ne_zero (t : Fin 3 → k) (p : Fin 4 → k) (s : k)
    (ht : ∀ i j, t i ≠ p j) (hs : s ≠ 0) (hs₁ : s ≠ 1) :
    parameterDenominator t p s ≠ 0 := by
  rw [parameterDenominator, firstIncidenceBlock_eq_ordered]
  exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ =>
    Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (ht i j)) (pow_ne_zero _ hs))
    (sub_ne_zero.mpr hs₁)

abbrev ParameterLine := Projectivization ℂ (Fin 2 → ℂ)

private theorem coordinatePair_ne_zero (u v : ℂ) (hv : v ≠ 0) : (![u, v] : Fin 2 → ℂ) ≠ 0 := by
  intro h
  exact hv (congrFun h 1)

/-- Projective zero and infinity for the homogeneous parameter `[X_W:P₄s²(s−1)]`. -/
def zeroParameter : ParameterLine :=
  Projectivization.mk ℂ ![0, 1] (coordinatePair_ne_zero 0 1 one_ne_zero)

def infinityParameter : ParameterLine :=
  Projectivization.mk ℂ ![1, 0] (fun h => one_ne_zero (congrFun h 0))

/-- On the ordered chart with all the specified coordinate functions
invertible the actual homogeneous parameter is neither zero nor infinity. -/
theorem gaussianParameter_ne_boundary (t : Fin 3 → ℂ) (p : Fin 4 → ℂ) (s : ℂ)
    (r : Fin 4 → ℂ) (x₀ : ℂ) (ht : ∀ i j, t i ≠ p j) (hs : s ≠ 0) (hs₁ : s ≠ 1)
    (hr : ∀ i, r i ≠ 0) (hx : x₀ ≠ 0) :
    let q : ParameterLine := Projectivization.mk ℂ ![descendedX r x₀, parameterDenominator t p s]
      (coordinatePair_ne_zero _ _ (parameterDenominator_ne_zero t p s ht hs hs₁))
    q ≠ zeroParameter ∧ q ≠ infinityParameter := by
  dsimp [zeroParameter, infinityParameter]
  constructor <;> intro he
  · obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp he
    have h := congrFun ha.symm 0
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Matrix.cons_val_zero, mul_zero] at h
    exact (mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => hr i)) hx) h
  · obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp he
    have h := congrFun ha.symm 1
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero] at h
    exact (parameterDenominator_ne_zero t p s ht hs hs₁) h

/-- The ordered branch-free chart in the three period curves and the two
auxiliary elliptic curves, with the zero and pole locus of `x₀` removed. -/
abbrev OrderedOpen (p : IncidenceIndex → ℂ) :=
  (Fin 3 → unbranchedCover .gaussian p) ×
    {v : ℂ × ℂ // v.1 ≠ 0 ∧ v.2 ^ 2 = v.1 ^ 3 + v.1} ×
    {v : ℂ × ℂ // v.1 ≠ 0 ∧ v.1 ≠ 1 ∧ v.2 ^ 4 = v.1 ^ 3 * (v.1 - 1) ^ 3}

variable {p : IncidenceIndex → ℂ}

private abbrev t (a : OrderedOpen p) (i : Fin 3) : ℂ := (a.1 i).1.1
private abbrev x₀ (a : OrderedOpen p) : ℂ := a.2.1.1.1
private abbrev s (a : OrderedOpen p) : ℂ := a.2.2.1.1
private def r (a : OrderedOpen p) : Fin 4 → ℂ :=
  Fin.lastCases a.2.2.1.2 fun i => (a.1 i).1.2

private theorem t_ne (a : OrderedOpen p) (i : Fin 3) (j : Fin 4) : t a i ≠ p (.inl j) :=
  fun h => (a.1 i).property.1 ⟨.inl j, h.symm⟩

private theorem r_ne (a : OrderedOpen p) (i : Fin 4) : r a i ≠ 0 := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [r, Fin.lastCases_last]
    intro hz
    have he := a.2.2.property.2.2
    rw [hz, zero_pow (by decide)] at he
    exact (mul_ne_zero (pow_ne_zero _ a.2.2.property.1)
      (pow_ne_zero _ (sub_ne_zero.mpr a.2.2.property.2.1))) he.symm
  · rw [r, Fin.lastCases_castSucc]
    intro hz
    have he := (a.1 j).property.2
    rw [hz, zero_pow CoverType.gaussian.coverDegree_ne_zero] at he
    exact unbranched_coverEvaluation_ne_zero .gaussian p _ (a.1 j).property.1 he.symm

/-- The quotient parameter itself on the product of the explicit finite
curve charts, without an auxiliary choice of representative. -/
def chartParameter (a : OrderedOpen p) : ParameterLine :=
  Projectivization.mk ℂ ![descendedX (r a) (x₀ a), parameterDenominator (t a) (p ∘ Sum.inl) (s a)]
    (coordinatePair_ne_zero _ _ (parameterDenominator_ne_zero _ _ _ (t_ne a)
      a.2.2.property.1 a.2.2.property.2.1))

theorem chartParameter_ne_boundary (a : OrderedOpen p) :
    chartParameter a ≠ zeroParameter ∧ chartParameter a ≠ infinityParameter :=
  gaussianParameter_ne_boundary _ _ _ _ _ (t_ne a) a.2.2.property.1 a.2.2.property.2.1
    (r_ne a) a.2.1.property.1

theorem continuous_chartParameter : Continuous (chartParameter (p := p)) := by
  have hT (i : Fin 3) : Continuous (fun a : OrderedOpen p => t a i) :=
    ((continuous_subtype_val.fst).comp ((continuous_apply i).comp continuous_fst))
  have hX : Continuous (x₀ (p := p)) := continuous_subtype_val.fst.comp continuous_snd.fst
  have hS : Continuous (s (p := p)) := continuous_subtype_val.fst.comp continuous_snd.snd
  have hR (i : Fin 4) : Continuous (fun a : OrderedOpen p => r a i) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [r, Fin.lastCases_last, Function.comp_def] using
        (continuous_subtype_val.snd.comp continuous_snd.snd : Continuous (fun a : OrderedOpen p => a.2.2.1.2))
    · simpa only [r, Fin.lastCases_castSucc, Function.comp_def] using
        (continuous_subtype_val.snd.comp ((continuous_apply j).comp continuous_fst) :
          Continuous (fun a : OrderedOpen p => (a.1 j).1.2))
  have hNum : Continuous (fun a : OrderedOpen p => descendedX (r a) (x₀ a)) := by
    unfold descendedX rootProduct
    exact ((continuous_finsetProd _ fun i _ => hR i).pow 2).mul hX
  have hDen : Continuous (fun a : OrderedOpen p => parameterDenominator (t a) (p ∘ Sum.inl) (s a)) := by
    simp only [parameterDenominator, firstIncidenceBlock_eq_ordered]
    refine ((continuous_finsetProd _ fun i _ => ?_).mul (hS.pow 2)).mul (hS.sub continuous_const)
    exact continuous_finsetProd _ (fun _ _ => (hT i).sub continuous_const)
  have hv : Continuous (fun a : OrderedOpen p =>
      (![descendedX (r a) (x₀ a), parameterDenominator (t a) (p ∘ Sum.inl) (s a)] : Fin 2 → ℂ)) := by
    apply continuous_pi
    intro i
    fin_cases i
    · simpa using hNum
    · simpa using hDen
  exact (ProjectiveCompactness.continuous_projectivization_mk' ℂ (Fin 2 → ℂ)).comp (hv.subtype_mk _)

/-- The graph is closed within the genuine ordered open. Passing to limits
inside this chart introduces no fibre at zero or infinity. -/
theorem closure_orderedGraph_avoids_boundary {Z : Set (OrderedOpen p × ParameterLine)}
    (hZ : ∀ a ∈ Z, a.2 = chartParameter a.1) {a : OrderedOpen p × ParameterLine}
    (ha : a ∈ closure Z) : a.2 ≠ zeroParameter ∧ a.2 ≠ infinityParameter := by
  let : T2Space ParameterLine :=
    ProjectiveCoordinateChanges.finiteDimensionalProjectivization_t2Space (Fin 2 → ℂ)
  have hc : IsClosed {a : OrderedOpen p × ParameterLine | a.2 = chartParameter a.1} :=
    isClosed_eq continuous_snd (continuous_chartParameter.comp continuous_fst)
  have hs : Z ⊆ {a : OrderedOpen p × ParameterLine | a.2 = chartParameter a.1} :=
    fun a ha => hZ a ha
  have h : a.2 = chartParameter a.1 := closure_minimal hs hc ha
  rw [h]
  exact chartParameter_ne_boundary a.1

#print axioms fixedParameter_eq_factorized
#print axioms gaussianParameter_ne_boundary
#print axioms closure_orderedGraph_avoids_boundary

end

end MumfordUpstream.GaussianBoundaryParameter
