import Mumford.CubicToricCechFarkas
import Mumford.CubicToricStratum
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.Localization.Away.Lemmas

/-! The initial equations on the six exceptional rays of the cubic
Newton modification. On the three facet rays the higher-weight axis is
linear on the slice (t=1).

On the dense torus of ray nine, the ratio z/t has weight one. Scaling by
its inverse normalizes z and t to the same value. The binomial then
solves for p, leaving the three coordinates q, r and t. The two monomial
initials are nowhere zero on their dense tori.

To use these equations for the compact model, restrict each pointed
Cartesian Newton comparison along its specified complex point. The two
fibres over the original and corrected centres then agree as schemes.
Transversality on lower torus orbits is needed to exclude components of
the strict divisor lying entirely in the lower strata. -/

namespace Mumford.Cubic.Toric

open MvPolynomial
open scoped Polynomial

noncomputable section

local notation "initial" => MvPolynomial.weightedHomogeneousComponent

set_option maxHeartbeats 1500000

private theorem ray_occurs (v : Fin 11) :
    ∃ a : Fin 29, ∃ i : Fin 5, (chart a).point i = v := by
  revert v
  decide

theorem newtonMinimum_realWeight (v : Fin 11) :
    newtonMinimum (realWeight v) = (rayMinimum v : ℝ) := by
  obtain ⟨a,i,hi⟩ := ray_occurs v
  rw [← hi, chart_minimum_eq, rayMinimum_eq_chart]

def exceptionalFacetRay : NewtonAxis → Fin 11
  | .p => 5
  | .q => 6
  | .r => 7

def exceptionalLowerAxes : NewtonAxis → NewtonAxis × NewtonAxis
  | .p => (.q, .r)
  | .q => (.p, .r)
  | .r => (.p, .q)

def exceptionalSliceCoordinates (a : NewtonAxis) (z u v w : ℂ) : NewtonVariable → ℂ :=
  (match a with
  | .p => ![z, w, u, v, 1]
  | .q => ![z, u, w, v, 1]
  | .r => ![z, u, v, w, 1]) ∘ variableIndex

private theorem sum_axes {A : Type*} [AddCommMonoid A] (f : NewtonAxis → A) :
    ∑ a, f a = f .p + f .q + f .r := by
  classical
  have h : (Finset.univ : Finset NewtonAxis) = {.p, .q, .r} := by
    ext a
    cases a <;> simp
  rw [h]
  simp [add_assoc]

def exceptionalInitialAtRay (κ δ : ℂ) (f : NewtonAxis → ℂ[X]) (v : Fin 11) :
    MvPolynomial NewtonVariable ℂ :=
  compactInitialFace κ δ f (realWeight v) (newtonMinimum (realWeight v))

/-- The three facet polynomials in their original weighted coordinates. -/
theorem facetRay_eq (a : NewtonAxis) :
    let b := (exceptionalLowerAxes a).1
    let c := (exceptionalLowerAxes a).2
    ∀ (κ δ : ℂ) (f : NewtonAxis → ℂ[X]),
      exceptionalInitialAtRay κ δ f (exceptionalFacetRay a) =
        X NewtonVariable.z ^ 2 + cubicFaceMonomial κ + C δ * X NewtonVariable.t ^ 4 +
          (axisQuartic b (f b) + axisQuartic c (f c)) := by
  intro b c κ δ f
  cases a <;>
    norm_num [exceptionalInitialAtRay, newtonMinimum_realWeight, exceptionalFacetRay, exceptionalLowerAxes, b, c,
      compactInitialFace, axisFace, SelectAxis, cubicWeight, realWeight, naturalWeight,
      variableIndex, NewtonAxis.coordinate, rayMinimum, ray, sum_axes, add_assoc]

/-- On a facet ray the low-weight coordinates and the covering coordinate
determine the high-weight coordinate by a linear equation at (t=1). -/
theorem facetRay_slice_eval (a : NewtonAxis) (κ δ : ℂ) (f : NewtonAxis → ℂ[X])
    (hf : ∀ b, (f b).natDegree ≤ 4) (hf₀ : ∀ b, (f b).coeff 0 = 0) (z u v w : ℂ) :
    eval (exceptionalSliceCoordinates a z u v w) (exceptionalInitialAtRay κ δ f (exceptionalFacetRay a)) =
      κ * u * v * w + (z ^ 2 + δ + (f (exceptionalLowerAxes a).1).eval u +
        (f (exceptionalLowerAxes a).2).eval v) := by
  rw [facetRay_eq a]
  have ht : (exceptionalSliceCoordinates a z u v w) .t ≠ 0 := by
    cases a <;> simp [exceptionalSliceCoordinates, variableIndex]
  simp only [map_add, map_pow, eval_X, eval_C, map_mul, cubicFaceMonomial]
  rw [axisQuartic_eval (exceptionalLowerAxes a).1 (hf _) (hf₀ _) _ ht,
    axisQuartic_eval (exceptionalLowerAxes a).2 (hf _) (hf₀ _) _ ht]
  cases a <;> simp [exceptionalSliceCoordinates, exceptionalLowerAxes, variableIndex,
    NewtonAxis.coordinate] <;> ring

/-- Each facet slice is the graph of a rational expression on the open
where its two remaining axis coordinates are nonzero. -/
theorem facetRay_slice_zero_iff (a : NewtonAxis) (κ δ : ℂ) (hκ : κ ≠ 0)
    (f : NewtonAxis → ℂ[X]) (hf : ∀ b, (f b).natDegree ≤ 4)
    (hf₀ : ∀ b, (f b).coeff 0 = 0) (z u v w : ℂ) (hu : u ≠ 0) (hv : v ≠ 0) :
    eval (exceptionalSliceCoordinates a z u v w) (exceptionalInitialAtRay κ δ f (exceptionalFacetRay a)) = 0 ↔
      w = -(z ^ 2 + δ + (f (exceptionalLowerAxes a).1).eval u +
        (f (exceptionalLowerAxes a).2).eval v) / (κ * u * v) := by
  rw [facetRay_slice_eval a κ δ f hf hf₀]
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero hκ hu) hv), mul_comm w]
  rw [eq_neg_iff_add_eq_zero]

/-- The other three exceptional rays have monomial, binomial and monomial
initial equations respectively. -/
theorem lowerExceptionalInitials (κ δ : ℂ) (f : NewtonAxis → ℂ[X]) :
    exceptionalInitialAtRay κ δ f 8 = cubicFaceMonomial κ ∧
      exceptionalInitialAtRay κ δ f 9 = X NewtonVariable.z ^ 2 + cubicFaceMonomial κ ∧
      exceptionalInitialAtRay κ δ f 10 = X NewtonVariable.z ^ 2 := by
  norm_num [exceptionalInitialAtRay, newtonMinimum_realWeight, compactInitialFace, axisFace, SelectAxis,
    cubicWeight, realWeight, naturalWeight, variableIndex, NewtonAxis.coordinate, rayMinimum,
    ray, sum_axes]

/-- Terms above the Newton boundary do not affect these faces of the
actual corrected equation. -/
theorem correctedInitial_eq_exceptionalInitialAtRay (κ δ : ℂ) (f : NewtonAxis → ℂ[X])
    (G : MvPolynomial NewtonVariable ℂ)
    (hG : ∀ d ∈ G.support, d .z = 0 ∧ 5 ≤ ∑ i, d i) (v : Fin 11) (hv : 5 ≤ v.val) :
    initial (realWeight v) (newtonMinimum (realWeight v)) (normalizedLocalPolynomial κ δ f + G) =
      exceptionalInitialAtRay κ δ f v := by
  have hPos (j : NewtonVariable) : 0 < realWeight v j := by
    change (0 : ℝ) < (naturalWeight v j : ℝ)
    exact_mod_cast (show 0 < naturalWeight v j from noncoordinate_ray_positive v hv (variableIndex j))
  exact initial_normalizedLocalPolynomial_add_high_degree (newtonMinimum_supporting hPos) κ δ f G hG

/-- The two monomial initials have no zero on their dense tori. -/
theorem monomialExceptional_nonvanishing (κ δ : ℂ) (hκ : κ ≠ 0) (f : NewtonAxis → ℂ[X])
    (x : NewtonVariable → ℂ) (hx : ∀ j, x j ≠ 0) :
    eval x (exceptionalInitialAtRay κ δ f 8) ≠ 0 ∧ eval x (exceptionalInitialAtRay κ δ f 10) ≠ 0 := by
  obtain ⟨h₈,_,h₁₀⟩ := lowerExceptionalInitials κ δ f
  rw [h₈,h₁₀]
  simp [cubicFaceMonomial, hx, hκ]

/-- The binomial face on ray nine is the graph of a rational expression
on its dense torus. -/
theorem binomialExceptional_zero_iff (κ δ : ℂ) (hκ : κ ≠ 0)
    (f : NewtonAxis → ℂ[X]) (x : NewtonVariable → ℂ) (hq : x .q ≠ 0) (hr : x .r ≠ 0) :
    eval x (exceptionalInitialAtRay κ δ f 9) = 0 ↔
      x .p = -(x .z ^ 2) / (κ * x .q * x .r) := by
  rw [(lowerExceptionalInitials κ δ f).2.1]
  simp only [cubicFaceMonomial, map_add, map_pow, eval_X, map_mul, eval_C]
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero hκ hq) hr), eq_neg_iff_add_eq_zero]
  ring_nf

/-- The restriction of the strict chart equation to a single boundary
coordinate is literally the corresponding ray face, up to a torus unit. -/
theorem strictEquation_singleBoundary (κ δ : ℂ) (f : NewtonAxis → ℂ[X])
    (hκ : κ ≠ 0) (ht : QuarticFaceTests δ f) (G : MvPolynomial NewtonVariable ℂ)
    (hG : ∀ d ∈ G.support, d .z = 0 ∧ 5 ≤ ∑ i, d i)
    (a : Fin 29) (i : Fin 5) (hi : 5 ≤ ((chart a).point i).val) (y : Fin 5 → ℂ)
    (hy : vanishingCoordinates y = {i}) :
    eval y (strictPolynomial a (normalizedLocalPolynomial κ δ f + G)) = 0 ↔
      eval (monomialMap a (fillZeros y)) (exceptionalInitialAtRay κ δ f ((chart a).point i)) = 0 := by
  let F := normalizedLocalPolynomial κ δ f + G
  let D := stratumSupport a (vanishingCoordinates y) F
  let y' := fillZeros y
  let x := monomialMap a y'
  let m := extractMonomial a y'
  have hm : m ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ (fillZeros_ne_zero y j))
  have hF (d) (hd : d ∈ F.support) (j) : minimumExponent a j ≤ chartPower a d j :=
    normalized_chart_exponent_le κ δ f hκ ht G hG a j d hd
  have hWeight : stratumWeight a (vanishingCoordinates y) = realWeight ((chart a).point i) := by
    rw [hy]
    funext j
    simp [stratumWeight]
  have hFace : exceptionalInitialAtRay κ δ f ((chart a).point i) =
      ∑ d ∈ D, monomial d (F.coeff d) := by
    rw [← correctedInitial_eq_exceptionalInitialAtRay κ δ f G hG _ hi, ← hWeight]
    exact stratum_initial_eq_sum a _ F hF
  have he : eval x (exceptionalInitialAtRay κ δ f ((chart a).point i)) =
      m * eval y (strictPolynomial a F) := by
    rw [hFace, map_sum, strictPolynomial, map_sum]
    have hsum := eval_strictStratum_filter a F y (fun _ => 1)
    simp only [one_mul] at hsum
    rw [hsum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    exact eval_monomialMap_term a y' d _ (hF d (Finset.mem_filter.mp hd).1)
  change eval y (strictPolynomial a F) = 0 ↔ eval x _ = 0
  rw [he, mul_eq_zero]
  exact ⟨Or.inr, fun hv => hv.resolve_left hm⟩

/-- On a torus slice a polynomial with invertible linear coefficient
defines an open in the coefficient scheme. The open condition means
that the solution for the eliminated variable is invertible. -/
def unitLinearTorusRingEquiv {R : Type*} [CommRing R] (u : Rˣ) (b : R) :
    let Q := R[X] ⧸ Ideal.span ({Polynomial.C (u : R) * Polynomial.X + Polynomial.C b} : Set R[X])
    Localization.Away ((Ideal.Quotient.mk _ Polynomial.X) : Q) ≃+*
      Localization.Away (-(↑u⁻¹ : R) * b) := by
  intro Q
  let c := -(↑u⁻¹ : R) * b
  let p : R[X] := Polynomial.X - Polynomial.C c
  have hp : p * Polynomial.C (u : R) = Polynomial.C (u : R) * Polynomial.X + Polynomial.C b := by
    have hc : c * (u : R) = -b := by
      calc
        c * (u : R) = -((↑u⁻¹ : R) * (u : R) * b) := by unfold c; ring
        _ = -b := by simp
    rw [sub_mul, mul_comm Polynomial.X, ← Polynomial.C_mul, hc, Polynomial.C_neg, sub_neg_eq_add]
  have hs : Ideal.span ({Polynomial.C (u : R) * Polynomial.X + Polynomial.C b} : Set R[X]) =
      Ideal.span ({p} : Set R[X]) := by
    rw [← hp]
    have hu : IsUnit (Polynomial.C (u : R)) := (Units.isUnit u).map Polynomial.C
    rw [Ideal.span_singleton_mul_right_unit hu]
  let E : Q ≃+* R := (Ideal.quotientEquivAlgOfEq R hs).toRingEquiv.trans
    (Polynomial.quotientSpanXSubCAlgEquiv c).toRingEquiv
  have hX : E (Ideal.Quotient.mk _ Polynomial.X) = c := by
    change (Polynomial.X : R[X]).eval c = c
    exact Polynomial.eval_X
  have hmap : (Submonoid.powers (Ideal.Quotient.mk _ Polynomial.X : Q)).map E.toMonoidHom =
      Submonoid.powers c := by
    rw [Submonoid.map_powers]
    exact congrArg Submonoid.powers hX
  exact IsLocalization.ringEquivOfRingEquiv _ _ E hmap

#print axioms facetRay_slice_zero_iff
#print axioms lowerExceptionalInitials
#print axioms correctedInitial_eq_exceptionalInitialAtRay
#print axioms monomialExceptional_nonvanishing
#print axioms binomialExceptional_zero_iff
#print axioms strictEquation_singleBoundary
#print axioms unitLinearTorusRingEquiv

end
end Mumford.Cubic.Toric
