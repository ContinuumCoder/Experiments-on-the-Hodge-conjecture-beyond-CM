import Mumford.GaussianCubicComparison
import Mumford.GaussianCubicInfinityChart
import MumfordUpstream.GaussianRootBaseChange
import MumfordUpstream.CubicCoveringNormalization

/-! The original Gaussian quotient meets the compact cubic in its
single base chart \(a\ne0\), including points with \(e=0\). -/

namespace MumfordUpstream.GaussianCompactCubicChart

open CategoryTheory Polynomial
open Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.CubicDivisorTransition
open Mumford.GaussianCubicInfinityChart
open MumfordUpstream.GaussianWeierstrassPointQuotient MumfordUpstream.GaussianWeierstrassScheme
open MumfordUpstream.CubicProjectiveTopology MumfordUpstream.CubicAmbientTopology
open MumfordUpstream.CubicRelativePurity
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open scoped BigOperators

noncomputable section

set_option maxHeartbeats 550000

variable {p : IncidenceIndex → ℂ} (w : BranchFreeWeierstrass p)

private abbrev rows := branchPlaneRows p
private abbrev y := w.val.y
private abbrev s := w.val.s
private abbrev v : Fin 4 → ℂ := fun i => w.val.cubic.eval (p (.inl i))
private abbrev r : Fin 4 → ℂ := fun i => w.val.cubic.eval (p (.inr i))
private abbrev P := ∏ i, v w i
private abbrev Q := ∏ i, r w i
private abbrev D := P w * s w ^ 2 * (s w - 1)
private abbrev a := v w 0 / (s w - 1)

def originalParameterValue : ℂ := w.val.x / D w

private theorem firstBlock_ne_zero : P w ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun j _ => w.property.2.2.1 (.inl j))

private theorem denominator_ne_zero : D w ≠ 0 :=
  mul_ne_zero (mul_ne_zero (firstBlock_ne_zero w) (pow_ne_zero _ w.property.2.2.2.1))
    (sub_ne_zero.mpr w.property.2.2.2.2.1)

private theorem a_ne_zero : a w ≠ 0 :=
  div_ne_zero (w.property.2.2.1 (.inl 0)) (sub_ne_zero.mpr w.property.2.2.2.2.1)

theorem originalParameterValue_ne_zero : originalParameterValue w ≠ 0 :=
  div_ne_zero w.property.2.2.2.2.2 (denominator_ne_zero w)

private theorem row_original (hp : Function.Injective p) (i : Fin 4) :
    evalRow (rows (p := p)) i (v w) = r w i := by
  have hd : w.val.cubic.degree ≤ 3 :=
    degree_le_of_natDegree_le (by rw [w.property.2.1])
  have hI : w.val.cubic = Lagrange.interpolate Finset.univ (p ∘ Sum.inl) (v w) := by
    apply Lagrange.eq_interpolate (hp.comp Sum.inl_injective).injOn
    simpa using hd.trans_lt (by norm_num : (3 : WithBot ℕ) < 4)
  have he := congrArg (fun u : ℂ[X] => u.eval (p (.inr i))) hI
  rw [branchPlaneRows_interpolation] at he
  exact he.symm

def cubicBaseCoordinate : ℂ := recoverInfinityBase (rows (p := p)) (v w) (s w)
def cubicLinearCoordinate : ℂ := v w 1 / a w
def cubicFibreCoordinate : ℂ := recoverInfinityFibre (rows (p := p)) (v w) (s w)

/-- In the infinity base chart the covering coordinate is divided by
the square root, by the two branch units, and by the square of \(a\). -/
def cubicCoveringCoordinate (u : ℂ) : ℂ :=
  y w / (D w * u * (s w * (s w - 1)) * a w ^ 2)

private theorem coveringCoordinate_sq (u : ℂ) (hu : u ^ 2 = originalParameterValue w) :
    cubicCoveringCoordinate w u ^ 2 =
      (originalParameterValue w ^ 2 * P w * s w + Q w * (s w - 1)) /
        ((s w * (s w - 1)) * a w ^ 4) := by
  let c := originalParameterValue w
  let d := D w
  let z := s w
  let B := c ^ 2 * P w * z + Q w * (z - 1)
  have hd : d ≠ 0 := denominator_ne_zero w
  have ha : a w ≠ 0 := a_ne_zero w
  have hz : z ≠ 0 := w.property.2.2.2.1
  have hz₁ : z - 1 ≠ 0 := sub_ne_zero.mpr w.property.2.2.2.2.1
  have hu₀ : u ≠ 0 := by
    intro h
    exact originalParameterValue_ne_zero w (hu.symm.trans (by rw [h]; simp))
  have hx : w.val.x = c * d := (div_mul_cancel₀ _ hd).symm
  have hY : y w ^ 2 = gaussianFixedRadicand (P w) (Q w) z c := by
    have h := w.val.equation
    rw [Fintype.prod_sum_type, hx] at h
    calc
      _ = (c * d) ^ 3 + ((P w * Q w) * (z ^ 3 * (z - 1) ^ 3)) * (c * d) := h
      _ = _ := by
        unfold gaussianFixedRadicand
        change (c * d) ^ 3 + ((P w * Q w) * (z ^ 3 * (z - 1) ^ 3)) * (c * d) = _
        dsimp only [d]
        ring
  rw [gaussianFixedRadicand_factor] at hY
  change (y w / (d * u * (z * (z - 1)) * a w ^ 2)) ^ 2 = B / (z * (z - 1) * a w ^ 4)
  rw [div_pow, hY]
  apply (div_eq_div_iff
    (pow_ne_zero _ (mul_ne_zero (mul_ne_zero (mul_ne_zero hd hu₀) (mul_ne_zero hz hz₁)) (pow_ne_zero _ ha)))
    (mul_ne_zero (mul_ne_zero hz hz₁) (pow_ne_zero _ ha))).mpr
  change (d ^ 2 * (c * z * (z - 1) * B)) * (z * (z - 1) * a w ^ 4) =
    B * (d * u * (z * (z - 1)) * a w ^ 2) ^ 2
  change u ^ 2 = c at hu
  rw [← hu]
  ring

private theorem normalizeIncidenceProduct (l : Fin 4 → ℂ) (a : ℂ) :
    (∏ i, l i / a) = (∏ i, l i) / a ^ 4 := by
  rw [Finset.prod_div_distrib]
  congr 1
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem normalizedSquaring (t c P Q a z : ℂ)
    (ht : t * (t - 1) ≠ 0) (ha : a ≠ 0)
    (hz : z ^ 2 = (c ^ 2 * P * t + Q * (t - 1)) / ((t * (t - 1)) * a ^ 4)) :
    t * (t - 1) * z ^ 2 - (c ^ 2 * (P / a ^ 4) * t + (Q / a ^ 4) * (t - 1)) = 0 := by
  rw [hz, sub_eq_zero, ← mul_div_assoc]
  have h : t * (t - 1) * (c ^ 2 * P * t + Q * (t - 1)) / ((t * (t - 1)) * a ^ 4) =
      (c ^ 2 * P * t + Q * (t - 1)) / a ^ 4 :=
    mul_div_mul_left _ _ ht
  rw [h]
  ring

/-- The native branch-free quotient coordinate has the compact cubic
equation at the square of its original parameter. -/
theorem cubicInfinityEquation_zero (hp : Function.Injective p)
    (h₀ : (rows (p := p)).entries 0 2 ≠ 0) (h₁ : (rows (p := p)).entries 1 2 ≠ 0)
    (hdet : determinantRatio (rows (p := p)) ≠ 0)
    (u : ℂ) (hu : u ^ 2 = originalParameterValue w) :
    infinityEquation (coefficients (rows (p := p)) (originalParameterValue w ^ 2))
      (cubicBaseCoordinate w) 1 (cubicLinearCoordinate w) (cubicFibreCoordinate w) (s w)
        (cubicCoveringCoordinate w u) = 0 := by
  let k := cubicBaseCoordinate w
  let b := cubicLinearCoordinate w
  let f := cubicFibreCoordinate w
  let z := cubicCoveringCoordinate w u
  let t := s w
  let c := originalParameterValue w
  have ht : t * (t - 1) ≠ 0 :=
    mul_ne_zero w.property.2.2.2.1 (sub_ne_zero.mpr w.property.2.2.2.2.1)
  have H := infinityEquation_incidence (rows (p := p)) h₀ h₁ k b f t (c ^ 2) z
  dsimp only at H
  have hV : infinityIncidence (rows (p := p)) k b f t = fun i => v w i / a w :=
    infinityIncidence_recover _ (v w) t (w.property.2.2.1 (.inl 0))
      w.property.2.2.2.1 w.property.2.2.2.2.1 hdet
  have hQ (i : Fin 4) : evalRow (rows (p := p)) i (fun j => v w j / a w) = r w i / a w := by
    rw [← row_original w hp]
    simp only [evalRow, div_eq_mul_inv, mul_assoc, Finset.sum_mul]
  have hP' := normalizeIncidenceProduct (v w) (a w)
  have hQ' := normalizeIncidenceProduct (r w) (a w)
  rw [hV, Finset.prod_congr rfl (fun i _ => hQ i), hP', hQ'] at H
  have h0 : t * (t - 1) * z ^ 2 -
      (c ^ 2 * (P w / a w ^ 4) * t + (Q w / a w ^ 4) * (t - 1)) = 0 := by
    exact normalizedSquaring t c (P w) (Q w) (a w) z ht (a_ne_zero w)
      (coveringCoordinate_sq w u hu)
  have hZ : t * (t - 1) *
      infinityEquation (coefficients (rows (p := p)) (c ^ 2)) k 1 b f t z = 0 := H.trans h0
  exact (mul_eq_zero.mp hZ).resolve_left ht

private def fibreVector (u : ℂ) : FibreNonzero :=
  ⟨![1, cubicLinearCoordinate w, cubicFibreCoordinate w, s w, cubicCoveringCoordinate w u],
    fun h => one_ne_zero (congrFun h 0)⟩

/-- The image is an actual point of the compact cubic on the regular
infinity-base chart, including when its finite base coordinate is absent. -/
def compactCubicPoint (hp : Function.Injective p)
    (h₀ : (rows (p := p)).entries 0 2 ≠ 0) (h₁ : (rows (p := p)).entries 1 2 ≠ 0)
    (hdet : determinantRatio (rows (p := p)) ≠ 0)
    (u : ℂ) (hu : u ^ 2 = originalParameterValue w) :
    cubicAnalyticLocus (coefficients (rows (p := p)) (originalParameterValue w ^ 2)) := by
  refine ⟨chartInclusion true (cubicBaseCoordinate w, Projectivization.mk' ℂ (fibreVector w u)), ?_⟩
  apply (cubicAnalyticLocus_chartInclusion_iff _ true _ (fibreVector w u)).mpr
  exact cubicInfinityEquation_zero w hp h₀ h₁ hdet u hu

/-- The parameter calculated in point coordinates is evaluation of the
actual regular parameter on the affine scheme. -/
theorem character_originalParameterValue (p : IncidenceIndex → ℂ)
    (χ : affineComplexPoints (WeierstrassOpenRing p)) :
    originalParameterValue (characterPoint p χ) = χ (weierstrassParameterUnit p) := by
  let w := characterPoint p χ
  have h := congrArg χ (weierstrassParameterUnit_mul_denominator p)
  have hD : χ (openBase p (firstIncidenceProduct p * MvPolynomial.X 3 ^ 2 *
        (MvPolynomial.X 3 - 1))) = D w := by
    simp only [map_mul, map_pow, map_sub, map_one, firstIncidenceProduct, map_prod,
      characterPoint_incidence, ← characterPoint_s]
    rfl
  have h' : χ (weierstrassParameterUnit p) * D w = w.val.x := by
    change χ (↑(weierstrassParameterUnit p) * _) = χ (openBase p (MvPolynomial.X 4)) at h
    rw [map_mul, hD] at h
    exact h
  exact (div_eq_iff (denominator_ne_zero w)).mpr h'.symm

abbrev rootChar (p : IncidenceIndex → ℂ) := affineComplexPoints (GaussianSqrtRing p)

def originalChar (p : IncidenceIndex → ℂ) (χ : rootChar p) :
    affineComplexPoints (WeierstrassOpenRing p) :=
  χ.comp ((Algebra.algHom (WeierstrassOpenRing p) (WeierstrassOpenRing p)
    (GaussianSqrtRing p)).restrictScalars ℂ)

abbrev chosenRoot (p : IncidenceIndex → ℂ) (χ : rootChar p) :=
  χ (AdjoinRoot.root (gaussianSqrtPolynomial p))

theorem chosenRoot_sq (p : IncidenceIndex → ℂ) (χ : rootChar p) :
    chosenRoot p χ ^ 2 = originalParameterValue (characterPoint p (originalChar p χ)) := by
  have h := congrArg χ (gaussianSqrt_root_sq p)
  rw [map_pow] at h
  exact h.trans (character_originalParameterValue p (originalChar p χ)).symm

/-- Points on the actual Cartesian square-root cover yield points of the
compact cubic at the square of the original parameter. -/
def nativeSqrtCompactCubicPoint (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (h₀ : (rows (p := p)).entries 0 2 ≠ 0) (h₁ : (rows (p := p)).entries 1 2 ≠ 0)
    (hdet : determinantRatio (rows (p := p)) ≠ 0) (χ : rootChar p) :
    cubicAnalyticLocus (coefficients (rows (p := p))
      (originalParameterValue (characterPoint p (originalChar p χ)) ^ 2)) :=
  compactCubicPoint (characterPoint p (originalChar p χ)) hp h₀ h₁ hdet (chosenRoot p χ) (chosenRoot_sq p χ)

private abbrev witness := witnessPoint ℂ

/-- The compact point comparison specializes to the original ordered
branch witness without any extra conditions on its coefficients. -/
def nativeWitnessSqrtCompactCubicPoint (χ : rootChar witness) :
    cubicAnalyticLocus (coefficients (branchPlaneRows witness)
      (originalParameterValue (characterPoint witness (originalChar witness χ)) ^ 2)) := by
  obtain ⟨h₀, h₁, hdet⟩ := witness_coefficients (K := ℂ)
  exact nativeSqrtCompactCubicPoint witness witnessPoint_injective h₀ h₁ hdet χ

#print axioms cubicInfinityEquation_zero
#print axioms compactCubicPoint
#print axioms nativeSqrtCompactCubicPoint
#print axioms nativeWitnessSqrtCompactCubicPoint

end

end MumfordUpstream.GaussianCompactCubicChart
