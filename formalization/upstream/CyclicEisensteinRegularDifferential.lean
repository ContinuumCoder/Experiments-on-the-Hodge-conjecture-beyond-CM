import Mumford.CyclicEisensteinEquationPresentation
import MumfordUpstream.CyclicReciprocalRegularDifferential
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.Module

/-! The first Eisenstein eigenform is regular on the full finite chart. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open Polynomial Algebra Mumford.Cubic Mumford.CyclicPeriodField
open Mumford.CyclicEisensteinAffineNormalization
open scoped KaehlerDifferential

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable (p : IncidenceIndex → ℂ)

private abbrev R := ℂ[X]
private abbrev A := EisensteinAffineRing p
private abbrev P := firstBranchPolynomial (K := ℂ)
private abbrev Q := lastBranchPolynomial (K := ℂ)
private abbrev T := algebraMap R (A p)
private abbrev D := KaehlerDifferential.D ℂ (A p)
private abbrev δt := D p (chartT p)

private def weightedDerivative : R :=
  2 * (P p).derivative * Q p + P p * (Q p).derivative

private theorem weightedDerivative_eval_ne_zero (hp : Function.Injective p) (t : ℂ)
    (h : (coverBranchPolynomial .eisenstein p).eval t = 0) :
    (weightedDerivative p).eval t ≠ 0 := by
  have hPQ : (P p).eval t = 0 ∨ (Q p).eval t = 0 := by
    simp only [coverBranchPolynomial, CoverType.firstExponent, eval_mul, eval_pow, mul_eq_zero] at h
    exact h.imp_left (fun hP => eq_zero_of_pow_eq_zero hP)
  have hd := productDerivative_eval_ne_zero p hp t
    (by rw [eval_mul]; exact mul_eq_zero.mpr hPQ)
  simp only [weightedDerivative, derivative_mul, eval_add, eval_mul] at hd ⊢
  rcases hPQ with hP | hQ
  · rw [hP, zero_mul, add_zero] at hd ⊢
    rw [mul_assoc]
    exact mul_ne_zero (by norm_num) hd
  · rw [hQ, mul_zero, zero_add] at hd ⊢
    exact hd

set_option backward.isDefEq.respectTransparency true in
private theorem weightedDerivative_coprime (hp : Function.Injective p) :
    IsCoprime (coverBranchPolynomial .eisenstein p) (weightedDerivative p) := by
  let : EuclideanDomain R := Polynomial.instEuclideanDomain
  let : IsPrincipalIdealRing R := EuclideanDomain.instIsPrincipalIdealRing
  apply IsRelPrime.isCoprime
  intro f hf hg
  by_contra hunit
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root f (fun hdeg =>
    hunit (Polynomial.isUnit_iff_degree_eq_zero.mpr hdeg))
  have hEval (g : R) (h : f ∣ g) : g.eval t = 0 := by
    obtain ⟨q, rfl⟩ := h
    rw [eval_mul, ht.eq_zero, zero_mul]
  exact weightedDerivative_eval_ne_zero p hp t (hEval _ hf) (hEval _ hg)

private theorem chartY_pow_six : chartY p ^ 6 = T p (coverBranchPolynomial .eisenstein p) := by
  rw [show (6 : ℕ) = 3 * 2 from rfl, pow_mul, chartY_cubed, mul_pow, chartW_sq]
  simp only [coverBranchPolynomial, CoverType.firstExponent, map_pow, map_mul]

private theorem D_basePolynomial (f : R) : D p (T p f) = (T p f.derivative) • δt p := by
  have h : KaehlerDifferential.D ℂ R f = f.derivative • KaehlerDifferential.D ℂ R X := by
    apply (KaehlerDifferential.polynomialEquiv ℂ).injective
    simp [KaehlerDifferential.polynomialEquiv_D, derivative_X]
  change KaehlerDifferential.D ℂ (A p) (algebraMap R (A p) f) =
    (algebraMap R (A p) f.derivative) •
      KaehlerDifferential.D ℂ (A p) (algebraMap R (A p) X)
  have hA := congrArg (KaehlerDifferential.map ℂ ℂ R (A p)) h
  simpa only [KaehlerDifferential.map_D, map_smul, IsScalarTower.algebraMap_smul] using hA

private theorem clearedDifferential :
    ((6 : A p) * chartW p * (chartY p)^2) • D p (chartY p) =
      T p (weightedDerivative p) • δt p := by
  have hw := congrArg (D p) (chartW_sq p)
  rw [Derivation.leibniz_pow, D_basePolynomial] at hw
  have hw' : ((2 : A p) * chartW p) • D p (chartW p) = T p (Q p).derivative • δt p := by
    simpa only [Nat.reduceSub, pow_one, ← Nat.cast_smul_eq_nsmul (A p), smul_smul,
      Nat.cast_ofNat] using hw
  have hy := congrArg (D p) (chartY_cubed p)
  rw [Derivation.leibniz_pow, Derivation.leibniz, D_basePolynomial] at hy
  have hy' : ((3 : A p) * (chartY p)^2) • D p (chartY p) =
      (T p (P p)) • D p (chartW p) + (chartW p) • (T p (P p).derivative • δt p) := by
    simpa only [Nat.reduceSub, ← Nat.cast_smul_eq_nsmul (A p), smul_smul, Nat.cast_ofNat] using hy
  calc
    _ = ((2 : A p) * chartW p) • (((3 : A p) * (chartY p)^2) • D p (chartY p)) := by module
    _ = (T p (P p)) • (((2 : A p) * chartW p) • D p (chartW p)) +
        ((2 : A p) * (chartW p)^2 * T p (P p).derivative) • δt p := by
      rw [hy']
      module
    _ = _ := by
      rw [hw', chartW_sq]
      simp only [weightedDerivative, map_mul, map_add, map_ofNat]
      module

/-- The full affine normalization supports a regular differential whose
product with the covering coordinate is (dt). -/
theorem exists_eisensteinFiniteFirstEigenform (hp : Function.Injective p) :
    ∃ ω : Ω[A p⁄ℂ], chartY p • ω = δt p := by
  obtain ⟨a, c, h⟩ := weightedDerivative_coprime p hp
  let ω := (T p a * (chartY p)^5) • δt p +
    (T p c * ((6 : A p) * chartW p * chartY p)) • D p (chartY p)
  refine ⟨ω, ?_⟩
  have ha : chartY p * (T p a * (chartY p)^5) =
      T p a * T p (coverBranchPolynomial .eisenstein p) := by
    rw [← chartY_pow_six p]
    ring
  have hc : chartY p * (T p c * ((6 : A p) * chartW p * chartY p)) =
      T p c * ((6 : A p) * chartW p * (chartY p)^2) := by ring
  change chartY p • ω = δt p
  dsimp only [ω]
  rw [smul_add, smul_smul, smul_smul, ha, hc, ← smul_smul (T p c), clearedDifferential,
    smul_smul, ← add_smul, ← map_mul (T p), ← map_mul (T p), ← map_add (T p), h, map_one, one_smul]

def eisensteinFiniteFirstEigenform (hp : Function.Injective p) : Ω[A p⁄ℂ] :=
  Classical.choose (exists_eisensteinFiniteFirstEigenform p hp)

theorem eisensteinFiniteFirstEigenform_mul_root (hp : Function.Injective p) :
    chartY p • eisensteinFiniteFirstEigenform p hp = δt p :=
  Classical.choose_spec (exists_eisensteinFiniteFirstEigenform p hp)

theorem eisensteinFiniteFirstEigenform_toField (hp : Function.Injective p)
    [Fact (Irreducible (coverPolynomial .eisenstein p))] :
    kaehlerChartPullback ((eisensteinAffineToField p).restrictScalars ℂ)
      (eisensteinFiniteFirstEigenform p hp) = firstDifferential .eisenstein p := by
  let ϕ := (eisensteinAffineToField p).restrictScalars ℂ
  let y := coveringCoordinate .eisenstein p
  have hy : y ≠ 0 := coveringCoordinate_ne_zero .eisenstein p
  have hr : ϕ (chartY p) = y := eisensteinAffineToField_y p
  have ht : KaehlerDifferential.D ℂ (CurveField .eisenstein p) (ϕ (chartT p)) = dt .eisenstein p := by
    change KaehlerDifferential.D ℂ (CurveField .eisenstein p)
      (eisensteinAffineToField p (algebraMap R (A p) X)) = _
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply R (RatFunc ℂ) (CurveField .eisenstein p)]
    rfl
  apply hy.isUnit.smul_left_cancel.mp
  have h := congrArg (kaehlerChartPullback ϕ) (eisensteinFiniteFirstEigenform_mul_root p hp)
  change kaehlerChartPullback ϕ (chartY p • eisensteinFiniteFirstEigenform p hp) =
    kaehlerChartPullback ϕ (D p (chartT p)) at h
  rw [kaehlerChartPullback_smul, kaehlerChartPullback_D, hr, ht] at h
  change y • kaehlerChartPullback ϕ _ = _
  rw [h, firstDifferential, smul_smul, mul_inv_cancel₀ hy, one_smul]

/-- The opposite eigendifferential has a regular representative across
both finite ramification types. -/
theorem exists_eisensteinFiniteOppositeBaseForm (hp : Function.Injective p) :
    ∃ ω : Ω[A p⁄ℂ], (chartY p)^5 • ω = T p (P p) • δt p := by
  obtain ⟨a, c, h⟩ := weightedDerivative_coprime p hp
  let y := chartY p
  let w := chartW p
  let ω := (T p a * T p (P p) * y) • δt p +
    (T p c * (6 : A p)) • D p y
  have ha : (w * y^2) * (T p a * T p (P p) * y) =
      T p a * T p (coverBranchPolynomial .eisenstein p) := by
    have hy : y^3 = T p (P p) * w := chartY_cubed p
    rw [← chartY_pow_six p]
    change (w * y^2) * (T p a * T p (P p) * y) = T p a * y^6
    calc
      _ = T p a * ((T p (P p) * w) * y^3) := by ring
      _ = _ := by rw [← hy]; ring
  have hc : (w * y^2) * (T p c * (6 : A p)) =
      T p c * ((6 : A p) * w * y^2) := by ring
  have hclear : (w * y^2) • ω = δt p := by
    dsimp only [ω]
    rw [smul_add, smul_smul, smul_smul, ha, hc, ← smul_smul (T p c), clearedDifferential,
      smul_smul, ← add_smul, ← map_mul (T p), ← map_mul (T p), ← map_add (T p), h, map_one, one_smul]
  have hrel : y^5 = T p (P p) * (w * y^2) := by
    rw [show y^5 = y^3 * y^2 by ring]
    change chartY p ^ 3 * y^2 = _
    rw [chartY_cubed, mul_assoc]
  exact ⟨ω, by change y^5 • ω = _; rw [hrel, ← smul_smul, hclear]⟩

def eisensteinFiniteOppositeBaseForm (hp : Function.Injective p) : Ω[A p⁄ℂ] :=
  Classical.choose (exists_eisensteinFiniteOppositeBaseForm p hp)

theorem eisensteinFiniteOppositeBaseForm_mul_rootPower (hp : Function.Injective p) :
    (chartY p)^5 • eisensteinFiniteOppositeBaseForm p hp = T p (P p) • δt p :=
  Classical.choose_spec (exists_eisensteinFiniteOppositeBaseForm p hp)

/-- The five opposite Eisenstein forms on the actual finite chart. -/
def eisensteinFiniteOppositeForm (hp : Function.Injective p) (j : Fin 5) : Ω[A p⁄ℂ] :=
  chartT p ^ (j : ℕ) • eisensteinFiniteOppositeBaseForm p hp

theorem eisensteinFiniteOppositeForm_mul_rootPower (hp : Function.Injective p) (j : Fin 5) :
    (chartY p)^5 • eisensteinFiniteOppositeForm p hp j = T p (oppositeNumerator .eisenstein p j) • δt p := by
  rw [eisensteinFiniteOppositeForm, smul_smul, mul_comm, ← smul_smul,
    eisensteinFiniteOppositeBaseForm_mul_rootPower, smul_smul]
  simp [oppositeNumerator, CoverType.firstExponent, chartT]

set_option backward.isDefEq.respectTransparency true in
/-- The regular finite representatives are the paper's actual opposite
meromorphic eigendifferentials. -/
theorem eisensteinFiniteOppositeForm_toField (hp : Function.Injective p) (j : Fin 5)
    [Fact (Irreducible (coverPolynomial .eisenstein p))] :
    kaehlerChartPullback ((eisensteinAffineToField p).restrictScalars ℂ)
      (eisensteinFiniteOppositeForm p hp j) = oppositeDifferential .eisenstein p j := by
  let ϕ : A p →ₐ[ℂ] CurveField .eisenstein p := (eisensteinAffineToField p).restrictScalars ℂ
  let y := coveringCoordinate .eisenstein p
  have hy : y ≠ 0 := coveringCoordinate_ne_zero .eisenstein p
  have hr : ϕ (chartY p) = y := eisensteinAffineToField_y p
  have hBase (q : R) : ϕ (T p q) = algebraMap R (CurveField .eisenstein p) q := by
    exact AlgHom.commutes (eisensteinAffineToField p) q
  have ht : KaehlerDifferential.D ℂ (CurveField .eisenstein p) (ϕ (chartT p)) = dt .eisenstein p := by
    change KaehlerDifferential.D ℂ (CurveField .eisenstein p) (ϕ (T p X)) = _
    rw [hBase, IsScalarTower.algebraMap_apply R (RatFunc ℂ) (CurveField .eisenstein p)]
    rfl
  apply (pow_ne_zero 5 hy).isUnit.smul_left_cancel.mp
  have hRootPower : ϕ ((chartY p) ^ 5) = y ^ 5 :=
    (map_pow ϕ (chartY p) 5).trans (congrArg (fun z : CurveField .eisenstein p => z ^ 5) hr)
  have h := congrArg (kaehlerChartPullback ϕ) (eisensteinFiniteOppositeForm_mul_rootPower p hp j)
  rw [kaehlerChartPullback_smul, kaehlerChartPullback_smul, hRootPower, hBase,
    kaehlerChartPullback_D, ht] at h
  change y^5 • kaehlerChartPullback ϕ _ = _
  rw [h, oppositeDifferential, smul_smul]
  change _ • dt .eisenstein p = (y^5 *
    (algebraMap R (CurveField .eisenstein p) (oppositeNumerator .eisenstein p j) / y^5)) • dt .eisenstein p
  congr 1
  field_simp

#print axioms eisensteinFiniteOppositeForm_toField
#print axioms eisensteinFiniteFirstEigenform_mul_root
#print axioms eisensteinFiniteFirstEigenform_toField

end

end MumfordUpstream.CyclicPeriodCompactCurve
