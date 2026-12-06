import Mumford.PolynomialPencilSimpleRoots
import MumfordUpstream.GaussianQuarticPlaneFibre

/-! A general plane through the fixed branch line meets its residual
cubic transversely at a point of the line. -/

namespace MumfordUpstream.GaussianWeierstrassScheme

open Mumford Mumford.Cubic Mumford.DoubleSolid
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private abbrev l (p : IncidenceIndex → ℂ) := p (.inl 0)
private abbrev r (p : IncidenceIndex → ℂ) := p (.inr 0)
private abbrev lastThree : Finset (Fin 4) := Finset.univ.erase 0

private def lineFactor (p : IncidenceIndex → ℂ) (j : IncidenceIndex) : ℂ[X] :=
  Polynomial.C ((p j-l p)*(p j-r p)) * (Polynomial.C (p j) - Polynomial.X)

private def lineBlock (p : IncidenceIndex → ℂ) (side : Fin 4 → IncidenceIndex) : ℂ[X] :=
  ∏ i ∈ lastThree, lineFactor p (side i)

private theorem lineFactor_scale_ne_zero (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (j : IncidenceIndex) (hl : j ≠ .inl 0) (hr : j ≠ .inr 0) :
    (p j-l p)*(p j-r p) ≠ 0 :=
  mul_ne_zero (sub_ne_zero.mpr (hp.ne hl)) (sub_ne_zero.mpr (hp.ne hr))

private theorem lineBlock_eval_ne_zero (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (side : Fin 4 → IncidenceIndex)
    (hSide : ∀ i ∈ lastThree, side i ≠ .inl 0 ∧ side i ≠ .inr 0)
    (y : ℂ) (hy : ∀ i ∈ lastThree, p (side i) ≠ y) :
    (lineBlock p side).eval y ≠ 0 := by
  simp only [lineBlock, Polynomial.eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  simp only [lineFactor, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
  exact mul_ne_zero (lineFactor_scale_ne_zero p hp _ (hSide i hi).1 (hSide i hi).2)
    (sub_ne_zero.mpr (hy i hi))

private theorem firstLineBlock_hasSimpleRoot (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :
    ∃ y : ℂ, (lineBlock p Sum.inl).eval y = 0 ∧ (lineBlock p Sum.inl).derivative.eval y ≠ 0 := by
  let y := p (.inl 1)
  have hi : (1 : Fin 4) ∈ lastThree := by decide
  let D := ∏ j ∈ lastThree.erase (1 : Fin 4), lineFactor p (.inl j)
  have hP : lineBlock p Sum.inl = lineFactor p (.inl 1) * D :=
    (Finset.mul_prod_erase _ (fun j => lineFactor p (.inl j)) hi).symm
  have hD : D.eval y ≠ 0 := by
    simp only [D, Polynomial.eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have hj₁ : j ≠ 1 := Finset.ne_of_mem_erase hj
    have hj₀ : j ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
    simp only [lineFactor, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
    exact mul_ne_zero
      (lineFactor_scale_ne_zero p hp _ (fun h => hj₀ (Sum.inl.inj h)) (by simp))
      (sub_ne_zero.mpr (hp.ne (fun h => hj₁ (Sum.inl.inj h))))
  have hY : (lineFactor p (.inl 1)).eval y = 0 := by simp [lineFactor, y]
  refine ⟨y, by rw [hP, Polynomial.eval_mul, hY, zero_mul], ?_⟩
  have hFact : (lineFactor p (.inl 1)).derivative.eval y ≠ 0 := by
    simp only [lineFactor, Polynomial.derivative_C_mul, Polynomial.derivative_sub,
      Polynomial.derivative_C, Polynomial.derivative_X, zero_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_neg, Polynomial.eval_one]
    exact mul_ne_zero (lineFactor_scale_ne_zero p hp _ (by decide) (by simp)) (neg_ne_zero.mpr one_ne_zero)
  rw [hP, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
    hY, zero_mul, add_zero]
  exact mul_ne_zero hFact hD

def gaussianQuarticBranchLineResidual (p : IncidenceIndex → ℂ) (c s t : ℂ) : ℂ[X] :=
  Polynomial.C (c^2*s) * lineBlock p Sum.inl + Polynomial.C t * (Polynomial.C (s-1) * lineBlock p Sum.inr)

private theorem lineBlock_eval_right_ne_zero_of_left_zero (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (y : ℂ) (hy : (lineBlock p Sum.inl).eval y = 0) :
    (lineBlock p Sum.inr).eval y ≠ 0 := by
  have hRoot : ∃ i ∈ lastThree, p (.inl i) = y := by
    by_contra! hn
    exact lineBlock_eval_ne_zero p hp Sum.inl
      (fun i hi => ⟨(fun h => (Finset.ne_of_mem_erase hi) (Sum.inl.inj h)), by simp⟩) y hn hy
  obtain ⟨i, _, hy'⟩ := hRoot
  exact lineBlock_eval_ne_zero p hp Sum.inr
    (fun j hj => ⟨by simp, fun h => (Finset.ne_of_mem_erase hj) (Sum.inr.inj h)⟩)
    y (fun j _ h => by rw [← hy'] at h; exact (by simp : Sum.inr j ≠ Sum.inl i) (hp h))

/-- The numerator of the plane parameter when the branch node is
chosen as the variable on the marked line. -/
def gaussianQuarticNodeParameterNumerator (p : IncidenceIndex → ℂ) (c s : ℂ) : ℂ[X] :=
  -(Polynomial.C (c ^ 2 * s) * lineBlock p Sum.inl)

/-- The denominator in the rational change of parameter from the
branch node to the pencil of planes. -/
def gaussianQuarticNodeParameterDenominator (p : IncidenceIndex → ℂ) (s : ℂ) : ℂ[X] :=
  Polynomial.C (s - 1) * lineBlock p Sum.inr

theorem gaussianQuarticNodeParameterNumerator_eval (p : IncidenceIndex → ℂ) (c s y : ℂ) :
    (gaussianQuarticNodeParameterNumerator p c s).eval y =
      -(c ^ 2 * s * ∏ i ∈ lastThree,
        (p (.inl i)-l p)*(p (.inl i)-r p)*(p (.inl i)-y)) := by
  simp only [gaussianQuarticNodeParameterNumerator,lineBlock,lineFactor,Polynomial.eval_neg,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X]

theorem gaussianQuarticNodeParameterDenominator_eval (p : IncidenceIndex → ℂ) (s y : ℂ) :
    (gaussianQuarticNodeParameterDenominator p s).eval y =
      (s-1) * ∏ i ∈ lastThree,
        (p (.inr i)-l p)*(p (.inr i)-r p)*(p (.inr i)-y) := by
  simp only [gaussianQuarticNodeParameterDenominator,lineBlock,lineFactor,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X]

theorem gaussianQuarticNodeParameter_residual_zero (p : IncidenceIndex → ℂ) (c s y : ℂ)
    (hD : (gaussianQuarticNodeParameterDenominator p s).eval y ≠ 0) :
    (gaussianQuarticBranchLineResidual p c s
      ((gaussianQuarticNodeParameterNumerator p c s).eval y /
        (gaussianQuarticNodeParameterDenominator p s).eval y)).eval y = 0 := by
  let P := Polynomial.C (c ^ 2 * s) * lineBlock p Sum.inl
  let Q := gaussianQuarticNodeParameterDenominator p s
  change (P + Polynomial.C ((-P).eval y / Q.eval y) * Q).eval y = 0
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_neg]
  change P.eval y + ((-P.eval y) / Q.eval y) * Q.eval y = 0
  rw [div_mul_cancel₀ _ (show Q.eval y ≠ 0 from hD),add_neg_cancel]

theorem gaussianQuarticNodeParameter_of_residual_zero (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) {c s t y : ℂ} (hc : c ≠ 0) (hs : s ≠ 0) (h₁ : s ≠ 1)
    (hy : (gaussianQuarticBranchLineResidual p c s t).eval y = 0) :
    (gaussianQuarticNodeParameterDenominator p s).eval y ≠ 0 ∧
      (gaussianQuarticNodeParameterNumerator p c s).eval y /
        (gaussianQuarticNodeParameterDenominator p s).eval y = t := by
  let P := Polynomial.C (c ^ 2 * s) * lineBlock p Sum.inl
  let Q := gaussianQuarticNodeParameterDenominator p s
  change (P + Polynomial.C t * Q).eval y = 0 at hy
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C] at hy
  change P.eval y + t * Q.eval y = 0 at hy
  have hQ : Q.eval y ≠ 0 := by
    intro hQ
    have hP : P.eval y = 0 := by rwa [hQ,mul_zero,add_zero] at hy
    have hL : (lineBlock p Sum.inl).eval y = 0 :=
      (mul_eq_zero.mp (by simpa only [P,Polynomial.eval_mul,Polynomial.eval_C] using hP)).resolve_left
        (mul_ne_zero (pow_ne_zero 2 hc) hs)
    have hR : (s - 1) * (lineBlock p Sum.inr).eval y = 0 := by
      simpa only [Q,gaussianQuarticNodeParameterDenominator,Polynomial.eval_mul,Polynomial.eval_C] using hQ
    exact (mul_ne_zero (sub_ne_zero.mpr h₁) (lineBlock_eval_right_ne_zero_of_left_zero p hp y hL)) hR
  refine ⟨hQ,(div_eq_iff hQ).mpr ?_⟩
  change (-P).eval y = t * Q.eval y
  rw [Polynomial.eval_neg]
  exact (eq_neg_of_add_eq_zero_right hy).symm

/-- Away from finitely many plane parameters the residual cubic has a
simple point on the branch line. -/
theorem gaussianQuarticBranchLineResidual_cofinite_simpleRoot
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p) {c s : ℂ} (hc : c ≠ 0)
    (hs : s ≠ 0) (hs₁ : s ≠ 1) :
    ∃ bad : Set ℂ, bad.Finite ∧ ∀ t ∉ bad, ∃ y : ℂ,
      (gaussianQuarticBranchLineResidual p c s t).eval y = 0 ∧
        (gaussianQuarticBranchLineResidual p c s t).derivative.eval y ≠ 0 := by
  let P := Polynomial.C (c^2*s) * lineBlock p Sum.inl
  let Q := Polynomial.C (s-1) * lineBlock p Sum.inr
  have hCoeff : c^2*s ≠ 0 := mul_ne_zero (pow_ne_zero 2 hc) hs
  have hDisjoint (y : ℂ) (hy : P.eval y = 0) : Q.eval y ≠ 0 := by
    have hPL := (mul_eq_zero.mp (show (c^2*s) * (lineBlock p Sum.inl).eval y = 0 by
      simpa only [P, Polynomial.eval_mul, Polynomial.eval_C] using hy)).resolve_left hCoeff
    have hRoot : ∃ i ∈ lastThree, p (.inl i) = y := by
      by_contra! hn
      exact lineBlock_eval_ne_zero p hp Sum.inl
        (fun i hi => ⟨(fun h => (Finset.ne_of_mem_erase hi) (Sum.inl.inj h)), by simp⟩)
        y hn hPL
    obtain ⟨i, _, hy'⟩ := hRoot
    simp only [Q, Polynomial.eval_mul, Polynomial.eval_C]
    exact mul_ne_zero (sub_ne_zero.mpr hs₁) (lineBlock_eval_ne_zero p hp Sum.inr
      (fun j hj => ⟨by simp, fun h => (Finset.ne_of_mem_erase hj) (Sum.inr.inj h)⟩)
      y (fun j _ h => by rw [← hy'] at h; exact (by simp : Sum.inr j ≠ Sum.inl i) (hp h)))
  have hSimple : ∃ y, P.eval y = 0 ∧ P.derivative.eval y ≠ 0 := by
    obtain ⟨y, hy, hDeriv⟩ := firstLineBlock_hasSimpleRoot p hp
    exact ⟨y, by simp only [P, Polynomial.eval_mul, Polynomial.eval_C, hy, mul_zero],
      by simpa only [P, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C] using
        mul_ne_zero hCoeff hDeriv⟩
  obtain ⟨y, hy₀, hy⟩ := hSimple
  have hP : P ≠ 0 := fun h => hy (by simp [h])
  have hN : P.natDegree ≠ 0 := fun h => hy (by rw [Polynomial.eq_C_of_natDegree_eq_zero h]; simp)
  exact polynomialPencil_cofinite_exists_simpleRoot P Q hDisjoint ⟨y,hy₀,hy⟩ P.natDegree hN
    (Polynomial.leadingCoeff_ne_zero.mpr hP)

/-- Restriction to the branch line with the coordinate equal to the
third root of the monic cubic. -/
def monicBranchLineCoordinates (p : IncidenceIndex → ℂ) :
    MonicPlaneCoordinates →ₐ[ℂ] ℂ[X] :=
  MvPolynomial.aeval ![Polynomial.C (l p + r p) + Polynomial.X, 0]

theorem monicBranchLineCoordinates_eval (p : IncidenceIndex → ℂ) (y : ℂ)
    (v : MonicPlaneCoordinates) :
    (monicBranchLineCoordinates p v).eval y = MvPolynomial.eval ![l p+r p+y,0] v := by
  let e : ℂ[X] →ₐ[ℂ] ℂ := Polynomial.aeval y
  have h : e.comp (monicBranchLineCoordinates p) = MvPolynomial.aeval ![l p+r p+y,0] := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
    fin_cases i
    · change e (monicBranchLineCoordinates p (MvPolynomial.X 0)) = l p+r p+y
      simp only [monicBranchLineCoordinates, MvPolynomial.aeval_X, Matrix.cons_val_zero, map_add,
        e, Polynomial.aeval_C, Polynomial.aeval_X]
      rfl
    · change e (monicBranchLineCoordinates p (MvPolynomial.X 1)) = 0
      simp only [monicBranchLineCoordinates, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero, map_zero]
  exact DFunLike.congr_fun h v

theorem gaussianQuarticPlaneResidual_on_branchLine (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (c s t : ℂ) :
    monicBranchLineCoordinates p (gaussianQuarticPlaneResidual p c s t) =
      gaussianQuarticBranchLineResidual p c s t := by
  have hr : r p ≠ l p := hp.ne (by decide)
  apply Polynomial.funext
  intro y
  rw [monicBranchLineCoordinates_eval]
  simp only [gaussianQuarticPlaneResidual, map_add, map_mul, map_prod, MvPolynomial.eval_C,
    monicPlaneRestriction_on_branchLine _ _ _ _ _ hr, gaussianQuarticBranchLineResidual, lineBlock,
    lineFactor, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_X]
  ring

theorem gaussianQuarticPlaneResidual_cofinite_transverse_branchLine
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p) {c s : ℂ} (hc : c ≠ 0)
    (hs : s ≠ 0) (hs₁ : s ≠ 1) :
    ∃ bad : Set ℂ, bad.Finite ∧ ∀ t ∉ bad, ∃ y : ℂ,
      MvPolynomial.eval ![l p+r p+y,0] (gaussianQuarticPlaneResidual p c s t) = 0 ∧
        (monicBranchLineCoordinates p (gaussianQuarticPlaneResidual p c s t)).derivative.eval y ≠ 0 := by
  obtain ⟨bad, hfin, h⟩ := gaussianQuarticBranchLineResidual_cofinite_simpleRoot p hp hc hs hs₁
  refine ⟨bad, hfin, ?_⟩
  intro t ht
  obtain ⟨y, hy, hsimple⟩ := h t ht
  refine ⟨y, ?_, ?_⟩
  · rw [← monicBranchLineCoordinates_eval, gaussianQuarticPlaneResidual_on_branchLine p hp]
    exact hy
  · rwa [gaussianQuarticPlaneResidual_on_branchLine p hp]

#print axioms gaussianQuarticPlaneResidual_cofinite_transverse_branchLine
#print axioms gaussianQuarticNodeParameter_residual_zero
#print axioms gaussianQuarticNodeParameter_of_residual_zero

end
end MumfordUpstream.GaussianWeierstrassScheme
