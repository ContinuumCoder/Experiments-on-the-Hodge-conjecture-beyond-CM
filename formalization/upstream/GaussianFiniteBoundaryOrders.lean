import MumfordUpstream.CyclicSimpleBranchUniformizer
import MumfordUpstream.GaussianAuxiliaryAffinePoints
import Mumford.CyclicGaussianAffineNormalization

/-! The actual simple finite branch parameters of the Gaussian factors. -/

namespace MumfordUpstream.GaussianFiniteBoundaryOrders

open Polynomial Mumford.Cubic Mumford.CyclicPeriodField
open MumfordUpstream.CyclicSimpleBranchUniformizer
open MumfordUpstream.GaussianAuxiliaryCurves

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

private abbrev gaussianPolynomial (p : IncidenceIndex → ℂ) := coverBranchPolynomial .gaussian p

theorem gaussianPolynomial_eq_product (p : IncidenceIndex → ℂ) :
    gaussianPolynomial p = ∏ i : IncidenceIndex, (X - C (p i)) := by
  simp [gaussianPolynomial, coverBranchPolynomial, CoverType.firstExponent, firstBranchPolynomial,
    lastBranchPolynomial, Fintype.prod_sum_type, IncidenceIndex]

theorem gaussianPolynomial_simpleFactor (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (i : IncidenceIndex) : ∃ G : ℂ[X], gaussianPolynomial p = (X - C (p i)) * G ∧ G.eval (p i) ≠ 0 := by
  classical
  let G := ∏ j ∈ Finset.univ.erase i, (X - C (p j))
  refine ⟨G, ?_, ?_⟩
  · rw [gaussianPolynomial_eq_product]
    exact (Finset.mul_prod_erase Finset.univ (fun j => X - C (p j)) (Finset.mem_univ i)).symm
  · change (evalRingHom (p i)) G ≠ 0
    rw [show G = _ from rfl, map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    simp only [map_sub, coe_evalRingHom, eval_X, eval_C]
    exact sub_ne_zero.mpr fun he => (Finset.ne_of_mem_erase hj) (hp he.symm)

theorem gaussianPolynomial_eval_branch (p : IncidenceIndex → ℂ) (i : IncidenceIndex) :
    (gaussianPolynomial p).eval (p i) = 0 := by
  rw [gaussianPolynomial_eq_product, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

abbrev GaussianBranchRing (p : IncidenceIndex → ℂ) (i : IncidenceIndex) :=
  BranchLocalRing 4 (gaussianPolynomial p) (p i) (by decide) (gaussianPolynomial_eval_branch p i)

/-- Every finite marked Gaussian period point has the original covering
coordinate as a generator of its local maximal ideal. -/
theorem gaussianFiniteBranch_uniformizer (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (i : IncidenceIndex) :
    let A := GaussianBranchRing p i
    let q := algebraMap (CurveRing 4 (gaussianPolynomial p)) A
    IsLocalRing.maximalIdeal A = Ideal.span {q (root 4 (gaussianPolynomial p))} ∧
      ∃ u : Aˣ, q (parameterDifference 4 (gaussianPolynomial p) (p i)) = q (root 4 (gaussianPolynomial p)) ^ 4 * (u : A) := by
  obtain ⟨G, hG, hu⟩ := gaussianPolynomial_simpleFactor p hp i
  exact branchLocal_uniformizer 4 (gaussianPolynomial p) G (p i) (by decide)
    (gaussianPolynomial_eval_branch p i) hG hu

def oppositeBlock (p : IncidenceIndex → ℂ) : IncidenceIndex → ℂ[X]
  | .inl _ => lastBranchPolynomial p
  | .inr _ => firstBranchPolynomial p

theorem gaussianFiniteBranch_oppositeBlock_unit (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (i : IncidenceIndex) :
    IsUnit (algebraMap (CurveRing 4 (gaussianPolynomial p)) (GaussianBranchRing p i)
      (AdjoinRoot.of (equation 4 (gaussianPolynomial p)) (oppositeBlock p i))) := by
  apply branchLocal_base_isUnit
  cases i with
  | inl i =>
    simp only [oppositeBlock, lastBranchPolynomial, eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    simp only [eval_sub, eval_X, eval_C, sub_ne_zero]
    exact fun h => nomatch hp h
  | inr i =>
    simp only [oppositeBlock, firstBranchPolynomial, eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    simp only [eval_sub, eval_X, eval_C, sub_ne_zero]
    exact fun h => nomatch hp h

/-- Both formulas are the same original curve factor in the Gaussian
function field. The denominator is a unit on the appropriate finite side. -/
theorem gaussianCurveFactor_field_identity (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :
    letI : Fact (Irreducible (coverPolynomial .gaussian p)) := ⟨coverPolynomial_irreducible .gaussian p hp⟩
    let E := CurveField .gaussian p
    let f := (algebraMap (RatFunc ℂ) E).comp (algebraMap ℂ[X] (RatFunc ℂ))
    let w := coveringCoordinate .gaussian p
    w ^ 2 / f (firstBranchPolynomial p) = f (lastBranchPolynomial p) / w ^ 2 := by
  let : Fact (Irreducible (coverPolynomial .gaussian p)) := ⟨coverPolynomial_irreducible .gaussian p hp⟩
  let E := CurveField .gaussian p
  let f := (algebraMap (RatFunc ℂ) E).comp (algebraMap ℂ[X] (RatFunc ℂ))
  let w := coveringCoordinate .gaussian p
  have hf : Function.Injective f := (algebraMap (RatFunc ℂ) E).injective.comp
    (IsFractionRing.injective ℂ[X] (RatFunc ℂ))
  have hP : f (firstBranchPolynomial p) ≠ 0 := by
    apply (map_ne_zero_iff f hf).mpr
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => X_sub_C_ne_zero (p (.inl i)))
  have hQ : f (lastBranchPolynomial p) ≠ 0 := by
    apply (map_ne_zero_iff f hf).mpr
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => X_sub_C_ne_zero (p (.inr i)))
  have hw4 : w ^ 4 = f (firstBranchPolynomial p) * f (lastBranchPolynomial p) := by
    have hF : coverBranchPolynomial .gaussian p = firstBranchPolynomial p * lastBranchPolynomial p := by
      simp [coverBranchPolynomial, CoverType.firstExponent]
    rw [← map_mul f, ← hF]
    exact coveringCoordinate_pow .gaussian p
  have hw : w ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide)] at hw4
    exact (mul_ne_zero hP hQ) hw4.symm
  change w ^ 2 / f (firstBranchPolynomial p) = f (lastBranchPolynomial p) / w ^ 2
  apply (div_eq_div_iff hP (pow_ne_zero _ hw)).mpr
  rw [← pow_add, show (2 : ℕ) + 2 = 4 by decide, hw4]
  exact mul_comm _ _

private theorem ellipticOrigin_eq_zero : (radicand .E₀).eval 0 = 0 := by
  change ((X : ℂ[X]) * (X ^ 2 + 1)).eval 0 = 0
  simp

abbrev EllipticOriginRing := BranchLocalRing 2 (radicand .E₀) 0 (by decide) ellipticOrigin_eq_zero

/-- On the first auxiliary curve the actual factor `x₀` is the square of
the local parameter `y₀` times a native local unit at the finite zero. -/
theorem ellipticOrigin_parameter_square :
    let q := algebraMap (CurveRing 2 (radicand .E₀)) EllipticOriginRing
    let y := q (CyclicSimpleBranchUniformizer.root 2 (radicand .E₀))
    let x := q (AdjoinRoot.of (equation 2 (radicand .E₀)) X)
    IsLocalRing.maximalIdeal EllipticOriginRing = Ideal.span {y} ∧ ∃ u : EllipticOriginRingˣ, x = y ^ 2 * (u : EllipticOriginRing) := by
  have h := branchLocal_uniformizer 2 (radicand .E₀) (X ^ 2 + 1) 0 (by decide)
    ellipticOrigin_eq_zero (by simp [show radicand .E₀ = (X : ℂ[X]) * (X ^ 2 + 1) from rfl]) (by simp)
  have he : parameterDifference 2 (radicand .E₀) 0 = AdjoinRoot.of (equation 2 (radicand .E₀)) X := by
    unfold parameterDifference
    rw [map_zero, sub_zero]
  rw [he] at h
  exact h

private theorem gaussianAux_eval_branch (t : ℂ) (ht : t = 0 ∨ t = 1) : (radicand .E_g).eval t = 0 := by
  change ((X : ℂ[X]) * (X - 1)).eval t = 0
  rcases ht with rfl | rfl <;> simp

abbrev GaussianAuxBranchRing (t : ℂ) (ht : t = 0 ∨ t = 1) :=
  BranchLocalRing 4 (radicand .E_g) t (by decide) (gaussianAux_eval_branch t ht)

/-- The affine normalized Gaussian auxiliary root is a local parameter
at each of the two actual finite marks. -/
theorem gaussianAuxFiniteBranches_uniformizer (t : ℂ) (ht : t = 0 ∨ t = 1) :
    let q := algebraMap (CurveRing 4 (radicand .E_g)) (GaussianAuxBranchRing t ht)
    IsLocalRing.maximalIdeal (GaussianAuxBranchRing t ht) = Ideal.span {q (CyclicSimpleBranchUniformizer.root 4 (radicand .E_g))} := by
  rcases ht with rfl | rfl
  · exact (branchLocal_uniformizer 4 (radicand .E_g) (X - 1) 0 (by decide)
      (gaussianAux_eval_branch 0 (Or.inl rfl)) (by simp [show radicand .E_g = (X : ℂ[X]) * (X - 1) from rfl])
      (by simp)).1
  · exact (branchLocal_uniformizer 4 (radicand .E_g) X 1 (by decide)
      (gaussianAux_eval_branch 1 (Or.inr rfl)) (by
        rw [show radicand .E_g = (X : ℂ[X]) * (X - 1) from rfl, C_1, mul_comm]) (by simp)).1

noncomputable def gaussianAuxOppositePolynomial (t : ℂ) : ℂ[X] :=
  if t = 0 then X - 1 else X

theorem gaussianAuxFiniteBranch_opposite_unit (t : ℂ) (ht : t = 0 ∨ t = 1) :
    IsUnit (algebraMap (CurveRing 4 (radicand .E_g)) (GaussianAuxBranchRing t ht)
      (AdjoinRoot.of (equation 4 (radicand .E_g)) (gaussianAuxOppositePolynomial t))) := by
  apply branchLocal_base_isUnit
  rcases ht with rfl | rfl <;> simp [gaussianAuxOppositePolynomial]

/-- The two presentations of the auxiliary function agree in the actual
Gaussian field. They exhibit the opposite square factors at `s=0,1`. -/
theorem gaussianAuxiliaryFactor_field_identity :
    (parameter .E_g - 1) / GaussianAuxiliaryCurves.root .E_g ^ 2 =
      GaussianAuxiliaryCurves.root .E_g ^ 2 / parameter .E_g := by
  have hprod : parameter .E_g * (parameter .E_g - 1) ≠ 0 := by
    intro h
    rcases mul_eq_zero.mp h with h | h
    · exact parameter_transcendental .E_g (by rw [h]; exact isAlgebraic_zero)
    · exact parameter_transcendental .E_g (by rw [sub_eq_zero.mp h]; exact isAlgebraic_one)
  have hs : parameter .E_g ≠ 0 := fun h => hprod (by rw [h, zero_mul])
  have hu : GaussianAuxiliaryCurves.root .E_g ≠ 0 := by
    intro h
    have he := gaussianNormalizedEquation
    rw [h, zero_pow (by decide)] at he
    exact hprod he.symm
  apply (div_eq_div_iff (pow_ne_zero _ hu) hs).mpr
  rw [← pow_add, show (2 : ℕ) + 2 = 4 by decide, gaussianNormalizedEquation, mul_comm]

#print axioms gaussianFiniteBranch_uniformizer
#print axioms gaussianFiniteBranch_oppositeBlock_unit
#print axioms gaussianCurveFactor_field_identity
#print axioms ellipticOrigin_parameter_square
#print axioms gaussianAuxFiniteBranches_uniformizer
#print axioms gaussianAuxFiniteBranch_opposite_unit
#print axioms gaussianAuxiliaryFactor_field_identity

end

end MumfordUpstream.GaussianFiniteBoundaryOrders
