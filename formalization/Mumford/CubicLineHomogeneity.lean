import Mumford.CubicCoefficientSpecialization
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! The line parameter records Taylor degree. Its fourth coefficient in the
actual finite chart is a homogeneous quartic in the tangent direction. -/

namespace Mumford.CubicPlaneConfiguration

open Polynomial Mumford.CubicDivisorTransition

noncomputable section

set_option maxHeartbeats 1000000

variable {R σ : Type*} [CommRing R]

private def homogeneousTaylor (σ R : Type*) [CommRing R] : Subring (MvPolynomial σ R)[X] where
  carrier := {f | ∀ n, (f.coeff n).IsHomogeneous n}
  zero_mem' := by intro n; simpa using MvPolynomial.isHomogeneous_zero (σ := σ) (R := R) n
  one_mem' := by
    intro n
    cases n with
    | zero => simpa using (MvPolynomial.isHomogeneous_one (σ := σ) (R := R))
    | succ n => simpa [coeff_one] using MvPolynomial.isHomogeneous_zero (σ := σ) (R := R) (n+1)
  add_mem' := by intro f g hf hg n; rw [coeff_add]; exact (hf n).add (hg n)
  neg_mem' := by intro f hf n; rw [coeff_neg]; exact (hf n).neg
  mul_mem' := by
    intro f g hf hg n
    rw [coeff_mul]
    apply MvPolynomial.IsHomogeneous.sum
    intro ij hij
    have he : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    exact he ▸ (hf ij.1).mul (hg ij.2)

private theorem const_taylor (c : R) : C (MvPolynomial.C c : MvPolynomial σ R) ∈ homogeneousTaylor σ R := by
  intro n
  cases n with
  | zero => simpa using (MvPolynomial.isHomogeneous_C σ c)
  | succ n => simpa using MvPolynomial.isHomogeneous_zero (σ := σ) (R := R) (n+1)

private theorem linear_taylor (v : MvPolynomial σ R) (hv : v.IsHomogeneous 1) :
    X * C v ∈ homogeneousTaylor σ R := by
  intro n
  by_cases h : n = 1
  · subst n
    simpa [coeff_X_mul] using hv
  · rw [mul_comm X, C_mul_X_eq_monomial, coeff_monomial]
    simp [Ne.symm h, MvPolynomial.isHomogeneous_zero]

/-- Any homogeneous linear substitution in the tangent direction preserves
the Taylor grading of the actual line equation. -/
theorem lineCoefficient_isHomogeneous (A : CubicCoefficients R) (p : Fin 5 → R)
    (v : Fin 5 → MvPolynomial σ R) (hv : ∀ j, (v j).IsHomogeneous 1) (n : ℕ) :
    ((linePolynomial (A.map MvPolynomial.C) (MvPolynomial.C ∘ p) v).coeff n).IsHomogeneous n := by
  let T := homogeneousTaylor σ R
  let B : CubicCoefficients T := A.map (fun c => ⟨C (MvPolynomial.C c), const_taylor c⟩)
  let l (j : Fin 5) : T := ⟨C (MvPolynomial.C (p j)) + X * C (v j),
    T.add_mem (const_taylor (p j)) (linear_taylor (v j) (hv j))⟩
  let f := finiteEquation B (l 0) 1 (l 1) (l 2) (l 3) (l 4)
  have hf : T.subtype f = linePolynomial (A.map MvPolynomial.C) (MvPolynomial.C ∘ p) v := by
    dsimp only [f]
    rw [map_finiteEquation]
    rfl
  rw [← hf]
  exact f.property n

/-- Replace the tangent direction by the linear combination of two actual
frame vectors, keeping both variables before setting the second to one. -/
def binaryLineCoefficient (A : CubicCoefficients R) (p u w : Fin 5 → R) (n : ℕ) : MvPolynomial (Fin 2) R :=
  (linePolynomial (A.map MvPolynomial.C) (MvPolynomial.C ∘ p) (fun j =>
    MvPolynomial.C (u j) * MvPolynomial.X 0 + MvPolynomial.C (w j) * MvPolynomial.X 1)).coeff n

theorem binaryLineCoefficient_isHomogeneous (A : CubicCoefficients R) (p u w : Fin 5 → R) (n : ℕ) :
    (binaryLineCoefficient A p u w n).IsHomogeneous n :=
  lineCoefficient_isHomogeneous A p _ (fun j =>
    (MvPolynomial.isHomogeneous_C_mul_X (u j) 0).add (MvPolynomial.isHomogeneous_C_mul_X (w j) 1)) n

/-- The actual one-variable coefficient polynomial on the axis chart
with tangent direction `s u + w`. Its constant restricts to `w`. -/
def axisLineCoefficient (A : CubicCoefficients R) (p u w : Fin 5 → R) (n : ℕ) : R[X] :=
  (linePolynomial (A.map C) (C ∘ p) (fun j => C (u j) * X + C (w j))).coeff n

theorem axisLineCoefficient_eval (A : CubicCoefficients R) (p u w : Fin 5 → R) (n : ℕ) (s : R) :
    (axisLineCoefficient A p u w n).eval s = (linePolynomial A p (fun j => u j * s + w j)).coeff n := by
  have h := lineCoefficient_map (evalRingHom s) (A.map C) (C ∘ p) (fun j => C (u j) * X + C (w j)) n
  have hA : (A.map C).map (evalRingHom s) = A := by
    cases A
    simp [CubicCoefficients.map, LinearCoefficients.map]
  have hp : evalRingHom s ∘ (C ∘ p) = p := by funext j; simp
  have hv : (evalRingHom s) ∘ (fun j => C (u j) * X + C (w j)) = fun j => u j * s + w j := by
    funext j
    simp
  rw [hA, hp, hv] at h
  exact h

@[simp] theorem axisLineCoefficient_coeff_zero (A : CubicCoefficients R) (p u w : Fin 5 → R) (n : ℕ) :
    (axisLineCoefficient A p u w n).coeff 0 = (linePolynomial A p w).coeff n := by
  simpa only [coeff_zero_eq_eval_zero, mul_zero, zero_add] using axisLineCoefficient_eval A p u w n (0 : R)

private def axisEval (R : Type*) [CommRing R] : MvPolynomial (Fin 2) R →+* R[X] :=
  MvPolynomial.eval₂Hom C (fun i => if i = 0 then X else 1)

private theorem axisEval_binaryLineCoefficient (A : CubicCoefficients R) (p u w : Fin 5 → R) (n : ℕ) :
    axisEval R (binaryLineCoefficient A p u w n) = axisLineCoefficient A p u w n := by
  have hA : (A.map MvPolynomial.C).map (axisEval R) = A.map C := by
    cases A
    simp [axisEval, CubicCoefficients.map, LinearCoefficients.map]
  rw [binaryLineCoefficient, lineCoefficient_map, hA, axisLineCoefficient]
  simp [axisEval, Function.comp_def]

private theorem axisEval_monomial (d : Fin 2 →₀ ℕ) (c : R) :
    axisEval R (MvPolynomial.monomial d c) = monomial (d 0) c := by
  rw [axisEval, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  simp [C_mul_X_pow_eq_monomial]

/-- The axis polynomial has degree at most the index of the Taylor
coefficient. In particular the fourth coefficient has degree at most four
over the full coordinate ring, with no residue-field assumptions. -/
theorem axisLineCoefficient_natDegree_le (A : CubicCoefficients R) (p u w : Fin 5 → R) (n : ℕ) :
    (axisLineCoefficient A p u w n).natDegree ≤ n := by
  rw [← axisEval_binaryLineCoefficient]
  let Q := binaryLineCoefficient A p u w n
  have hQ : Q.IsHomogeneous n := binaryLineCoefficient_isHomogeneous A p u w n
  change (axisEval R Q).natDegree ≤ n
  have hf : axisEval R Q = ∑ d ∈ Q.support, monomial (d 0) (Q.coeff d) := by
    conv_lhs => rw [MvPolynomial.as_sum Q]
    simp only [map_sum, axisEval_monomial]
  rw [hf]
  apply natDegree_sum_le_of_forall_le
  intro d hd
  have h : d.degree = n := by
    rw [Finsupp.degree_eq_weight_one, ← Pi.one_def]
    exact hQ (MvPolynomial.mem_support_iff.mp hd)
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at h
  exact (natDegree_monomial_le _).trans (by omega)

/-- The one-variable axis is formed by an arbitrary linear inverse frame.
This equality applies before imposing any determinant invertibility. -/
theorem axisLineCoefficient_eval_frame {V : Type*} [AddCommGroup V] [Module R V]
    (A : CubicCoefficients R) (p : Fin 5 → R) (lin : V →ₗ[R] (Fin 5 → R))
    (sAxis tAxis : V) (n : ℕ) (s : R) :
    (axisLineCoefficient A p (lin sAxis) (lin tAxis) n).eval s =
      (linePolynomial A p (lin (s • sAxis + tAxis))).coeff n := by
  have h : (fun j => lin sAxis j * s + lin tAxis j) = lin (s • sAxis + tAxis) := by
    funext j
    simp [smul_eq_mul, mul_comm]
  rw [axisLineCoefficient_eval, h]

/-- Axis polynomials commute with changing the parameter ring. -/
theorem axisLineCoefficient_map {S : Type*} [CommRing S] (i : R →+* S)
    (A : CubicCoefficients R) (p u w : Fin 5 → R) (n : ℕ) :
    (axisLineCoefficient A p u w n).map i = axisLineCoefficient (A.map i) (i ∘ p) (i ∘ u) (i ∘ w) n := by
  have h := lineCoefficient_map (mapRingHom i) (A.map C) (C ∘ p) (fun j => C (u j) * X + C (w j)) n
  have hA : (A.map C).map (mapRingHom i) = (A.map i).map C := by
    cases A
    simp [CubicCoefficients.map, LinearCoefficients.map]
  have hp : mapRingHom i ∘ (C ∘ p) = C ∘ (i ∘ p) := by funext j; simp
  have hv : mapRingHom i ∘ (fun j => C (u j) * X + C (w j)) = fun j => C (i (u j)) * X + C (i (w j)) := by
    funext j
    simp
  rw [hA, hp, hv] at h
  exact h

/-- Subtract the common value on the `t` axis, as in the quartic input
to the compact Newton faces. -/
def nonconstantAxisQuartic (A : CubicCoefficients R) (p u w : Fin 5 → R) : R[X] :=
  axisLineCoefficient A p u w 4 - C ((linePolynomial A p w).coeff 4)

theorem nonconstantAxisQuartic_natDegree_le (A : CubicCoefficients R) (p u w : Fin 5 → R) :
    (nonconstantAxisQuartic A p u w).natDegree ≤ 4 := by
  rw [nonconstantAxisQuartic, sub_eq_add_neg]
  exact natDegree_add_le_of_degree_le (axisLineCoefficient_natDegree_le A p u w 4) (by
    rw [natDegree_neg, natDegree_C]
    exact Nat.zero_le _)

@[simp] theorem nonconstantAxisQuartic_coeff_zero (A : CubicCoefficients R) (p u w : Fin 5 → R) :
    (nonconstantAxisQuartic A p u w).coeff 0 = 0 := by
  simp [nonconstantAxisQuartic]

theorem nonconstantAxisQuartic_map {S : Type*} [CommRing S] (i : R →+* S)
    (A : CubicCoefficients R) (p u w : Fin 5 → R) :
    (nonconstantAxisQuartic A p u w).map i = nonconstantAxisQuartic (A.map i) (i ∘ p) (i ∘ u) (i ∘ w) := by
  unfold nonconstantAxisQuartic
  rw [Polynomial.map_sub, axisLineCoefficient_map, map_C, lineCoefficient_map i A p w 4]

#print axioms lineCoefficient_isHomogeneous
#print axioms binaryLineCoefficient_isHomogeneous
#print axioms axisLineCoefficient_coeff_zero
#print axioms axisLineCoefficient_natDegree_le
#print axioms axisLineCoefficient_eval_frame
#print axioms axisLineCoefficient_map
#print axioms nonconstantAxisQuartic_natDegree_le
#print axioms nonconstantAxisQuartic_coeff_zero
#print axioms nonconstantAxisQuartic_map

end

end Mumford.CubicPlaneConfiguration
