import Mumford.CyclicPeriodField
import Mathlib.RingTheory.Polynomial.DegreeLT

/-! Residue coordinates of the simple-pole quadratic differentials at
the five moving branch points. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {K : Type*} [Field K]

def evaluationCoordinatesLinear {n : ℕ} (q : Fin n → K) :
    degreeLT K n →ₗ[K] (Fin n → K) where
  toFun f i := f.val.eval (q i)
  map_add' f g := by ext i; simp
  map_smul' a f := by ext i; simp [eval_smul]

/-- Values at distinct nodes give all coordinates of a degree-bounded
polynomial. -/
def evaluationCoordinates {n : ℕ} (q : Fin n → K) (hq : Function.Injective q) :
    degreeLT K n ≃ₗ[K] (Fin n → K) := by
  refine LinearEquiv.ofBijective (evaluationCoordinatesLinear q) ⟨?_,?_⟩
  · intro f g h
    apply Subtype.ext
    have hf : f.val.degree < n := (mem_degreeLT.mp f.property)
    have hg : g.val.degree < n := (mem_degreeLT.mp g.property)
    refine Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ hq.injOn
      (by simpa using hf) (by simpa using hg) (fun i _ => ?_)
    exact congrFun h i
  · intro v
    let f := Lagrange.interpolate Finset.univ q v
    have hf : f ∈ degreeLT K n := mem_degreeLT.mpr (by
      simpa only [Finset.card_univ,Fintype.card_fin] using
        Lagrange.degree_interpolate_lt (s := Finset.univ) v hq.injOn)
    refine ⟨⟨f,hf⟩,?_⟩
    funext i
    exact Lagrange.eval_interpolate_at_node v hq.injOn (Finset.mem_univ i)

@[simp] theorem evaluationCoordinates_apply {n : ℕ} (q : Fin n → K) (hq : Function.Injective q)
    (f : degreeLT K n) (i : Fin n) :
    evaluationCoordinates q hq f i = f.val.eval (q i) := rfl

def markedDivisorPolynomial (p : IncidenceIndex → K) : K[X] :=
  firstBranchPolynomial p * lastBranchPolynomial p

theorem markedDivisorPolynomial_eq_prod (p : IncidenceIndex → K) :
    markedDivisorPolynomial p = ∏ i : IncidenceIndex, (X - C (p i)) := by
  rw [Fintype.prod_sum_type]
  rfl

def markedDivisorComplement (p : IncidenceIndex → K) (j : IncidenceIndex) : K[X] :=
  ∏ i ∈ Finset.univ.erase j, (X - C (p i))

theorem markedDivisorPolynomial_factor (p : IncidenceIndex → K) (j : IncidenceIndex) :
    markedDivisorPolynomial p = (X - C (p j)) * markedDivisorComplement p j := by
  rw [markedDivisorPolynomial_eq_prod]
  exact (Finset.mul_prod_erase Finset.univ (fun i => X - C (p i)) (Finset.mem_univ j)).symm

theorem markedDivisorDerivative_eval (p : IncidenceIndex → K) (j : IncidenceIndex) :
    (markedDivisorPolynomial p).derivative.eval (p j) = (markedDivisorComplement p j).eval (p j) := by
  rw [markedDivisorPolynomial_factor p j,derivative_mul,derivative_sub,derivative_X,derivative_C]
  simp

theorem markedDivisorDerivative_ne_zero (p : IncidenceIndex → K) (hp : Function.Injective p) (j : IncidenceIndex) :
    (markedDivisorPolynomial p).derivative.eval (p j) ≠ 0 := by
  rw [markedDivisorDerivative_eval]
  let e : K[X] →+* K := evalRingHom (p j)
  have hProduct : e (markedDivisorComplement p j) =
      ∏ i ∈ Finset.univ.erase j, (p j - p i) := by
    change e (∏ i ∈ Finset.univ.erase j, (X - C (p i))) = _
    rw [map_prod e]
    apply Finset.prod_congr rfl
    intro i _
    calc
      e (X - C (p i)) = e X - e (C (p i)) := e.map_sub _ _
      _ = p j - p i := by simp [e]
  change e (markedDivisorComplement p j) ≠ 0
  rw [hProduct]
  exact Finset.prod_ne_zero_iff.mpr
    (fun i hi => sub_ne_zero.mpr fun hij => (Finset.ne_of_mem_erase hi) (hp hij).symm)

private def coordinateDivision {n : ℕ} (d : Fin n → K) (hd : ∀ i, d i ≠ 0) :
    (Fin n → K) ≃ₗ[K] (Fin n → K) where
  toFun x i := x i / d i
  invFun x i := x i * d i
  map_add' x y := by ext i; simp [add_div]
  map_smul' a x := by ext i; simp [smul_eq_mul,mul_div_assoc]
  left_inv x := by ext i; exact div_mul_cancel₀ _ (hd i)
  right_inv x := by ext i; exact mul_div_cancel_right₀ _ (hd i)

/-- The residues after contraction with the moving-coordinate tangent
vectors give an isomorphism to the five cotangent coordinates. -/
def movingResidueCoordinates (p : IncidenceIndex → K) (hp : Function.Injective p)
    (i : Fin 5 → IncidenceIndex) (hi : Function.Injective i) :
    degreeLT K 5 ≃ₗ[K] (Fin 5 → K) :=
  (evaluationCoordinates (p ∘ i) (hp.comp hi)).trans
    (coordinateDivision (fun j => (markedDivisorPolynomial p).derivative.eval (p (i j)))
      (fun j => markedDivisorDerivative_ne_zero p hp (i j)))

@[simp] theorem movingResidueCoordinates_apply (p : IncidenceIndex → K) (hp : Function.Injective p)
    (i : Fin 5 → IncidenceIndex) (hi : Function.Injective i) (f : degreeLT K 5) (j : Fin 5) :
    movingResidueCoordinates p hp i hi f j =
      f.val.eval (p (i j)) / (markedDivisorPolynomial p).derivative.eval (p (i j)) := rfl

#print axioms evaluationCoordinates
#print axioms movingResidueCoordinates

end

end Mumford.CyclicPeriodField
