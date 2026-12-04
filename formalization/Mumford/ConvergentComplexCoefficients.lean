import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.MvPolynomial.Eval

/-! # Coefficients of one polynomial along a convergent parameter sequence -/

namespace Mumford.Cubic

open Filter
open scoped Topology

noncomputable section

/-- A complex sequence with its limit included at the index `none`. -/
def convergentComplexSubring : Subring (Option ℕ → ℂ) where
  carrier := {a | Tendsto (fun n => a (some n)) atTop (𝓝 (a none))}
  zero_mem' := tendsto_const_nhds
  one_mem' := tendsto_const_nhds
  add_mem' ha hb := ha.add hb
  mul_mem' ha hb := ha.mul hb
  neg_mem' ha := ha.neg

abbrev ConvergentComplexCoefficients := ↥convergentComplexSubring

/-- Specialize at a term of the sequence or at its limit. -/
def convergentComplexEval (j : Option ℕ) : ConvergentComplexCoefficients →+* ℂ where
  toFun a := a.val j
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem convergentComplexEval_tendsto (a : ConvergentComplexCoefficients) :
    Tendsto (fun n => convergentComplexEval (some n) a) atTop (𝓝 (convergentComplexEval none a)) :=
  a.property

/-- An everywhere nonzero convergent coefficient with nonzero limit is
a unit in the coefficient ring, with pointwise reciprocal. -/
def convergentComplexUnit (a : ConvergentComplexCoefficients)
    (ha : ∀ j, convergentComplexEval j a ≠ 0) : ConvergentComplexCoefficientsˣ where
  val := a
  inv := ⟨fun j => (convergentComplexEval j a)⁻¹, (convergentComplexEval_tendsto a).inv₀ (ha none)⟩
  val_inv := Subtype.ext (funext fun j => mul_inv_cancel₀ (ha j))
  inv_val := Subtype.ext (funext fun j => inv_mul_cancel₀ (ha j))

/-- One polynomial over convergent coefficients has a single finite
support containing the supports of all its complex specializations. -/
theorem convergentPolynomial_support {ι : Type*} (p : MvPolynomial ι ConvergentComplexCoefficients)
    (j : Option ℕ) : (p.map (convergentComplexEval j)).support ⊆ p.support :=
  MvPolynomial.support_map_subset _ _

/-- Specializing the polynomial along the sequence commutes with taking
the limit of every coefficient. -/
theorem convergentPolynomial_coefficient_tendsto {ι : Type*}
    (p : MvPolynomial ι ConvergentComplexCoefficients) (d : ι →₀ ℕ) :
    Tendsto (fun n => (p.map (convergentComplexEval (some n))).coeff d) atTop
      (𝓝 ((p.map (convergentComplexEval none)).coeff d)) := by
  simpa only [MvPolynomial.coeff_map] using convergentComplexEval_tendsto (p.coeff d)

#print axioms convergentComplexUnit
#print axioms convergentPolynomial_support
#print axioms convergentPolynomial_coefficient_tendsto

end

end Mumford.Cubic
