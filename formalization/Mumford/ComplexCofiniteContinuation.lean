import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Algebra.MvPolynomial.Eval

/-! Polynomial equations extend across the finitely many bad values of
a complex affine coordinate. -/

namespace Mumford

open Set Topology

theorem dense_complement_finite_complex (s : Set ℂ) (hs : s.Finite) : Dense sᶜ := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simp
  | @insert a s ha hs ih =>
    rw [show (insert a s)ᶜ = sᶜ ∩ {a}ᶜ from by ext x; simp [not_or,and_comm]]
    exact ih.inter_of_isOpen_right (dense_compl_singleton a) isOpen_compl_singleton

theorem continuous_eq_zero_of_cofinite {f : ℂ → ℂ} (hCont : Continuous f)
    {s : Set ℂ} (hs : s.Finite) (h : ∀ x ∉ s, f x = 0) : ∀ x, f x = 0 := by
  intro x
  have hClosed : IsClosed {x | f x = 0} := isClosed_eq hCont continuous_const
  have hIn : closure sᶜ ⊆ {x | f x = 0} := closure_minimal (fun x hx => h x hx) hClosed
  apply hIn
  rw [(dense_complement_finite_complex s hs).closure_eq]
  trivial

theorem continuous_mvPolynomial_eval {α ι : Type*} [TopologicalSpace α]
    (a : α → ι → ℂ) (ha : ∀ i, Continuous (fun v => a v i)) (f : MvPolynomial ι ℂ) :
    Continuous (fun v => MvPolynomial.eval (a v) f) := by
  refine MvPolynomial.induction_on (motive := fun g => Continuous (fun v => MvPolynomial.eval (a v) g)) f ?_ ?_ ?_
  · intro c
    simpa only [MvPolynomial.eval_C] using (continuous_const : Continuous (fun _ : α => c))
  · intro p q hp hq
    simp only [map_add]
    change Continuous ((fun v => MvPolynomial.eval (a v) p) + (fun v => MvPolynomial.eval (a v) q))
    exact hp.add hq
  · intro p i hp
    simp only [map_mul,MvPolynomial.eval_X]
    change Continuous ((fun v => MvPolynomial.eval (a v) p) * (fun v => a v i))
    exact hp.mul (ha i)

#print axioms continuous_eq_zero_of_cofinite
#print axioms continuous_mvPolynomial_eval

end Mumford
