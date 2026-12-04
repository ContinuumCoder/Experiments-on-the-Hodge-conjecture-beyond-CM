import Mathlib

/-!
# Directional derivatives of the chart equations

Evaluation over the dual numbers records the value of a polynomial
and the directional differential calculated from its partial
derivatives. This permits the changes of variables of the incidence
chart to be checked over a ring, including at first order.
-/

namespace Mumford.Cubic

open MvPolynomial TrivSqZeroExt

noncomputable section

abbrev DualNumber (K : Type*) := TrivSqZeroExt K K

variable {K σ : Type*} [CommRing K]

def dualLift (a b : K) : DualNumber K := inl a + inr b

@[simp] theorem fst_dualLift (a b : K) : (dualLift a b).fst = a := by simp [dualLift]
@[simp] theorem snd_dualLift (a b : K) : (dualLift a b).snd = b := by simp [dualLift]

def evalAtDual (f : MvPolynomial σ K) (x v : σ → K) : DualNumber K :=
  eval₂ (inlHom K K) (fun i => dualLift (x i) (v i)) f

@[simp] theorem evalAtDual_fst (f : MvPolynomial σ K) (x v : σ → K) :
    (evalAtDual f x v).fst = eval x f := by
  have hcomp : (fstHom K K K).toRingHom.comp (inlHom K K) = RingHom.id K := by
    ext a
    rfl
  have h := eval₂_comp_left (fstHom K K K).toRingHom (inlHom K K)
    (fun i : σ => dualLift (x i) (v i)) f
  have hx : (fstHom K K K).toRingHom ∘ (fun i : σ => dualLift (x i) (v i)) = x := by
    funext i
    exact fst_dualLift _ _
  rw [hcomp, hx] at h
  exact h

theorem evalAtDual_snd [Fintype σ] (f : MvPolynomial σ K) (x v : σ → K) :
    (evalAtDual f x v).snd = ∑ i, v i * eval x (pderiv i f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp [evalAtDual, eval₂_C]
  | add f g hf hg =>
    have h : evalAtDual (f + g) x v = evalAtDual f x v + evalAtDual g x v := by
      simp [evalAtDual, eval₂_add]
    rw [h, snd_add, hf, hg]
    simp [mul_add, Finset.sum_add_distrib]
  | mul_X f n hf =>
    have h : evalAtDual (f * X n) x v = evalAtDual f x v * dualLift (x n) (v n) := by
      simp [evalAtDual, eval₂_mul, eval₂_X]
    rw [h, snd_mul, fst_dualLift, snd_dualLift, smul_eq_mul, op_smul_eq_mul, evalAtDual_fst, hf]
    have hp (i : σ) : eval x (pderiv i (X n)) = if i = n then 1 else 0 := by
      by_cases he : i = n
      · simp [he]
      · simp [he, pderiv_X_of_ne (Ne.symm he)]
    simp only [pderiv_mul, map_add, map_mul, eval_X, hp, mul_add, Finset.sum_add_distrib]
    have h1 : (∑ i, v i * (eval x (pderiv i f) * x n)) =
        (∑ i, v i * eval x (pderiv i f)) * x n := by
      simp [Finset.sum_mul, mul_assoc]
    have h2 : (∑ i, v i * (eval x f * (if i = n then 1 else 0))) = v n * eval x f := by
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [h1, h2]
    ring

theorem eval₂_eq_zero_of_partials [Fintype σ] (f : MvPolynomial σ K)
    (x : σ → DualNumber K)
    (hf : eval (fun i => (x i).fst) f = 0)
    (hd : ∀ i, eval (fun j => (x j).fst) (pderiv i f) = 0) :
    eval₂ (inlHom K K) x f = 0 := by
  have he : eval₂ (inlHom K K) x f =
      evalAtDual f (fun i => (x i).fst) (fun i => (x i).snd) := by
    unfold evalAtDual
    congr
    funext i
    exact (inl_fst_add_inr_snd_eq (x i)).symm
  rw [he]
  apply TrivSqZeroExt.ext
  · simpa using hf
  · simp [evalAtDual_snd, hd]

end

end Mumford.Cubic
