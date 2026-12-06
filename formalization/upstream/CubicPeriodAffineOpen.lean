import MumfordUpstream.CubicPeriodBranchSlice
import Mumford.CyclicPeriodDifferentialMatrix
import Mumford.BallPeriods
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! Openness on the actual fixed-three slice once the differential of
the marked period map is identified with the residue matrix. -/

namespace MumfordUpstream.CubicAmbientTopology

open Set Topology MvPolynomial
open Mumford.CyclicPeriodField

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem continuous_slice_eval (d : MvPolynomial (Fin 5) ℂ) :
    Continuous (fun x : Fin 5 → ℂ => eval x d) := by
  induction d using MvPolynomial.induction_on with
  | C c => simpa only [eval_C] using (continuous_const : Continuous (fun _ : Fin 5 → ℂ => c))
  | add p q hp hq => simpa only [map_add,Pi.add_def] using hp.add hq
  | mul_X p i hp => simpa only [map_mul,eval_X,Pi.mul_def] using hp.mul (continuous_apply i)

private theorem continuous_radiusSq : Continuous (Mumford.BallPeriods.radiusSq (ι := Fin 5)) := by
  unfold Mumford.BallPeriods.radiusSq
  exact continuous_finsetSum _ fun i _ => Complex.continuous_normSq.comp (continuous_apply i)

/-- The inverse-function step uses the exact residue transpose as its
differential input at the represented configuration. -/
theorem exists_open_period_image_on_good_slice
    (a : Fin 3 → ℂ) (lambdaValue : ℂ) (d : MvPolynomial (Fin 5) ℂ)
    (x₀ : Fin 5 → ℂ) (hx₀ : eval x₀ d ≠ 0)
    (hp : Function.Injective (fixedBranchSlice a lambdaValue x₀).points)
    (period : (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (hDerivative : HasStrictFDerivAt period
      ((periodJacobianModel (fixedBranchSlice a lambdaValue x₀).points hp).toContinuousLinearEquiv.toContinuousLinearMap) x₀)
    (hBall : Mumford.BallPeriods.radiusSq (period x₀) < 1) :
    ∃ V : Set (Fin 5 → ℂ), IsOpen V ∧ period x₀ ∈ V ∧
      ∀ y ∈ V, Mumford.BallPeriods.radiusSq y < 1 ∧
        ∃ x : Fin 5 → ℂ, eval x d ≠ 0 ∧ period x = y := by
  let e := hDerivative.toOpenPartialHomeomorph period
  have hx : x₀ ∈ e.source := hDerivative.mem_toOpenPartialHomeomorph_source
  let U : Set (Fin 5 → ℂ) := {x | eval x d ≠ 0} ∩ e.source
  have hU : IsOpen U := (isOpen_ne_fun (continuous_slice_eval d) continuous_const).inter e.open_source
  have hI : IsOpen (e '' U) := e.isOpen_image_of_subset_source hU inter_subset_right
  let B : Set (Fin 5 → ℂ) := {y | Mumford.BallPeriods.radiusSq y < 1}
  have hB : IsOpen B := isOpen_lt continuous_radiusSq continuous_const
  refine ⟨(e '' U) ∩ B,hI.inter hB,⟨⟨x₀,⟨hx₀,hx⟩,rfl⟩,hBall⟩,?_⟩
  rintro y ⟨⟨x,⟨hx',_⟩,rfl⟩,hy⟩
  exact ⟨hy,x,hx',rfl⟩

#print axioms exists_open_period_image_on_good_slice

end

end MumfordUpstream.CubicAmbientTopology
