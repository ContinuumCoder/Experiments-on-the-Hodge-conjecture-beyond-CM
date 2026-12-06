import MumfordUpstream.PureHodgeImage

/-! Polarization from a finite splitting whose signed summands have
nonnegative Hermitian pairings on each Hodge type. -/

namespace MumfordUpstream.PureHodgeTransport

open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {I : Type*} [Fintype I]

private theorem baseChange_sum_apply (B : I → LinearMap.BilinForm ℚ V)
    (x y : ℂ ⊗[ℚ] V) :
    (∑ i, B i).baseChange ℂ x y = ∑ i, (B i).baseChange ℂ x y := by
  induction x using TensorProduct.inductionOn with
  | tmul a u =>
    induction y using TensorProduct.inductionOn with
    | tmul b v =>
      simp only [LinearMap.BilinForm.baseChange_tmul, LinearMap.sum_apply, Finset.sum_smul]
    | add y z hy hz =>
      simp only [map_add,hy,hz,Finset.sum_add_distrib]
  | add x z hx hz =>
    simp only [map_add,LinearMap.add_apply,hx,hz,Finset.sum_add_distrib]

/-- The signed rational forms need only have one strictly positive
contribution on each nonzero vector of a single Hodge type. -/
def purePolarizationOfPositivePieces {n : ℕ} (H : Pure V n)
    (B : I → LinearMap.BilinForm ℚ V) (phase : ℕ × ℕ → ℂ)
    (hSymm : ∀ i, (B i).IsSymm)
    (hAdj : ∀ i k x y,
      (B i).baseChange ℂ (pureProjector H k x) y =
        (B i).baseChange ℂ x (pureProjector H k.swap y))
    (hNonneg : ∀ i (k : ℕ × ℕ) {x : ℂ ⊗[ℚ] V}, x ∈ H.piece k.1 k.2 →
      0 ≤ (phase k * (B i).baseChange ℂ (conjugate V x) x).re)
    (hPositive : ∀ (k : ℕ × ℕ) {x : ℂ ⊗[ℚ] V}, x ∈ H.piece k.1 k.2 → x ≠ 0 →
      ∃ i, 0 < (phase k * (B i).baseChange ℂ (conjugate V x) x).re) :
    PurePolarization H where
  form := ∑ i, B i
  reflexive := by
    intro x y h
    have hxy : (∑ i, B i) y x = (∑ i, B i) x y := by
      simp only [LinearMap.sum_apply]
      exact Finset.sum_congr rfl (fun i _ => (hSymm i).eq y x)
    exact hxy.trans h
  projector_adjoint := by
    intro k x y
    rw [baseChange_sum_apply,baseChange_sum_apply]
    exact Finset.sum_congr rfl (fun i _ => hAdj i k x y)
  conjugate_nonzero := by
    intro k x hx hne hz
    obtain ⟨i,hi⟩ := hPositive k hx hne
    have h : 0 < ∑ j, (phase k * (B j).baseChange ℂ (conjugate V x) x).re :=
      Finset.sum_pos' (fun j _ => hNonneg j k hx) ⟨i,Finset.mem_univ i,hi⟩
    have he := congrArg (fun w : ℂ => (phase k * w).re) hz
    change Complex.reLm (phase k * (∑ j, B j).baseChange ℂ (conjugate V x) x) =
      Complex.reLm (phase k * 0) at he
    rw [baseChange_sum_apply,Finset.mul_sum,map_sum,mul_zero,map_zero] at he
    exact (ne_of_gt h) he

#print axioms purePolarizationOfPositivePieces

end
end MumfordUpstream.PureHodgeTransport
