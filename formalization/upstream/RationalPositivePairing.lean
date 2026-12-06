import MumfordUpstream.PureHodgeImage
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! A rational dot product is Hermitian positive after complexification. -/

namespace MumfordUpstream.PureHodgeTransport

open Module
open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {V I : Type*} [AddCommGroup V] [Module ℚ V] [Fintype I]

def rationalDotProduct (b : Basis I ℚ V) : LinearMap.BilinForm ℚ V :=
  ∑ i, (b.coord i).smulRight (b.coord i)

theorem rationalDotProduct_apply (b : Basis I ℚ V) (x y : V) :
    rationalDotProduct b x y = ∑ i, b.repr x i * b.repr y i := by
  simp only [rationalDotProduct,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.smul_apply,
    Basis.coord_apply,smul_eq_mul]

theorem rationalDotProduct_symm (b : Basis I ℚ V) : (rationalDotProduct b).IsSymm := by
  constructor
  intro x y
  simp only [rationalDotProduct_apply,mul_comm (b.repr x _)]

theorem rationalDotProduct_baseChange (b : Basis I ℚ V) (x y : ℂ ⊗[ℚ] V) :
    (rationalDotProduct b).baseChange ℂ x y =
      ∑ i, (b.baseChange ℂ).repr x i * (b.baseChange ℂ).repr y i := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    induction y using TensorProduct.inductionOn with
    | tmul c y =>
      rw [LinearMap.BilinForm.baseChange_tmul,rationalDotProduct_apply]
      simp only [Basis.baseChange_repr_tmul, Algebra.smul_def,map_sum,map_mul,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    | add y z hy hz => simp only [map_add,Finsupp.add_apply,hy,hz,mul_add,Finset.sum_add_distrib]
  | add x z hx hz =>
    simp only [map_add,LinearMap.add_apply,Finsupp.add_apply,hx,hz,add_mul,Finset.sum_add_distrib]

theorem rationalBasis_conjugate_repr (b : Basis I ℚ V) (x : ℂ ⊗[ℚ] V) (i : I) :
    (b.baseChange ℂ).repr (conjugate V x) i = star ((b.baseChange ℂ).repr x i) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x => simp [conjugate_tmul,Basis.baseChange_repr_tmul,Algebra.smul_def]
  | add x z hx hz => simp only [map_add,Finsupp.add_apply,hx,hz,star_add]

theorem rationalDotProduct_conjugate_real (b : Basis I ℚ V) (x : ℂ ⊗[ℚ] V) :
    ((rationalDotProduct b).baseChange ℂ (conjugate V x) x).re =
      ∑ i, Complex.normSq ((b.baseChange ℂ).repr x i) := by
  rw [rationalDotProduct_baseChange]
  simp only [rationalBasis_conjugate_repr]
  change Complex.reLm (∑ i, star ((b.baseChange ℂ).repr x i) * (b.baseChange ℂ).repr x i) = _
  rw [map_sum Complex.reLm]
  exact Finset.sum_congr rfl (fun i _ => by
    let z := (b.baseChange ℂ).repr x i
    change Complex.reLm (starRingEnd ℂ z * z) = Complex.normSq z
    rw [mul_comm,Complex.mul_conj]
    rfl)

theorem rationalDotProduct_conjugate_nonneg (b : Basis I ℚ V) (x : ℂ ⊗[ℚ] V) :
    0 ≤ ((rationalDotProduct b).baseChange ℂ (conjugate V x) x).re := by
  rw [rationalDotProduct_conjugate_real]
  exact Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _)

theorem rationalDotProduct_conjugate_pos (b : Basis I ℚ V) {x : ℂ ⊗[ℚ] V} (hx : x ≠ 0) :
    0 < ((rationalDotProduct b).baseChange ℂ (conjugate V x) x).re := by
  have hex : ∃ i, (b.baseChange ℂ).repr x i ≠ 0 := by
    by_contra! h
    apply hx
    apply (b.baseChange ℂ).repr.injective
    ext i
    exact (h i).trans (by simp)
  obtain ⟨i,hi⟩ := hex
  rw [rationalDotProduct_conjugate_real]
  exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _) ⟨i,Finset.mem_univ i,Complex.normSq_pos.mpr hi⟩

#print axioms rationalDotProduct_conjugate_pos

end
end MumfordUpstream.PureHodgeTransport
