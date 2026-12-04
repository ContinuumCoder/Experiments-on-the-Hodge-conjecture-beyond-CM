import MumfordUpstream.MumfordClassicalActiveWeil

/-! # The target Hodge lines of decomposable native corestriction words -/

namespace Mumford.QuaternionHodgeStructure

open Module Matrix OAI.AlgebraicGeometry.ComplexMultiplication
open WeightOne.CM Mumford.AbelianPowerHodge Mumford.HodgeCircle
open Mumford.PowerTensorCoordinates (factorwiseAction factorwiseAction_repr)
open Mumford.QuaternionTriple

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The decomposable tensor in the native quaternion word coordinates. -/
def nativeDecomposableWord (d : Basis Word ℂ V) (x : Fin 3 → Fin 2 → ℂ) : V :=
  d.equivFun.symm (fun w => ∏ i, x i (w i))

theorem factorwiseAction_nativeDecomposableWord (d : Basis Word ℂ V)
    (M : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (x : Fin 3 → Fin 2 → ℂ) :
    factorwiseAction (singleWordBasis d) M (nativeDecomposableWord d x) =
      nativeDecomposableWord d (fun i => (M i).mulVec (x i)) := by
  classical
  apply d.equivFun.injective
  funext w
  let y := nativeDecomposableWord d x
  have hy (u : Word) : d.repr y u = ∏ i, x i (u i) := by
    change d.equivFun (d.equivFun.symm _) u = _
    rw [LinearEquiv.apply_symm_apply]
  have h := factorwiseAction_repr (singleWordBasis d) M y () w
  change d.equivFun (factorwiseAction (singleWordBasis d) M y) w =
      ∑ u : Word, (∏ i, M i (w i) (u i)) * d.repr y u at h
  rw [h]
  change (∑ u : Word, (∏ i, M i (w i) (u i)) * d.repr y u) =
      d.equivFun (d.equivFun.symm _) w
  rw [LinearEquiv.apply_symm_apply]
  simp only [Matrix.mulVec, dotProduct]
  simp_rw [hy, ← Finset.prod_mul_distrib]
  simp_rw [Fintype.prod_sum]

private theorem product_oneFactorMatrix_eigenvalue (active : Fin 3)
    (M : Matrix (Fin 2) (Fin 2) ℂ) (x : Fin 3 → Fin 2 → ℂ) (t : ℂ)
    (ht : M.mulVec (x active) = t • x active) (w : Word) :
    (∏ i, (oneFactorMatrix active M i).mulVec (x i) (w i)) =
      t * ∏ i, x i (w i) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ active),
    ← Finset.mul_prod_erase Finset.univ (fun i => x i (w i)) (Finset.mem_univ active)]
  have hp : (∏ i ∈ Finset.univ.erase active, (oneFactorMatrix active M i).mulVec (x i) (w i)) =
      ∏ i ∈ Finset.univ.erase active, x i (w i) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [oneFactorMatrix, if_neg (Finset.ne_of_mem_erase hi).symm, Matrix.one_mulVec]
  rw [hp]
  simp [oneFactorMatrix, ht, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- The active eigenvalue determines the target Hodge type of a
decomposable word in the original fourfold's actual marking. -/
theorem nativeDecomposableWord_mem_type {U : Type*} [AddCommGroup U] [Module ℚ U]
    (H : WeightOneHodgeStructure U) (d : Basis Word ℂ (Complexification U))
    (active : Fin 3) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hW : weightOneAction H (Units.mk0 Complex.I Complex.I_ne_zero) =
      factorwiseAction (singleWordBasis d) (oneFactorMatrix active M))
    (x : Fin 3 → Fin 2 → ℂ) (s : Bool)
    (hx : M.mulVec (x active) = (if s then Complex.I else -Complex.I) • x active) (a : ℂ) :
    a • nativeDecomposableWord d x ∈ if s then H.holomorphic else H.antiholomorphic := by
  let t := if s then Complex.I else -Complex.I
  have he : weightOneAction H (Units.mk0 Complex.I Complex.I_ne_zero) (nativeDecomposableWord d x) =
      t • nativeDecomposableWord d x := by
    rw [hW, factorwiseAction_nativeDecomposableWord]
    apply d.equivFun.injective
    simp only [nativeDecomposableWord, LinearEquiv.apply_symm_apply, map_smul]
    funext w
    exact product_oneFactorMatrix_eigenvalue active M x t hx w
  cases s
  · apply Submodule.smul_mem
    exact (mem_antiholomorphic_iff_weil_i H _).mpr he
  · apply Submodule.smul_mem
    exact (mem_holomorphic_iff_weil_i H _).mpr he

#print axioms nativeDecomposableWord_mem_type

end

end Mumford.QuaternionHodgeStructure
