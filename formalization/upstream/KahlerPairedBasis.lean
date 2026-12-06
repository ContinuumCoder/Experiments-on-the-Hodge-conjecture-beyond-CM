import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! A real paired basis adapted to a positive Hermitian metric. -/

namespace Mumford.Betti

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

private theorem complex_smul_eq_two_real {E : Type*}
    [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
    (c : ℂ) (v : E) : c • v = c.re • v + c.im • (Complex.I • v) := by
  rw [← algebraMap_smul ℂ c.re v, ← algebraMap_smul ℂ c.im (Complex.I • v)]
  change c • v = (c.re : ℂ) • v + (c.im : ℂ) • (Complex.I • v)
  rw [← mul_smul, ← add_smul, Complex.re_add_im]

@[instance_reducible]
private def kahlerInnerCore {E : Type*}
    [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
    (g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hSym : ∀ u v, g u v = g v u)
    (hPos : ∀ u, u ≠ 0 → 0 < g u u)
    (hJ : ∀ u v, g (Complex.I • u) v = -g u (Complex.I • v)) :
    InnerProductSpace.Core ℂ E where
  inner x y := ⟨g x y, -g x (Complex.I • y)⟩
  conj_inner_symm x y := by
    apply Complex.ext
    · exact hSym y x
    · change -(-g y (Complex.I • x)) = -g x (Complex.I • y)
      rw [neg_neg, hSym y _, hJ]
  re_inner_nonneg x := by
    change 0 ≤ g x x
    by_cases hx : x = 0
    · simp [hx]
    · exact (hPos x hx).le
  add_left x y z := by
    apply Complex.ext
    · change g (x + y) z = g x z + g y z
      simp
    · change -g (x + y) (Complex.I • z) = -g x (Complex.I • z) + -g y (Complex.I • z)
      simp [add_comm]
  smul_left x y r := by
    have hJJ : g (Complex.I • x) (Complex.I • y) = g x y := by
      rw [hJ, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, neg_neg]
    apply Complex.ext
    · change g (r • x) y = r.re * g x y - (-r.im) * (-g x (Complex.I • y))
      rw [complex_smul_eq_two_real]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hJ]
      ring
    · change -g (r • x) (Complex.I • y) = r.re * (-g x (Complex.I • y)) + (-r.im) * g x y
      rw [complex_smul_eq_two_real]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hJJ]
      ring
  definite x hx := by
    by_contra hn
    exact (ne_of_gt (hPos x hn)) (congrArg Complex.re hx)

/-- A compatible positive tangent metric admits a real orthonormal
basis formed by vectors and their images under multiplication by I. -/
theorem exists_kahlerPairedBasis {E : Type*}
    [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    (g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hSym : ∀ u v, g u v = g v u) (hPos : ∀ u, u ≠ 0 → 0 < g u u)
    (hJ : ∀ u v, g (Complex.I • u) v = -g u (Complex.I • v)) :
    ∃ B : Module.Basis (Fin (Module.finrank ℂ E) × Fin 2) ℝ E,
      (∀ i, B (i, 1) = Complex.I • B (i, 0)) ∧
      ∀ i j, g (B i) (B j) = if i = j then 1 else 0 := by
  classical
  let C := kahlerInnerCore g hSym hPos hJ
  let : InnerProductSpace.Core ℂ E := C
  let : NormedAddCommGroup E := C.toNormedAddCommGroup
  let : InnerProductSpace ℂ E := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ E)
  let e := stdOrthonormalBasis ℂ E
  let b := Complex.basisOneI.smulTower e.toBasis
  let B := b.reindex (Equiv.prodComm _ _)
  have hB (i : Fin (Module.finrank ℂ E)) (j : Fin 2) : B (i, j) = Complex.basisOneI j • e i := by
    rw [Module.Basis.reindex_apply]
    exact Module.Basis.smulTower_apply ..
  refine ⟨B, ?_, ?_⟩
  · intro i
    rw [hB, hB]
    simp [Complex.basisOneI]
  · rintro ⟨i, a⟩ ⟨j, b⟩
    rw [hB, hB]
    change (inner ℂ (Complex.basisOneI a • e i) (Complex.basisOneI b • e j)).re = _
    rw [inner_smul_left, inner_smul_right, (orthonormal_iff_ite.mp e.orthonormal)]
    fin_cases a <;> fin_cases b <;> by_cases hij : i = j <;> simp [Complex.basisOneI, hij]

#print axioms exists_kahlerPairedBasis

end
end Mumford.Betti
