import MumfordUpstream.ProjectiveTateLefschetzPolarization

/-! Transport of primitive nonnegativity under a rational comparison. -/

namespace MumfordUpstream.PureHodgeTransport

open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

variable {V W A D F G : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  [AddCommGroup A] [Module ℚ A] [AddCommGroup D] [Module ℚ D]
  [AddCommGroup F] [Module ℚ F] [AddCommGroup G] [Module ℚ G]

/-- A comparison preserving the interior image, primitive kernel and
pairing up to positive scale transfers nonnegativity over `ℂ`. -/
theorem primitiveNonnegative_of_positive_similarity
    (B : LinearMap.BilinForm ℚ V) (C : LinearMap.BilinForm ℚ W)
    (a : A →ₗ[ℚ] V) (d : D →ₗ[ℚ] W)
    (L : V →ₗ[ℚ] F) (M : W →ₗ[ℚ] G)
    (e : V ≃ₗ[ℚ] W) (m : A →ₗ[ℚ] D) (l : F →ₗ[ℚ] G)
    (hA : e.toLinearMap.comp a = d.comp m) (hL : M.comp e.toLinearMap = l.comp L)
    (scale : ℚ) (hs : 0 < scale)
    (hB : pullbackRationalPairing C e.toLinearMap = scale • B)
    (hC : ∀ z ∈ (d.baseChange ℂ).range, M.baseChange ℂ z = 0 →
      0 ≤ (C.baseChange ℂ (conjugate W z) z).re) :
    ∀ x ∈ (a.baseChange ℂ).range, L.baseChange ℂ x = 0 →
      0 ≤ (B.baseChange ℂ (conjugate V x) x).re := by
  intro x hx hLx
  let y := e.toLinearMap.baseChange ℂ x
  have hy : y ∈ (d.baseChange ℂ).range := by
    obtain ⟨z,hz⟩ := hx
    refine ⟨m.baseChange ℂ z,?_⟩
    have h := congrArg (LinearMap.baseChange ℂ) hA
    simp only [LinearMap.baseChange_comp] at h
    exact (DFunLike.congr_fun h z).symm.trans (congrArg (e.toLinearMap.baseChange ℂ) hz)
  have hMy : M.baseChange ℂ y = 0 := by
    have h := congrArg (LinearMap.baseChange ℂ) hL
    simp only [LinearMap.baseChange_comp] at h
    calc
      M.baseChange ℂ y = l.baseChange ℂ (L.baseChange ℂ x) := DFunLike.congr_fun h x
      _ = 0 := by rw [hLx,map_zero]
  have hp := hC y hy hMy
  change 0 ≤ (C.baseChange ℂ (conjugate W (e.toLinearMap.baseChange ℂ x))
    (e.toLinearMap.baseChange ℂ x)).re at hp
  rw [← baseChange_conjugate,← pullbackRationalPairing_baseChange,hB] at hp
  have hScale : (scale • B).baseChange ℂ (conjugate V x) x =
      (scale : ℂ) * B.baseChange ℂ (conjugate V x) x := by
    rw [Mumford.Betti.rationalBilinearForm_baseChange_smul, Algebra.smul_def]
    rfl
  rw [hScale,Complex.mul_re,Complex.ratCast_re,Complex.ratCast_im,zero_mul,sub_zero] at hp
  exact nonneg_of_mul_nonneg_right hp (by exact_mod_cast hs : (0 : ℝ) < (scale : ℝ))

#print axioms primitiveNonnegative_of_positive_similarity

end
end MumfordUpstream.PureHodgeTransport
