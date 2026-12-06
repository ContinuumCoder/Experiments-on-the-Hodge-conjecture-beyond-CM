import MumfordUpstream.CubicBranchTangentOpen
import MumfordUpstream.CubicBranchIntegralOpen
import MumfordUpstream.CubicDivisorIntegral

/-! Common principal parameter lines for the compact family and
the tangent parametrizations. -/

namespace MumfordUpstream.CubicAmbientTopology

open Set MvPolynomial
open Mumford.CubicPlaneConfiguration Mumford.CubicDivisorTransition
open CubicAlgebraicDivisorGlobal CubicCompactAffineChart CubicWitnessIrreducible

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

private abbrev C (t : CubicBranchParameter) := coefficients t.rows t.gamma

/-- The fibre conditions used by the strict compact family and by the
tangent parametrization of the original cubic. -/
def CertifiedCubicTangentFibre (t : CubicBranchParameter) : Prop :=
  Function.Injective t.points ∧ t.toPlaneParameter ∈ certifiedCubicPlaneParameters ∧
  cubicProjectiveJacobianLocus (C t) = range (movingSectionAmbientPoint t.rows t.gamma) ∧
  AlgebraicGeometry.IsIntegral (cubicDivisorScheme (C t)) ∧ (C t).a6.f ≠ 0 ∧
  ∃ χ : CompactAffineRingAt (C t) false →ₐ[ℂ] ℂ, χ (finiteTangentOpenEquation (C t)) ≠ 0

private theorem isPathConnected_polynomial_nonvanishing (f : Polynomial ℂ) (h : f ≠ 0) :
    IsPathConnected {s : ℂ | f.eval s ≠ 0} := by
  classical
  let B : Set ℂ := f.roots.toFinset
  have hB : B.Finite := f.roots.toFinset.finite_toSet
  have hEq : {s : ℂ | f.eval s ≠ 0} = Bᶜ := by
    ext s
    change f.eval s ≠ 0 ↔ s ∉ f.roots.toFinset
    rw [Multiset.mem_toFinset,Polynomial.mem_roots h]
    rfl
  rw [hEq]
  apply hB.countable.isPathConnected_compl_of_one_lt_rank
  rw [← Module.finrank_eq_rank,Complex.finrank_real_complex]
  norm_num

/-- The curve used to compare the witness with a target parameter has
only certified, integral fibres with a nonempty tangent chart. -/
theorem exists_branchLine_principalOpen_with_tangentCharts :
    ∃ d : MvPolynomial CubicBranchParameterIndex ℂ, d ≠ 0 ∧
      ∀ q : CubicBranchParameter, eval q d ≠ 0 →
        ∃ f : Polynomial ℂ, f.eval 0 ≠ 0 ∧ f.eval 1 ≠ 0 ∧ IsPathConnected {s | f.eval s ≠ 0} ∧
          ∀ s, f.eval s ≠ 0 → CertifiedCubicTangentFibre (branchLineFromWitness q s) := by
  obtain ⟨d,hd,hD⟩ := exists_absolute_branchTwoSection_Newton_principalOpen
  obtain ⟨a,ha,hA⟩ := exists_branchIntegralNewton_principalOpen
  obtain ⟨b,hb,hB⟩ := exists_absolute_branchTangent_principalOpen
  let e := a*b
  have hE : eval cubicWitnessBranchParameter e ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero ha hb
  have he : e ≠ 0 := fun hz => hE (hz ▸ map_zero _)
  refine ⟨d*e,mul_ne_zero hd he,fun q hq => ?_⟩
  have hq' : eval q d ≠ 0 ∧ eval q e ≠ 0 := by
    rwa [map_mul,mul_ne_zero_iff] at hq
  obtain ⟨g,hg₀,hg₁,_,hG⟩ := branchLine_has_certified_principalOpen d hD q hq'.1
  let f := g * branchLinePolynomial q e
  have h₀ : f.eval 0 ≠ 0 := by
    change (g * branchLinePolynomial q e).eval 0 ≠ 0
    rw [Polynomial.eval_mul,eval_branchLinePolynomial,branchLineFromWitness_zero]
    exact mul_ne_zero hg₀ hE
  have h₁ : f.eval 1 ≠ 0 := by
    change (g * branchLinePolynomial q e).eval 1 ≠ 0
    rw [Polynomial.eval_mul,eval_branchLinePolynomial,branchLineFromWitness_one]
    exact mul_ne_zero hg₁ hq'.2
  have hf : f ≠ 0 := by
    intro hz
    rw [hz,Polynomial.eval_zero] at h₀
    exact h₀ rfl
  refine ⟨f,h₀,h₁,isPathConnected_polynomial_nonvanishing f hf,fun s hs => ?_⟩
  let t := branchLineFromWitness q s
  change (g * branchLinePolynomial q (a*b)).eval s ≠ 0 at hs
  rw [Polynomial.eval_mul,eval_branchLinePolynomial,map_mul,mul_ne_zero_iff,mul_ne_zero_iff] at hs
  obtain ⟨hP,hCert,hJ⟩ := hG s hs.1
  have hIrred := ((hA t).mp hs.2.1).2.2
  obtain ⟨_,hA6,χ,hχ⟩ := hB t hs.2.2
  have hI := cubicDivisorScheme_isIntegral_of_chartQuotients (C t)
    (fun j => chartHomogeneousQuotient_isDomain_of_test _ j (hIrred j))
  exact ⟨hP,hCert,hJ,hI,hA6,χ,hχ⟩

#print axioms exists_branchLine_principalOpen_with_tangentCharts

end
end MumfordUpstream.CubicAmbientTopology
