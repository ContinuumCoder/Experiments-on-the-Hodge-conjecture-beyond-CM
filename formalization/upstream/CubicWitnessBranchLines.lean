import MumfordUpstream.CubicBranchCertifiedZariski
import MumfordUpstream.CubicFamilyHodgeType
import Mathlib.Analysis.Convex.PathConnected

/-! A line through the explicit witness and any certified branch point
meets the bad locus only at finitely many parameters. Its zero parameter
is retained using the independent calculation at the witness. -/

namespace MumfordUpstream.CubicAmbientTopology

open Set MvPolynomial
open Mumford.Cubic Mumford.CubicPlaneConfiguration

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

def branchLineFromWitness (q : CubicBranchParameter) (s : ℂ) : CubicBranchParameter :=
  fun k => cubicWitnessBranchParameter k + s * (q k - cubicWitnessBranchParameter k)

@[simp]
theorem branchLineFromWitness_zero (q : CubicBranchParameter) :
    branchLineFromWitness q 0 = cubicWitnessBranchParameter := by
  funext k
  simp [branchLineFromWitness]

@[simp]
theorem branchLineFromWitness_one (q : CubicBranchParameter) : branchLineFromWitness q 1 = q := by
  funext k
  simp [branchLineFromWitness,add_sub_cancel]

def branchLinePolynomial (q : CubicBranchParameter) :
    MvPolynomial CubicBranchParameterIndex ℂ →+* Polynomial ℂ :=
  eval₂Hom Polynomial.C (fun k => Polynomial.C (cubicWitnessBranchParameter k) +
    Polynomial.X * Polynomial.C (q k - cubicWitnessBranchParameter k))

theorem eval_branchLinePolynomial (q : CubicBranchParameter) (s : ℂ)
    (f : MvPolynomial CubicBranchParameterIndex ℂ) :
    (branchLinePolynomial q f).eval s = eval (branchLineFromWitness q s) f := by
  have h : (Polynomial.evalRingHom s).comp (branchLinePolynomial q) = eval (branchLineFromWitness q s) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp [branchLinePolynomial]
    · intro k
      simp [branchLinePolynomial,branchLineFromWitness]
  exact DFunLike.congr_fun h f

private theorem witnessBranch_good :
    Function.Injective cubicWitnessBranchParameter.points ∧
      cubicWitnessBranchParameter.toPlaneParameter ∈ certifiedCubicPlaneParameters ∧
      cubicProjectiveJacobianLocus (coefficients cubicWitnessBranchParameter.rows cubicWitnessBranchParameter.gamma) =
        range (movingSectionAmbientPoint cubicWitnessBranchParameter.rows cubicWitnessBranchParameter.gamma) := by
  obtain ⟨U,_,hU,hG⟩ := exists_open_branchTwoSectionNeighborhood
  obtain ⟨hPoints,hCert,hJ⟩ := hG _ hU
  refine ⟨hPoints,hCert,le_antisymm hJ ?_⟩
  obtain ⟨h₀,h₁,hA⟩ := branchPlaneRows_chart_pivots _ hPoints _
  rintro _ ⟨j,rfl⟩
  exact movingSectionAmbientPoint_mem_projectiveJacobian _ _ h₀ hA j

/-- The good parameters on the witness line include an algebraic deleted
finite complement containing zero and one. The sign action is independent
of this restriction, since it is the same ambient involution in every fibre. -/
theorem branchLine_has_certified_connectedOpen
    (d : MvPolynomial CubicBranchParameterIndex ℂ)
    (hD : ∀ t : CubicBranchParameter, eval t d ≠ 0 → Function.Injective t.points ∧
      t.toPlaneParameter ∈ certifiedCubicPlaneParameters ∧
      cubicProjectiveJacobianLocus (coefficients t.rows t.gamma) = range (movingSectionAmbientPoint t.rows t.gamma))
    (q : CubicBranchParameter) (hq : eval q d ≠ 0) :
    ∃ bad : Set ℂ, bad.Finite ∧ (0 : ℂ) ∉ bad ∧ (1 : ℂ) ∉ bad ∧ IsPathConnected badᶜ ∧
      ∀ s ∉ bad, let t := branchLineFromWitness q s
        Function.Injective t.points ∧ t.toPlaneParameter ∈ certifiedCubicPlaneParameters ∧
          cubicProjectiveJacobianLocus (coefficients t.rows t.gamma) = range (movingSectionAmbientPoint t.rows t.gamma) := by
  classical
  let f := branchLinePolynomial q d
  have hf : f ≠ 0 := by
    intro h
    apply hq
    rw [← branchLineFromWitness_one q,← eval_branchLinePolynomial]
    change f.eval 1 = 0
    rw [h,Polynomial.eval_zero]
  let roots : Set ℂ := f.roots.toFinset
  let bad := roots \ {0}
  have hFin : bad.Finite := f.roots.toFinset.finite_toSet.subset sdiff_subset
  have h0 : (0 : ℂ) ∉ bad := fun h => h.2 rfl
  have h1 : (1 : ℂ) ∉ bad := by
    intro h
    apply hq
    have hR : (1 : ℂ) ∈ f.roots.toFinset := h.1
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf] at hR
    rw [← branchLineFromWitness_one q,← eval_branchLinePolynomial]
    exact hR
  have hRank : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank,Complex.finrank_real_complex]
    norm_num
  refine ⟨bad,hFin,h0,h1,hFin.countable.isPathConnected_compl_of_one_lt_rank hRank,?_⟩
  intro s hs
  by_cases h : s = 0
  · subst s
    simpa only [branchLineFromWitness_zero] using witnessBranch_good
  apply hD
  intro hz
  apply hs
  refine ⟨?_,h⟩
  change s ∈ f.roots.toFinset
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hf]
  exact (eval_branchLinePolynomial q s d).trans hz

#print axioms branchLine_has_certified_connectedOpen

end
end MumfordUpstream.CubicAmbientTopology
