import OAI.AlgebraicGeometry.AbelianVariety.HodgeCharacters

/-! # Distinguishing the two geometric types of the normalized cube -/

namespace Mumford

open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.AlgebraicGeometry.AbelianVariety.HodgeCharacters.Constructions.ExteriorCohomology
open OAI.Analysis.DifferentialForms.Manifold.Bidegree

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The two pure components are separated by the actual cohomological
Weil operator evaluated at the imaginary unit. -/
theorem abelian_fifth_hodge_types_disjoint (A : AbelianVariety) :
    Disjoint (A.variety.pureBettiSubspace 3 2) (A.variety.pureBettiSubspace 2 3) := by
  apply Submodule.disjoint_def.mpr
  intro x hx hy
  let z := Units.mk0 Complex.I Complex.I_ne_zero
  have h₁ := (pureBetti_iff_scalarAction A 3 2 x).mp hx z
  have h₂ := (pureBetti_iff_scalarAction A 2 3 x).mp hy z
  have h₁' : bidegreeCharacter 3 2 z = Complex.I := by
    change Complex.I ^ 3 * (star Complex.I) ^ 2 = Complex.I
    simp [pow_succ', Complex.I_mul_I, mul_assoc]
  have h₂' : bidegreeCharacter 2 3 z = -Complex.I := by
    change Complex.I ^ 2 * (star Complex.I) ^ 3 = -Complex.I
    simp [pow_succ', Complex.I_mul_I, mul_assoc]
  have he : Complex.I • x = (-Complex.I) • x := by
    rw [h₁'] at h₁
    rw [h₂'] at h₂
    exact h₁.symm.trans h₂
  have hz : (Complex.I - (-Complex.I)) • x = 0 := by
    rw [sub_smul, he, sub_self]
  refine (smul_eq_zero.mp hz).resolve_left ?_
  intro h
  have hi := congrArg Complex.im h
  norm_num at hi

#print axioms abelian_fifth_hodge_types_disjoint

end

end Mumford
