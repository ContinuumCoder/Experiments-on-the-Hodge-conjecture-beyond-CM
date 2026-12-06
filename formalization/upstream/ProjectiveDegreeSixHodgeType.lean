import MumfordUpstream.ProjectiveMiddleHodgeOrthogonality
import MumfordUpstream.ComplementaryComplexCup

/-! On a projective fourfold whose degree-two cohomology is of type
(1,1), Poincaré duality makes degree six of type (3,3). -/

namespace Mumford.Betti

open CategoryTheory
open Mumford.Betti.ComplementaryComplexCup
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.CohomologyBaseChange.CM
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.Decomposition.CM.Abelian
open OAI.AlgebraicTopology.Cohomology.Singular.RationalComplex
open OAI.Analysis.HodgeTheory.Decomposition.Core.Constructions
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

theorem projectiveDegreeTwo_hodgePiece_eq_top
    (W : Variety) (hT : W.rationalHodgeClasses 1 = ⊤) :
    hodgePiece W.presentation 2 ⟨(1,1),rfl⟩ = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨a,rfl⟩ := (bettiComplexificationEquiv W 2).surjective x
  let F := bettiComplexificationEquiv W 2
  let D := hodgePiece W.presentation 2 ⟨(1,1),rfl⟩
  change F a ∈ D
  induction a using TensorProduct.inductionOn with
  | tmul c a =>
    have ha : a ∈ W.rationalHodgeClasses 1 := hT.symm ▸ Submodule.mem_top
    let b : W.complexCohomology 2 := W.rationalCohomologyInclusion 2 a
    have hB : b ∈ D := (hodgePiece_mem_iff_native W 2 ⟨(1,1),rfl⟩ b).mpr ha
    change singularCohomologyComplexification _ 2 (c ⊗ₜ[ℚ] a) ∈ D
    rw [singularCohomologyComplexification_tmul]
    exact D.smul_mem c hB
  | add a b ha hb =>
    rw [map_add]
    exact D.add_mem (ha Submodule.mem_top) (hb Submodule.mem_top)

theorem projectiveFourfold_degreeSix_offDiagonal_eq_bot
    (W : Variety) (hW : W.complexDimension = 4) (hT : W.rationalHodgeClasses 1 = ⊤)
    (i : Bidegree 6) (hi : i.val.1 ≠ i.val.2) :
    hodgePiece W.presentation 6 i = ⊥ := by
  apply le_antisymm _ bot_le
  intro a ha
  apply (Submodule.mem_bot ℂ).mpr
  have hd : 6 + 2 = 2 * W.complexDimension := by rw [hW]
  apply eq_zero_of_forall_complementaryComplexCup_eq_zero W 6 2 hd a
  intro b
  let j : Bidegree 2 := ⟨(1,1),rfl⟩
  have hb : b ∈ hodgePiece W.presentation 2 j :=
    (projectiveDegreeTwo_hodgePiece_eq_top W hT).ge Submodule.mem_top
  exact projectiveComplementaryCup_eq_zero W 6 2 hd i j (fun eq => hi (Nat.add_right_cancel eq))
    a b ha hb

#print axioms projectiveDegreeTwo_hodgePiece_eq_top
#print axioms projectiveFourfold_degreeSix_offDiagonal_eq_bot

end
end Mumford.Betti
