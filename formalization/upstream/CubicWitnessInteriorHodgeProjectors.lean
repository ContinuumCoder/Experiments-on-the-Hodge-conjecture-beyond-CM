import MumfordUpstream.CubicWitnessInteriorHodgePairing
import MumfordUpstream.InteriorHodgeQuotient
import OAI.Analysis.HodgeTheory.Decomposition.Constructions
import OAI.Analysis.HodgeTheory.Decomposition.Projectors
import Mathlib.Algebra.DirectSum.Decomposition

/-! The canonical compact Hodge projections descend to the interior
quotient once the exceptional boundary kills the off-diagonal pieces. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective
open OAI.AlgebraicGeometry.ComplexMultiplication.CohomologyBaseChange.CM
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.Analysis.HodgeTheory.Decomposition.Definitions
open OAI.Analysis.HodgeTheory.Decomposition.Constructions
open InteriorHodgeQuotient
open scoped TensorProduct BigOperators

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

private def nativeHodgeProjection (Y : IntegralProjectiveVariety) (n : ℕ) (i : Bidegree n) :
    Module.End ℂ (Y.complexCohomology n) := by
  let H := hodgePiece Y.presentation n
  letI : DirectSum.Decomposition H := (hodge_decomposition_and_filtration Y.presentation n).1.chooseDecomposition
  exact (H i).subtype.comp ((DirectSum.component ℂ (Bidegree n) (fun j => ↥(H j)) i).comp
    (DirectSum.decomposeLinearEquiv H).toLinearMap)

private theorem nativeHodgeProjection_mem (Y : IntegralProjectiveVariety) (n : ℕ) (i : Bidegree n)
    (a : Y.complexCohomology n) : nativeHodgeProjection Y n i a ∈ hodgePiece Y.presentation n i := by
  unfold nativeHodgeProjection
  exact Subtype.property _

private theorem nativeHodgeProjections_sum (Y : IntegralProjectiveVariety) (n : ℕ) (a : Y.complexCohomology n) :
    ∑ i, nativeHodgeProjection Y n i a = a := by
  classical
  let H := hodgePiece Y.presentation n
  letI : DirectSum.Decomposition H := (hodge_decomposition_and_filtration Y.presentation n).1.chooseDecomposition
  let b := DirectSum.decompose H a
  change ∑ i, (b i : Y.complexCohomology n) = a
  rw [← DirectSum.sum_support_decompose H a]
  symm
  exact Finset.sum_subset (Finset.subset_univ b.support) (fun i _ hi => by
    rw [DFinsupp.notMem_support_iff.mp hi]
    rfl)

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hS : Smooth (witnessStrictStructure h₀ h₁ hA hdet D hD))

private abbrev V := witnessStrictProjectiveVariety h₀ h₁ hA hdet D hD hS
private abbrev H := ℂ ⊗[ℚ] (V h₀ h₁ hA hdet D hD hS).rationalCohomology 4
private abbrev e := bettiComplexificationEquiv (V h₀ h₁ hA hdet D hD hS) 4

def witnessStrictHodgeProjection (i : Bidegree 4) : Module.End ℂ (H h₀ h₁ hA hdet D hD hS) :=
  (e h₀ h₁ hA hdet D hD hS).symm.toLinearMap.comp
    ((nativeHodgeProjection (V h₀ h₁ hA hdet D hD hS) 4 i).comp
      (e h₀ h₁ hA hdet D hD hS).toLinearMap)

private abbrev P := witnessStrictHodgeProjection h₀ h₁ hA hdet D hD hS

theorem witnessStrictHodgeProjections_sum (a : H h₀ h₁ hA hdet D hD hS) :
    ∑ i, P h₀ h₁ hA hdet D hD hS i a = a := by
  let E := e h₀ h₁ hA hdet D hD hS
  apply E.injective
  rw [map_sum]
  simp only [E, P, witnessStrictHodgeProjection, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  exact nativeHodgeProjections_sum (V h₀ h₁ hA hdet D hD hS) 4 (E a)

theorem witnessStrictHodgeProjection_mem (i : Bidegree 4) (a : H h₀ h₁ hA hdet D hD hS) :
    e h₀ h₁ hA hdet D hD hS (P h₀ h₁ hA hdet D hD hS i a) ∈
      hodgePiece (V h₀ h₁ hA hdet D hD hS).presentation 4 i := by
  simp only [P, witnessStrictHodgeProjection, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  exact nativeHodgeProjection_mem _ _ _ _

private theorem complementary_of_index_sum (i j : Bidegree 4)
    (h : i.val.1 + j.val.1 = i.val.2 + j.val.2) : j = swapBidegree i := by
  apply Subtype.ext
  apply Prod.ext
  all_goals
    have hi := i.property
    have hj := j.property
    change i.val.1 + i.val.2 = 4 at hi
    change j.val.1 + j.val.2 = 4 at hj
    first | change j.val.1 = i.val.2 | change j.val.2 = i.val.1
    omega

/-- The complementary Hodge projector is the adjoint for the actual
complexified Poincaré pairing on the smooth strict divisor. -/
theorem witnessStrictHodgeProjectors_adjoint (i : Bidegree 4) (a b : H h₀ h₁ hA hdet D hD hS) :
    let B := LinearMap.BilinForm.baseChange ℂ (witnessStrictMiddlePairing h₀ h₁ hA hdet D hD hS)
    B (P h₀ h₁ hA hdet D hD hS i a) b = B a (P h₀ h₁ hA hdet D hD hS (swapBidegree i) b) := by
  intro B
  apply projectors_adjoint_of_noncomplementary_zero _ swapBidegree
    (fun i => Subtype.ext (Prod.ext rfl rfl)) B (witnessStrictHodgeProjections_sum h₀ h₁ hA hdet D hD hS)
  intro j k hjk x y
  refine witnessStrictMiddlePairing_hodgePiece_orthogonal h₀ h₁ hA hdet D hD hS j k
    (fun h => hjk (complementary_of_index_sum j k h)) _ _ ?_ ?_
  · exact witnessStrictHodgeProjection_mem h₀ h₁ hA hdet D hD hS j x
  · exact witnessStrictHodgeProjection_mem h₀ h₁ hA hdet D hD hS k y

#print axioms witnessStrictHodgeProjections_sum
#print axioms witnessStrictHodgeProjectors_adjoint

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
