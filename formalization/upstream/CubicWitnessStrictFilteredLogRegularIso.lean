import MumfordUpstream.CubicWitnessStrictFilteredLogComparison
import MumfordUpstream.CartierFilteredLogRetainedIso
import MumfordUpstream.ModuleRestrictionUnderlying

/-! The strict F³ comparison is invertible in degrees three and
four on the open corresponding to the regular locus of the cubic. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace HomologicalComplex
open CubicAlgebraicAmbient CubicAlgebraicFormsModel AlgebraicExteriorModuleSheaf
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open OAI.AlgebraicTopology.Sheaf.OpenRestriction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

theorem witnessStrictFilteredLogComparison_regular_f_isIso
    (hS : Smooth (witnessStrictStructure h₀ h₁ hA hdet D hD)) (q : ℕ) (hq : 3 ≤ q) :
    IsIso ((witnessStrictFilteredLogComparison_regular h₀ h₁ hA hdet D hD hS).f (q : ℤ)) := by
  let U := witnessStrictRegularOpen h₀ h₁ hA hdet D hD
  let R := U.isOpenEmbedding.sheafPullback AddCommGrpCat.{0}
  change IsIso (R.map ((witnessStrictFilteredLogComparison h₀ h₁ hA hdet D hD hS).f (q : ℤ)))
  unfold witnessStrictFilteredLogComparison
  refine map_cartierLogFromAlgebraicTruncation_f_isIso
    (Z := Over.mk (witnessStrictStructure h₀ h₁ hA hdet D hD))
    (I := witnessStrictBoundaryIdeal h₀ h₁ hA hdet D hD) R _ _ 3 q (by exact_mod_cast hq) ?_
  exact sheafPullback_toSheaf_map_isIso U _
    (witnessStrictFilteredLogCoefficient_regular_isIso h₀ h₁ hA hdet D hD hS q)

#print axioms witnessStrictFilteredLogComparison_regular_f_isIso

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
