import MumfordUpstream.GermSupportedBettiInterior
import MumfordUpstream.CubicWitnessInteriorPoincare
import OAI.AlgebraicTopology.Cohomology.Singular.ChartLocalContractible

/-! Ordinary restriction from the exact strict divisor annihilates the
kernel of the literal closed boundary restriction under the middle pairing. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open OAI AlgebraicGeometry CategoryTheory CategoryTheory.Abelian TopologicalSpace
open CubicProjectiveTopology CompactInteriorOrthogonality
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicGeometry.Comparison.Betti.ConstantSheafSections
open OAI.AlgebraicGeometry.Comparison.Betti.SingularExtNaturality
open OAI.AlgebraicGeometry.ComplexMultiplication.CohomologyBaseChange.CM
open OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hS : Smooth (witnessStrictStructure h₀ h₁ hA hdet D hD))

private abbrev V := witnessStrictProjectiveVariety h₀ h₁ hA hdet D hD hS
private abbrev Y := (V h₀ h₁ hA hdet D hD hS).analyticSpace
private abbrev X := TopCat.of (Y h₀ h₁ hA hdet D hD hS)
private abbrev U := witnessStrictInteriorOpen h₀ h₁ hA hdet D hD
private abbrev J := witnessStrictRegularBettiInclusion h₀ h₁ hA hdet D hD
private abbrev H := ℂ ⊗[ℚ] (V h₀ h₁ hA hdet D hD hS).rationalCohomology 4

local instance : StronglyLocallyContractibleSpace (Y h₀ h₁ hA hdet D hD hS) :=
  ChartLocalContractible.stronglyLocallyContractibleSpace_of_chartedSpace
    (V h₀ h₁ hA hdet D hD hS).analyticModel (Y h₀ h₁ hA hdet D hD hS)

local instance : HasDerivedCategory.{1} (ComplexSheaves (X h₀ h₁ hA hdet D hD hS)) :=
  HasDerivedCategory.standard _
local instance : HasExt.{1} (ComplexSheaves (X h₀ h₁ hA hdet D hD hS)) :=
  hasExt_of_hasDerivedCategory _

/-- The defining restriction of constant coefficients to the closed
exceptional boundary, applied to a class on the literal strict divisor. -/
def witnessStrictClosedBoundaryClass (a : H h₀ h₁ hA hdet D hD hS) :=
  let O : Opens (Y h₀ h₁ hA hdet D hD hS) := U h₀ h₁ hA hdet D hD
  let R := Mumford.ClosedConstantExtension.restriction
    (X := X h₀ h₁ hA hdet D hD hS) (O : Set (Y h₀ h₁ hA hdet D hD hS))ᶜ
  let b := singularCohomologyComplexification (X h₀ h₁ hA hdet D hD hS) 4 a
  (singularLocallyConstantExtEquiv (X h₀ h₁ hA hdet D hD hS) 4 b).comp (Ext.mk₀ R) (add_zero 4)

theorem witnessStrictMiddlePairing_annihilates_closedBoundaryKernel
    (a b : H h₀ h₁ hA hdet D hD hS)
    (ha : Functor.singularCohomologyPullback (ModuleCat.of ℂ ℂ) (J h₀ h₁ hA hdet D hD) 4
        (singularCohomologyComplexification (X h₀ h₁ hA hdet D hD hS) 4 a) = 0)
    (hb : witnessStrictClosedBoundaryClass h₀ h₁ hA hdet D hD hS b = 0) :
    (witnessStrictMiddlePairing h₀ h₁ hA hdet D hD hS).baseChange ℂ a b = 0 := by
  let V₀ := V h₀ h₁ hA hdet D hD hS
  let O : Opens V₀.analyticSpace := U h₀ h₁ hA hdet D hD
  let f := (interiorExtension O 4).hom
  have h := Mumford.GermSupportedBettiInterior.mem_baseChange_interiorExtension_of_closedRestriction_zero
    V₀.analyticModel V₀.analyticSpace O 4 b hb
  obtain ⟨w,rfl⟩ := h
  have ho := (witnessStrictComplexRestriction_eq_zero_iff_orthogonal h₀ h₁ hA hdet D hD hS a).mp ha
  apply ho
  refine ⟨f.rangeRestrict.baseChange ℂ w,?_⟩
  have hf : f.range.subtype.comp f.rangeRestrict = f := rfl
  change ((f.range.subtype.baseChange ℂ).comp (f.rangeRestrict.baseChange ℂ)) w =
    f.baseChange ℂ w
  rw [← LinearMap.baseChange_comp, hf]

#print axioms witnessStrictMiddlePairing_annihilates_closedBoundaryKernel

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
