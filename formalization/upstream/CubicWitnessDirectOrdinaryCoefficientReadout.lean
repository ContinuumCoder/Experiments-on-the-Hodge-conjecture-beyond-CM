import MumfordUpstream.CubicWitnessOriginalCoefficientMerge
import MumfordUpstream.CubicWitnessRegularAnalyticOrdinaryCoefficients
import MumfordUpstream.CubicWitnessDegreeReadCompatibility

/-! Normalize each ordinary cochain coefficient on the full
original regular complement. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace HomologicalComplex
open CubicAlgebraicAmbient CubicAlgebraicFormsModel AlgebraicExteriorModuleSheaf
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open MumfordUpstream.AdditiveHolomorphicBettiReadout
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000

private theorem precompRead {C : Type*} [Category C]
    {A B D E J K : C} {s : A ⟶ B} {u : E ⟶ J} {v' : J ⟶ K}
    {t : B ⟶ E} {v : A ⟶ K} (hg : s ≫ t ≫ u ≫ v' = v)
    (q : B ⟶ D) (p : D ⟶ E) (h : q ≫ p = t) :
    s ≫ q ≫ p ≫ u ≫ v' = v := by
  rw [← Category.assoc q p,h,hg]

private theorem replaceRead {C : Type*} [Category C] {A B D : C}
    {a : A ⟶ B} {r r' : B ⟶ D} {b : A ⟶ D}
    (h : a ≫ r = b) (hr : r = r') : a ≫ r' = b :=
  (congrArg (a ≫ ·) hr.symm).trans h

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev r (n : ℕ) := witnessOrdinaryAnalyticDegreeRead h₀ h₁ hA hdet D hD n

set_option linter.defProp false in
def witnessOrdinaryAnalyticPreviousCoefficient_fullRead :=
  precompRead (witnessOrdinaryOriginalAnalyticCoefficient_eq_direct h₀ h₁ hA hdet D hD 4)
    (witnessOrdinaryAnalyticPreviousCoefficient h₀ h₁ hA hdet D hD) (r h₀ h₁ hA hdet D hD 4)
    (witnessOrdinaryAnalyticPreviousCoefficient_read h₀ h₁ hA hdet D hD)

#print axioms witnessOrdinaryAnalyticPreviousCoefficient_fullRead

set_option linter.defProp false in
def witnessOrdinaryAnalyticTopCoefficient_fullRead :=
  precompRead (witnessOrdinaryOriginalAnalyticCoefficient_eq_direct h₀ h₁ hA hdet D hD 5)
    (witnessOrdinaryAnalyticTopCoefficient h₀ h₁ hA hdet D hD) (r h₀ h₁ hA hdet D hD 5)
    (witnessOrdinaryAnalyticTopCoefficient_read h₀ h₁ hA hdet D hD)

#print axioms witnessOrdinaryAnalyticTopCoefficient_fullRead

set_option linter.defProp false in
private def witnessOrdinaryPreviousSharedRead :=
  replaceRead (witnessOrdinaryAnalyticPreviousCoefficient_read h₀ h₁ hA hdet D hD)
    (witnessOrdinaryAnalyticDegreeRead_eq_shared h₀ h₁ hA hdet D hD 4)

set_option linter.defProp false in
private def witnessOrdinaryTopSharedRead :=
  replaceRead (witnessOrdinaryAnalyticTopCoefficient_read h₀ h₁ hA hdet D hD)
    (witnessOrdinaryAnalyticDegreeRead_eq_shared h₀ h₁ hA hdet D hD 5)

set_option linter.defProp false in
def witnessOrdinaryAnalyticPreviousCoefficient_fullShared :=
  precompRead (witnessOrdinaryOriginalAnalyticCoefficient_eq_direct h₀ h₁ hA hdet D hD 4)
    (witnessOrdinaryAnalyticPreviousCoefficient h₀ h₁ hA hdet D hD) _
    (witnessOrdinaryPreviousSharedRead h₀ h₁ hA hdet D hD)

set_option linter.defProp false in
def witnessOrdinaryAnalyticTopCoefficient_fullShared :=
  precompRead (witnessOrdinaryOriginalAnalyticCoefficient_eq_direct h₀ h₁ hA hdet D hD 5)
    (witnessOrdinaryAnalyticTopCoefficient h₀ h₁ hA hdet D hD) _
    (witnessOrdinaryTopSharedRead h₀ h₁ hA hdet D hD)

#print axioms witnessOrdinaryAnalyticPreviousCoefficient_fullShared
#print axioms witnessOrdinaryAnalyticTopCoefficient_fullShared

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
