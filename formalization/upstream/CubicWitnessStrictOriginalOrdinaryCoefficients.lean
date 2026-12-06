import MumfordUpstream.CubicWitnessDirectOrdinaryCoefficientReadout
import MumfordUpstream.CubicWitnessDegreeReadCompatibility

/-! Reading the ordinary realization of the compact logarithmic class
after inserting regular forms gives direct restriction of those forms. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace HomologicalComplex
open CubicAlgebraicAmbient CubicAlgebraicFormsModel AlgebraicExteriorModuleSheaf
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open MumfordUpstream.AdditiveHolomorphicBettiReadout
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000

private theorem applyCompRead {C : Type*} [Category C] [Abelian C]
    {A B D : CochainComplex C ℤ} {m : A ⟶ D} {b : A ⟶ B} {c : B ⟶ D}
    (hm : m = b ≫ c) (k : ℤ) {W : C}
    {r : D.X k ⟶ W} {a : A.X k ⟶ W}
    (h : b.f k ≫ c.f k ≫ r = a) :
    m.f k ≫ r = a := by
  rw [hm,HomologicalComplex.comp_f,Category.assoc,h]

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private theorem composeAfterRead {C : Type*} [Category C]
    {A B T U J X W : C} {b : A ⟶ B} {p : A ⟶ T} {s : T ⟶ U} {q : U ⟶ B}
    (hb : b = p ≫ s ≫ q) {x : B ⟶ W} {R : B ⟶ J} {j : J ⟶ X} {e : X ⟶ W}
    (hx : x = R ≫ j ≫ e) :
    b ≫ x = p ≫ s ≫ q ≫ R ≫ j ≫ e := by
  rw [hb,hx]
  simp only [Category.assoc]

private theorem substituteAfterRead {C : Type*} [Category C]
    {B T U J X W : C} {s : T ⟶ U} {q : U ⟶ B} {R : B ⟶ J} {j : J ⟶ X} {e : X ⟶ W}
    {a : T ⟶ W} (ha : s ≫ q ≫ R ≫ j ≫ e = a)
    {A : C} (p : A ⟶ T) {x : A ⟶ W}
    (hx : x = p ≫ s ≫ q ≫ R ≫ j ≫ e) : x = p ≫ a :=
  hx.trans (congrArg (p ≫ ·) ha)

private abbrev a := witnessModificationStructure h₀ h₁ hA hdet D hD
private abbrev d := ordinaryExteriorDifferential (Over.mk (a h₀ h₁ hA hdet D hD)) 4
private abbrev h := witnessModificationStructure_eq_native h₀ h₁ hA hdet D hD

set_option linter.defProp false in
private def strictFourComponents :=
  composeAfterRead (witnessRegularAnalyticCochainMap_four h₀ h₁ hA hdet D hD (h h₀ h₁ hA hdet D hD))
    (witnessOrdinaryCommonToOriginalFull_f_shared h₀ h₁ hA hdet D hD 4)

set_option linter.defProp false in
private def strictFiveComponents :=
  composeAfterRead (witnessRegularAnalyticCochainMap_five h₀ h₁ hA hdet D hD (h h₀ h₁ hA hdet D hD))
    (witnessOrdinaryCommonToOriginalFull_f_shared h₀ h₁ hA hdet D hD 5)

set_option linter.defProp false in
private def strictFourNormalized :=
  substituteAfterRead (witnessOrdinaryAnalyticPreviousCoefficient_fullShared h₀ h₁ hA hdet D hD)
    (MumfordUpstream.TwoTermResidueSequence.twoTermPreviousTermIso (d h₀ h₁ hA hdet D hD) 5).hom
    (strictFourComponents h₀ h₁ hA hdet D hD)

set_option linter.defProp false in
private def strictFiveNormalized :=
  substituteAfterRead (witnessOrdinaryAnalyticTopCoefficient_fullShared h₀ h₁ hA hdet D hD)
    (MumfordUpstream.TwoTermResidueSequence.twoTermLastTermIso (d h₀ h₁ hA hdet D hD) 5).hom
    (strictFiveComponents h₀ h₁ hA hdet D hD)

set_option linter.defProp false in
def witnessStrictOrdinaryOriginalFull_precompFour :=
  applyCompRead (witnessStrictOrdinaryOriginalFull_comp_regular h₀ h₁ hA hdet D hD hForm) 4
    (strictFourNormalized h₀ h₁ hA hdet D hD)

set_option linter.defProp false in
def witnessStrictOrdinaryOriginalFull_precompFive :=
  applyCompRead (witnessStrictOrdinaryOriginalFull_comp_regular h₀ h₁ hA hdet D hD hForm) 5
    (strictFiveNormalized h₀ h₁ hA hdet D hD)

#print axioms witnessStrictOrdinaryOriginalFull_precompFour
#print axioms witnessStrictOrdinaryOriginalFull_precompFive

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
