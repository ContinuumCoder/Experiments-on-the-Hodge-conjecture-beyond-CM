import MumfordUpstream.CubicWitnessRelaxedAnalyticCochain
import MumfordUpstream.CochainLastTermNormalization

/-! The top coefficient of the original ordinary map retains the
actual exterior transport under the equality of structure morphisms. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory HomologicalComplex Mumford.TwoTermHypercohomology
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev S (X : Scheme.{0}) := TopCat.Sheaf AddCommGrpCat.{0} X.toTopCat
private abbrev F (X : Scheme.{0}) := SheafOfModules.toSheaf X.ringCatSheaf
private abbrev d {X : Scheme.{0}} (a : X ⟶ complexBase) := ordinaryExteriorDifferential (Over.mk a) 4
private abbrev M {X : Scheme.{0}} (a : X ⟶ complexBase) := (F X).obj (exteriorModuleSheaf (Over.mk a) 5)
private abbrev i {X : Scheme.{0}} (a : X ⟶ complexBase) := (lastTermInclusion (d a) 5).hom
private abbrev e {X : Scheme.{0}} (a : X ⟶ complexBase) := singleObjXSelf (.up ℤ) 5 (M a)

theorem ordinaryExteriorTwoTerm_structureChange_comp_lastTerm {X : Scheme.{0}} {a b : X ⟶ complexBase}
    (h : a = b) {L : CochainComplex (S X) ℤ}
    (v : (twoTerm (d b) 5).obj ⟶ L) (u : M b ⟶ L.X 5)
    (hv : (i b ≫ v).f 5 = (e b).hom ≫ u) :
    (i a ≫ (ordinaryExteriorTwoTermStructureChange h).hom ≫ v).f 5 =
      (e a).hom ≫ (F X).map (exteriorStructureChange h 5) ≫ u := by
  have hs := ordinaryExteriorTwoTerm_structureChange_lastTerm h
  have h₀ := cochainComponent_comp_normalized 5 (e a) (e b)
    (i a) (i b) (ordinaryExteriorTwoTermStructureChange h).hom v
    ((F X).map (exteriorStructureChange h 5)) u hs hv
  simpa only [Category.assoc,Iso.hom_inv_id_assoc] using congrArg ((e a).hom ≫ ·) h₀

#print axioms ordinaryExteriorTwoTerm_structureChange_comp_lastTerm

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory HomologicalComplex
open CubicAlgebraicAmbient CubicAlgebraicFormsModel AlgebraicExteriorModuleSheaf
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration Mumford.TwoTermHypercohomology
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev Y₀ := Over.mk (witnessModificationStructure h₀ h₁ hA hdet D hD)
private abbrev Y₁ := witnessCompactModificationOver h₀ h₁ hA hdet D hD
set_option linter.defProp false in
def witnessRegularAnalyticCochainMap_normalizedComposition
    (h : (Y₀ h₀ h₁ hA hdet D hD).hom = (Y₁ h₀ h₁ hA hdet D hD).hom) :=
  ordinaryExteriorTwoTerm_structureChange_comp_lastTerm
    (X := (Y₀ h₀ h₁ hA hdet D hD).left)
    (a := (Y₀ h₀ h₁ hA hdet D hD).hom)
    (b := (Y₁ h₀ h₁ hA hdet D hD).hom) h
    (witnessOrdinaryTwoTermToAnalyticCommonOpen h₀ h₁ hA hdet D hD)
    (witnessOrdinaryAnalyticTopCoefficient h₀ h₁ hA hdet D hD)
    (witnessOrdinaryTwoTermToAnalyticCommonOpen_lastTerm h₀ h₁ hA hdet D hD)

#print axioms witnessRegularAnalyticCochainMap_normalizedComposition

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
