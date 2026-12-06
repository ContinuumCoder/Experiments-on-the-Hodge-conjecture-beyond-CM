import MumfordUpstream.CubicWitnessRelaxedTopCompatibility
import MumfordUpstream.CubicWitnessRegularAnalyticTopCoefficient
import MumfordUpstream.ExteriorCoefficientPrecomposition

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open CategoryTheory AlgebraicGeometry HomologicalComplex Mumford.TwoTermHypercohomology
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section
set_option backward.isDefEq.respectTransparency false

private abbrev S (X : Scheme.{0}) := TopCat.Sheaf AddCommGrpCat.{0} X.toTopCat
private abbrev F (X : Scheme.{0}) := SheafOfModules.toSheaf X.ringCatSheaf
private abbrev d {X : Scheme.{0}} (a : X ⟶ complexBase) := ordinaryExteriorDifferential (Over.mk a) 4
private abbrev M {X : Scheme.{0}} (a : X ⟶ complexBase) := (F X).obj (exteriorModuleSheaf (Over.mk a) 5)

theorem ordinaryExteriorTwoTerm_comp_coefficient {X : Scheme.{0}} {a b : X ⟶ complexBase}
    (h : a = b) {L : CochainComplex (S X) ℤ}
    (v₀ : (twoTerm (d a) 5).obj ⟶ L) (v : (twoTerm (d b) 5).obj ⟶ L)
    (hv₀ : v₀ = (ordinaryExteriorTwoTermStructureChange h).hom ≫ v)
    (u : M b ⟶ L.X 5)
    (hv : (ordinaryExteriorTwoTermLastHom b ≫ v).f 5 = (ordinaryExteriorTwoTermLastIso b).hom ≫ u)
    {B : S X} (r : M a ⟶ B) (m : B ⟶ L.X 5)
    (hr : r ≫ m = (ordinaryExteriorTwoTermLastIso a).inv ≫ (ordinaryExteriorTwoTermLastHom a ≫ v₀).f 5) :
    r ≫ m = precomposeExteriorCoefficient (F X) (exteriorStructureChange h 5) u := by
  subst v₀
  unfold precomposeExteriorCoefficient
  have hcomp := ordinaryExteriorTwoTerm_structureChange_comp_lastTerm h v u hv
  exact hr.trans ((congrArg ((ordinaryExteriorTwoTermLastIso a).inv ≫ ·) hcomp).trans
    ((ordinaryExteriorTwoTermLastIso a).inv_hom_id_assoc _))

#print axioms ordinaryExteriorTwoTerm_comp_coefficient

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open CategoryTheory AlgebraicGeometry HomologicalComplex
open CubicAlgebraicAmbient CubicAlgebraicFormsModel AlgebraicExteriorModuleSheaf
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration Mumford.TwoTermHypercohomology
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev a := witnessModificationStructure h₀ h₁ hA hdet D hD
private abbrev b := (witnessCompactModificationOver h₀ h₁ hA hdet D hD).hom
private abbrev Y := Over.mk (a h₀ h₁ hA hdet D hD)
private abbrev F := SheafOfModules.toSheaf (Y h₀ h₁ hA hdet D hD).left.ringCatSheaf

set_option linter.defProp false in
def witnessRelaxedActualCoefficient_regularShared
    (h : a h₀ h₁ hA hdet D hD = b h₀ h₁ hA hdet D hD) :=
  ordinaryExteriorTwoTerm_comp_coefficient (X := (Y h₀ h₁ hA hdet D hD).left) h
    (witnessRegularAnalyticCochainMap h₀ h₁ hA hdet D hD)
    (witnessOrdinaryTwoTermToAnalyticCommonOpen h₀ h₁ hA hdet D hD)
    (witnessRegularAnalyticCochainMap_eq_structureChange_hom h₀ h₁ hA hdet D hD h)
    (witnessOrdinaryAnalyticTopCoefficient h₀ h₁ hA hdet D hD)
    (witnessOrdinaryTwoTermToAnalyticCommonOpen_lastTerm h₀ h₁ hA hdet D hD)
    ((F h₀ h₁ hA hdet D hD).map (witnessRegularToRelaxedFive h₀ h₁ hA hdet D hD hForm))
    (witnessRelaxedLastTermCoefficient h₀ h₁ hA hdet D hD hForm
      (witnessRelaxedAnalyticCochain h₀ h₁ hA hdet D hD hForm))
    (witnessRelaxedLastTermCoefficient_regular h₀ h₁ hA hdet D hD hForm)

#print axioms witnessRelaxedActualCoefficient_regularShared

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
