import MumfordUpstream.CubicWitnessRegularAnalyticPreviousCoefficient
import MumfordUpstream.CubicWitnessRegularAnalyticTopCoefficient
import MumfordUpstream.CubicWitnessRelaxedNativeAlgebraicCoefficient
import MumfordUpstream.TwoTermLastInclusionIso
import MumfordUpstream.AdditiveExteriorStructureChange

/-! Cochain coefficients across a literal change of scalar morphism. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomologicalComplex
open Mumford.TwoTermHypercohomology MumfordUpstream.TwoTermResidueSequence
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000

private abbrev S (X : Scheme.{0}) := TopCat.Sheaf AddCommGrpCat.{0} X.toTopCat
private abbrev F (X : Scheme.{0}) := SheafOfModules.toSheaf X.ringCatSheaf
private abbrev d {X : Scheme.{0}} (a : X ⟶ complexBase) := ordinaryExteriorDifferential (Over.mk a) 4
private abbrev M {X : Scheme.{0}} (a : X ⟶ complexBase) (q : ℕ) :=
  (F X).obj (exteriorModuleSheaf (Over.mk a) q)

theorem ordinaryExteriorTwoTerm_comp_previous {X : Scheme.{0}} {a b : X ⟶ complexBase}
    (h : a = b) {L : CochainComplex (S X) ℤ}
    (v₀ : (twoTerm (d a) 5).obj ⟶ L) (v : (twoTerm (d b) 5).obj ⟶ L)
    (hv₀ : v₀ = (ordinaryExteriorTwoTermStructureChange h).hom ≫ v)
    (u : M b 4 ⟶ L.X 4)
    (hv : v.f 4 = (twoTermPreviousTermIso (d b) 5).hom ≫ u) :
    v₀.f 4 = (twoTermPreviousTermIso (d a) 5).hom ≫ additiveExteriorStructureChange h 4 ≫ u := by
  subst b
  have hv' : v₀ = v := hv₀.trans (Category.id_comp v)
  clear hv₀
  subst v₀
  rw [additiveExteriorStructureChange,
    show exteriorStructureChange rfl 4 = 𝟙 (exteriorModuleSheaf (Over.mk a) 4) from rfl,
    (F X).map_id]
  exact hv.trans (congrArg ((twoTermPreviousTermIso (d a) 5).hom ≫ ·) (Category.id_comp u).symm)

theorem ordinaryExteriorTwoTerm_comp_last {X : Scheme.{0}} {a b : X ⟶ complexBase}
    (h : a = b) {L : CochainComplex (S X) ℤ}
    (v₀ : (twoTerm (d a) 5).obj ⟶ L) (v : (twoTerm (d b) 5).obj ⟶ L)
    (hv₀ : v₀ = (ordinaryExteriorTwoTermStructureChange h).hom ≫ v)
    (u : M b 5 ⟶ L.X 5)
    (hv : ((lastTermInclusion (d b) 5).hom ≫ v).f 5 = (singleObjXSelf (.up ℤ) 5 (M b 5)).hom ≫ u) :
    v₀.f 5 = (twoTermLastTermIso (d a) 5).hom ≫ additiveExteriorStructureChange h 5 ≫ u := by
  subst b
  have hv' : v₀ = v := hv₀.trans (Category.id_comp v)
  clear hv₀
  subst v₀
  rw [additiveExteriorStructureChange,
    show exteriorStructureChange rfl 5 = 𝟙 (exteriorModuleSheaf (Over.mk a) 5) from rfl,
    (F X).map_id]
  trans (twoTermLastTermIso (d a) 5).hom ≫ u
  swap
  · exact congrArg ((twoTermLastTermIso (d a) 5).hom ≫ ·) (Category.id_comp u).symm
  let i := (lastTermInclusion (d a) 5).hom
  let : IsIso (i.f 5) := lastTermInclusion_f_isIso (d a) 5
  apply (cancel_epi (i.f 5)).mp
  calc
    _ = (singleObjXSelf (.up ℤ) 5 (M a 5)).hom ≫ u := hv
    _ = (i.f 5 ≫ (twoTermLastTermIso (d a) 5).hom) ≫ u :=
      congrArg (· ≫ u) (lastTermInclusion_f_comp_lastTermIso (d a) 5).symm
    _ = _ := Category.assoc _ _ _

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory
open CubicAlgebraicAmbient CubicAlgebraicFormsModel AlgebraicExteriorModuleSheaf
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev a := witnessModificationStructure h₀ h₁ hA hdet D hD
private abbrev b := (witnessCompactModificationOver h₀ h₁ hA hdet D hD).hom
private abbrev Y := Over.mk (a h₀ h₁ hA hdet D hD)

set_option linter.defProp false in
def witnessRegularAnalyticCochainMap_four
    (h : a h₀ h₁ hA hdet D hD = b h₀ h₁ hA hdet D hD) :=
  ordinaryExteriorTwoTerm_comp_previous (X := (Y h₀ h₁ hA hdet D hD).left) h
    (witnessRegularAnalyticCochainMap h₀ h₁ hA hdet D hD)
    (witnessOrdinaryTwoTermToAnalyticCommonOpen h₀ h₁ hA hdet D hD)
    (witnessRegularAnalyticCochainMap_eq_structureChange_hom h₀ h₁ hA hdet D hD h)
    (witnessOrdinaryAnalyticPreviousCoefficient h₀ h₁ hA hdet D hD)
    (witnessOrdinaryTwoTermToAnalyticCommonOpen_previousTerm h₀ h₁ hA hdet D hD)

set_option linter.defProp false in
def witnessRegularAnalyticCochainMap_five
    (h : a h₀ h₁ hA hdet D hD = b h₀ h₁ hA hdet D hD) :=
  ordinaryExteriorTwoTerm_comp_last (X := (Y h₀ h₁ hA hdet D hD).left) h
    (witnessRegularAnalyticCochainMap h₀ h₁ hA hdet D hD)
    (witnessOrdinaryTwoTermToAnalyticCommonOpen h₀ h₁ hA hdet D hD)
    (witnessRegularAnalyticCochainMap_eq_structureChange_hom h₀ h₁ hA hdet D hD h)
    (witnessOrdinaryAnalyticTopCoefficient h₀ h₁ hA hdet D hD)
    (witnessOrdinaryTwoTermToAnalyticCommonOpen_lastTerm h₀ h₁ hA hdet D hD)

#print axioms witnessRegularAnalyticCochainMap_four
#print axioms witnessRegularAnalyticCochainMap_five

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
