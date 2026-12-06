import MumfordUpstream.CubicWitnessRelaxedDerivedBetti
import MumfordUpstream.CubicWitnessRelaxedAnalyticCochain

/-! The last term of the actual relaxed map agrees with ordinary
exterior realization upon precomposition with the regular coefficient. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace HomologicalComplex
open CubicAlgebraicAmbient CubicAlgebraicFormsModel AlgebraicExteriorModuleSheaf
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration Mumford.TwoTermHypercohomology
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4500000
set_option maxRecDepth 10000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev Y : Over complexBase := Over.mk (witnessModificationStructure h₀ h₁ hA hdet D hD)
private abbrev F := SheafOfModules.toSheaf (Y h₀ h₁ hA hdet D hD).left.ringCatSheaf
private abbrev R := ordinaryExteriorDifferential (Y h₀ h₁ hA hdet D hD) 4
private abbrev d := witnessRelaxedDifferential h₀ h₁ hA hdet D hD hForm
private abbrev La := (F h₀ h₁ hA hdet D hD).obj (exteriorModuleSheaf (Y h₀ h₁ hA hdet D hD) 5)
private abbrev Lb := (F h₀ h₁ hA hdet D hD).obj (witnessRelaxedDoublePoleModule h₀ h₁ hA hdet D hD)
private abbrev a := ordinaryExteriorTwoTermLastIso (witnessModificationStructure h₀ h₁ hA hdet D hD)
private abbrev b := singleObjXSelf (.up ℤ) 5 (Lb h₀ h₁ hA hdet D hD)
private abbrev r := witnessRegularToCompactLog h₀ h₁ hA hdet D hD hForm
private abbrev t := witnessCompactResidueToRelaxed h₀ h₁ hA hdet D hD hForm
private abbrev m := witnessRelaxedAnalyticCochain h₀ h₁ hA hdet D hD hForm

theorem witnessRelaxedLastTermCoefficient_regular :
    (F h₀ h₁ hA hdet D hD).map (witnessRegularToRelaxedFive h₀ h₁ hA hdet D hD hForm) ≫
      witnessRelaxedLastTermCoefficient h₀ h₁ hA hdet D hD hForm (m h₀ h₁ hA hdet D hD hForm) =
    (ordinaryExteriorTwoTermLastIso (witnessModificationStructure h₀ h₁ hA hdet D hD)).inv ≫
      (ordinaryExteriorTwoTermLastHom (witnessModificationStructure h₀ h₁ hA hdet D hD) ≫
      witnessRegularAnalyticCochainMap h₀ h₁ hA hdet D hD).f 5 := by
  let i := lastTermInclusion (R h₀ h₁ hA hdet D hD) 5
  let j := lastTermInclusion (d h₀ h₁ hA hdet D hD hForm) 5
  let r₀ := r h₀ h₁ hA hdet D hD hForm
  let t₀ := t h₀ h₁ hA hdet D hD hForm
  let m₀ := m h₀ h₁ hA hdet D hD hForm
  let mReg := witnessRegularAnalyticCochainMap h₀ h₁ hA hdet D hD
  let rFive := (F h₀ h₁ hA hdet D hD).map (witnessRegularToRelaxedFive h₀ h₁ hA hdet D hD hForm)
  let e := a h₀ h₁ hA hdet D hD
  let e' := b h₀ h₁ hA hdet D hD
  have hr : (r₀.hom ≫ t₀.hom) ≫ m₀.hom = mReg :=
    witnessRelaxedAnalyticCochain_regular h₀ h₁ hA hdet D hD hForm
  have h : (i ≫ r₀ ≫ t₀).hom.f 5 ≫ m₀.hom.f 5 = (i.hom ≫ mReg).f 5 := by
    change (((i.hom ≫ r₀.hom ≫ t₀.hom) ≫ m₀.hom).f 5) = _
    have hAssoc := Category.assoc i.hom (r₀.hom ≫ t₀.hom) m₀.hom
    exact (congrArg (fun u => u.f 5) hAssoc).trans (congrArg (fun u => (i.hom ≫ u).f 5) hr)
  have hFive : (i ≫ r₀ ≫ t₀).hom.f 5 = e.hom ≫ rFive ≫ e'.inv ≫ j.hom.f 5 :=
    witnessRegularToRelaxed_lastTerm_five h₀ h₁ hA hdet D hD hForm
  rw [hFive] at h
  have h' := congrArg (e.inv ≫ ·) h
  simp only [Category.assoc,Iso.inv_hom_id_assoc] at h'
  change rFive ≫ (e'.inv ≫ (j.hom ≫ m₀.hom).f 5) = e.inv ≫ (i.hom ≫ mReg).f 5
  simpa only [HomologicalComplex.comp_f,Category.assoc] using h'

#print axioms witnessRelaxedLastTermCoefficient_regular

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
