import MumfordUpstream.CubicWitnessFilteredResidueLift
import MumfordUpstream.CubicWitnessRelaxedGlobalRepresentatives
import MumfordUpstream.CubicWitnessRelaxedFiveToOriginal

/-! A retained strict-transform class lifts through residue and then
admits a global degree-five numerator in the relaxed pole complex. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace MvPolynomial Opposite
open AlgebraicExteriorModuleSheaf CubicAlgebraicFormsModel
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration Mumford.TwoTermHypercohomology
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3700000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev J (X : TopCat.{0}) := Opens.grothendieckTopology X
private abbrev Sh (X : TopCat.{0}) := Sheaf (J X) Ab
private abbrev Γ₀ (X : TopCat.{0}) : Sh X ⥤ Ab := Sheaf.Γ (J X) Ab

local instance filteredGlobalPoleAdditiveDerived : HasDerivedCategory.{1} Ab := HasDerivedCategory.standard _
local instance filteredGlobalPoleSheafDerived (X : TopCat.{0}) : HasDerivedCategory.{1} (Sh X) := HasDerivedCategory.standard _
local instance filteredGlobalPoleSectionsAdditive (X : TopCat.{0}) : (Γ₀ X).Additive :=
  (constantSheafΓAdj (J X) Ab).right_adjoint_additive

private abbrev H (X : TopCat.{0}) (n : ℤ) :=
  DerivedCategory.Plus.Q ⋙ (Γ₀ X).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor Ab n

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev X := (witnessGlobalAlgebraicStrictTransform h₀ h₁ hA hdet D hD).toTopCat
private abbrev Y := (witnessCompactModification h₀ h₁ hA hdet D hD).globalModel.toTopCat
private abbrev S := witnessCompactResidueTwoTermSequence h₀ h₁ hA hdet D hD hForm
private abbrev d := witnessRelaxedDifferential h₀ h₁ hA hdet D hD hForm
private abbrev t := witnessCompactResidueToRelaxed h₀ h₁ hA hdet D hD hForm

/-- The two equalities retain the same cohomology lift, through residue
on the one hand and relaxation to a global top section on the other. -/
theorem witnessStrictLogF3_has_globalPoleRepresentative
    (z : (H (X h₀ h₁ hA hdet D hD) 4).obj (witnessStrictLogF3Plus h₀ h₁ hA hdet D hD hForm)) :
    ∃ (w : (H (Y h₀ h₁ hA hdet D hD) 5).obj (S h₀ h₁ hA hdet D hD hForm).X₂)
      (s : Γ(witnessRelaxedDoublePoleModule h₀ h₁ hA hdet D hD,⊤)),
      (H (Y h₀ h₁ hA hdet D hD) 5).map (S h₀ h₁ hA hdet D hD hForm).g w =
        witnessStrictLogF3ResidueTarget h₀ h₁ hA hdet D hD hForm z ∧
      let e := (Sheaf.ΓNatIsoSheafSections (J (Y h₀ h₁ hA hdet D hD)) Ab isTerminalTop).app
        ((SheafOfModules.toSheaf (witnessCompactModification h₀ h₁ hA hdet D hD).globalModel.ringCatSheaf).obj
          (witnessRelaxedDoublePoleModule h₀ h₁ hA hdet D hD))
      lastTermGlobalSectionsMap (Γ₀ (Y h₀ h₁ hA hdet D hD)) (d h₀ h₁ hA hdet D hD hForm) 5
        (e.inv s) = (H (Y h₀ h₁ hA hdet D hD) 5).map (t h₀ h₁ hA hdet D hD hForm) w := by
  obtain ⟨w,hw⟩ := witnessStrictLogF3_exists_residue_lift h₀ h₁ hA hdet D hD hForm z
  let V := Y h₀ h₁ hA hdet D hD
  let L := witnessRelaxedDoublePoleModule h₀ h₁ hA hdet D hD
  let e := (Sheaf.ΓNatIsoSheafSections (J V) Ab isTerminalTop).app
    ((SheafOfModules.toSheaf (witnessCompactModification h₀ h₁ hA hdet D hD).globalModel.ringCatSheaf).obj L)
  let f := lastTermGlobalSectionsMap (Γ₀ V) (d h₀ h₁ hA hdet D hD hForm) 5
  have he := witnessRelaxedGlobalRepresentatives_epi h₀ h₁ hA hdet D hD hForm
  obtain ⟨s,hs⟩ := (AddCommGrpCat.epi_iff_surjective f).mp he ((H V 5).map (t h₀ h₁ hA hdet D hD hForm) w)
  refine ⟨w,e.hom s,hw,?_⟩
  change f (e.inv (e.hom s)) = _
  rw [Iso.hom_inv_id_apply]
  exact hs

#print axioms witnessStrictLogF3_has_globalPoleRepresentative

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
