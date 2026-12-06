import MumfordUpstream.CubicWitnessOrdinaryToExceptionalLog
import MumfordUpstream.CubicAmbientOrdinaryVanishing
import MumfordUpstream.ZariskiLowDegreeLeray
import MumfordUpstream.ShortExactHypercohomology
import MumfordUpstream.CubicWitnessOrdinaryLogIso
import MumfordUpstream.CubicWitnessNewtonLogCompatibilityProof
import OAI.AlgebraicGeometry.SheafCohomology.Cech.DerivedGlobalSections

/-! The low-degree comparison needed to deduce the vanishing of the
kernel in the compact logarithmic residue sequence. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open CubicAlgebraicAmbient CubicAlgebraicFormsModel AlgebraicExteriorModuleSheaf
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.SheafCohomology
open MumfordUpstream.ShiftedDerivedSingleCohomology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev M := witnessCompactModification h₀ h₁ hA hdet D hD
private abbrev X := (M h₀ h₁ hA hdet D hD).globalModel
private abbrev p := (M h₀ h₁ hA hdet D hD).toBase
private abbrev J := Opens.grothendieckTopology (X h₀ h₁ hA hdet D hD)
private abbrev Ab := AddCommGrpCat.{0}
private abbrev N (q : ℕ) := witnessCompactExceptionalLogForms h₀ h₁ hA hdet D hD q
private abbrev L (q : ℕ) := (SheafOfModules.toSheaf (X h₀ h₁ hA hdet D hD).ringCatSheaf).obj
  (N h₀ h₁ hA hdet D hD q)

private abbrev P := TopCat.Sheaf.pushforward Ab (p h₀ h₁ hA hdet D hD).base
private abbrev Sh := Sheaf (J h₀ h₁ hA hdet D hD) Ab
private abbrev Γ₀ : Sh h₀ h₁ hA hdet D hD ⥤ Ab := Sheaf.Γ (J h₀ h₁ hA hdet D hD) Ab

local instance : HasDerivedCategory.{1} Ab := HasDerivedCategory.standard _
local instance : HasDerivedCategory.{1} (Sh h₀ h₁ hA hdet D hD) := HasDerivedCategory.standard _
local instance : HasFiniteBiproducts (Sh h₀ h₁ hA hdet D hD) := Abelian.hasFiniteBiproducts
local instance : (Γ₀ h₀ h₁ hA hdet D hD).Additive :=
  (constantSheafΓAdj (J h₀ h₁ hA hdet D hD) Ab).right_adjoint_additive
local instance {Y Z : TopCat.{0}} (π : Y ⟶ Z) : (TopCat.Sheaf.pushforward Ab π).Additive where
  map_add := by intros; apply Sheaf.hom_ext; rfl

private theorem exceptionalLogTerm_isZero (q n : ℕ)
    (h : ∀ k : ℕ, 0 < k → k ≤ n → IsZero (((P h₀ h₁ hA hdet D hD).rightDerived k).obj
      (L h₀ h₁ hA hdet D hD q)))
    (ho : IsZero ((Sheaf.functorH (Opens.grothendieckTopology cubicAmbientScheme) n).obj
      ((SheafOfModules.toSheaf cubicAmbientScheme.ringCatSheaf).obj (exteriorModuleSheaf cubicAmbientOverComplex q))))
    [IsIso (witnessCompactOrdinaryToExceptionalLogPushforward h₀ h₁ hA hdet D hD q)] :
    IsZero (((Γ₀ h₀ h₁ hA hdet D hD).rightDerived n).obj (L h₀ h₁ hA hdet D hD q)) := by
  let Y := cubicAmbientScheme
  let X₀ := X h₀ h₁ hA hdet D hD
  let L₀ := L h₀ h₁ hA hdet D hD q
  let F := (SheafOfModules.toSheaf Y.ringCatSheaf) ⋙ Sheaf.functorH (Opens.grothendieckTopology Y) n
  let e := F.mapIso (asIso (witnessCompactOrdinaryToExceptionalLogPushforward h₀ h₁ hA hdet D hD q))
  have hY := ho.of_iso e.symm
  have hX := ZariskiLowDegreeLeray.isZero_schemeCohomology_of_pushforward
    (p h₀ h₁ hA hdet D hD) (N h₀ h₁ hA hdet D hD q) n h hY
  exact hX.of_iso (Cech.Compat.TopCat.Sheaf.H.addEquivRightDerivedGlobalSections
    (X := X₀.toTopCat) L₀ n).symm.toAddCommGrpIso

/-- The compact exceptional logarithmic kernel has zero sixth
hypercohomology once the direct-image calculation in degrees one and
two is known for the actual coefficient sheaves. -/
theorem witnessCompactExceptionalLog_hypercohomology6_isZero
    (d : L h₀ h₁ hA hdet D hD 4 ⟶ L h₀ h₁ hA hdet D hD 5)
    (h₄ : ∀ k : ℕ, 0 < k → k ≤ 2 → IsZero (((P h₀ h₁ hA hdet D hD).rightDerived k).obj
      (L h₀ h₁ hA hdet D hD 4)))
    (h₅ : IsZero (((P h₀ h₁ hA hdet D hD).rightDerived 1).obj (L h₀ h₁ hA hdet D hD 5)))
    [IsIso (witnessCompactOrdinaryToExceptionalLogPushforward h₀ h₁ hA hdet D hD 4)]
    [IsIso (witnessCompactOrdinaryToExceptionalLogPushforward h₀ h₁ hA hdet D hD 5)] :
    IsZero ((DerivedCategory.Plus.homologyFunctor Ab 6).obj ((Γ₀ h₀ h₁ hA hdet D hD).rightDerivedFunctorPlus.obj
      (DerivedCategory.Plus.Q.obj (Mumford.TwoTermHypercohomology.twoTerm d 5)))) := by
  have H₄ := exceptionalLogTerm_isZero h₀ h₁ hA hdet D hD 4 2 h₄
    (AddCommGrpCat.isZero_iff_subsingleton.mpr CubicAmbientOrdinaryVanishing.ambientOmegaFour_H2_subsingleton)
  have H₅ := exceptionalLogTerm_isZero h₀ h₁ hA hdet D hD 5 1
    (fun k hk hle => (show k = 1 by omega) ▸ h₅)
    (AddCommGrpCat.isZero_iff_subsingleton.mpr CubicAmbientOrdinaryVanishing.ambientOmegaFive_H1_subsingleton)
  apply Mumford.TwoTermHypercohomology.twoTerm_next_isZero (Γ₀ h₀ h₁ hA hdet D hD) d 5
  · exact H₅.of_iso (shiftedSingleDerivedCohomologyIso _ (L h₀ h₁ hA hdet D hD 5) 5 1)
  · exact H₄.of_iso (shiftedSingleDerivedCohomologyIso _ (L h₀ h₁ hA hdet D hD 4) 5 2)

#print axioms witnessCompactExceptionalLog_hypercohomology6_isZero

/-- Sixth hypercohomology of the two highest exceptional log terms vanishes
on the compact witness. The coefficient comparison is on the common étale modification. -/
theorem witnessCompactExceptionalLog_hypercohomology6_isZero_proved
    (d : L h₀ h₁ hA hdet D hD 4 ⟶ L h₀ h₁ hA hdet D hD 5) :
    IsZero ((DerivedCategory.Plus.homologyFunctor Ab 6).obj ((Γ₀ h₀ h₁ hA hdet D hD).rightDerivedFunctorPlus.obj
      (DerivedCategory.Plus.Q.obj (Mumford.TwoTermHypercohomology.twoTerm d 5)))) := by
  let : IsIso (witnessCompactOrdinaryToExceptionalLogPushforward h₀ h₁ hA hdet D hD 4) :=
    witnessCompactOrdinaryToExceptionalLogPushforward_isIso h₀ h₁ hA hdet D hD 4
  let : IsIso (witnessCompactOrdinaryToExceptionalLogPushforward h₀ h₁ hA hdet D hD 5) :=
    witnessCompactOrdinaryToExceptionalLogPushforward_isIso h₀ h₁ hA hdet D hD 5
  obtain ⟨hz₄,hz₅⟩ := witnessCompactExceptionalLog_lowDirectImages h₀ h₁ hA hdet D hD
    (witnessNewtonLogCompatibility_proved h₀ h₁ hA hdet D hD 4)
    (witnessNewtonLogCompatibility_proved h₀ h₁ hA hdet D hD 5)
  exact witnessCompactExceptionalLog_hypercohomology6_isZero h₀ h₁ hA hdet D hD d hz₄ hz₅

/-- On the compact modification, the residue map of the short exact
logarithmic sequence is onto in degree five. -/
theorem witnessCompactExceptionalLog_hypercohomology5_residue_epi
    (d : L h₀ h₁ hA hdet D hD 4 ⟶ L h₀ h₁ hA hdet D hD 5)
    {C P₀ : CochainComplex.Plus (Sh h₀ h₁ hA hdet D hD)}
    (i : Mumford.TwoTermHypercohomology.twoTerm d 5 ⟶ C) (r : C ⟶ P₀)
    (w : i ≫ r = 0)
    (h : ((ShortComplex.mk i r w).map (CochainComplex.Plus.ι _)).ShortExact) :
    Epi ((DerivedCategory.Plus.homologyFunctor Ab 5).map
      ((Γ₀ h₀ h₁ hA hdet D hD).rightDerivedFunctorPlus.map ((DerivedCategory.Plus.Q).map r))) := by
  exact ShortExactHypercohomology.epi_homology_of_shortExact_of_next_isZero
    (Γ₀ h₀ h₁ hA hdet D hD).rightDerivedFunctorPlus i r w h 5
    (witnessCompactExceptionalLog_hypercohomology6_isZero_proved h₀ h₁ hA hdet D hD d)

#print axioms witnessCompactExceptionalLog_hypercohomology6_isZero_proved
#print axioms witnessCompactExceptionalLog_hypercohomology5_residue_epi

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
