import MumfordUpstream.CubicWitnessRegularClosedCoefficientJoin
import MumfordUpstream.CubicWitnessRegularResidueNativeStructure

/-! The compact residue comparison in the analytic cochain complex
of the original regular divisor. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace HomologicalComplex
open MumfordUpstream.AlgebraicExteriorModuleSheaf
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000

private theorem applyClosedStructure {C D : Type*} [Category C] [Category D] (P : C ⥤ D)
    {A B E : C} {R S : D} {x : R ⟶ P.obj A} {m : A ⟶ B} {n : B ⟶ E}
    {v : R ⟶ S} {d : S ⟶ P.obj B} {e : S ⟶ P.obj E}
    (h₂ : d ≫ P.map n = e) (h₁ : x ≫ P.map m = v ≫ d) :
    x ≫ P.map (m ≫ n) = v ≫ e := by
  rw [P.map_comp,← Category.assoc x,h₁,Category.assoc,h₂]

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev P := TopCat.Sheaf.pushforward AddCommGrpCat.{0}
  (witnessRegularAnalytificationToCompactZariski h₀ h₁ hA hdet D hD)

set_option linter.defProp false in
def witnessCompactRegularClosedCoefficient_native (q : ℕ) :=
  applyClosedStructure (P h₀ h₁ hA hdet D hD)
    (witnessCompactRegularClosedCoefficient_transport h₀ h₁ hA hdet D hD q)
    (witnessCompactRegularClosedCoefficient_old_join h₀ h₁ hA hdet D hD hForm q)

#print axioms witnessCompactRegularClosedCoefficient_native

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient

