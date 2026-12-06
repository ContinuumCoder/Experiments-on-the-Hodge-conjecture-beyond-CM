import MumfordUpstream.CubicWitnessRegularClosedSchemeNormalization

/-! The compact residue square in the original regular divisor's
holomorphic coefficient, with its scalar structure and empty boundary
identified by the actual morphisms. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open CubicAlgebraicAmbient CubicAlgebraicFormsModel MumfordUpstream.AlgebraicExteriorModuleSheaf
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open MumfordUpstream.TopologicalCochainPushforward
open OAI.AlgebraicGeometry.Comparison.Betti OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.Comparison.Betti.Analytification.Pushforward
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4700000
set_option maxRecDepth 15500

private abbrev P {X Y : TopCat.{0}} (f : X ⟶ Y) := TopCat.Sheaf.pushforward AddCommGrpCat.{0} f

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev Y : Over complexBase := Over.mk (witnessModificationStructure h₀ h₁ hA hdet D hD)
private abbrev k := witnessRegularAnalytificationToCompactZariski h₀ h₁ hA hdet D hD
private abbrev F := SheafOfModules.toSheaf (Y h₀ h₁ hA hdet D hD).left.ringCatSheaf

private theorem normalizeAnalyticSquare {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {A A₀ B B₀ : C} {E T : D}
    {u : A ⟶ A₀} {r : A ⟶ B} {d : B ⟶ B₀}
    {z : F.obj A₀ ⟶ T} {m : F.obj B₀ ⟶ E} {n : E ⟶ T}
    (h : F.map (𝟙 A ≫ u) ≫ z = (F.map (r ≫ d) ≫ m) ≫ n) :
    F.map u ≫ z = F.map r ≫ F.map d ≫ m ≫ n := by
  simpa only [Category.id_comp,F.map_comp,Category.assoc] using h

private theorem normalizeResiduePrefix {C D : Type*} [Category C] [Category D]
    (P : C ⥤ D) {A B : D} {A' B' T : C}
    {r : A ⟶ B} {d : B ⟶ P.obj A'} {p : A ⟶ P.obj T}
    {m : A' ⟶ B'} {n : B' ⟶ T} {w : B ⟶ P.obj T}
    (h₂ : d ≫ P.map (m ≫ n) = w)
    (h₁ : p = r ≫ d ≫ P.map m ≫ P.map n) :
    p = r ≫ w := by
  rw [h₁,← P.map_comp,h₂]

set_option linter.defProp false in
def witnessCompactRegularClosedCoefficient_old_join (q : ℕ) :=
  let P₀ := P (k h₀ h₁ hA hdet D hD)
  let h := witnessCompactActualAnalyticResidueSquare h₀ h₁ hA hdet D hD hForm q
  let hNorm := witnessCompactRegularClosedCoefficient_old h₀ h₁ hA hdet D hD q
  normalizeResiduePrefix P₀ hNorm (normalizeAnalyticSquare (F h₀ h₁ hA hdet D hD) h)

#print axioms witnessCompactRegularClosedCoefficient_old_join

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
