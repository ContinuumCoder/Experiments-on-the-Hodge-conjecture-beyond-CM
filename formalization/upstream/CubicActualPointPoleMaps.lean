import MumfordUpstream.CubicActualPointJets

/-! # The two analytic local quotients of the actual global pole term -/

namespace MumfordUpstream.CubicAmbientTopology

open Filter Set
open Mumford.Cubic MumfordUpstream.CubicProjectiveTopology MumfordUpstream.CubicAnalyticJets
open OAI.AlgebraicGeometry.ComplexGroups.HolomorphicAlgebraicity.HolomorphicGerms.Constructions.Germs
open scoped Topology

noncomputable section

abbrev singularSupport : Set CompactAmbient := witnessInclusion '' compactWitnessPoints
abbrev WitnessGlobalDoublePoleForms := GloballyRepresentedPoleForms 5 2 singularSupport

theorem singularSupport_sign (x : CompactAmbient) (hx : x ∈ singularSupport) :
    ambientSignHomeomorphism x ∈ singularSupport := by
  rwa [ambientSingularPoints_sign_fixed hx]

theorem actualPoleNumeratorGerm_mem_originIdeal (form : WitnessGlobalDoublePoleForms)
    (a : WitnessAffine) (ha : a ∈ witnessAffineSingularPoints) :
    actualPoleNumeratorGerm singularSupport form a.val ∈ originIdeal 5 := by
  have hp : ambientChartParametrization finiteEChart (witnessAffineToAmbientModel a.val) ∈ singularSupport := by
    rw [witnessAffine_chart_matches_embedding]
    apply mem_image_of_mem
    rcases (show a = witnessAffinePoint0 ∨ a = witnessAffinePoint1 by
      simpa only [witnessAffineSingularPoints, mem_insert_iff, mem_singleton_iff] using ha) with rfl | rfl
    · simp [compactWitnessPoints, compactWitnessPoint0]
    · simp [compactWitnessPoints, compactWitnessPoint1]
  rw [mem_originIdeal]
  change globalChartNumeratorValue finiteEChart 5 2 singularSupport form (normalizedPatchFrame 0)
    (witnessAffineToAmbientModel (a.val + 0)) = 0
  rw [add_zero]
  exact globalChartNumeratorValue_vanishes finiteEChart 5 2 singularSupport form (normalizedPatchFrame 0) _ hp

theorem chartEquation0_is_normalized_actual_germ :
    chartEquation0.val = ((fun t : WitnessAffineCoordinates =>
      (150 : ℂ)⁻¹ * ambientDefiningFunction finiteEChart (witnessAffineToAmbientModel (witnessPoint0Coordinates + t))) :
      Germ (𝓝 (0 : WitnessAffineCoordinates)) ℂ) := by
  rw [chartEquation0, polynomialGerm_germ]
  apply congrArg (fun f : WitnessAffineCoordinates → ℂ => (f : Germ (𝓝 (0 : WitnessAffineCoordinates)) ℂ))
  funext t
  rw [ambientDefiningFunction_on_witnessAffine]
  simp [normalizedLocalChart0, localChartEquation0, witnessPoint0Coordinates, witnessAffineEquation,
    scaledCubicEquation, Pi.add_apply, map_ofNat]

theorem chartEquation1_is_normalized_actual_germ :
    chartEquation1.val = ((fun t : WitnessAffineCoordinates =>
      (150 : ℂ)⁻¹ * ambientDefiningFunction finiteEChart (witnessAffineToAmbientModel (witnessPoint1Coordinates + t))) :
      Germ (𝓝 (0 : WitnessAffineCoordinates)) ℂ) := by
  rw [chartEquation1, polynomialGerm_germ]
  apply congrArg (fun f : WitnessAffineCoordinates → ℂ => (f : Germ (𝓝 (0 : WitnessAffineCoordinates)) ℂ))
  funext t
  rw [ambientDefiningFunction_on_witnessAffine]
  simp [normalizedLocalChart1, localChartEquation1, witnessPoint1Coordinates, witnessAffineEquation,
    scaledCubicEquation, Pi.add_apply, map_ofNat, map_neg]

def actualGlobalFirstPointPole (form : WitnessGlobalDoublePoleForms) : doublePoleSpace chartEquation0 :=
  numeratorToDoublePole chartEquation0_ne_zero
    ⟨actualPoleNumeratorGerm singularSupport form witnessPoint0Coordinates,
      actualPoleNumeratorGerm_mem_originIdeal form witnessAffinePoint0 (by simp [witnessAffineSingularPoints])⟩

def actualGlobalSecondPointPole (form : WitnessGlobalDoublePoleForms) : doublePoleSpace chartEquation1 :=
  numeratorToDoublePole chartEquation1_ne_zero
    ⟨actualPoleNumeratorGerm singularSupport form witnessPoint1Coordinates,
      actualPoleNumeratorGerm_mem_originIdeal form witnessAffinePoint1 (by simp [witnessAffineSingularPoints])⟩

/-- The actual local meromorphic jet maps have zero common kernel on the odd global pole forms. -/
theorem actualOddPoleForm_eq_zero_of_local_jet_maps (form : WitnessGlobalDoublePoleForms)
    (hOdd : globalPoleSign 5 2 singularSupport singularSupport_sign form = -form)
    (h₀ : doublePoleJet chartEquation0_ne_zero (actualGlobalFirstPointPole form) = 0)
    (h₁ : doublePoleJet chartEquation1_ne_zero (actualGlobalSecondPointPole form) = 0) : form = 0 :=
  actualOddPoleForm_eq_zero_of_point_jets singularSupport singularSupport_sign form hOdd
    ((doublePoleJet_eq_zero_iff chartEquation0_ne_zero _).mp h₀)
    ((doublePoleJet_eq_zero_iff chartEquation1_ne_zero _).mp h₁)

#print axioms chartEquation0_is_normalized_actual_germ
#print axioms chartEquation1_is_normalized_actual_germ
#print axioms actualOddPoleForm_eq_zero_of_local_jet_maps

end

end MumfordUpstream.CubicAmbientTopology
