import MumfordUpstream.CubicOddPolePointProjection
import MumfordUpstream.CubicPoleIntegrationDeck

/-! # The filtered pole reduction with an ordinary relative Betti sign -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory TopologicalSpace Set
open MumfordUpstream.CubicAnalyticJets
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false

private abbrev d : ambientTop ⟶ ambientTop := (TopCat.isoOfHomeo ambientSignHomeomorphism).hom
private abbrev hd : MapsTo d (ambientComplement : Set ambientTop) ambientComplement :=
  fun x hx => (ambientComplementSignHomeomorphism ⟨x, hx⟩).property
private abbrev τ := relativeSingularCohomologyMap (ModuleCat.of ℂ ℂ) d hd 6
private abbrev π := oddGlobalPoleProjection 5 2 singularSupport singularSupport_sign

theorem witnessGlobalDoublePoleClass_oddProjection (a : WitnessGlobalDoublePoleForms)
    (ha : τ (witnessGlobalDoublePoleClass a) = -witnessGlobalDoublePoleClass a) :
    witnessGlobalDoublePoleClass (π a) = witnessGlobalDoublePoleClass a := by
  let b := globalPoleSign 5 2 singularSupport singularSupport_sign a
  let f := witnessGlobalDoublePoleClass
  change f ((1 / 2 : ℂ) • (a - b)) = f a
  calc
    _ = (1 / 2 : ℂ) • f (a - b) := f.map_smul _ _
    _ = (1 / 2 : ℂ) • (f a - f b) := congrArg ((1 / 2 : ℂ) • ·) (f.map_sub a b)
    _ = f a := by
      have h : f b = -f a := (witnessGlobalDoublePoleClass_deck a).trans ha
      rw [h, sub_neg_eq_add, ← two_smul ℂ, smul_smul]
      norm_num

/-- The filtration comparison may produce a pole representative without a
sign assumption on the form. The ordinary relative class supplies the sign,
and averaging leaves the two point-jet constraints unchanged. -/
theorem witnessOddRelativeBetti_eq_bot_of_filtered_pole_comparison (V : Submodule ℂ WitnessRelativeBetti6)
    (hOdd : ∀ x ∈ V, τ x = -x)
    (comparison : ∀ x ∈ V, ∃ a : WitnessPoleHypercohomology5, ambientPoleToRelativeBetti a = x ∧
      let form := witnessPoleHypercohomologyForm a
      doublePoleJet chartEquation0_ne_zero (actualGlobalFirstPointPole form) = 0 ∧
      doublePoleJet chartEquation1_ne_zero (actualGlobalSecondPointPole form) = 0) : V = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  obtain ⟨a, ha, h₀, h₁⟩ := comparison x hx
  let b := witnessPoleHypercohomologyForm a
  have hb : witnessGlobalDoublePoleClass b = x := (witnessGlobalDoublePoleClass_of_hypercohomology a).trans ha
  have hbOdd : τ (witnessGlobalDoublePoleClass b) = -witnessGlobalDoublePoleClass b := by simpa only [hb] using hOdd x hx
  have hp := witnessGlobalDoublePoleClass_oddProjection b hbOdd
  obtain ⟨h₀', h₁'⟩ := oddGlobalPoleProjection_point_jets b h₀ h₁
  have hz := actualOddPoleForm_eq_zero_of_local_jet_maps (π b)
    (oddGlobalPoleProjection_odd 5 2 singularSupport singularSupport_sign b) h₀' h₁'
  change x = 0
  rw [← hb, ← hp, hz, map_zero]

#print axioms witnessGlobalDoublePoleClass_oddProjection
#print axioms witnessOddRelativeBetti_eq_bot_of_filtered_pole_comparison

end

end MumfordUpstream.CubicAmbientTopology
