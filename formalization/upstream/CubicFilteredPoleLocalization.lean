import MumfordUpstream.CubicNativeFilteredAveraging

/-! # The strict support boundary and the analytic pole computation -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory TopologicalSpace Set
open MumfordUpstream.CubicAnalyticJets MumfordUpstream.CubicOddRelativeCohomology
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

private abbrev C := ModuleCat.of ℂ ℂ
private abbrev Z := ambientTop
private abbrev U : Set Z := ambientComplement
private abbrev d : Z ⟶ Z := (TopCat.isoOfHomeo ambientSignHomeomorphism).hom
private abbrev hd : MapsTo d U U := fun x hx => (ambientComplementSignHomeomorphism ⟨x, hx⟩).property
private abbrev δ := relativeCohomologyConnecting C Z U 5
private abbrev τ := relativeSingularCohomologyMap C d hd 6

abbrev WitnessComplementBetti5 := Basic.singularCohomology C (TopCat.of U) 5

private theorem odd_mem_supportBoundaryRange (x : WitnessRelativeBetti6) (hx : τ x = -x) :
    x ∈ δ.hom.range := by
  let e := compactCubicScalarOddRelativeEquiv ℂ
  let b : negativeSubmodule τ.hom := ⟨x, (mem_negativeSubmodule τ.hom _).mpr hx⟩
  refine ⟨(e.symm b).val, ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply b)

/-- Strictness of the actual support boundary lifts an odd filtered class
through the complement. A comparison identifying the pole complex with the
relevant filtration on the complement supplies the desired pole class. -/
theorem witnessOddRelative_strict_pole_lift
    (Fcompl : Submodule ℂ WitnessComplementBetti5) (Frel : Submodule ℂ WitnessRelativeBetti6)
    (hstrict : Fcompl.map δ.hom = Frel ⊓ δ.hom.range)
    (hpoles : ambientPoleToComplementBetti.hom.range = Fcompl)
    (x : WitnessRelativeBetti6) (hx : x ∈ Frel) (hodd : τ x = -x) :
    ∃ a : WitnessPoleHypercohomology5, ambientPoleToRelativeBetti a = x := by
  have hr : x ∈ Frel ⊓ δ.hom.range := ⟨hx, odd_mem_supportBoundaryRange x hodd⟩
  rw [← hstrict] at hr
  obtain ⟨z, hz, rfl⟩ := hr
  rw [← hpoles] at hz
  obtain ⟨a, rfl⟩ := hz
  exact ⟨a, rfl⟩

/-- The odd degree-six intersection calculation uses strictness, the
comparison on the complement, and the comparison of the actual local point
maps with the two jet kernels. -/
theorem witnessOddRelative_eq_bot_of_strict_pole_localization
    (V Frel : Submodule ℂ WitnessRelativeBetti6) (Fcompl : Submodule ℂ WitnessComplementBetti5)
    (hV : V ≤ Frel) (hodd : ∀ x ∈ V, τ x = -x)
    (hstrict : Fcompl.map δ.hom = Frel ⊓ δ.hom.range)
    (hpoles : ambientPoleToComplementBetti.hom.range = Fcompl)
    (hpoint : ∀ a : WitnessPoleHypercohomology5, ambientPoleToRelativeBetti a ∈ V →
      let form := witnessPoleHypercohomologyForm a
      doublePoleJet chartEquation0_ne_zero (actualGlobalFirstPointPole form) = 0 ∧
      doublePoleJet chartEquation1_ne_zero (actualGlobalSecondPointPole form) = 0) : V = ⊥ := by
  apply witnessOddRelativeBetti_eq_bot_of_filtered_pole_comparison V hodd
  intro x hx
  obtain ⟨a, ha⟩ := witnessOddRelative_strict_pole_lift Fcompl Frel hstrict hpoles x (hV hx) (hodd x hx)
  exact ⟨a, ha, hpoint a (ha.symm ▸ hx)⟩

#print axioms witnessOddRelative_strict_pole_lift
#print axioms witnessOddRelative_eq_bot_of_strict_pole_localization

end

end MumfordUpstream.CubicAmbientTopology
