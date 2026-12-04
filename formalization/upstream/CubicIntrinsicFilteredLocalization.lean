import MumfordUpstream.CubicIntrinsicRelativePointComparison
import MumfordUpstream.CubicFilteredPoleLocalization

/-! # The filtered localization input for the intrinsic odd part -/

namespace MumfordUpstream.CubicIntrinsicOddComplement

open CategoryTheory
open MumfordUpstream.CubicProjectiveTopology MumfordUpstream.CubicAmbientTopology
open MumfordUpstream.CubicAnalyticJets MumfordUpstream.CubicOddRelativeCohomology
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

private abbrev Boundary := relativeCohomologyConnecting (ModuleCat.of ℂ ℂ) ambientTop
  (ambientComplement : Set ambientTop) 5

/-- The intrinsic odd intersection Hodge calculation reduces to the
filtered normal-orientation comparison, strictness of the ordinary
localization boundary, and the two point conditions on pole classes. -/
theorem compactIntrinsicOddFiltration_eq_bot_of_strict_localization
    (F : ℤ → Submodule ℂ ComplexWitnessIH4)
    (Fcompl : Submodule ℂ WitnessComplementBetti5) (Frel : Submodule ℂ WitnessRelativeBetti6)
    (hF : (F 3 ⊓ compactWitnessOddIH4).map compactIntrinsicComplexIH4ToRelative ≤ Frel)
    (hstrict : Fcompl.map Boundary.hom = Frel ⊓ Boundary.hom.range)
    (hpoles : ambientPoleToComplementBetti.hom.range = Fcompl)
    (hpoint : ∀ a : WitnessPoleHypercohomology5,
      (∀ i, compactRelativeComplexPointGerm i 6 (ambientPoleToRelativeBetti a) = 0) →
      let form := witnessPoleHypercohomologyForm a
      doublePoleJet chartEquation0_ne_zero (actualGlobalFirstPointPole form) = 0 ∧
        doublePoleJet chartEquation1_ne_zero (actualGlobalSecondPointPole form) = 0) :
    F 3 ⊓ compactWitnessOddIH4 = ⊥ := by
  apply compactWitnessIntrinsicOddFiltration_eq_bot_of_lift_and_jets F
  intro x hx
  have hxF := hF (show compactIntrinsicComplexIH4ToRelative x ∈
    (F 3 ⊓ compactWitnessOddIH4).map compactIntrinsicComplexIH4ToRelative from ⟨x, hx, rfl⟩)
  have hsign : compactWitnessSignComplexIH4 x = -x :=
    eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp hx.2)
  have hodd := compactIntrinsicComplexIH4ToRelative_deck x
  rw [hsign, map_neg] at hodd
  obtain ⟨a, ha⟩ := witnessOddRelative_strict_pole_lift Fcompl Frel hstrict hpoles _ hxF hodd
  refine ⟨a, ha, hpoint a ?_⟩
  intro i
  rw [ha]
  exact compactIntrinsicComplexIH4ToRelative_pointGerm_zero i x

#print axioms compactIntrinsicOddFiltration_eq_bot_of_strict_localization

end

end MumfordUpstream.CubicIntrinsicOddComplement
