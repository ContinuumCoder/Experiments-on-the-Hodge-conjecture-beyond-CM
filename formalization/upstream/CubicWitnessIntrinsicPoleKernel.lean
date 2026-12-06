import MumfordUpstream.CubicWitnessOrdinaryJet
import MumfordUpstream.CubicIntrinsicFilteredLocalization
import MumfordUpstream.CubicNativeFilteredAveraging

/-! The ordinary intersection subgroup and the pole-represented subgroup
have zero intersection in the odd part, before choosing any filtration. -/

namespace MumfordUpstream.CubicIntrinsicOddComplement

open CategoryTheory
open Mumford.Cubic Mumford.CubicPlaneConfiguration
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicAnalyticJets
open MumfordUpstream.CubicProjectiveTopology MumfordUpstream.CubicOddRelativeCohomology
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence

noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The two ordinary point germs detect the odd global double-pole form. -/
theorem witnessOddPole_eq_zero_of_ordinaryGerms_zero (w : WitnessGlobalDoublePoleForms)
    (hOdd : globalPoleSign 5 2 singularSupport singularSupport_sign w = -w)
    (hG : ∀ j : Fin 2, compactRelativeComplexPointGerm j 6 (witnessIntegratedDoublePoleClass w) = 0) :
    w = 0 := by
  have h₀ : doublePoleJet chartEquation0_ne_zero (actualGlobalFirstPointPole w) = 0 := by
    apply (doublePoleJet_eq_zero_iff chartEquation0_ne_zero _).mpr
    have h := witnessOddPole_jetIdeal_of_ordinaryGerm_zero 0 w hOdd (hG 0)
    rw [witnessCenter_eq,if_pos rfl] at h
    exact h
  have h₁ : doublePoleJet chartEquation1_ne_zero (actualGlobalSecondPointPole w) = 0 := by
    apply (doublePoleJet_eq_zero_iff chartEquation1_ne_zero _).mpr
    have h := witnessOddPole_jetIdeal_of_ordinaryGerm_zero 1 w hOdd (hG 1)
    rw [witnessCenter_eq,if_neg (by decide : (1 : Fin 2) ≠ 0)] at h
    exact h
  exact actualOddPoleForm_eq_zero_of_local_jet_maps w hOdd h₀ h₁

/-- A pole-represented relative class vanishes if it is odd and its
two ordinary point germs vanish. -/
theorem witnessRelativePoleClass_eq_zero_of_odd_germs (a : WitnessPoleHypercohomology5)
    (hOdd : actualDeckOnDegreeSix ℂ (ambientPoleToRelativeBetti a) = -ambientPoleToRelativeBetti a)
    (hg : ∀ j : Fin 2, compactRelativeComplexPointGerm j 6 (ambientPoleToRelativeBetti a) = 0) :
    ambientPoleToRelativeBetti a = 0 := by
  let w := witnessPoleHypercohomologyForm a
  let z := ambientPoleToRelativeBetti a
  let w' := oddGlobalPoleProjection 5 2 singularSupport singularSupport_sign w
  have hw : witnessGlobalDoublePoleClass w = z := witnessGlobalDoublePoleClass_of_hypercohomology a
  have hproj : witnessGlobalDoublePoleClass w' = z := by
    have hs : actualDeckOnDegreeSix ℂ (witnessGlobalDoublePoleClass w) = -witnessGlobalDoublePoleClass w := by
      rw [hw]
      exact hOdd
    exact (witnessGlobalDoublePoleClass_oddProjection w hs).trans hw
  have hSign : globalPoleSign 5 2 singularSupport singularSupport_sign w' = -w' :=
    oddGlobalPoleProjection_odd 5 2 singularSupport singularSupport_sign w
  have hG (j : Fin 2) : compactRelativeComplexPointGerm j 6 (witnessIntegratedDoublePoleClass w') = 0 := by
    rw [← witnessGlobalDoublePoleClass_eq_integration,hproj]
    exact hg j
  have hzero := witnessOddPole_eq_zero_of_ordinaryGerms_zero w' hSign hG
  rw [show ambientPoleToRelativeBetti a = z from rfl,← hproj,hzero,map_zero]

/-- An odd class in the intrinsic intersection subgroup cannot be
represented by a nonzero global double pole in the ambient complement. -/
theorem compactIntrinsicOddIH4_pole_range_inter_eq_bot :
    compactWitnessOddIH4.map compactIntrinsicComplexIH4ToRelative ⊓
      ambientPoleToRelativeBetti.hom.range = ⊥ := by
  apply le_antisymm _ bot_le
  rintro _ ⟨⟨x,hx,rfl⟩,⟨a,ha⟩⟩
  let z := compactIntrinsicComplexIH4ToRelative x
  change z = 0
  have hsign : compactWitnessSignComplexIH4 x = -x :=
    eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp hx)
  have hodd : actualDeckOnDegreeSix ℂ z = -z := by
    rw [compactIntrinsicComplexIH4ToRelative_deck,hsign,map_neg]
  have hA : ambientPoleToRelativeBetti a = z := ha
  have hg (j : Fin 2) : compactRelativeComplexPointGerm j 6 (ambientPoleToRelativeBetti a) = 0 :=
    (congrArg (compactRelativeComplexPointGerm j 6) hA).trans
      (compactIntrinsicComplexIH4ToRelative_pointGerm_zero j x)
  exact hA.symm.trans (witnessRelativePoleClass_eq_zero_of_odd_germs a (hA.symm ▸ hodd) hg)

/-- The only remaining filtered input is that the intrinsic odd Hodge
level has a lift represented by an actual global constrained pole. -/
theorem compactIntrinsicOddFiltration_eq_bot_of_pole_range
    (F : ℤ → Submodule ℂ ComplexWitnessIH4)
    (hF : (F 3 ⊓ compactWitnessOddIH4).map compactIntrinsicComplexIH4ToRelative ≤
      ambientPoleToRelativeBetti.hom.range) : F 3 ⊓ compactWitnessOddIH4 = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  have h : compactIntrinsicComplexIH4ToRelative x ∈
      compactWitnessOddIH4.map compactIntrinsicComplexIH4ToRelative ⊓ ambientPoleToRelativeBetti.hom.range :=
    ⟨⟨x,hx.2,rfl⟩,hF ⟨x,hx,rfl⟩⟩
  rw [compactIntrinsicOddIH4_pole_range_inter_eq_bot] at h
  change x = 0
  exact compactIntrinsicComplexIH4ToRelative_injective
    ((Submodule.mem_bot ℂ).mp h |>.trans compactIntrinsicComplexIH4ToRelative.map_zero.symm)

/-- It suffices to prove the representative theorem directly on the
intrinsic odd image in the complement. -/
theorem compactIntrinsicOddFiltration_eq_bot_of_complement_pole_range
    (F : ℤ → Submodule ℂ ComplexWitnessIH4)
    (hlift : ∀ x : compactWitnessOddIH4, x.val ∈ F 3 →
      (compactIntrinsicOddIH4ToComplement x).val ∈ ambientPoleToComplementBetti.hom.range) :
    F 3 ⊓ compactWitnessOddIH4 = ⊥ := by
  apply compactIntrinsicOddFiltration_eq_bot_of_pole_range F
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨a,ha⟩ := hlift ⟨x,hx.2⟩ hx.1
  exact ⟨a,(compactIntrinsicOddIH4ToComplement_lift_iff ⟨x,hx.2⟩ a).mp ha⟩

/-- The filtration and strictness assertions of the manuscript imply the
remaining global pole lift. The local jet comparison is now a theorem. -/
theorem compactIntrinsicOddFiltration_eq_bot_of_strict_poles
    (F : ℤ → Submodule ℂ ComplexWitnessIH4)
    (Fcompl : Submodule ℂ WitnessComplementBetti5) (Frel : Submodule ℂ WitnessRelativeBetti6)
    (hF : (F 3 ⊓ compactWitnessOddIH4).map compactIntrinsicComplexIH4ToRelative ≤ Frel)
    (hstrict :
      let δ := relativeCohomologyConnecting (ModuleCat.of ℂ ℂ) ambientTop (ambientComplement : Set ambientTop) 5
      Fcompl.map δ.hom = Frel ⊓ δ.hom.range)
    (hpoles : ambientPoleToComplementBetti.hom.range = Fcompl) : F 3 ⊓ compactWitnessOddIH4 = ⊥ := by
  apply compactIntrinsicOddFiltration_eq_bot_of_pole_range F
  rintro _ ⟨x,hx,rfl⟩
  have hs : compactWitnessSignComplexIH4 x = -x :=
    eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp hx.2)
  have hodd := compactIntrinsicComplexIH4ToRelative_deck x
  rw [hs,map_neg] at hodd
  exact witnessOddRelative_strict_pole_lift Fcompl Frel hstrict hpoles _ (hF ⟨x,hx,rfl⟩) hodd

#print axioms compactIntrinsicOddIH4_pole_range_inter_eq_bot
#print axioms witnessOddPole_eq_zero_of_ordinaryGerms_zero
#print axioms witnessRelativePoleClass_eq_zero_of_odd_germs
#print axioms compactIntrinsicOddFiltration_eq_bot_of_pole_range
#print axioms compactIntrinsicOddFiltration_eq_bot_of_complement_pole_range
#print axioms compactIntrinsicOddFiltration_eq_bot_of_strict_poles

end
end MumfordUpstream.CubicIntrinsicOddComplement
