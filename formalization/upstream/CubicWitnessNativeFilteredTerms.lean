import MumfordUpstream.CubicHodgeIdealPoleComparison

/-! The local section conditions define a full realization of the
two analytic pole terms on the original compact witness. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory TopologicalSpace Opposite Set
open MumfordUpstream.CubicProjectiveTopology
open OAI.AlgebraicGeometry.Comparison.Betti

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

private abbrev Z := witnessInclusion '' compactWitnessPoints

private theorem finiteZ : Z.Finite :=
  ((finite_singleton compactWitnessPoint1).insert compactWitnessPoint0).image witnessInclusion

/-- Both filtered terms include every holomorphic form satisfying the
specified local numerator conditions. The differential is exterior
differentiation on the complement. -/
def compactWitnessNativeFilteredTerms : WitnessHodgeIdealTerms where
  four := ambientPolePresheaf 4 1 ∅
  five := ambientPolePresheaf 5 2 Z
  d := ambientPolePresheafDifferential
  inclFour := ambientPoleFormsInclusion 4 1 ∅
  inclFive := ambientPoleFormsInclusion 5 2 Z
  exteriorCompatibility := by
    apply NatTrans.ext
    funext W
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro form
    change ((Holomorphic.DeRhamComplex.complex AmbientModel (↥(W.unop ⊓ ambientComplement))).d 4 5) form.val =
      Holomorphic.DeRhamComplex.differential AmbientModel (↥(W.unop ⊓ ambientComplement)) 4 form.val
    rw [Holomorphic.DeRhamComplex.complex_d]
    rfl
  fourGerms W x :=
    (ambientPoleFormsOnOpen_iff_germTest 4 1 ∅ finite_empty W.unop x.val).mp x.property
  fiveGerms W x :=
    (ambientPoleFormsOnOpen_iff_germTest 5 2 Z finiteZ W.unop x.val).mp x.property

theorem compactWitnessNativeFilteredTerms_four_range (W : (Opens CompactAmbient)ᵒᵖ)
    (v : (ambientComplementFormPresheaf 4).obj W) :
    (∃ u : compactWitnessNativeFilteredTerms.four.obj W,
      compactWitnessNativeFilteredTerms.inclFour.app W u = v) ↔
      PoleNumeratorGermTest 4 1 ∅ W.unop v := by
  constructor
  · rintro ⟨u, rfl⟩
    exact compactWitnessNativeFilteredTerms.fourGerms W u
  · intro h
    exact ⟨⟨v, (ambientPoleFormsOnOpen_iff_germTest 4 1 ∅ finite_empty W.unop v).mpr h⟩, rfl⟩

theorem compactWitnessNativeFilteredTerms_five_range (W : (Opens CompactAmbient)ᵒᵖ)
    (v : (ambientComplementFormPresheaf 5).obj W) :
    (∃ u : compactWitnessNativeFilteredTerms.five.obj W,
      compactWitnessNativeFilteredTerms.inclFive.app W u = v) ↔
      PoleNumeratorGermTest 5 2 Z W.unop v := by
  constructor
  · rintro ⟨u, rfl⟩
    exact compactWitnessNativeFilteredTerms.fiveGerms W u
  · intro h
    exact ⟨⟨v, (ambientPoleFormsOnOpen_iff_germTest 5 2 Z finiteZ W.unop v).mpr h⟩, rfl⟩

theorem compactWitnessNativeFilteredTerms_complex :
    compactWitnessNativeFilteredTerms.filteredComplex = ambientPoleComplex := rfl

theorem compactWitnessNativeFilteredTerms_Betti :
    compactWitnessNativeFilteredTerms.filteredBettiMap = ambientPoleToComplementBetti := rfl

#print axioms compactWitnessNativeFilteredTerms
#print axioms compactWitnessNativeFilteredTerms_five_range
#print axioms compactWitnessNativeFilteredTerms_Betti

end
end MumfordUpstream.CubicAmbientTopology
