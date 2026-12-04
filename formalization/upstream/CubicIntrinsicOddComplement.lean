import MumfordUpstream.CubicIntrinsicIHRelativeDeck
import MumfordUpstream.CubicIHRelativeCoefficients
import MumfordUpstream.CubicOddRelativeCohomology

/-! # The intrinsic odd cubic intersection cohomology in the complement -/

namespace MumfordUpstream.CubicIntrinsicOddComplement

open CategoryTheory CategoryTheory.Limits TopologicalSpace Set
open MumfordUpstream.CubicProjectiveTopology MumfordUpstream.CubicAmbientTopology
open MumfordUpstream.CubicIntrinsicIHRelativeDeck
open MumfordUpstream.CubicOddRelativeCohomology
open MumfordUpstream.CubicAnalyticJets
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev e := compactIntrinsicIH4RelativeGermKernelEquiv

/-- The intrinsic rational comparison extends to the actual complex relative
Betti group of the compact projective ambient pair. -/
def compactIntrinsicComplexIH4ToRelative := compactWitnessComplexIH4ToRelative e

/-- The complex comparison is injective. -/
theorem compactIntrinsicComplexIH4ToRelative_injective : Function.Injective compactIntrinsicComplexIH4ToRelative :=
  compactWitnessComplexIH4ToRelative_injective e

/-- The actual ambient relative deck map agrees with the complexified intrinsic IH map. -/
theorem compactIntrinsicComplexIH4ToRelative_deck (x : ComplexWitnessIH4) :
    actualDeckOnDegreeSix ℂ (compactIntrinsicComplexIH4ToRelative x) =
      compactIntrinsicComplexIH4ToRelative (compactWitnessSignComplexIH4 x) :=
  compactWitnessComplexIH4ToRelative_deck e
    (fun x => (compactIntrinsicIH4RelativeGermKernelEquiv_deck x).symm) x

private abbrev relOdd := negativeSubmodule (actualDeckOnDegreeSix ℂ).hom

/-- The intrinsic odd intersection cohomology injects into the odd degree-six
relative Betti group, retaining the original geometric sign action. -/
def compactIntrinsicOddIH4ToRelative : compactWitnessOddIH4 →ₗ[ℂ] relOdd :=
  (compactIntrinsicComplexIH4ToRelative.domRestrict compactWitnessOddIH4).codRestrict relOdd (fun x => by
    apply (mem_negativeSubmodule _ _).mpr
    have hx : compactWitnessSignComplexIH4 x.val = -x.val :=
      (mem_negativeSubmodule compactWitnessSignComplexIH4 _).mp x.property
    change actualDeckOnDegreeSix ℂ (compactIntrinsicComplexIH4ToRelative x.val) =
      -compactIntrinsicComplexIH4ToRelative x.val
    rw [compactIntrinsicComplexIH4ToRelative_deck, hx, map_neg])

/-- The geometric connecting map then puts the intrinsic odd intersection
cohomology inside degree five of the actual complement. -/
def compactIntrinsicOddIH4ToComplement :=
  (compactCubicScalarOddRelativeEquiv ℂ).symm.toLinearMap.comp compactIntrinsicOddIH4ToRelative

theorem compactIntrinsicOddIH4ToComplement_injective : Function.Injective compactIntrinsicOddIH4ToComplement :=
  (compactCubicScalarOddRelativeEquiv ℂ).symm.injective.comp
    (fun _ _ h => Subtype.ext (compactIntrinsicComplexIH4ToRelative_injective (congrArg Subtype.val h)))

/-- The localization connecting map sends the complement comparison to the
intrinsic relative Betti class. -/
theorem compactIntrinsicOddIH4ToComplement_connecting (x : compactWitnessOddIH4) :
    relativeCohomologyConnecting (ModuleCat.of ℂ ℂ) ambientTop (ambientComplement : Set ambientTop) 5
      (compactIntrinsicOddIH4ToComplement x).val = compactIntrinsicComplexIH4ToRelative x.val := by
  have h := (compactCubicScalarOddRelativeEquiv ℂ).apply_symm_apply (compactIntrinsicOddIH4ToRelative x)
  exact congrArg Subtype.val h

/-- Representing the odd intersection-cohomology class by a pole class in
the complement agrees with representing its normalized relative class. -/
theorem compactIntrinsicOddIH4ToComplement_lift_iff (x : compactWitnessOddIH4) (a : WitnessPoleHypercohomology5) :
    ambientPoleToComplementBetti a = (compactIntrinsicOddIH4ToComplement x).val ↔
      ambientPoleToRelativeBetti a = compactIntrinsicComplexIH4ToRelative x.val := by
  let δ := relativeCohomologyConnecting (ModuleCat.of ℂ ℂ) ambientTop (ambientComplement : Set ambientTop) 5
  have : Mono δ := (relativeCohomology_exact_subspace (ModuleCat.of ℂ ℂ) ambientTop _ 5).mono_g
    ((compactAmbientScalarBetti_five_isZero ℂ).eq_zero_of_src _)
  have hi : Function.Injective δ.hom := (ModuleCat.mono_iff_injective δ).1 inferInstance
  change _ = _ ↔ δ.hom (ambientPoleToComplementBetti a) = _
  rw [← compactIntrinsicOddIH4ToComplement_connecting x]
  exact hi.eq_iff.symm

set_option maxHeartbeats 1200000 in
/-- The complement formulation of the filtered double-pole reduction. -/
theorem compactIntrinsicOddFiltration_eq_bot_of_complement_lift_and_jets
    (F : ℤ → Submodule ℂ ComplexWitnessIH4)
    (filteredComparison : ∀ x : compactWitnessOddIH4, x.val ∈ F 3 → ∃ a : WitnessPoleHypercohomology5,
      ambientPoleToComplementBetti a = (compactIntrinsicOddIH4ToComplement x).val ∧
        let form := witnessPoleHypercohomologyForm a
        doublePoleJet chartEquation0_ne_zero (actualGlobalFirstPointPole form) = 0 ∧
          doublePoleJet chartEquation1_ne_zero (actualGlobalSecondPointPole form) = 0) :
    F 3 ⊓ compactWitnessOddIH4 = ⊥ := by
  apply compactWitnessIntrinsicOddFiltration_eq_bot_of_lift_and_jets F
  intro x hx
  obtain ⟨a, ha, hj⟩ := filteredComparison ⟨x, hx.2⟩ hx.1
  exact ⟨a, (compactIntrinsicOddIH4ToComplement_lift_iff ⟨x, hx.2⟩ a).mp ha, hj⟩

#print axioms compactIntrinsicComplexIH4ToRelative_deck
#print axioms compactIntrinsicOddIH4ToComplement_injective
#print axioms compactIntrinsicOddIH4ToComplement_connecting
#print axioms compactIntrinsicOddIH4ToComplement_lift_iff
#print axioms compactIntrinsicOddFiltration_eq_bot_of_complement_lift_and_jets

end

end MumfordUpstream.CubicIntrinsicOddComplement
