import MumfordUpstream.CubicSingularRelativeKernel
import MumfordUpstream.CubicIntrinsicIHRelativeDeck
import MumfordUpstream.CubicNativeFilteredAveraging
import MumfordUpstream.CubicOddRelativeCoefficients

/-! # The actual relative-Betti map from intersection cohomology -/

namespace MumfordUpstream.CubicAmbientTopology

open MumfordUpstream.CubicProjectiveTopology MumfordUpstream.CubicSingularRelativeKernel
open MumfordUpstream.CubicOddRelativeCohomology MumfordUpstream.RelativeBettiCoefficientExtension
open MumfordUpstream.CubicAnalyticJets
open MumfordUpstream.CubicIntrinsicIHRelativeDeck
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open CategoryTheory
open scoped TensorProduct

noncomputable section

private abbrev RationalRelative := relativeSingularCohomology (ModuleCat.of ℚ ℚ) ambientTop
  (ambientComplement : Set ambientTop) 6

variable (e : compactWitnessIH4 ≃ₗ[ℚ] compactCubicRelativeGermKernel)

/-- Forget the two vanishing germ conditions through the intrinsic
degree-four intersection cohomology comparison. -/
def compactWitnessIH4ToRelative : compactWitnessIH4 →ₗ[ℚ] RationalRelative :=
  compactCubicRelativeGermKernel.subtype.comp e.toLinearMap

theorem compactWitnessIH4ToRelative_injective : Function.Injective (compactWitnessIH4ToRelative e) :=
  Subtype.val_injective.comp e.injective

/-- Extension of the rational intersection-cohomology comparison to the
relative Betti cohomology of the actual pair with complex coefficients. -/
def compactWitnessComplexIH4ToRelative : ComplexWitnessIH4 →ₗ[ℂ] WitnessRelativeBetti6 :=
  (relativeCohomologyCoefficientMap ℂ ambientTop (ambientComplement : Set ambientTop) 6).comp
    ((compactWitnessIH4ToRelative e).baseChange ℂ)

theorem compactWitnessComplexIH4ToRelative_injective : Function.Injective (compactWitnessComplexIH4ToRelative e) := by
  let f := compactWitnessIH4ToRelative e
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (compactWitnessIH4ToRelative_injective e))
  have hi : Function.Injective (f.baseChange ℂ) := by
    have hbase : (g.baseChange ℂ).comp (f.baseChange ℂ) = LinearMap.id := by
      rw [← LinearMap.baseChange_comp, hg, LinearMap.baseChange_id]
    exact Function.LeftInverse.injective (fun x => LinearMap.congr_fun hbase x)
  exact (relativeCohomologyCoefficientMap_injective ℂ ambientTop _ 6).comp hi

theorem compactWitnessComplexIH4ToRelative_deck
    (he : ∀ x, actualDeckOnDegreeSix ℚ (compactWitnessIH4ToRelative e x) =
      compactWitnessIH4ToRelative e (compactWitnessSignIH4 x))
    (x : ComplexWitnessIH4) :
    actualDeckOnDegreeSix ℂ (compactWitnessComplexIH4ToRelative e x) =
      compactWitnessComplexIH4ToRelative e (compactWitnessSignComplexIH4 x) := by
  let c := relativeCohomologyCoefficientMap ℂ ambientTop (ambientComplement : Set ambientTop) 6
  let d : ambientTop ⟶ ambientTop := (TopCat.isoOfHomeo ambientSignHomeomorphism).hom
  let hd : Set.MapsTo d (ambientComplement : Set ambientTop) (ambientComplement : Set ambientTop) :=
    fun y hy => (ambientComplementSignHomeomorphism ⟨y, hy⟩).property
  rw [compactWitnessComplexIH4ToRelative, LinearMap.comp_apply, LinearMap.comp_apply]
  change (relativeSingularCohomologyMap (ModuleCat.of ℂ ℂ) d hd 6)
      (c ((compactWitnessIH4ToRelative e).baseChange ℂ x)) =
    c ((compactWitnessIH4ToRelative e).baseChange ℂ (compactWitnessSignComplexIH4 x))
  rw [relativeCohomologyCoefficientMap_naturality]
  congr 1
  have h :
      (actualDeckOnDegreeSix ℚ).hom.comp (compactWitnessIH4ToRelative e) =
        (compactWitnessIH4ToRelative e).comp compactWitnessSignIH4.toLinearMap :=
    LinearMap.ext he
  have h' := congrArg (LinearMap.baseChange ℂ) h
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at h'
  exact LinearMap.congr_fun h' x

/-- A filtered lift through the actual relative Betti map with the two
point conditions suffices for the odd intersection Hodge vanishing. -/
theorem compactWitnessOddFiltration_eq_bot_of_actual_relative_lift
    (F : ℤ → Submodule ℂ ComplexWitnessIH4)
    (filteredComparison : ∀ x ∈ F 3 ⊓ compactWitnessOddIH4, ∃ a : WitnessPoleHypercohomology5,
      ambientPoleToRelativeBetti a = compactWitnessComplexIH4ToRelative e x ∧ witnessOddPointConditions a) :
    F 3 ⊓ compactWitnessOddIH4 = ⊥ :=
  compactWitnessOddFiltration_eq_bot_of_native_comparison F (compactWitnessComplexIH4ToRelative e)
    (compactWitnessComplexIH4ToRelative_injective e) filteredComparison

/-- Under the normalized intrinsic comparison, the two local jet
conditions suffice for a filtered lift. The sign of the relative class
allows the representative itself to be averaged after the lift. -/
theorem compactWitnessOddFiltration_eq_bot_of_relative_lift_and_jets
    (he : ∀ x, actualDeckOnDegreeSix ℚ (compactWitnessIH4ToRelative e x) =
      compactWitnessIH4ToRelative e (compactWitnessSignIH4 x))
    (F : ℤ → Submodule ℂ ComplexWitnessIH4)
    (filteredComparison : ∀ x ∈ F 3 ⊓ compactWitnessOddIH4, ∃ a : WitnessPoleHypercohomology5,
      ambientPoleToRelativeBetti a = compactWitnessComplexIH4ToRelative e x ∧
        let form := witnessPoleHypercohomologyForm a
        doublePoleJet chartEquation0_ne_zero (actualGlobalFirstPointPole form) = 0 ∧
        doublePoleJet chartEquation1_ne_zero (actualGlobalSecondPointPole form) = 0) :
    F 3 ⊓ compactWitnessOddIH4 = ⊥ := by
  let f := compactWitnessComplexIH4ToRelative e
  let V := (F 3 ⊓ compactWitnessOddIH4).map f
  have hV : V = ⊥ := by
    apply witnessOddRelativeBetti_eq_bot_of_filtered_pole_comparison
    · rintro _ ⟨x, hx, rfl⟩
      have hsign : compactWitnessSignComplexIH4 x = -x :=
        eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp hx.2)
      change actualDeckOnDegreeSix ℂ (f x) = -f x
      exact (compactWitnessComplexIH4ToRelative_deck e he x).trans (by rw [hsign, map_neg])
    · rintro _ ⟨x, hx, rfl⟩
      exact filteredComparison x hx
  apply le_antisymm _ bot_le
  intro x hx
  have hfx : f x ∈ V := ⟨x, hx, rfl⟩
  rw [hV, Submodule.mem_bot] at hfx
  change x = 0
  exact compactWitnessComplexIH4ToRelative_injective e (hfx.trans (f.map_zero).symm)

/-- The unparameterized comparison uses the intrinsic deck action and
the orientation from the complex normal to the regular divisor. Only the
filtered lift and its two local jet conditions remain as inputs. -/
theorem compactWitnessIntrinsicOddFiltration_eq_bot_of_lift_and_jets
    (F : ℤ → Submodule ℂ ComplexWitnessIH4)
    (filteredComparison : ∀ x ∈ F 3 ⊓ compactWitnessOddIH4, ∃ a : WitnessPoleHypercohomology5,
      ambientPoleToRelativeBetti a = compactWitnessComplexIH4ToRelative compactIntrinsicIH4RelativeGermKernelEquiv x ∧
        let form := witnessPoleHypercohomologyForm a
        doublePoleJet chartEquation0_ne_zero (actualGlobalFirstPointPole form) = 0 ∧
        doublePoleJet chartEquation1_ne_zero (actualGlobalSecondPointPole form) = 0) :
    F 3 ⊓ compactWitnessOddIH4 = ⊥ :=
  compactWitnessOddFiltration_eq_bot_of_relative_lift_and_jets compactIntrinsicIH4RelativeGermKernelEquiv
    (fun x => (compactIntrinsicIH4RelativeGermKernelEquiv_deck x).symm) F filteredComparison

/-- The filtered comparison gives type (2,2) for the pure odd part of
the actual compact witness. -/
theorem compactWitnessOdd_is_diagonal_of_actual_relative_lift
    (F G : ℤ → Submodule ℂ ComplexWitnessIH4)
    (hdecomp : ⨆ p, G p = compactWitnessOddIH4)
    (hF : ∀ p : ℤ, 3 ≤ p → G p ≤ F 3)
    (hconj : ∀ (p : ℤ) (x : ComplexWitnessIH4), x ∈ G p → witnessConjugation x ∈ G (4 - p))
    (filteredComparison : ∀ x ∈ F 3 ⊓ compactWitnessOddIH4, ∃ a : WitnessPoleHypercohomology5,
      ambientPoleToRelativeBetti a = compactWitnessComplexIH4ToRelative e x ∧ witnessOddPointConditions a) :
    compactWitnessOddIH4 = G 2 :=
  compactWitness_odd_is_diagonal_of_filtration_zero F G hdecomp hF hconj
    (compactWitnessOddFiltration_eq_bot_of_actual_relative_lift e F filteredComparison)

#print axioms compactWitnessIH4ToRelative_injective
#print axioms compactWitnessComplexIH4ToRelative_injective
#print axioms compactWitnessComplexIH4ToRelative_deck
#print axioms compactWitnessOddFiltration_eq_bot_of_actual_relative_lift
#print axioms compactWitnessOddFiltration_eq_bot_of_relative_lift_and_jets
#print axioms compactWitnessIntrinsicOddFiltration_eq_bot_of_lift_and_jets
#print axioms compactWitnessOdd_is_diagonal_of_actual_relative_lift

end

end MumfordUpstream.CubicAmbientTopology
