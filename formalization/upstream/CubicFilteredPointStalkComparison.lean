import MumfordUpstream.CubicIntrinsicFilteredLocalization
import MumfordUpstream.CubicFilteredPointJet

/-! The filtered point quotient is a local epimorphism. A compatible injection
from its first filtered term into the actual Betti stalk detects the jet of each
global pole class, without a surjectivity premise on global cohomology. -/

namespace MumfordUpstream.CubicIntrinsicOddComplement

open CategoryTheory Mumford.PointDirectImage
open MumfordUpstream.CubicProjectiveTopology MumfordUpstream.CubicAmbientTopology
open MumfordUpstream.CubicAnalyticJets MumfordUpstream.CubicOddRelativeCohomology
open OAI.AlgebraicGeometry.ComplexGroups.HolomorphicAlgebraicity.HolomorphicGerms.Constructions.Germs
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence

noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

/-- The holomorphic equations used to compute the two actual point jets. -/
def witnessEquationAt : Fin 2 → OriginGerm 5 := ![chartEquation0, chartEquation1]

theorem witnessEquationAt_ne_zero (i : Fin 2) : witnessEquationAt i ≠ 0 := by
  fin_cases i
  · exact chartEquation0_ne_zero
  · exact chartEquation1_ne_zero

theorem witnessEquationAt_derivative_z (i : Fin 2) : derivativeGerm (Fin.last 4) (witnessEquationAt i) =
    2 * coordinate 5 (Fin.last 4) := by
  fin_cases i
  · exact chartEquation0_derivative_z
  · exact chartEquation1_derivative_z

/-- Restriction of a global double-pole form to the specified analytic chart. -/
def witnessLocalPole (a : WitnessPoleHypercohomology5) (i : Fin 2) : doublePoleSpace (witnessEquationAt i) := by
  refine Fin.cases (motive := fun j => doublePoleSpace (witnessEquationAt j)) ?_ ?_ i
  · exact actualGlobalFirstPointPole (witnessPoleHypercohomologyForm a)
  · intro j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact actualGlobalSecondPointPole (witnessPoleHypercohomologyForm a)

/-- The genuine relative singular-cohomology stalk at a witness point. -/
abbrev WitnessRelativePointStalk (i : Fin 2) :=
  (relativeCohomologyPresheaf (ModuleCat.of ℂ ℂ) ambientTop (ambientComplement : Set ambientTop) 6).stalk
    (compactWitnessAmbientSingularPoint i)

/-- At each actual singular point, the map of local double poles onto the
first filtered term determines the kernel of the Betti germ on global pole
classes. The Betti comparison is its indicated commuting injection. -/
theorem witnessPole_pointGerm_zero_iff_jet_zero (i : Fin 2)
    {H : Type} [AddCommGroup H] [Module ℂ H]
    (F : ℤ → Submodule ℂ H) (hF : Antitone F) (h₅ : F 5 = ⊥)
    [FiniteDimensional ℂ (F 4)] (h₄ : Module.finrank ℂ (F 4) = 4)
    (q : doublePoleSpace (witnessEquationAt i) →ₗ[ℂ] level F 1) (hq : Function.Surjective q)
    (hlinear : ∀ (r : OriginGerm 5) (a : originIdeal 5),
      levelOneDistribution F hF h₅ (q (numeratorToDoublePole (witnessEquationAt_ne_zero i) (r • a))) =
        pointJetAction 5 r (levelOneDistribution F hF h₅
          (q (numeratorToDoublePole (witnessEquationAt_ne_zero i) a))))
    (hder : ∀ a : doublePoleSpace (witnessEquationAt i),
      a.val = meromorphicDerivative (Fin.last 4) (germToMeromorphic (witnessEquationAt i))⁻¹ → q a = 0)
    (toStalk : level F 1 →ₗ[ℂ] (WitnessRelativePointStalk i)) (hinj : Function.Injective toStalk)
    (hcomm : ∀ a : WitnessPoleHypercohomology5, toStalk (q (witnessLocalPole a i)) =
      compactRelativeComplexPointGerm i 6 (ambientPoleToRelativeBetti a)) (a : WitnessPoleHypercohomology5) :
    compactRelativeComplexPointGerm i 6 (ambientPoleToRelativeBetti a) = 0 ↔
      doublePoleJet (witnessEquationAt_ne_zero i) (witnessLocalPole a i) = 0 := by
  rw [← hcomm a, ← toStalk.map_zero, hinj.eq_iff]
  exact analyticDoublePoleQuotient_of_equivariantPointMap (witnessEquationAt_ne_zero i) F hF h₅ h₄
    q hq hlinear (witnessEquationAt_derivative_z i) hder (witnessLocalPole a i)

/-- Assemble the strict complement lift and the two stalk kernel comparisons.
The two local comparison injections are used only through their kernel test. -/
theorem compactIntrinsicOddFiltration_eq_bot_of_stalkJetComparison
    (F : ℤ → Submodule ℂ ComplexWitnessIH4)
    (Fcompl : Submodule ℂ WitnessComplementBetti5) (Frel : Submodule ℂ WitnessRelativeBetti6)
    (hF : (F 3 ⊓ compactWitnessOddIH4).map compactIntrinsicComplexIH4ToRelative ≤ Frel)
    (hstrict :
      let δ := relativeCohomologyConnecting (ModuleCat.of ℂ ℂ) ambientTop (ambientComplement : Set ambientTop) 5
      Fcompl.map δ.hom = Frel ⊓ δ.hom.range)
    (hpoles : ambientPoleToComplementBetti.hom.range = Fcompl)
    (hPoint : ∀ (a : WitnessPoleHypercohomology5) (i : Fin 2),
      compactRelativeComplexPointGerm i 6 (ambientPoleToRelativeBetti a) = 0 →
        doublePoleJet (witnessEquationAt_ne_zero i) (witnessLocalPole a i) = 0) :
    F 3 ⊓ compactWitnessOddIH4 = ⊥ := by
  apply compactIntrinsicOddFiltration_eq_bot_of_strict_localization F Fcompl Frel hF hstrict hpoles
  intro a ha
  exact ⟨hPoint a 0 (ha 0), hPoint a 1 (ha 1)⟩

#print axioms witnessPole_pointGerm_zero_iff_jet_zero
#print axioms compactIntrinsicOddFiltration_eq_bot_of_stalkJetComparison

end

end MumfordUpstream.CubicIntrinsicOddComplement
