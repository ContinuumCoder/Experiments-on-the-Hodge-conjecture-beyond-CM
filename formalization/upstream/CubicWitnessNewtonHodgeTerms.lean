import MumfordUpstream.CubicHodgeIdealPoleComparison
import MumfordUpstream.CubicHodgeIdealNumeratorValue

/-! The two chart formulae for the first Hodge ideal give the native
germ conditions on the witness de Rham terms. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory TopologicalSpace Opposite Set
open CubicAnalyticJets CubicProjectiveTopology
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexGroups.HolomorphicAlgebraicity.HolomorphicGerms.Constructions.Germs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

private abbrev marked := witnessInclusion '' compactWitnessPoints

/-- The witness affine equations, normalized so that the square of the
covering coordinate has coefficient one. -/
def witnessNewtonEquation (i : Fin 2) : OriginGerm 5 :=
  if i = 0 then chartEquation0 else chartEquation1

theorem witnessNewtonEquation_firstIdeal (i : Fin 2) :
    analyticDoublePoleNewtonIdeal (witnessNewtonEquation i) = originIdeal 5 := by
  fin_cases i
  · exact chart0_analyticDoublePoleNewtonIdeal
  · exact chart1_analyticDoublePoleNewtonIdeal

/-- The first ideal calculated in Newton coordinates is the maximal
ideal, so any holomorphic change of local coordinates carries it to the
same first ideal in the affine coordinates. -/
theorem witnessNewton_firstIdeal_map_of_local_equiv
    (i : Fin 2) (e : OriginGerm 5 ≃ₐ[ℂ] OriginGerm 5) (f : OriginGerm 5)
    (hf : f ∈ (originIdeal 5) ^ 2) :
    Ideal.map e.toRingHom (analyticDoublePoleNewtonIdeal f) =
      analyticDoublePoleNewtonIdeal (witnessNewtonEquation i) := by
  rw [analyticDoublePoleNewtonIdeal_eq_originIdeal hf, witnessNewtonEquation_firstIdeal,
    originIdeal_eq_maximalIdeal]
  exact IsLocalRing.map_maximalIdeal_of_surjective e.toRingHom e.surjective

/-- A double-pole term obtained from the local Hodge ideal can be
tested with any tangent tuple after clearing its denominator.
At a marked point its coefficients have the analytic Newton formula's
order-one ideal in the corresponding normalized chart. -/
def WitnessNewtonDoublePoleTest (W : Opens CompactAmbient)
    (ω : HolomorphicFormsOnAmbientComplementOpen W 5) : Prop :=
  ∀ a x, x ∈ chartPreimageOpen a W →
    ∃ r : LocalPoleRepresentation a 5 2 ∅ W ω x,
      ambientChartParametrization a x ∈ marked →
        ∀ v, ∃ (i : Fin 2) (g : OriginGerm 5),
          ambientChartParametrization a x =
            witnessInclusion (if i = 0 then compactWitnessPoint0 else compactWitnessPoint1) ∧
          g ∈ analyticDoublePoleNewtonIdeal (witnessNewtonEquation i) ∧
          valueHom 0 g = Holomorphic.DeRhamComplex.inclusion AmbientModel r.domain 5
            r.numerator.val ⟨x,r.point_mem⟩ v

/-- The local Newton formula implies actual vanishing of the numerator
of the holomorphic five-form at both specified points. -/
theorem poleNumeratorGermTest_of_witnessNewtonDoublePole
    (W : Opens CompactAmbient) (ω : HolomorphicFormsOnAmbientComplementOpen W 5)
    (h : WitnessNewtonDoublePoleTest W ω) :
    PoleNumeratorGermTest 5 2 marked W ω := by
  intro a x hx
  obtain ⟨r,hr⟩ := h a x hx
  refine ⟨r,fun hm => ?_⟩
  apply ContinuousAlternatingMap.ext
  intro v
  obtain ⟨i,g,_,hg,hv⟩ := hr hm v
  rw [witnessNewtonEquation_firstIdeal, mem_originIdeal] at hg
  exact hv.symm.trans hg

/-- The analytic realizations of the filtered de Rham terms give the
actual native comparison once their local pole expressions are known. -/
def WitnessHodgeIdealTerms.ofNewtonCharts
    (four five : AmbientFormPresheaves) (d : four ⟶ five)
    (inclFour : four ⟶ ambientComplementFormPresheaf 4)
    (inclFive : five ⟶ ambientComplementFormPresheaf 5)
    (hD : inclFour ≫ ambientComplementPresheafDeRham.d 4 5 = d ≫ inclFive)
    (h₄ : ∀ (W : (Opens CompactAmbient)ᵒᵖ) (x : four.obj W),
      PoleNumeratorGermTest 4 1 ∅ W.unop (inclFour.app W x))
    (h₅ : ∀ (W : (Opens CompactAmbient)ᵒᵖ) (x : five.obj W),
      WitnessNewtonDoublePoleTest W.unop (inclFive.app W x)) : WitnessHodgeIdealTerms :=
  ⟨four, five, d, inclFour, inclFive, hD, h₄, fun W x =>
    poleNumeratorGermTest_of_witnessNewtonDoublePole W.unop (inclFive.app W x) (h₅ W x)⟩

#print axioms witnessNewtonEquation_firstIdeal
#print axioms witnessNewton_firstIdeal_map_of_local_equiv
#print axioms poleNumeratorGermTest_of_witnessNewtonDoublePole
#print axioms WitnessHodgeIdealTerms.ofNewtonCharts

end
end MumfordUpstream.CubicAmbientTopology
