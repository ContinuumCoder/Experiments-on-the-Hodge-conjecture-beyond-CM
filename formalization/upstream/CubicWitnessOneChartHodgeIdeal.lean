import MumfordUpstream.CubicLocalPoleNumeratorOverlap
import MumfordUpstream.CubicWitnessNewtonHodgeTerms

/-! The first Hodge ideal needs to be evaluated in just one normalized
chart at each of the two singular points. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory TopologicalSpace Set Opposite
open CubicAnalyticJets CubicProjectiveTopology
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexGroups.HolomorphicAlgebraicity.HolomorphicGerms.Constructions.Germs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private abbrev marked := witnessInclusion '' compactWitnessPoints

/-- A genuine double-pole term with the first Hodge ideal in one chart at
each marked point lies in the native constrained pole term. -/
theorem poleNumeratorGermTest_of_one_Newton_chart (W : Opens CompactAmbient)
    (form : HolomorphicFormsOnAmbientComplementOpen W 5)
    (hBound : ∀ a x, x ∈ chartPreimageOpen a W →
      Nonempty (LocalPoleRepresentation a 5 2 ∅ W form x))
    (hNewton : ∀ i : Fin 2,
      witnessInclusion (if i = 0 then compactWitnessPoint0 else compactWitnessPoint1) ∈ W →
      ∃ (b : AmbientChartIndex) (y : AmbientModel)
        (s : LocalPoleRepresentation b 5 2 ∅ W form y),
        ambientChartParametrization b y =
          witnessInclusion (if i = 0 then compactWitnessPoint0 else compactWitnessPoint1) ∧
        ∀ v, ∃ g : OriginGerm 5,
          g ∈ analyticDoublePoleNewtonIdeal (witnessNewtonEquation i) ∧
          valueHom 0 g = Holomorphic.DeRhamComplex.inclusion AmbientModel s.domain 5
            s.numerator.val ⟨y,s.point_mem⟩ v) :
    PoleNumeratorGermTest 5 2 marked W form := by
  intro a x hx
  obtain ⟨r⟩ := hBound a x hx
  refine ⟨r,?_⟩
  rintro ⟨q,hq,heq⟩
  have hp : q = compactWitnessPoint0 ∨ q = compactWitnessPoint1 := by
    simpa only [compactWitnessPoints, mem_insert_iff, mem_singleton_iff] using hq
  have hi : ∃ i : Fin 2, q = if i = 0 then compactWitnessPoint0 else compactWitnessPoint1 := by
    rcases hp with rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
  obtain ⟨i,rfl⟩ := hi
  have hw : ambientChartParametrization a x ∈ W := hx
  obtain ⟨b,y,s,hy,hg⟩ := hNewton i (heq.symm ▸ hw)
  refine localPoleNumerator_zero_of_same_point r s (heq.symm.trans hy.symm) ?_
  apply ContinuousAlternatingMap.ext
  intro v
  obtain ⟨g,hg₁,hg₂⟩ := hg v
  rw [witnessNewtonEquation_firstIdeal, mem_originIdeal] at hg₁
  exact hg₂.symm.trans hg₁

/-- Construct the filtered realization by checking the order bound on
both terms and the first Hodge ideal in one chart at each singularity. -/
def WitnessHodgeIdealTerms.ofOneNewtonChart
    (four five : AmbientFormPresheaves) (d : four ⟶ five)
    (inclFour : four ⟶ ambientComplementFormPresheaf 4)
    (inclFive : five ⟶ ambientComplementFormPresheaf 5)
    (hD : inclFour ≫ ambientComplementPresheafDeRham.d 4 5 = d ≫ inclFive)
    (h₄ : ∀ (W : (Opens CompactAmbient)ᵒᵖ) (x : four.obj W),
      PoleNumeratorGermTest 4 1 ∅ W.unop (inclFour.app W x))
    (h₅ : ∀ (W : (Opens CompactAmbient)ᵒᵖ) (x : five.obj W) a v,
      v ∈ chartPreimageOpen a W.unop →
      Nonempty (LocalPoleRepresentation a 5 2 ∅ W.unop (inclFive.app W x) v))
    (hNewton : ∀ (W : (Opens CompactAmbient)ᵒᵖ) (x : five.obj W) (i : Fin 2),
      witnessInclusion (if i = 0 then compactWitnessPoint0 else compactWitnessPoint1) ∈ W.unop →
      ∃ (b : AmbientChartIndex) (y : AmbientModel)
        (s : LocalPoleRepresentation b 5 2 ∅ W.unop (inclFive.app W x) y),
        ambientChartParametrization b y =
          witnessInclusion (if i = 0 then compactWitnessPoint0 else compactWitnessPoint1) ∧
        ∀ v, ∃ g : OriginGerm 5,
          g ∈ analyticDoublePoleNewtonIdeal (witnessNewtonEquation i) ∧
          valueHom 0 g = Holomorphic.DeRhamComplex.inclusion AmbientModel s.domain 5
            s.numerator.val ⟨y,s.point_mem⟩ v) : WitnessHodgeIdealTerms :=
  ⟨four, five, d, inclFour, inclFive, hD, h₄, fun W x =>
    poleNumeratorGermTest_of_one_Newton_chart W.unop (inclFive.app W x) (h₅ W x) (hNewton W x)⟩

#print axioms poleNumeratorGermTest_of_one_Newton_chart
#print axioms WitnessHodgeIdealTerms.ofOneNewtonChart

end
end MumfordUpstream.CubicAmbientTopology
