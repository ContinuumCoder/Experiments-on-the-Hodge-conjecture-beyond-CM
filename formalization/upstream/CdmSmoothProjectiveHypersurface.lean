import MumfordUpstream.SaitoAlgebraicBettiLocalization
import MumfordUpstream.CubicWitnessCompactLocalCompleteIntersection
import MumfordUpstream.CubicWitnessStrictIntegral
import MumfordUpstream.CubicWitnessModificationSmooth
import MumfordUpstream.CubicAmbientScrollPresentation

/-! Geometric hypotheses for the localized Hodge-module comparison
of a reduced hypersurface in a smooth projective ambient variety. -/

namespace MumfordUpstream.SaitoAlgebraicBettiLocalization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open OAI.AlgebraicGeometry.Foundations.Scheme

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

/-- Zariski-local principal presentation of the actual closed immersion
by a nonzerodivisor. -/
def CutByNonzerodivisor {Y Z : Scheme.{0}} (i : Z ⟶ Y) : Prop :=
  ∀ x : Y, ∃ (A : CommRingCat.{0}) (f : A) (j : Spec A ⟶ Y)
    (s : Spec (.of (A ⧸ Ideal.span ({f} : Set A))) ⟶ Z),
    IsOpenImmersion j ∧ x ∈ Set.range j ∧ IsRegular f ∧
      IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {f})))) s j i

/-- The geometric locus to which the hypersurface support morphism
of Chen, Dirks and Mustaţă applies in the projective setting. -/
structure SmoothProjectiveHypersurface {Y : TopCat.{0}} {U : Set Y}
    (P : AlgebraicPair Y U) : Prop where
  ambientSmooth : Smooth P.ambient.hom
  ambientProjective : Nonempty
    (SmoothProjective.ProjectivePresentation P.ambient.left P.ambient.hom)
  reduced : IsReduced P.support.left
  hypersurface : CutByNonzerodivisor P.inclusion.left

open MumfordUpstream.CubicAlgebraicAmbient MumfordUpstream.CubicAmbientTopology
open MumfordUpstream.CubicWitnessFiniteAffineAmbient MumfordUpstream.CubicAmbientScroll
open MumfordUpstream.CubicAlgebraicDivisorGlobal MumfordUpstream.CubicCompactPivotChart
open MumfordUpstream.CubicAlgebraicAnalyticEquations (witnessCoefficients)
open MumfordUpstream.CubicAlgebraicFormsModel

/-- The compact witness fulfils the reduced hypersurface conditions on
its two actual projective charts and their affine refinements. -/
theorem compactWitnessAlgebraicPair_smoothProjectiveHypersurface :
    SmoothProjectiveHypersurface compactWitnessAlgebraicPair := by
  let h : compactAmbientSchemeOver.hom = cubicAmbientToComplex := cubicAmbient_structure_eq.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · change Smooth compactAmbientSchemeOver.hom
    rw [h]
    exact cubicAmbientToComplex_smooth
  · change Nonempty
      (SmoothProjective.ProjectivePresentation compactAmbientSchemeOver.left compactAmbientSchemeOver.hom)
    rw [h]
    exact cubicAmbient_projectivePresentation
  · change IsReduced (cubicDivisorScheme witnessCoefficients)
    let : IsIntegral (cubicDivisorScheme witnessCoefficients) := witnessCompactCubic_isIntegral
    infer_instance
  · change CutByNonzerodivisor (cubicDivisorToAmbient witnessCoefficients)
    intro x
    obtain ⟨b, p, hx, hreg, hcart⟩ := witnessCompactCubic_affine_hypersurface_chart x
    let j := ambientPivotChart b p
    have hOpen : IsOpenImmersion j := inferInstance
    have hx' : x ∈ Set.range j := hx
    refine ⟨CommRingCat.of (PivotRing p), pivotEquation witnessCoefficients b p, j,
      divisorPivotChart witnessCoefficients b p, hOpen, hx', hreg, ?_⟩
    exact hcart

#print axioms compactWitnessAlgebraicPair_smoothProjectiveHypersurface

end
end MumfordUpstream.SaitoAlgebraicBettiLocalization
