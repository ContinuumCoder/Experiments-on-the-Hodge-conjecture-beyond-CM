import MumfordUpstream.CubicCompactDivisorSignScheme
import MumfordUpstream.CubicWitnessCompactAnalyticDivisor

/-! The algebraic covering involution on the compact cubic induces the
same involution used on the intrinsic intersection complex. -/

namespace MumfordUpstream.CubicAlgebraicAmbient

open AlgebraicGeometry CategoryTheory Topology
open CubicAlgebraicDivisorGlobal CubicAmbientTopology CubicProjectiveTopology
open CubicAlgebraicAnalyticEquations (witnessCoefficients)
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- The original covering involution as a morphism of complex schemes. -/
def compactWitnessAlgebraicSign : compactWitnessSchemeOver ⟶ compactWitnessSchemeOver :=
  Over.homMk (cubicDivisorSign witnessCoefficients) (by
    change cubicDivisorSign witnessCoefficients ≫
      cubicDivisorToAmbient witnessCoefficients ≫ compactAmbientSchemeOver.hom = _
    rw [← Category.assoc, cubicDivisorSign_inclusion, Category.assoc]
    exact congrArg (cubicDivisorToAmbient witnessCoefficients ≫ ·) (Over.w cubicAmbientSignOver))

theorem compactWitnessAlgebraicSign_inclusion :
    compactWitnessAlgebraicSign ≫ compactWitnessSchemeInclusion =
      compactWitnessSchemeInclusion ≫ cubicAmbientSignOver :=
  Over.OverMorphism.ext (cubicDivisorSign_inclusion witnessCoefficients)

theorem compactWitnessAlgebraicSign_sq :
    compactWitnessAlgebraicSign ≫ compactWitnessAlgebraicSign = 𝟙 _ :=
  Over.OverMorphism.ext (cubicDivisorSign_sq witnessCoefficients)

/-- The covering involution acts on the original compact analytic witness
through the algebraic automorphism of its native compact divisor. -/
theorem compactWitnessPointHomeomorph_equivariant (x : CompactWitness) :
    compactWitnessPointHomeomorph (compactWitnessInvolution x) =
      schemeComplexPoints.map compactWitnessAlgebraicSign (compactWitnessPointHomeomorph x) := by
  let e := compactWitnessPointHomeomorph
  let a := compactAmbientPointHomeomorph
  let i := compactWitnessSchemeInclusion
  let s := compactWitnessAlgebraicSign
  let t := cubicAmbientSignOver
  apply (schemeComplexPoints.isClosedEmbedding_map_of_isClosedImmersion i).injective
  calc
    _ = a (witnessInclusion (compactWitnessInvolution x)) :=
      compactWitnessPointHomeomorph_inclusion (compactWitnessInvolution x)
    _ = a (ambientSignHomeomorphism (witnessInclusion x)) :=
      congrArg a (witnessInclusion_equivariant x)
    _ = schemeComplexPoints.map t (a (witnessInclusion x)) :=
      compactAmbientPointHomeomorph_equivariant (witnessInclusion x)
    _ = schemeComplexPoints.map t (schemeComplexPoints.map i (e x)) :=
      congrArg (schemeComplexPoints.map t) (compactWitnessPointHomeomorph_inclusion x).symm
    _ = schemeComplexPoints.map (i ≫ t) (e x) := rfl
    _ = schemeComplexPoints.map (s ≫ i) (e x) :=
      congrArg (fun (f : compactWitnessSchemeOver ⟶ compactAmbientSchemeOver) =>
        schemeComplexPoints.map f (e x)) compactWitnessAlgebraicSign_inclusion.symm
    _ = _ := rfl

#print axioms compactWitnessAlgebraicSign_sq
#print axioms compactWitnessPointHomeomorph_equivariant

end
end MumfordUpstream.CubicAlgebraicAmbient
