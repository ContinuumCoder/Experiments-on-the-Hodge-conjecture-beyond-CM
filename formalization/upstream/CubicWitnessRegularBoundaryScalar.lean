import MumfordUpstream.CubicWitnessPoleBoundaryEndpoint
import MumfordUpstream.CubicWitnessComplexInterior

/-! Scalar extension of the normalized regular residue comparison. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open CategoryTheory AlgebraicGeometry TopologicalSpace
open CubicAmbientTopology CubicRegularAmbient CubicProjectiveTopology
open CubicIntrinsicIHRelativeDeck CubicIntrinsicOddComplement CubicAnalyticJets
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.ComplexMultiplication.CohomologyBaseChange.CM
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

private abbrev C := ModuleCat.of ℂ ℂ
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev A := ambientTop
private abbrev W := ambientRegularTop
private abbrev Z := TopCat.of compactWitnessRegularOpen
private abbrev S := schemeComplexPointsFunctor.obj witnessOriginalRegularOver
private abbrev i := ambientRegularOpen.inclusion'
private abbrev O := (ambientComplement : Set A)
private abbrev U := i ⁻¹' O
private abbrev d : S ⟶ Z := (TopCat.isoOfHomeo witnessOriginalRegularPointHomeomorph).inv
private abbrev F := compactWitnessIH4ToRelative compactIntrinsicIH4RelativeGermKernelEquiv
private abbrev g : compactWitnessIH4 →ₗ[ℚ] Basic.singularCohomology Q Z 4 :=
  compactWitnessIH4ToRegularBetti.hom
private abbrev r (K : Type) [Field K] :=
  relativeSingularCohomologyMap (ModuleCat.of K K) i (A := U) (B := O) (fun _ hx => hx) 6

/-- An ordinary complex residue map normalized on rational cochains also
has the specified normalization on every complex intersection class. -/
theorem witnessRegularBoundaryScalar_extend
    (T : Basic.singularCohomology C S 4 →ₗ[ℂ] relativeSingularCohomology C W U 6)
    (c : ℂ)
    (h : ∀ x : compactWitnessIH4,
      T (RationalComplex.rationalToComplexCohomology S 4
        (Functor.singularCohomologyPullback Q d 4 (g x))) =
      c • rationalToComplexRelativeCohomology W U 6 (r ℚ (F x)))
    (z : ComplexWitnessIH4) :
    T (Functor.singularCohomologyPullback C d 4 (compactWitnessComplexIH4ToRegularBetti z)) =
      c • r ℂ (compactIntrinsicRelativeCochainChange z) := by
  rw [show compactIntrinsicRelativeCochainChange z = relativeCochainCoefficientExtension A O 6 (F.baseChange ℂ z)
    from rfl]
  rw [relativeCochainCoefficientExtension_pullback i (fun _ hx => hx)]
  change T (Functor.singularCohomologyPullback C d 4 (singularCohomologyComplexification Z 4 (g.baseChange ℂ z))) =
    c • relativeCochainCoefficientExtension W U 6 ((r ℚ).hom.baseChange ℂ (F.baseChange ℂ z))
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add,smul_add,ha,hb]
  | tmul a x =>
    have hx : Functor.singularCohomologyPullback C d 4
        (RationalComplex.rationalToComplexCohomology Z 4 (g x)) =
      RationalComplex.rationalToComplexCohomology S 4
        (Functor.singularCohomologyPullback Q d 4 (g x)) :=
      (ConcreteCategory.congr_hom (RationalComplex.rationalToComplexCohomology_naturality d 4) (g x)).symm
    rw [LinearMap.baseChange_tmul,LinearMap.baseChange_tmul,LinearMap.baseChange_tmul,
      singularCohomologyComplexification_tmul,relativeCochainCoefficientExtension_tmul,map_smul,map_smul,hx,h x,
      smul_comm]

#print axioms witnessRegularBoundaryScalar_extend

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
