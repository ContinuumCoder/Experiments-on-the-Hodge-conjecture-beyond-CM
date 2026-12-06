import MumfordUpstream.CubicWitnessMovingRegularModel
import MumfordUpstream.CubicWitnessComplexInterior
import MumfordUpstream.CubicAlgebraicInteriorCohomology
import MumfordUpstream.CubicRegularIHBettiSign

/-! The fixed algebraic regular open and the witness fibre of the moving
family carry the same restriction of the intrinsic intersection classes. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace
open CubicAlgebraicAmbient CubicAlgebraicDivisorGlobal CubicAmbientTopology CubicProjectiveTopology
open Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexMultiplication.CohomologyBaseChange.CM
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open scoped TensorProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3500000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev C := ModuleCat.of ℂ ℂ
private abbrev q := cubicWitnessPlaneParameter
private abbrev a := coefficients q.rows q.2
private abbrev R := (Opens.toTopCat compactWitnessTop).obj compactWitnessRegularOpen
private abbrev A := schemePointSpace witnessOriginalRegularOver
private abbrev E : R ≅ A := TopCat.isoOfHomeo witnessOriginalRegularPointHomeomorph
private abbrev K : R ≅ cubicFamilyRegularTop q := TopCat.isoOfHomeo cubicWitnessFamilyRegularHomeomorph

variable (hJ : cubicProjectiveJacobianLocus a = Set.range (movingSectionAmbientPoint q.rows q.2))

private abbrev B := schemePointSpace (movingCubicRegularOver q hJ)
private abbrev G : cubicFamilyRegularTop q ≅ B hJ :=
  TopCat.isoOfHomeo (movingCubicRegularPointHomeomorph q hJ)

/-- An isomorphism over the common ambient agrees with the specified
homeomorphisms of the regular loci. -/
theorem witnessMovingRegularIso_points {e : movingCubicRegularOver q hJ ≅ witnessOriginalRegularOver}
    (he : e.hom ≫ witnessOriginalRegularInclusion ≫ compactWitnessSchemeInclusion =
      movingCubicRegularInclusion q hJ ≫ cubicFamilyAlgebraicInclusion a) :
    schemeComplexPointsFunctor.map e.hom ≫ E.inv = (G hJ).inv ≫ K.inv := by
  have hPoints (x : compactWitnessRegularOpen) :
      schemeComplexPoints.map e.hom
          (movingCubicRegularPointHomeomorph q hJ (cubicWitnessFamilyRegularHomeomorph x)) =
        witnessOriginalRegularPointHomeomorph x := by
    let j := witnessOriginalRegularInclusion ≫ compactWitnessSchemeInclusion
    let : IsOpenImmersion witnessOriginalRegularInclusion.left := inferInstance
    have hj : Function.Injective (schemeComplexPoints.map j) :=
      (schemeComplexPoints.isClosedEmbedding_map_of_isClosedImmersion compactWitnessSchemeInclusion).injective.comp
        (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion witnessOriginalRegularInclusion).injective
    apply hj
    let y := cubicWitnessFamilyRegularHomeomorph x
    let w := movingCubicRegularPointHomeomorph q hJ y
    calc
      _ = schemeComplexPoints.map (e.hom ≫ j) w :=
        (schemeComplexPoints.map_comp e.hom j w).symm
      _ = schemeComplexPoints.map (movingCubicRegularInclusion q hJ ≫ cubicFamilyAlgebraicInclusion a) w :=
        congrArg (fun k : movingCubicRegularOver q hJ ⟶ compactAmbientSchemeOver =>
          schemeComplexPoints.map k w) he
      _ = compactAmbientPointHomeomorph (witnessInclusion x.val) := by
        rw [schemeComplexPoints.map_comp]
        change schemeComplexPoints.map (cubicFamilyAlgebraicInclusion a)
          (schemeComplexPoints.map (movingCubicRegularInclusion q hJ)
            (movingCubicRegularPointHomeomorph q hJ y)) = _
        rw [movingRegularDivisorPointHomeomorph_toCompact,movingCubicPointHomeomorph_inclusion]
        rfl
      _ = _ := by
        change _ = schemeComplexPoints.map (witnessOriginalRegularInclusion ≫ compactWitnessSchemeInclusion)
          (witnessOriginalRegularPointHomeomorph x)
        rw [schemeComplexPoints.map_comp,witnessOriginalRegularPointHomeomorph_toCompact,
          compactWitnessPointHomeomorph_inclusion]
  have h : K.hom ≫ (G hJ).hom ≫ schemeComplexPointsFunctor.map e.hom = E.hom := by
    apply TopCat.ext
    exact hPoints
  calc
    _ = (G hJ).inv ≫ K.inv ≫
        (K.hom ≫ (G hJ).hom ≫ schemeComplexPointsFunctor.map e.hom) ≫ E.inv := by
      simp only [Category.assoc,Iso.inv_hom_id_assoc]
    _ = _ := by rw [h,Iso.hom_inv_id,Category.comp_id]

private theorem witnessMovingRegularRestriction_rat
    {e : movingCubicRegularOver q hJ ≅ witnessOriginalRegularOver}
    (he : e.hom ≫ witnessOriginalRegularInclusion ≫ compactWitnessSchemeInclusion =
      movingCubicRegularInclusion q hJ ≫ cubicFamilyAlgebraicInclusion a) (x : compactWitnessIH4) :
    cubicIH4ToAlgebraicRegularBetti q hJ (cubicWitnessFamilyIHEquiv 4 x) =
      Functor.singularCohomologyPullback Q (schemeComplexPointsFunctor.map e.hom ≫ E.inv) 4
        (compactWitnessIH4ToRegularBetti x) := by
  change Functor.singularCohomologyPullback Q (G hJ).inv 4
    (cubicFamilyIH4ToRegularBetti q hJ (cubicWitnessFamilyIHEquiv 4 x)) = _
  rw [cubicWitnessFamilyIH4_regularTransport,witnessMovingRegularIso_points hJ he,
    Functor.singularCohomologyPullback_comp]
  rfl

/-- The complexified ordinary classes used by the compact algebraic
filtration and the fixed relative boundary are literally the same. -/
theorem witnessMovingRegularRestriction
    {e : movingCubicRegularOver q hJ ≅ witnessOriginalRegularOver}
    (he : e.hom ≫ witnessOriginalRegularInclusion ≫ compactWitnessSchemeInclusion =
      movingCubicRegularInclusion q hJ ≫ cubicFamilyAlgebraicInclusion a)
    (x : ℂ ⊗[ℚ] compactWitnessIH4) :
    singularCohomologyComplexification (B hJ) 4
      ((cubicIH4ToAlgebraicRegularBetti q hJ).hom.baseChange ℂ
        ((cubicWitnessFamilyIHEquiv 4).toLinearMap.baseChange ℂ x)) =
      Functor.singularCohomologyPullback C (schemeComplexPointsFunctor.map e.hom ≫ E.inv) 4
        (compactWitnessComplexIH4ToRegularBetti x) := by
  let f := schemeComplexPointsFunctor.map e.hom ≫ E.inv
  have h : (cubicIH4ToAlgebraicRegularBetti q hJ).hom.comp (cubicWitnessFamilyIHEquiv 4).toLinearMap =
      (Functor.singularCohomologyPullback Q f 4).hom.comp compactWitnessIH4ToRegularBetti.hom := by
    ext x
    exact witnessMovingRegularRestriction_rat hJ he x
  have hC := congrArg (LinearMap.baseChange ℂ) h
  simp only [LinearMap.baseChange_comp] at hC
  change _ = Functor.singularCohomologyPullback C f 4
    (singularCohomologyComplexification R 4 (compactWitnessIH4ToRegularBetti.hom.baseChange ℂ x))
  rw [singularCohomologyComplexification_naturality]
  exact congrArg (singularCohomologyComplexification (B hJ) 4) (DFunLike.congr_fun hC x)

#print axioms witnessMovingRegularIso_points
#print axioms witnessMovingRegularRestriction

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
