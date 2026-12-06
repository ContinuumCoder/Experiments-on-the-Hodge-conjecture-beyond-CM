import MumfordUpstream.CubicWitnessRegularManifold
import MumfordUpstream.CubicWitnessModificationSmooth
import MumfordUpstream.CubicWitnessModificationAnalytic
import MumfordUpstream.CubicRegularAmbient

/-! The regular ambient Betti pair is the complex point space of
the original smooth algebraic divisor in the punctured projective bundle. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace
open CubicAlgebraicAmbient CubicAlgebraicFormsModel CubicAlgebraicDivisorGlobal
open CubicAlgebraicAnalyticEquations (witnessCoefficients)
open CubicAmbientTopology CubicProjectiveTopology CubicRegularAmbient
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

private abbrev d := cubicDivisorToAmbient witnessCoefficients
private abbrev U := witnessModelOutside

/-- The original ambient scheme with precisely the two witness
singular points removed. -/
def witnessRegularAmbientOver : Over complexBase :=
  Over.mk (U.ι ≫ compactAmbientSchemeOver.hom)

def witnessRegularAmbientInclusion : witnessRegularAmbientOver ⟶ compactAmbientSchemeOver :=
  Over.homMk U.ι rfl

instance witnessRegularAmbientInclusion_isOpenImmersion :
    IsOpenImmersion witnessRegularAmbientInclusion.left :=
  inferInstanceAs (IsOpenImmersion U.ι)

instance witnessRegularAmbientOver_smooth : Smooth witnessRegularAmbientOver.hom := by
  let : Smooth cubicAmbientToComplex := cubicAmbientToComplex_smooth
  change Smooth (U.ι ≫ compactAmbientSchemeOver.hom)
  rw [show compactAmbientSchemeOver.hom = cubicAmbientToComplex from cubicAmbient_structure_eq.symm]
  infer_instance

/-- The original regular cubic as a closed divisor of the actual
regular ambient scheme. -/
def witnessRegularDivisorInclusion : witnessOriginalRegularOver ⟶ witnessRegularAmbientOver :=
  Over.homMk (d ∣_ U) (by
    change (d ∣_ U) ≫ U.ι ≫ compactAmbientSchemeOver.hom =
      (d ⁻¹ᵁ U).ι ≫ compactWitnessSchemeOver.hom
    rw [← Category.assoc, (isPullback_morphismRestrict d U).w, Category.assoc]
    exact congrArg ((d ⁻¹ᵁ U).ι ≫ ·) (Over.w compactWitnessSchemeInclusion))

instance witnessRegularDivisorInclusion_isClosedImmersion :
    IsClosedImmersion witnessRegularDivisorInclusion.left := by
  change IsClosedImmersion (d ∣_ U)
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (isPullback_morphismRestrict d U).flip inferInstance

theorem witnessRegularDivisorInclusion_square :
    witnessRegularDivisorInclusion ≫ witnessRegularAmbientInclusion =
      witnessOriginalRegularInclusion ≫ compactWitnessSchemeInclusion :=
  Over.OverMorphism.ext (isPullback_morphismRestrict d U).w

private theorem ambientRegular_underlying_iff (x : ambientTop) :
    schemeComplexPoints.underlying (compactAmbientPointHomeomorph x) ∈ U ↔ x ∈ ambientRegularOpen := by
  change schemeComplexPoints.underlying (compactAmbientPointHomeomorph x) ∉ witnessCompactPoints ↔
    x ∉ witnessInclusion '' compactWitnessPoints
  apply not_congr
  constructor
  · rintro ⟨i,hi⟩
    have h := (underlying_eq_center (compactAmbientPointHomeomorph x) i).mp hi.symm
    rw [Homeomorph.symm_apply_apply] at h
    have hPt : compactWitnessSingularPoint i ∈ compactWitnessPoints := by
      fin_cases i <;> simp [compactWitnessSingularPoint, compactWitnessPoints]
    exact ⟨compactWitnessSingularPoint i,hPt,h.symm⟩
  · rintro ⟨y,hy,rfl⟩
    have hy' : y = compactWitnessPoint0 ∨ y = compactWitnessPoint1 := by
      simpa [compactWitnessPoints] using hy
    have h (i : Fin 2) (e : y = compactWitnessSingularPoint i) :
        schemeComplexPoints.underlying (compactAmbientPointHomeomorph (witnessInclusion y)) ∈
          witnessCompactPoints := by
      refine ⟨i,?_⟩
      exact ((underlying_eq_center (compactAmbientPointHomeomorph (witnessInclusion y)) i).mpr
        (by rw [Homeomorph.symm_apply_apply]; exact congrArg witnessInclusion e)).symm
    exact hy'.elim (h 0) (h 1)

/-- The complex points of the punctured ambient scheme are the
punctured ambient topological space used for relative Betti excision. -/
def witnessRegularAmbientPointHomeomorph : ambientRegularOpen ≃ₜ
    schemeComplexPoints witnessRegularAmbientOver := by
  let E := compactAmbientPointHomeomorph
  let W := schemeComplexPoints.underlying ⁻¹' Set.range witnessRegularAmbientInclusion.left
  let F := schemeComplexPoints.openImmersionPointHomeomorph witnessRegularAmbientInclusion
  have h (x : ambientTop) : x ∈ ambientRegularOpen ↔ E x ∈ W := by
    change x ∈ ambientRegularOpen ↔ schemeComplexPoints.underlying (E x) ∈ Set.range U.ι
    rw [← Scheme.Hom.coe_opensRange, U.opensRange_ι]
    exact (ambientRegular_underlying_iff x).symm
  exact (E.subtype h).trans F.symm

theorem witnessRegularAmbientPointHomeomorph_toCompact (x : ambientRegularOpen) :
    schemeComplexPoints.map witnessRegularAmbientInclusion (witnessRegularAmbientPointHomeomorph x) =
      compactAmbientPointHomeomorph x.val := by
  let E := schemeComplexPoints.openImmersionPointHomeomorph witnessRegularAmbientInclusion
  change schemeComplexPoints.map witnessRegularAmbientInclusion (E.symm ⟨compactAmbientPointHomeomorph x.val,_⟩) =
    compactAmbientPointHomeomorph x.val
  rw [← schemeComplexPoints.openImmersionPointHomeomorph_val witnessRegularAmbientInclusion, E.apply_symm_apply]

/-- The algebraic immersion and the regular Betti divisor map are
the same map through the original homeomorphisms of point spaces. -/
theorem witnessRegularDivisorInclusion_points (x : compactWitnessRegularOpen) :
    schemeComplexPoints.map witnessRegularDivisorInclusion (witnessOriginalRegularPointHomeomorph x) =
      witnessRegularAmbientPointHomeomorph (regularCubicInclusion x) := by
  apply (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion
    witnessRegularAmbientInclusion).injective
  have hi :
      schemeComplexPoints.map (witnessRegularDivisorInclusion ≫ witnessRegularAmbientInclusion)
          (witnessOriginalRegularPointHomeomorph x) =
        schemeComplexPoints.map (witnessOriginalRegularInclusion ≫ compactWitnessSchemeInclusion)
          (witnessOriginalRegularPointHomeomorph x) :=
    congrArg (fun (f : witnessOriginalRegularOver ⟶ compactAmbientSchemeOver) =>
      schemeComplexPoints.map f (witnessOriginalRegularPointHomeomorph x))
      witnessRegularDivisorInclusion_square
  calc
    _ = schemeComplexPoints.map (witnessRegularDivisorInclusion ≫ witnessRegularAmbientInclusion)
          (witnessOriginalRegularPointHomeomorph x) := rfl
    _ = _ := hi
    _ = schemeComplexPoints.map compactWitnessSchemeInclusion (compactWitnessPointHomeomorph x.val) :=
      congrArg (schemeComplexPoints.map compactWitnessSchemeInclusion)
        (witnessOriginalRegularPointHomeomorph_toCompact x)
    _ = compactAmbientPointHomeomorph (witnessInclusion x.val) :=
      compactWitnessPointHomeomorph_inclusion x.val
    _ = _ := (witnessRegularAmbientPointHomeomorph_toCompact (regularCubicInclusion x)).symm

#print axioms witnessRegularDivisorInclusion_square
#print axioms witnessRegularDivisorInclusion_points

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
