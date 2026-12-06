import MumfordUpstream.CubicProjectiveAmbientCharts
import MumfordUpstream.CubicProjectiveExteriorSections
import MumfordUpstream.CubicProjectiveTwistFrames
import OAI.AlgebraicGeometry.SheafCohomology.Projective.TensorSectionBilinear

/-! # Twisted volume contractions as sections of the actual sheaf -/

namespace MumfordUpstream.CubicProjectiveTwistedContractionSections

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open CubicProjectiveKoszul CubicProjectiveForms CubicProjectiveOverlap
open CubicProjectiveVanishing CubicProjectiveAmbientCharts CubicProjectiveExteriorSections CubicProjectiveTwistFrames
open Mumford.ProjectiveExteriorContraction
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham
open CoordinateExtensions.MvPolynomial

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra
local instance (X : Scheme.{0}) : MonoidalCategory X.Modules := Monoidal.Scheme.Modules.monoidalCategory X

private abbrev threeForms := Exterior.ModuleSheaf.exteriorFormsModuleSheaf projectiveFourOver 3
private abbrev cubicTwist := projectiveFourSpaceTwist 3

/-- The contraction in the normalized chart, with its twist frame. -/
def localContractionWithTwist (d : ℤ) (i : Fin 5) (v : Fin 5 → ambientChartAlgebra i) :
    Γ(threeForms ⊗ projectiveFourSpaceTwist d, chart i) :=
  TensorSections.tensorSection threeForms (projectiveFourSpaceTwist d) (chart i)
    (nativeExteriorSection projectiveFourOver 3 (chart i)
      (coordinateContraction ℂ (ambientCoordinate i) v i)) (twistFrameSection i d)

abbrev leftRestriction (i k : Fin 5) :=
  (sectionAlgebras ℂ projectiveFourOver).map (homOfLE (coordinateOpenOverlap_le_left (R := ℂ) i k)).op

abbrev rightRestriction (i k : Fin 5) :=
  (sectionAlgebras ℂ projectiveFourOver).map (homOfLE (coordinateOpenOverlap_le_right (R := ℂ) i k)).op

set_option backward.isDefEq.respectTransparency false in
/-- A coefficient change by the inverse of the twist frame change gives
equal sections of the actual tensor product on the overlap. -/
theorem localContractionWithTwist_overlap (d : ℤ) (i k : Fin 5)
    (v : Fin 5 → ambientChartAlgebra i) (w : Fin 5 → ambientChartAlgebra k)
    (hraw : coordinateContraction ℂ (rightCoordinate i k) (rightRestriction i k ∘ w) k =
      (↑(transitionUnit i k ^ (-d)) : overlapAlgebra i k) •
        coordinateContraction ℂ (leftCoordinate i k) (leftRestriction i k ∘ v) i) :
    (threeForms ⊗ projectiveFourSpaceTwist d).presheaf.map
      (homOfLE (coordinateOpenOverlap_le_right (R := ℂ) i k)).op (localContractionWithTwist d k w) =
    (threeForms ⊗ projectiveFourSpaceTwist d).presheaf.map
      (homOfLE (coordinateOpenOverlap_le_left (R := ℂ) i k)).op (localContractionWithTwist d i v) := by
  let W := overlap i k
  let u := transitionUnit i k
  let xi := coordinateContraction ℂ (leftCoordinate i k) (leftRestriction i k ∘ v) i
  let xk := coordinateContraction ℂ (rightCoordinate i k) (rightRestriction i k ∘ w) k
  have hiForm :
      (Exterior.ModuleSheaf.exteriorFormsModulePresheaf projectiveFourOver 3).map
        (homOfLE (coordinateOpenOverlap_le_left (R := ℂ) i k)).op
        (coordinateContraction ℂ (ambientCoordinate i) v i) = xi :=
    formsMap_coordinateContraction (leftRestriction i k) (ambientCoordinate i) v i
  have hkForm :
      (Exterior.ModuleSheaf.exteriorFormsModulePresheaf projectiveFourOver 3).map
        (homOfLE (coordinateOpenOverlap_le_right (R := ℂ) i k)).op
        (coordinateContraction ℂ (ambientCoordinate k) w k) = xk :=
    formsMap_coordinateContraction (rightRestriction i k) (ambientCoordinate k) w k
  let r : Γ(projectiveFourSpace, W) := (u ^ (-d)).val
  let s : Γ(projectiveFourSpace, W) := (u ^ d).val
  have hunit : r * s = 1 := by
    have h := (zpow_add u (-d) d).symm.trans (by rw [neg_add_cancel, zpow_zero])
    exact congrArg Units.val h
  have hω : xk = r • xi := hraw
  let T := projectiveFourSpaceTwist d
  let hi := coordinateOpenOverlap_le_left (R := ℂ) i k
  let hk := coordinateOpenOverlap_le_right (R := ℂ) i k
  let pi := nativeExteriorSection projectiveFourOver 3 (chart i) (coordinateContraction ℂ (ambientCoordinate i) v i)
  let pk := nativeExteriorSection projectiveFourOver 3 (chart k) (coordinateContraction ℂ (ambientCoordinate k) w k)
  let Θ := nativeExteriorSection projectiveFourOver 3 W
  let b : Γ(T, W) := T.presheaf.map (homOfLE hi).op (twistFrameSection i d)
  let a : Γ(T, W) := T.presheaf.map (homOfLE hk).op (twistFrameSection k d)
  have hpI : threeForms.presheaf.map (homOfLE hi).op pi = Θ xi :=
    (nativeExteriorSection_restrict projectiveFourOver 3 hi _).trans (congrArg Θ hiForm)
  have hpK : threeForms.presheaf.map (homOfLE hk).op pk = Θ xk :=
    (nativeExteriorSection_restrict projectiveFourOver 3 hk _).trans (congrArg Θ hkForm)
  have hp : threeForms.presheaf.map (homOfLE hk).op pk = r • Θ xi :=
    hpK.trans ((congrArg Θ hω).trans (nativeExteriorSection_smul projectiveFourOver 3 W r xi))
  have hab : a = s • b := twistFrameSection_transition i k d
  let t := TensorSections.tensorSection threeForms T W
  calc
    _ = t (r • Θ xi) (s • b) :=
      (TensorSections.tensorSection_restrict threeForms T hk pk (twistFrameSection k d)).trans
        (congrArg₂ t hp hab)
    _ = (r * s) • t (Θ xi) b := TensorSectionBilinear.tensorSection_smul_both threeForms T W r s (Θ xi) b
    _ = t (Θ xi) b := (congrArg (fun u => u • t (Θ xi) b) hunit).trans (one_smul _ _)
    _ = _ := ((TensorSections.tensorSection_restrict threeForms T hi pi (twistFrameSection i d)).trans
      (congrArg₂ t hpI rfl)).symm

/-- The cubic twist is precisely the one for Euler representatives, whose
coordinates change by the overlap unit modulo the radial vector. -/
theorem localTwistedContraction_overlap (i k : Fin 5)
    (v : Fin 5 → ambientChartAlgebra i) (w : Fin 5 → ambientChartAlgebra k) (a : overlapAlgebra i k)
    (hvw : rightRestriction i k ∘ w =
      (transitionUnit i k : overlapAlgebra i k) • (leftRestriction i k ∘ v) + a • rightCoordinate i k) :
    (threeForms ⊗ cubicTwist).presheaf.map (homOfLE (coordinateOpenOverlap_le_right (R := ℂ) i k)).op
      (localContractionWithTwist 3 k w) =
    (threeForms ⊗ cubicTwist).presheaf.map (homOfLE (coordinateOpenOverlap_le_left (R := ℂ) i k)).op
      (localContractionWithTwist 3 i v) := by
  apply localContractionWithTwist_overlap
  rw [hvw]
  have hunit : (↑(transitionUnit i k ^ (-(3 : ℤ))) : overlapAlgebra i k) =
      (↑(transitionUnit i k)⁻¹ : overlapAlgebra i k) ^ 3 := by
    rw [zpow_neg, zpow_ofNat, ← inv_pow, Units.val_pow_eq_pow_val]
  rw [hunit]
  exact overlap_contraction_transition i k (leftRestriction i k ∘ v) a

#print axioms localTwistedContraction_overlap

end

end MumfordUpstream.CubicProjectiveTwistedContractionSections
