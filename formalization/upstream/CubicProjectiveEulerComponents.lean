import MumfordUpstream.CubicProjectiveKoszul
import OAI.AlgebraicGeometry.SheafCohomology.Projective.TensorSectionBilinear
import OAI.AlgebraicGeometry.SheafCohomology.Projective.TensorFrameSections

/-! # Local scalars of the projective Euler map -/

namespace MumfordUpstream.CubicProjectiveEulerComponents

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open CubicProjectiveKoszul
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open OAI.AlgebraicGeometry.Quotients.FiniteDescent.ProjectiveCoordinatesApp.Construction
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open CoordinateExtensions.MvPolynomial

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra
local instance (X : Scheme.{0}) : MonoidalCategory X.Modules := Monoidal.Scheme.Modules.monoidalCategory X
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- In the chart of the (i)th coordinate section, every (j)th
coordinate section has coefficient (X_j/X_i). -/
theorem coordinateSection_local_scale (i j : Fin 5) :
    (coordinateSection j).val.app (op (chart i)) (1 : Γ(projectiveFourSpace, chart i)) =
      (show Γ(projectiveFourSpace, chart i) from coordinateHyperplaneLocalEquation (R := ℂ) i j) •
        (show Γ(positiveBundle.sheaf, chart i) from
          (coordinateSection i).val.app (op (chart i)) (1 : Γ(projectiveFourSpace, chart i))) := by
  let r : Γ(projectiveFourSpace, chart i) := coordinateHyperplaneLocalEquation (R := ℂ) i j
  let p := FrameSections.overTrivializationSection positiveBundle.sheaf (chart i)
    (ProjectiveCoordinates.frame (R := ℂ) i 0)
  have hj : (coordinateSection j).val.app (op (chart i)) (1 : Γ(projectiveFourSpace, chart i)) = p r :=
    ProjectiveCoordinates.sectionHom_app (R := ℂ) i 0 j
  have hi : (coordinateSection i).val.app (op (chart i)) (1 : Γ(projectiveFourSpace, chart i)) = p 1 :=
    (ProjectiveCoordinates.sectionHom_app (R := ℂ) i 0 i).trans
      (congrArg p (coordinateHyperplaneLocalEquation_self (R := ℂ) i))
  have hp : r • p 1 = p r := by
    have h := FrameSections.overTrivializationSection_smul positiveBundle.sheaf (chart i)
      (ProjectiveCoordinates.frame (R := ℂ) i 0) r 1
    rw [mul_one] at h
    exact h
  exact hj.trans (hp.symm.trans (congrArg (fun y : Γ(positiveBundle.sheaf, chart i) => r • y) hi.symm))

/-- The same normalized scalar acts on the tensor of a local section
with the structure-sheaf generator. -/
theorem tensorCoordinateSection_local_scale (T : projectiveFourSpace.Modules) (i j : Fin 5)
    (t : Γ(T, chart i)) :
    (𝟙 T ⊗ₘ coordinateSection j).val.app (op (chart i))
        (TensorSections.tensorSection T (Line.Bundles.structureModule projectiveFourSpace) (chart i)
          t (1 : Γ(projectiveFourSpace, chart i))) =
      (show Γ(projectiveFourSpace, chart i) from coordinateHyperplaneLocalEquation (R := ℂ) i j) •
        (show Γ(T ⊗ positiveBundle.sheaf, chart i) from
          (𝟙 T ⊗ₘ coordinateSection i).val.app (op (chart i))
            (TensorSections.tensorSection T (Line.Bundles.structureModule projectiveFourSpace) (chart i)
              t (1 : Γ(projectiveFourSpace, chart i)))) := by
  let r : Γ(projectiveFourSpace, chart i) := coordinateHyperplaneLocalEquation (R := ℂ) i j
  let x : Γ(T, chart i) := (𝟙 T : T ⟶ T).val.app (op (chart i)) t
  let y (k : Fin 5) : Γ(positiveBundle.sheaf, chart i) :=
    (coordinateSection k).val.app (op (chart i)) (1 : Γ(projectiveFourSpace, chart i))
  let z := TensorSections.tensorSection T positiveBundle.sheaf (chart i) x
  have hj := TensorFrameSections.tensorSection_map (X := projectiveFourSpace)
    (𝟙 T) (coordinateSection j) (chart i) t (1 : Γ(projectiveFourSpace, chart i))
  have hi := TensorFrameSections.tensorSection_map (X := projectiveFourSpace)
    (𝟙 T) (coordinateSection i) (chart i) t (1 : Γ(projectiveFourSpace, chart i))
  have h := TensorSectionBilinear.tensorSection_smul_right T positiveBundle.sheaf (chart i) r x (y i)
  exact hj.trans ((congrArg z (coordinateSection_local_scale i j)).trans
    (h.trans (congrArg (fun w : Γ(T ⊗ positiveBundle.sheaf, chart i) => r • w) hi.symm)))

#print axioms coordinateSection_local_scale
#print axioms tensorCoordinateSection_local_scale

end

end MumfordUpstream.CubicProjectiveEulerComponents
