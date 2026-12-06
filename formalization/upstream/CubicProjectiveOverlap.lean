import Mumford.ProjectiveVolumeContraction
import Mumford.ProjectiveExteriorContraction
import MumfordUpstream.CubicProjectiveForms
import OAI.AlgebraicGeometry.Comparison.Betti.StandardSmoothBasis
import OAI.AlgebraicGeometry.SheafCohomology.Projective.IntegerTwistTransitions

/-! # Kähler differentials on the standard projective overlaps -/

namespace MumfordUpstream.CubicProjectiveOverlap

open AlgebraicGeometry CategoryTheory Opposite
open CubicProjectiveKoszul CubicProjectiveForms
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open CoordinateExtensions.MvPolynomial
open SpaceHyperplane.MvPolynomial
open Mumford.ProjectiveVolumeContraction
open Mumford.ProjectiveExteriorContraction

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] sectionAlgebra

abbrev overlap (i k : Fin 5) : projectiveFourSpace.Opens := coordinateOpenOverlap (R := ℂ) i k

abbrev overlapAlgebra (i k : Fin 5) := (sectionAlgebras ℂ projectiveFourOver).obj (op (overlap i k))

def leftCoordinate (i k j : Fin 5) : overlapAlgebra i k :=
  projectiveFourSpace.presheaf.map
    (homOfLE (coordinateOpenOverlap_le_left (R := ℂ) i k)).op
    (coordinateHyperplaneLocalEquation (R := ℂ) i j)

def rightCoordinate (i k j : Fin 5) : overlapAlgebra i k :=
  projectiveFourSpace.presheaf.map
    (homOfLE (coordinateOpenOverlap_le_right (R := ℂ) i k)).op
    (coordinateHyperplaneLocalEquation (R := ℂ) k j)

abbrev transitionUnit (i k : Fin 5) : (overlapAlgebra i k)ˣ :=
  coordinateOpenTransitionUnit (R := ℂ) i k

theorem transitionUnit_eq_leftCoordinate (i k : Fin 5) :
    (transitionUnit i k : overlapAlgebra i k) = leftCoordinate i k k := rfl

theorem leftCoordinate_eq_mul (i k j : Fin 5) :
    leftCoordinate i k j = (transitionUnit i k : overlapAlgebra i k) * rightCoordinate i k j :=
  coordinateHyperplaneLocalEquation_restrict_eq_transition_mul (R := ℂ) i k j

theorem rightCoordinate_eq_inverse_mul (i k j : Fin 5) :
    rightCoordinate i k j = (↑(transitionUnit i k)⁻¹ : overlapAlgebra i k) * leftCoordinate i k j := by
  rw [leftCoordinate_eq_mul, ← mul_assoc, Units.inv_mul, one_mul]

theorem leftCoordinate_at_pivot (i k : Fin 5) : leftCoordinate i k i = 1 := by
  unfold leftCoordinate
  rw [coordinateHyperplaneLocalEquation_self, map_one]
  rfl

private theorem chartImage_top (i : Fin 5) :
    (affineChartEmbedding i).left ''ᵁ ⊤ = chart i := by
  change (((affineChartIso i).hom ≫ (chart i).ι) ''ᵁ ⊤) = _
  rw [Scheme.Hom.image_top_eq_opensRange, Scheme.Hom.opensRange_comp_of_isIso, (chart i).opensRange_ι]

private abbrev chartAmbientAlgebra (i : Fin 5) := (sectionAlgebras ℂ projectiveFourOver).obj (op (chart i))

set_option backward.isDefEq.respectTransparency false in
private theorem chart_ambientSectionStandardSmooth (i : Fin 5) :
    Algebra.IsStandardSmooth ℂ (chartAmbientAlgebra i) := by
  let B := Affine.ExteriorRestrictions.globalCoordinateAlgebra (chartAffineOver i)
  let F (U : projectiveFourSpace.Opens) : Type :=
    ((sectionAlgebras ℂ projectiveFourOver).obj (op U)) ≃ₐ[ℂ] B
  have heq := congrArg F (chartImage_top i)
  let e : F (chart i) :=
    heq.mp (Open.ExteriorPresheaf.openImageSectionAlgEquiv (affineChartEmbedding i) ⊤)
  let : Algebra.IsStandardSmooth ℂ B := affineChart_isStandardSmooth i
  exact Algebra.IsStandardSmooth.of_algEquiv e.symm

theorem overlap_isStandardSmooth (i k : Fin 5) : Algebra.IsStandardSmooth ℂ (overlapAlgebra i k) := by
  let r : Γ(projectiveFourSpace, chart i) := coordinateHyperplaneLocalEquation (R := ℂ) i k
  have h := @StandardSmoothBasis.standardSmooth_section_basicOpen projectiveFourOver (chart i)
    (MvPolynomialClosure.MvPolynomial.coordinateOpen_isAffineOpen (R := ℂ) i) (chart_ambientSectionStandardSmooth i) r
  have he : projectiveFourSpace.basicOpen r = overlap i k :=
    coordinateHyperplaneLocalEquation_basicOpen (R := ℂ) i k
  exact (congrArg (fun U => Algebra.IsStandardSmooth ℂ
    ((sectionAlgebras ℂ projectiveFourOver).obj (op U))) he).mp h

theorem derivation_transition (i k j : Fin 5) {M : Type} [AddCommGroup M]
    [Module (overlapAlgebra i k) M] [Module ℂ M] [IsScalarTower ℂ (overlapAlgebra i k) M]
    (D : Derivation ℂ (overlapAlgebra i k) M) :
    D (rightCoordinate i k j) =
      (↑(transitionUnit i k)⁻¹ : overlapAlgebra i k) •
        D (leftCoordinate i k j) -
      ((↑(transitionUnit i k)⁻¹ : overlapAlgebra i k) * rightCoordinate i k j) •
        D (leftCoordinate i k k) := by
  let A := overlapAlgebra i k
  let t := transitionUnit i k
  let x := leftCoordinate i k j
  let y := rightCoordinate i k j
  have h : D x = (t : A) • D y + y • D (t : A) := by
    change D (leftCoordinate i k j) = _
    rw [← D.leibniz]
    exact congrArg D (leftCoordinate_eq_mul i k j)
  change D y = (↑t⁻¹ : A) • D x - ((↑t⁻¹ : A) * y) • D (leftCoordinate i k k)
  rw [← transitionUnit_eq_leftCoordinate, h, smul_add, smul_smul, smul_smul,
    Units.inv_mul, one_smul, add_sub_cancel_right]

/-- Differentiating the actual coordinate ratio in the complex algebra
of sections over the overlap. -/
theorem differential_transition (i k j : Fin 5) :
    KaehlerDifferential.D ℂ (overlapAlgebra i k) (rightCoordinate i k j) =
      (↑(transitionUnit i k)⁻¹ : overlapAlgebra i k) •
        KaehlerDifferential.D ℂ (overlapAlgebra i k) (leftCoordinate i k j) -
      ((↑(transitionUnit i k)⁻¹ : overlapAlgebra i k) * rightCoordinate i k j) •
        KaehlerDifferential.D ℂ (overlapAlgebra i k) (leftCoordinate i k k) :=
  derivation_transition i k j (KaehlerDifferential.D ℂ (overlapAlgebra i k))

private theorem derivation_coordinate_lift (i k : Fin 5)
    (D : Derivation ℂ (overlapAlgebra i k) (overlapAlgebra i k)) :
    (fun j => D (rightCoordinate i k j)) =
      chartLift (leftCoordinate i k) (fun j => D (leftCoordinate i k j)) k (transitionUnit i k) := by
  funext j
  rw [chartLift_apply, derivation_transition i k j, rightCoordinate_eq_inverse_mul i k j]
  simp only [smul_eq_mul]
  ring

/-- On the actual projective overlap, the oriented volume pairing of an
Euler lift and three derivations transforms by the coefficient of
`𝒪(3)`. -/
theorem overlap_volume_transition (i k : Fin 5) (v : Fin 5 → overlapAlgebra i k)
    (D₀ D₁ D₂ : Derivation ℂ (overlapAlgebra i k) (overlapAlgebra i k)) :
    volume (rightCoordinate i k) ((transitionUnit i k : overlapAlgebra i k) • v)
      (fun j => D₀ (rightCoordinate i k j)) (fun j => D₁ (rightCoordinate i k j))
      (fun j => D₂ (rightCoordinate i k j)) =
    (↑(transitionUnit i k)⁻¹ : overlapAlgebra i k) ^ 3 *
      volume (leftCoordinate i k) v (fun j => D₀ (leftCoordinate i k j))
        (fun j => D₁ (leftCoordinate i k j)) (fun j => D₂ (leftCoordinate i k j)) := by
  have hcoord : rightCoordinate i k =
      (↑(transitionUnit i k)⁻¹ : overlapAlgebra i k) • leftCoordinate i k := by
    funext j
    simpa only [Pi.smul_apply, smul_eq_mul] using rightCoordinate_eq_inverse_mul i k j
  rw [derivation_coordinate_lift i k D₀, derivation_coordinate_lift i k D₁, derivation_coordinate_lift i k D₂, hcoord]
  simpa only [zero_smul, add_zero] using
    (volume_chart_transition (leftCoordinate i k) v (fun j => D₀ (leftCoordinate i k j))
      (fun j => D₁ (leftCoordinate i k j)) (fun j => D₂ (leftCoordinate i k j)) k (transitionUnit i k) 0)

/-- The coordinate formula commutes with restriction on the actual
presheaf of algebraic differential forms. -/
theorem formsMap_coordinateContraction {A B : CommAlgCat.{0} ℂ}
    (f : A ⟶ B) (x v : Fin 5 → A) (i : Fin 5) :
    formsMap f 3 (coordinateContraction ℂ x v i) =
      coordinateContraction ℂ (f ∘ x) (f ∘ v) i := by
  rw [coordinateContraction, map_sum, coordinateContraction]
  apply Finset.sum_congr rfl
  intro j _
  rw [formsMap_smul, formsMap_mk]
  simp only [map_mul, map_pow, map_neg, map_one, map_sub, oneFormsMap_D, Function.comp_apply]

/-- The transition of the contraction holds as an equality in the third
exterior power of the actual Kähler module on the overlap. -/
theorem overlap_contraction_transition (i k : Fin 5) (v : Fin 5 → overlapAlgebra i k)
    (a : overlapAlgebra i k) :
    coordinateContraction ℂ (rightCoordinate i k)
      ((transitionUnit i k : overlapAlgebra i k) • v + a • rightCoordinate i k) k =
    (↑(transitionUnit i k)⁻¹ : overlapAlgebra i k) ^ 3 • coordinateContraction ℂ (leftCoordinate i k) v i := by
  classical
  let A := overlapAlgebra i k
  let : Algebra.IsStandardSmooth ℂ A := overlap_isStandardSmooth i k
  let I := Module.Free.ChooseBasisIndex A Ω[A⁄ℂ]
  let : LinearOrder I := linearOrderOfSTO WellOrderingRel
  let b : Module.Basis I A Ω[A⁄ℂ] := Module.Free.chooseBasis A Ω[A⁄ℂ]
  have hcoord : rightCoordinate i k = (↑(transitionUnit i k)⁻¹ : A) • leftCoordinate i k := by
    funext j
    simpa only [Pi.smul_apply, smul_eq_mul] using rightCoordinate_eq_inverse_mul i k j
  exact coordinateContraction_transition ℂ b (leftCoordinate i k) (rightCoordinate i k) v i k
    (transitionUnit i k) (leftCoordinate_at_pivot i k) (transitionUnit_eq_leftCoordinate i k) hcoord a

#print axioms leftCoordinate_eq_mul
#print axioms differential_transition
#print axioms overlap_volume_transition
#print axioms overlap_isStandardSmooth
#print axioms formsMap_coordinateContraction
#print axioms overlap_contraction_transition

end

end MumfordUpstream.CubicProjectiveOverlap
