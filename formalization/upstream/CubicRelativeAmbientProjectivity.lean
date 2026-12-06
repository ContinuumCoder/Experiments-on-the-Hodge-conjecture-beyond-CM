import MumfordUpstream.CubicRelativeAmbient
import MumfordUpstream.CubicAmbientScrollPresentation
import MumfordUpstream.RelativeProjectiveBlowupCoordinates

/-! Base change of the fixed cubic scroll embedding to the entire coefficient scheme. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CubicAlgebraicAmbient CubicAlgebraicFormsModel
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjective
open OAI.AlgebraicGeometry.Resolution.Blowups.PolynomialProjectiveBaseChange.Construction
open OAI.AlgebraicGeometry.HilbertScheme.Presentations.Projective.Flatness.GradedHilbert
open MumfordUpstream.RelativeProjectiveBlowup.Coordinates

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type) [CommRing R] [Algebra ℂ R]

/-- The relative ambient has the closed embedding obtained by base change
from its absolute scroll presentation. -/
theorem exists_cubicRelativeAmbient_closedProjective (P : ProjectivePresentation cubicAmbientScheme cubicAmbientToComplex) :
    ∃ e : cubicRelativeAmbient R ⟶ Proj (grading R P.ambientDimension),
      IsClosedImmersion e ∧ e ≫ projectiveStructureMap (grading R P.ambientDimension) = cubicRelativeAmbientProjection R := by
  let σ := Spec.map (CommRingCat.ofHom (algebraMap ℂ R))
  let a := pullback.fst cubicAmbientToComplex σ
  let π := cubicRelativeAmbientProjection R
  let n := P.ambientDimension
  have H := polynomialProjective_isPullback (R := ℂ) (S := R) (n := n)
  have hB : (a ≫ P.embedding) ≫ projectiveSpaceToBase n = π ≫ σ := by
    change (a ≫ P.embedding) ≫ projectiveSpaceToBase P.ambientDimension = π ≫ σ
    rw [Category.assoc,P.over_base]
    exact pullback.condition
  let e := H.lift (a ≫ P.embedding) π hB
  have hF := H.lift_fst (a ≫ P.embedding) π hB
  have hS := H.lift_snd (a ≫ P.embedding) π hB
  have hOuter : IsPullback a (e ≫ projectiveStructureMap (grading R n)) (P.embedding ≫ projectiveSpaceToBase n) σ := by
    change IsPullback a (e ≫ projectiveStructureMap (grading R n)) (P.embedding ≫ projectiveSpaceToBase P.ambientDimension) σ
    rw [hS,P.over_base]
    exact IsPullback.of_hasPullback _ _
  have hC := hOuter.of_bot hF.symm H
  let : IsClosedImmersion P.embedding := P.closedImmersion
  exact ⟨e,MorphismProperty.of_isPullback hC inferInstance,hS⟩

#print axioms exists_cubicRelativeAmbient_closedProjective

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
