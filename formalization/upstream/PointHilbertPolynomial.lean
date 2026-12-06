import OAI.AlgebraicGeometry.HilbertScheme.Presentations.CanonicalFiberPolynomial
import OAI.AlgebraicGeometry.HilbertScheme.Presentations.Closed.AmbientFiberPolynomial
import OAI.AlgebraicGeometry.HilbertScheme.Presentations.Hilbert.Existence

/-! Existence of the Hilbert polynomial of a flat projective family over a field. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory
open OAI.AlgebraicGeometry.HilbertScheme.Presentations

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

/-- Every projective Hilbert family over a field has a fibre Hilbert
polynomial in the fixed projective coordinates. -/
theorem exists_hasFiberHilbertPolynomial_over_field {S : Scheme.{u}} {Y : Over S}
    (B : Has.Core.ProjectivePresentation Y) {K : Type u} [Field K]
    (f : Spec (.of K) ⟶ S) (F : Hilbert.Functor.Family Y (Over.mk f)) :
    ∃ P : Polynomial ℚ, Has.Core.HasFiberHilbertPolynomial B F P := by
  let F' := Hilbert.ClosedAmbientMap.pushforwardFamily B.closedAmbientEmbedding F
  let I := Affine.IntrinsicHomogeneousCoordinates.GradedHilbert.affineNativeHomogeneousIdeal
    B.dimension f F'
  let J (p : PrimeSpectrum K) :=
    Projective.Saturation.GradedHilbert.projectiveSaturation
      (Graded.BaseChange.GradedHilbert.extendedHomogeneousIdeal
        (S := p.asIdeal.ResidueField) I)
  let p₀ : PrimeSpectrum K := ⟨⊥, inferInstance⟩
  obtain ⟨P, hP⟩ := Hilbert.Existence.GradedHilbert.exists_hilbertPolynomial (J p₀)
  have hResidue (p : PrimeSpectrum K) :
      Hilbert.Polynomial.GradedHilbert.HasHilbertPolynomial (J p).toIdeal P := by
    rw [Subsingleton.elim p p₀]
    exact hP
  have hCanonical :=
    CanonicalFiberPolynomial.GradedHilbert.canonicalFiberHilbertPolynomial_of_noetherian_affine_residues
      f F' P hResidue
  exact ⟨P, (Closed.AmbientFiberPolynomial.Core.hasFiberHilbertPolynomial_closedAmbient_iff
    B F P).mp hCanonical.hasFiberHilbertPolynomial⟩

#print axioms exists_hasFiberHilbertPolynomial_over_field

end
end Mumford.Betti
