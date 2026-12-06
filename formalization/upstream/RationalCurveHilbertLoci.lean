import MumfordUpstream.RationalCurveParameterFamily
import OAI.AlgebraicGeometry.HilbertScheme.Presentations.Hilbert.PolynomialRepresentation
import OAI.AlgebraicGeometry.HilbertScheme.Presentations.Hilbert.TuplePackageAssembly

/-! The Hilbert presentations of graphs of morphisms can use one
projective embedding of the ambient product for every polynomial. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.AlgebraicGeometry.HilbertScheme.Presentations

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

/-- A fixed presentation for the product yields the Hom locus of each
graph Hilbert polynomial. -/
theorem exists_hilbertHomLoci_fixed_presentation {S : Scheme.{u}} [IsLocallyNoetherian S]
    (L X : Over S) [Flat L.hom] [IsProper L.hom] [LocallyOfFinitePresentation L.hom]
    [IsSeparated X.hom] (B : Has.Core.ProjectivePresentation (L ⨯ X))
    (q : Polynomial ℚ) :
    Nonempty (Loci.Core.HilbertHomLoci L X B 1 (fun _ => q)) := by
  obtain ⟨H, hH, eH⟩ :=
    Hilbert.PolynomialRepresentation.GradedHilbert.exists_projectiveSpace_hilbert_representation
      S B.dimension q
  exact Hilbert.TuplePackageAssembly.Core.hilbertHomLoci_of_projective_space_components
    L X B 1 (fun _ => q) (fun _ => H) (fun _ => Classical.choice hH)
    (fun _ => Classical.choice eH)

#print axioms exists_hilbertHomLoci_fixed_presentation

end
end Mumford.Betti
