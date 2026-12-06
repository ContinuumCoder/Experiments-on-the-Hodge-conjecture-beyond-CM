import MumfordUpstream.ComplexSchemeCountableAvoidance
import MumfordUpstream.HilbertMorphismEvaluation
import MumfordUpstream.PointHilbertPolynomial
import Mathlib.Data.Finsupp.Encodable

/-! Rational curves joining pairs of complex points give a dominant
endpoint evaluation on one Hilbert polynomial locus. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.HilbertScheme.Presentations

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

private abbrev ComplexScheme := Over ProjectiveSpace.complexBase
private abbrev base := Over.mk (𝟙 ProjectiveSpace.complexBase)

private def polynomialCoefficients (q : Polynomial ℚ) : ℕ →₀ ℚ :=
  ⟨q.support, q.coeff, fun _ => Polynomial.mem_support_iff⟩

private theorem polynomialCoefficients_injective :
    Function.Injective polynomialCoefficients := by
  intro q₁ q₂ h
  exact Polynomial.ext (fun n => congrArg (fun c : ℕ →₀ ℚ => c n) h)

variable {L X : ComplexScheme}
  [Flat L.hom] [IsProper L.hom] [LocallyOfFinitePresentation L.hom] [IsSeparated X.hom]
  {B : Has.Core.ProjectivePresentation (L ⨯ X)} {p : Polynomial ℚ}

/-- Evaluation at the free endpoint on the scheme where the other
endpoint has been fixed. -/
def fixedEndpointEvaluation (H : Loci.Core.HilbertHomLoci L X B 1 (fun _ => p))
    (u v : schemeComplexPoints L) (y : schemeComplexPoints X) :
    pullback (evaluateUniversalMorphism H v 0) y ⟶ X :=
  pullback.fst (evaluateUniversalMorphism H v 0) y ≫ evaluateUniversalMorphism H u 0

/-- Among the countably many graph Hilbert polynomials, one gives a
dominant evaluation with the other endpoint fixed at a complex point
of the original open. -/
theorem exists_dominant_fixedEndpointEvaluation
    [AlgebraicGeometry.IsIntegral X.left] [LocallyOfFiniteType X.hom]
    (B : Has.Core.ProjectivePresentation (L ⨯ X))
    (H : ∀ q : Polynomial ℚ, Loci.Core.HilbertHomLoci L X B 1 (fun _ => q))
    (u v : schemeComplexPoints L) (U : X.left.Opens) (hU : U ≠ ⊥)
    (hConnect : ∀ x y : schemeComplexPoints X, schemeComplexPoints.underlying x ∈ U →
      schemeComplexPoints.underlying y ∈ U →
      ∃ f : L ⟶ X, u ≫ f = x ∧ v ≫ f = y) :
    ∃ y : schemeComplexPoints X, schemeComplexPoints.underlying y ∈ U ∧
      ∃ q : Polynomial ℚ, IsDominant (fixedEndpointEvaluation (H q) u v y).left := by
  let : Countable (Polynomial ℚ) := polynomialCoefficients_injective.countable
  obtain ⟨y, hy, _⟩ := exists_complexPoint_open_outside_countable_closed_family X U hU
    (fun a : Empty => a.elim) (fun a => a.elim) (fun a => a.elim)
  let Y (q : Polynomial ℚ) : ComplexScheme := pullback (evaluateUniversalMorphism (H q) v 0) y
  let f (q : Polynomial ℚ) : Y q ⟶ X := fixedEndpointEvaluation (H q) u v y
  have hCover (x : schemeComplexPoints X) (hx : schemeComplexPoints.underlying x ∈ U) :
      ∃ (q : Polynomial ℚ) (a : schemeComplexPoints (Y q)), schemeComplexPoints.map (f q) a = x := by
    obtain ⟨g, hgu, hgv⟩ := hConnect x y hx hy
    let graph := HomFunctor.Hom.graphFamily L X (Limits.prod.snd ≫ g : base ⨯ L ⟶ X)
    obtain ⟨q, hq⟩ := exists_hasFiberHilbertPolynomial_over_field B
      (𝟙 ProjectiveSpace.complexBase) graph
    obtain ⟨a, ha⟩ := exists_parameter_on_fixed_endpoint (H q) u v x y g 0
      (fun _ => hq) hgu hgv
    exact ⟨q, a, ha⟩
  exact ⟨y, hy, exists_dominant_of_countable_complexPoint_cover X Y f U hU hCover⟩

#print axioms exists_dominant_fixedEndpointEvaluation

end
end Mumford.Betti
