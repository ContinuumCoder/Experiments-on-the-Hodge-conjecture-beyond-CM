import MumfordUpstream.AnalyticResidueOrdinaryCoefficientEvaluation
import MumfordUpstream.SignedResidueClosedTransport

/-! Transport of the signed analytic residue through the closed
comparison from its composite structure morphism. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open CategoryTheory HomologicalComplex AlgebraicGeometry
open MumfordUpstream.SignedResidueCochainSequence
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev A (Y : Over complexBase) := (schemeComplexPointsFunctor.obj Y).Sheaf AddCommGrpCat.{0}
private abbrev isoSource {C : Type*} [Category C] {A B : C} (_ : A ≅ B) := A
private abbrev isoTarget {C : Type*} [Category C] {A B : C} (_ : A ≅ B) := B

variable {D Y : Over complexBase} [IsIntegral D.left] [Smooth D.hom] (f : D ⟶ Y)
  {L : CochainComplex (A Y) ℕ}

private abbrev iso := analyticClosedOrdinaryCanonicalTransport f
private abbrev K := isoSource (iso f)
private abbrev K' := isoTarget (iso f)

variable (r : ∀ q : ℕ, L.X (q+1) ⟶ (K f).X q)

def analyticTransportedResidue (q : ℕ) : L.X (q+1) ⟶ (K' f).X q :=
  r q ≫ (analyticResidueOrdinaryCoefficientTransport f q).hom

theorem analyticTransportedResidue_signed
    (h : ∀ q, L.d (q+1) (q+2) ≫ r (q+1) = r q ≫ (-(K f).d q (q+1))) (q : ℕ) :
    L.d (q+1) (q+2) ≫ analyticTransportedResidue f r (q+1) =
      analyticTransportedResidue f r q ≫ (-(K' f).d q (q+1)) :=
  residueClosedTransport_signed (iso f) r h q

#print axioms analyticTransportedResidue_signed

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
