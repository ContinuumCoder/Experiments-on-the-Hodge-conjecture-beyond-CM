import MumfordUpstream.AnalyticClosedStructureChange

/-! Coefficient evaluation of the closed scalar-structure transport. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory HomologicalComplex
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

theorem analyticResidueOrdinaryCoefficientTransport_hom {D Y : Over complexBase}
    [IsIntegral D.left] [Smooth D.hom] (f : D ⟶ Y) (q : ℕ) :
    (analyticResidueOrdinaryCoefficientTransport f q).hom =
      (analyticClosedOrdinaryCanonicalTransport f).hom.f q := rfl

private abbrev isoSource {C : Type*} [Category C] {A B : C} (_ : A ≅ B) := A
private abbrev isoTarget {C : Type*} [Category C] {A B : C} (_ : A ≅ B) := B

theorem analyticResidueOrdinaryCoefficientTransport_comm {D Y : Over complexBase}
    [IsIntegral D.left] [Smooth D.hom] (f : D ⟶ Y) (p q : ℕ) :
    (isoSource (analyticClosedOrdinaryCanonicalTransport f)).d p q ≫
      (analyticResidueOrdinaryCoefficientTransport f q).hom =
    (analyticResidueOrdinaryCoefficientTransport f p).hom ≫
      (isoTarget (analyticClosedOrdinaryCanonicalTransport f)).d p q :=
  ((analyticClosedOrdinaryCanonicalTransport f).hom.comm p q).symm

#print axioms analyticResidueOrdinaryCoefficientTransport_hom
#print axioms analyticResidueOrdinaryCoefficientTransport_comm

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
