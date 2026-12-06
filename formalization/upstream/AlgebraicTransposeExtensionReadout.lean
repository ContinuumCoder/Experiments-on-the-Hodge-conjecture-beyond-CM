import MumfordUpstream.AlgebraicOpenSheafDegreeReadout
import MumfordUpstream.AlgebraicTruncationRetainedTerms

/-! The ordinary degree identification before sheafifying a
transposed extended algebraic de Rham presheaf. -/

namespace MumfordUpstream.AlgebraicTruncationDerivedOpen

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

private theorem transposeOptionRead {S C : Type*} [Category S] [Category C] [Preadditive C] [HasZeroObject C]
    {a : Type*} {c : ComplexShape a} (F : S ⥤ HomologicalComplex C c) (u : S)
    {t : Option a} {q : a} (h : t = some q) :
    (Complex.Transpose.optionXIso F t u).hom ≫
      ((HomologicalComplex.extend.XIso (Complex.Transpose.transpose F) h).hom.app u) =
      (HomologicalComplex.extend.XIso (F.obj u) h).hom := by
  subst t
  exact Category.id_comp _

theorem transposeExtendIso_component_read {S C : Type*} [Category S] [Category C] [Preadditive C] [HasZeroObject C]
    {a b : Type*} {c : ComplexShape a} {d : ComplexShape b}
    (F : S ⥤ HomologicalComplex C c) (E : c.Embedding d)
    {i : a} {k : b} (h : E.f i = k) (t : S) :
    ((Complex.Transpose.transposeExtendIso F E).hom.f k).app t ≫
      (((Complex.Transpose.transpose F).extendXIso E h).hom.app t) =
    ((F.obj t).extendXIso E h).hom := by
  have h' : E.r k = some i := E.r_eq_some h
  exact transposeOptionRead F t h'

#print axioms transposeExtendIso_component_read

end
end MumfordUpstream.AlgebraicTruncationDerivedOpen
