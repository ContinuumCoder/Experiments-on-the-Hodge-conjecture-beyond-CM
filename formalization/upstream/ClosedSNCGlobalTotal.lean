import MumfordUpstream.ClosedSNCBicomplexComparison
import MumfordUpstream.CochainTotalGlobalPrimitive
import MumfordUpstream.SmallSheafCoproducts

/-! Comparison of the projective smooth-form total complex and global
cochains in the genuine sheaf total complex of an SNC boundary. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open CategoryTheory Limits Opposite TopologicalSpace HomologicalComplex₂
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjective
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.ConstantSheafSections
open Mumford.Betti
open MumfordUpstream.ClosedProjectiveDeRhamColumn
open MumfordUpstream.ProjectiveClosedRotationCodifferential
open _root_.AlgebraicTopology.AlternatingCofaceMapComplex

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000

private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev c := ComplexShape.up ℕ

local instance {X : TopCat.{0}} : HasCoproducts.{0} (FormSheaves X) :=
  Mumford.SmallSheafCoproducts.complex X

variable {U : CS} {W : Variety} {j : U ⟶ W.toOver} (D : CompactSNCBoundary W j)

abbrev CompactSNCBoundary.projectiveFormTotal :=
  (projectiveDeRhamDoubleComplex D.tupleNerve).total c

abbrev CompactSNCBoundary.closedFormTotal := D.deRhamBicomplex.total c

theorem CompactSNCBoundary.exists_closedFormTotalPrimitive (n : ℕ)
    (a : (D.tupleCoproduct (.mk 0)).componentForms (n+1))
    (b : D.projectiveFormTotal.X n)
    (hb : D.projectiveFormTotal.d n (n+1) b =
      (projectiveDeRhamDoubleComplex D.tupleNerve).ιTotal c 0 (n+1) (n+1) (Nat.zero_add _) a) :
    ∃ z : standardConstantSheaf (schemeComplexPointsFunctor.obj W.toOver) ⟶ D.closedFormTotal.X n,
      D.deRhamFormLinear (.mk 0) (n+1) a ≫ D.deRhamBicomplex.ιTotal c 0 (n+1) (n+1) (Nat.zero_add _) =
        z ≫ D.closedFormTotal.d n (n+1) :=
  Mumford.CochainTotalGlobalPrimitive.map_primitive_coyoneda
    (standardConstantSheaf (schemeComplexPointsFunctor.obj W.toOver))
    (projectiveDeRhamDoubleComplex D.tupleNerve) D.deRhamBicomplex
    D.deRhamBicomplexComparison 0 (n+1) n (Nat.zero_add _) a b hb

#print axioms CompactSNCBoundary.exists_closedFormTotalPrimitive

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
