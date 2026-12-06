import OAI.AlgebraicGeometry.Foundations.Scheme.SupportDimension
import OAI.AlgebraicGeometry.Cycles.Functoriality.ResidueDegree
import Mathlib.AlgebraicGeometry.Fiber

namespace MumfordUpstream.FibreSupportDimension

open AlgebraicGeometry CategoryTheory TopologicalSpace
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.CycleClass.Geometric.GenericPoint
open OAI.AlgebraicGeometry.Cycles.Functoriality.ResidueDegree.Construction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The base field acts on a point's residue field through the actual
structure morphism. -/
def residueScalarArrow {K : Type} [Field K] {X : Scheme}
    (f : X ⟶ Spec (.of K)) (x : X) : CommRingCat.of K ⟶ X.residueField x :=
  (Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop ≫ X.Γevaluation x

abbrev residueScalarAlgebra {K : Type} [Field K] {X : Scheme}
    (f : X ⟶ Spec (.of K)) (x : X) : Algebra K (X.residueField x) :=
  (residueScalarArrow f x).hom.toAlgebra

theorem residueScalarArrow_comp {K : Type} [Field K] {X Y : Scheme}
    (i : X ⟶ Y) (f : Y ⟶ Spec (.of K)) (x : X) :
    residueScalarArrow (i ≫ f) x = residueScalarArrow f (i x) ≫ i.residueFieldMap x := by
  rw [residueScalarArrow, residueScalarArrow, Scheme.Hom.comp_appTop]
  simp only [Category.assoc, Scheme.Γevaluation_naturality]

/-- Surjectivity on the stalks identifies residue fields compatibly
with their scalar maps. -/
def residueAlgebraEquivOfSurjectiveOnStalks {K : Type} [Field K] {X Y : Scheme}
    (i : X ⟶ Y) [SurjectiveOnStalks i] (f : Y ⟶ Spec (.of K)) (x : X) :
    letI := residueScalarAlgebra f (i x)
    letI := residueScalarAlgebra (i ≫ f) x
    (Y.residueField (i x)) ≃ₐ[K] (X.residueField x) := by
  let := residueScalarAlgebra f (i x)
  let := residueScalarAlgebra (i ≫ f) x
  refine { (ImmersionComplexPoints.residueFieldIsoOfSurjectiveOnStalks i x).commRingCatIsoToRingEquiv with
    commutes' := fun a => ?_ }
  change i.residueFieldMap x (residueScalarArrow f (i x) a) = residueScalarArrow (i ≫ f) x a
  rw [residueScalarArrow_comp]
  rfl

/-- The generic residue field and the function field have identical
transcendence degree with their native scalar structures. -/
theorem trdeg_genericResidue_eq_functionField {K : Type} [Field K] {X : Scheme} [IsIntegral X]
    (f : X ⟶ Spec (.of K)) :
    letI := residueScalarAlgebra f (genericPoint X)
    letI := FunctionFieldScalar.functionFieldScalarAlgebra f
    Algebra.trdeg K (X.residueField (genericPoint X)) = Algebra.trdeg K X.functionField := by
  let := residueScalarAlgebra f (genericPoint X)
  let := FunctionFieldScalar.functionFieldScalarAlgebra f
  let e : X.functionField ≃ₐ[K] (X.residueField (genericPoint X)) :=
    { (functionFieldResidueIso X).commRingCatIsoToRingEquiv with
      commutes' := fun a => ?_ }
  · exact e.trdeg_eq.symm
  change X.residue (genericPoint X) (FunctionFieldScalar.functionFieldScalarMap f a) =
    residueScalarArrow f (genericPoint X) a
  rfl

/-- The dimension of a reduced point closure is the transcendence
degree of the actual residue field at that point. -/
theorem supportTranscendenceDimension_cast_eq_residueTrdeg
    {K : Type} [Field K] {X : Scheme} (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    (Z : IrreducibleCloseds X) (x : X)
    (hx : reducedSupportι Z (genericPoint (reducedSupportScheme Z)) = x) :
    letI := residueScalarAlgebra f x
    (SupportDimension.supportTranscendenceDimension Z f : Cardinal) =
      Algebra.trdeg K (X.residueField x) := by
  subst x
  let i := reducedSupportι Z
  let T := reducedSupportScheme Z
  let u := genericPoint T
  let := residueScalarAlgebra f (i u)
  let := residueScalarAlgebra (i ≫ f) u
  let := FunctionFieldScalar.functionFieldScalarAlgebra (i ≫ f)
  exact (SupportDimension.supportTranscendenceDimension_cast Z f).trans
    ((trdeg_genericResidue_eq_functionField (i ≫ f)).symm.trans
      (residueAlgebraEquivOfSurjectiveOnStalks i f u).trdeg_eq.symm)

#print axioms supportTranscendenceDimension_cast_eq_residueTrdeg

end

end MumfordUpstream.FibreSupportDimension
