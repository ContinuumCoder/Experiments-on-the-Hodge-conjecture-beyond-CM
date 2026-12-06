import OAI.AlgebraicGeometry.Cycles.Functoriality.ResidueDegree

/-! Positive residue degree at the generic point detects equality of
the actual transcendence dimensions. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory TopologicalSpace
open OAI.AlgebraicGeometry.Cycles.Functoriality
open OAI.AlgebraicGeometry.Foundations.Scheme

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- A dominant morphism of integral schemes with positive generic
residue degree preserves the transcendence dimension over the base. -/
theorem schemeTranscendenceDimension_eq_of_genericResidueDegree_pos
    {K : Type} [Field K] {S T : Scheme} [IsIntegral S] [IsIntegral T]
    (f : S ⟶ T) (g : T ⟶ Spec (.of K))
    (hη : f (genericPoint S) = genericPoint T)
    (h : 0 < f.residueDegree (genericPoint S))
    [LocallyOfFiniteType g] [LocallyOfFiniteType (f ≫ g)] :
    TranscendenceDimension.schemeTranscendenceDimension g =
      TranscendenceDimension.schemeTranscendenceDimension (f ≫ g) := by
  let : Algebra K T.functionField := FunctionFieldScalar.functionFieldScalarAlgebra g
  let : Algebra K S.functionField := FunctionFieldScalar.functionFieldScalarAlgebra (f ≫ g)
  let : Algebra T.functionField S.functionField :=
    (FunctionFields.Construction.genericFieldMap f hη).hom.toAlgebra
  let : IsScalarTower K T.functionField S.functionField :=
    IsScalarTower.of_algHom (FunctionFields.Construction.genericFieldAlgHom f hη g)
  have hF : 0 < Module.finrank T.functionField S.functionField :=
    (ResidueDegree.Construction.genericFieldMap_finrank_eq_residueDegree f hη).symm ▸ h
  let : FiniteDimensional T.functionField S.functionField := FiniteDimensional.of_finrank_pos hF
  have hTrdeg := trdeg_add_eq K T.functionField (A := S.functionField)
  rw [trdeg_eq_zero_iff.mpr (inferInstance : Algebra.IsAlgebraic T.functionField S.functionField),
    add_zero] at hTrdeg
  apply Nat.cast_injective (R := Cardinal)
  rwa [TranscendenceDimension.schemeTranscendenceDimension_cast,
    TranscendenceDimension.schemeTranscendenceDimension_cast]

#print axioms schemeTranscendenceDimension_eq_of_genericResidueDegree_pos

end
end Mumford.Betti
