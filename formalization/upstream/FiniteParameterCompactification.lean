import MumfordUpstream.IntegralFamilyGraphClosure
import MumfordUpstream.ProperFiniteGenericOpen

/-! Compactify an integral parameter scheme by closing its graph, then
retain the entire finite étale restriction inside the original parameters. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open OAI.AlgebraicGeometry.CycleClass.Geometric
open OAI.AlgebraicGeometry.Cycles.Functoriality
open OAI.AlgebraicGeometry.Foundations.Scheme

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

private abbrev CS := Over ProjectiveSpace.complexBase

abbrev graphClosureOver {A X : CS} (D : IrreducibleCloseds (A ⨯ X).left) : CS :=
  Over.mk (GenericPoint.reducedSupportι D ≫ (A ⨯ X).hom)

/-- Evaluation on a graph closure, given by its second projection. -/
def graphClosureEvaluation {A X : CS} (D : IrreducibleCloseds (A ⨯ X).left) :
    graphClosureOver D ⟶ X :=
  (Over.homMk (GenericPoint.reducedSupportι D) rfl : graphClosureOver D ⟶ A ⨯ X) ≫ prod.snd

/-- A generically finite evaluation on a locally closed parameter
scheme acquires a proper compactification. After restricting the target
to a nonempty open the evaluation is finite étale and the compactifying
boundary has empty inverse image there. -/
theorem exists_finite_parameterCompactification {T A X : CS}
    [IsIntegral T.left] [IsNoetherian T.left] [IsIntegral X.left]
    [IsProper A.hom] [IsProper X.hom]
    (i : T ⟶ A) (f : T ⟶ X) (hi : IsImmersion i.left)
    (hη : f.left (genericPoint T.left) = genericPoint X.left)
    (hDegree : 0 < f.left.residueDegree (genericPoint T.left)) :
    ∃ (D : IrreducibleCloseds (A ⨯ X).left) (j : T ⟶ graphClosureOver D) (U : X.left.Opens),
      IsOpenImmersion j.left ∧ j ≫ graphClosureEvaluation D = f ∧
      genericPoint X.left ∈ U ∧
      IsFinite ((graphClosureEvaluation D).left ∣_ U) ∧ Etale ((graphClosureEvaluation D).left ∣_ U) ∧
      (↑((graphClosureEvaluation D).left ⁻¹ᵁ U) : Set (graphClosureOver D).left) ⊆ Set.range j.left := by
  obtain ⟨D, j, hOpen, hGraph⟩ := exists_integral_familyGraphClosure i f hi
  let W := graphClosureOver D
  let p := graphClosureEvaluation D
  let : IsIntegral W.left := inferInstanceAs (IsIntegral (GenericPoint.reducedSupportScheme D))
  let : IsOpenImmersion j.left := hOpen
  have hp : j ≫ p = f := by
    change j ≫ (Over.homMk (GenericPoint.reducedSupportι D) rfl : W ⟶ A ⨯ X) ≫ prod.snd = f
    rw [← Category.assoc, hGraph, prod.lift_snd]
  have hpLeft : j.left ≫ p.left = f.left := congrArg Over.Hom.left hp
  have hjη : j.left (genericPoint T.left) = genericPoint W.left :=
    genericPoint_eq_of_isOpenImmersion j.left
  have hpη : p.left (genericPoint W.left) = genericPoint X.left := by
    rw [← hjη, ← Scheme.Hom.comp_apply, hpLeft]
    exact hη
  have hpDegree : 0 < p.left.residueDegree (genericPoint W.left) := by
    rw [← hjη, ← ResidueDegree.Construction.residueDegree_pre_immersion, hpLeft]
    exact hDegree
  let : IsProper (prod.snd : A ⨯ X ⟶ X).left :=
    MorphismProperty.of_isPullback (P := @IsProper)
      (Over.isPullback_of_binaryFan_isLimit
        (BinaryFan.mk (prod.fst : A ⨯ X ⟶ A) (prod.snd : A ⨯ X ⟶ X))
        (prodIsProd A X)) inferInstance
  let : IsProper p.left := inferInstanceAs
    (IsProper (GenericPoint.reducedSupportι D ≫ (prod.snd : A ⨯ X ⟶ X).left))
  let : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  let V := j.left.opensRange
  have hV : genericPoint W.left ∈ V := ⟨_, hjη⟩
  obtain ⟨U, hU, hFinite, hEt, hContained⟩ :=
    exists_finiteEtale_open_inside_source_open p.left X.hom hpη hpDegree V hV
  exact ⟨D, j, U, hOpen, hp, hU, hFinite, hEt, hContained⟩

#print axioms exists_finite_parameterCompactification

end
end Mumford.Betti
