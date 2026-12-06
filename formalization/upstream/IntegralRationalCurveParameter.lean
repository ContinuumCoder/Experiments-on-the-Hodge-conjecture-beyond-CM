import MumfordUpstream.RationalCurveFiniteParameter
import MumfordUpstream.FiniteResidueFieldImage

/-! A dominant scheme of rational curves contains an integral family
whose free endpoint has finite generic degree. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.HilbertScheme.Presentations

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

private abbrev ComplexScheme := Over ProjectiveSpace.complexBase
private abbrev base := Over.mk (𝟙 ProjectiveSpace.complexBase)

def rationalCurveBaseMap (X : ComplexScheme) : X ⟶ base :=
  Over.homMk X.hom (Category.comp_id _)

variable {L X : ComplexScheme}
  [Flat L.hom] [IsProper L.hom] [LocallyOfFinitePresentation L.hom] [IsSeparated X.hom]
  {B : Has.Core.ProjectivePresentation (L ⨯ X)} {p : Polynomial ℚ}

/-- A closed integral parameter scheme inside the fixed endpoint locus
retains the universal family and has finite generic residue degree. -/
theorem exists_integral_fixedEndpointFamily
    [AlgebraicGeometry.IsIntegral X.left] [QuasiCompact X.hom] [LocallyOfFiniteType X.hom]
    (H : Loci.Core.HilbertHomLoci L X B 1 (fun _ => p))
    (u v : schemeComplexPoints L) (y : schemeComplexPoints X)
    (hDominant : IsDominant (fixedEndpointEvaluation H u v y).left) :
    ∃ (T : ComplexScheme) (j : T ⟶ pullback (evaluateUniversalMorphism H v 0) y)
      (_ : AlgebraicGeometry.IsIntegral T.left) (f : T ⨯ L ⟶ X),
      IsClosedImmersion j.left ∧
      (j ≫ fixedEndpointEvaluation H u v y).left (genericPoint T.left) = genericPoint X.left ∧
      ((j ≫ fixedEndpointEvaluation H u v y).left.residueFieldMap (genericPoint T.left)).hom.Finite ∧
      Limits.prod.lift (𝟙 T) (rationalCurveBaseMap T ≫ u) ≫ f = j ≫ fixedEndpointEvaluation H u v y ∧
      Limits.prod.lift (𝟙 T) (rationalCurveBaseMap T ≫ v) ≫ f = rationalCurveBaseMap T ≫ y := by
  let Y := pullback (evaluateUniversalMorphism H v 0) y
  let E := fixedEndpointEvaluation H u v y
  obtain ⟨K, hK, e, a, he, ha⟩ := exists_finiteExtension_fixedEndpointParameter H u v y hDominant
  obtain ⟨T₀, j₀, hT, hj, hη, hdeg⟩ :=
    exists_integral_closed_parameter_of_finiteExtension_point E.left e a he ha
  let T : ComplexScheme := Over.mk (j₀ ≫ Y.hom)
  let j : T ⟶ Y := Over.homMk j₀ rfl
  let c := j ≫ pullback.fst (evaluateUniversalMorphism H v 0) y
  let f := Limits.prod.map c (𝟙 L) ≫ universalMorphism H 0
  refine ⟨T, j, hT, f, hj, hη, hdeg, ?_, ?_⟩
  · exact (evaluateUniversalMorphism_at_family H c u 0).symm.trans
      (Category.assoc j (pullback.fst (evaluateUniversalMorphism H v 0) y)
        (evaluateUniversalMorphism H u 0))
  · have h : j ≫ pullback.snd (evaluateUniversalMorphism H v 0) y = rationalCurveBaseMap T := by
      apply Over.OverMorphism.ext
      exact (Category.comp_id _).symm.trans (j ≫ pullback.snd _ _).w
    calc
      _ = c ≫ evaluateUniversalMorphism H v 0 :=
        (evaluateUniversalMorphism_at_family H c v 0).symm
      _ = (j ≫ pullback.snd (evaluateUniversalMorphism H v 0) y) ≫ y := by
        simp only [c, Category.assoc, pullback.condition]
      _ = _ := by rw [h]

#print axioms exists_integral_fixedEndpointFamily

end
end Mumford.Betti
