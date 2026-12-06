import MumfordUpstream.RationalCurveParameterFamily
import MumfordUpstream.DominantOpenImage
import MumfordUpstream.FiniteFieldValuedPoint
import OAI.AlgebraicGeometry.HilbertScheme.Presentations.Projective.PresentationProper

/-! A dominant evaluation of rational curves gives a curve through the
generic point over a finite extension of the function field. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.HilbertScheme.Presentations

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

private abbrev ComplexScheme := Over ProjectiveSpace.complexBase

variable {L X : ComplexScheme}
  [Flat L.hom] [IsProper L.hom] [LocallyOfFinitePresentation L.hom] [IsSeparated X.hom]
  {B : Has.Core.ProjectivePresentation (L ⨯ X)} {p : Polynomial ℚ}

theorem fixedEndpointInclusion_isClosedImmersion
    (H : Loci.Core.HilbertHomLoci L X B 1 (fun _ => p))
    (v : schemeComplexPoints L) (y : schemeComplexPoints X) :
    IsClosedImmersion (pullback.fst (evaluateUniversalMorphism H v 0) y).left := by
  have hy : y.left ≫ X.hom = 𝟙 ProjectiveSpace.complexBase := y.w
  let : IsClosedImmersion (y.left ≫ X.hom) := by
    rw [hy]
    exact MorphismProperty.id_mem (W := @IsClosedImmersion) _
  have hyClosed : IsClosedImmersion y.left := IsClosedImmersion.of_comp y.left X.hom
  have hPull := (IsPullback.of_hasPullback (evaluateUniversalMorphism H v 0) y).map
    (Over.forget ProjectiveSpace.complexBase)
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion) hPull.flip hyClosed

/-- Evaluation is locally of finite type on the locus with a fixed endpoint. -/
theorem fixedEndpointEvaluation_locallyOfFiniteType
    (H : Loci.Core.HilbertHomLoci L X B 1 (fun _ => p))
    (u v : schemeComplexPoints L) (y : schemeComplexPoints X) :
    LocallyOfFiniteType (fixedEndpointEvaluation H u v y).left := by
  let f := evaluateUniversalMorphism H v 0
  let j := pullback.fst f y
  let : IsClosedImmersion j.left := fixedEndpointInclusion_isClosedImmersion H v y
  let : LocallyOfFiniteType H.homScheme.hom := H.hom_finiteType
  let : LocallyOfFiniteType (j.left ≫ H.homScheme.hom) := inferInstance
  let E := fixedEndpointEvaluation H u v y
  have he : E.left ≫ X.hom = j.left ≫ H.homScheme.hom := E.w.trans j.w.symm
  let : LocallyOfFiniteType (E.left ≫ X.hom) := by rw [he]; infer_instance
  exact locallyOfFiniteType_of_comp E.left X.hom

/-- A finite field extension of the generic residue field carries a
parameter sending one endpoint to the generic point and the other to
the specified complex point. -/
theorem exists_finiteExtension_fixedEndpointParameter
    [AlgebraicGeometry.IsIntegral X.left] [QuasiCompact X.hom] [LocallyOfFiniteType X.hom]
    (H : Loci.Core.HilbertHomLoci L X B 1 (fun _ => p))
    (u v : schemeComplexPoints L) (y : schemeComplexPoints X)
    (hDominant : IsDominant (fixedEndpointEvaluation H u v y).left) :
    ∃ (K : Type) (_ : Field K) (e : X.left.residueField (genericPoint X.left) →+* K)
      (a : Spec (.of K) ⟶ (pullback (evaluateUniversalMorphism H v 0) y).left),
      e.Finite ∧ a ≫ (fixedEndpointEvaluation H u v y).left =
        Spec.map (CommRingCat.ofHom e) ≫ X.left.fromSpecResidueField (genericPoint X.left) := by
  let f := fixedEndpointEvaluation H u v y
  let : IsDominant f.left := hDominant
  let : LocallyOfFiniteType f.left := fixedEndpointEvaluation_locallyOfFiniteType H u v y
  let : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  let : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  let : IsNoetherian X.left := {}
  let j := pullback.fst (evaluateUniversalMorphism H v 0) y
  let : IsClosedImmersion j.left := fixedEndpointInclusion_isClosedImmersion H v y
  let : IsOpenImmersion H.graphInclusion.left := H.graph_open
  let P := Classical.choice H.projective
  let : IsProper H.hilbert.hom := P.proper
  let : CompactSpace H.hilbert.left := QuasiCompact.compactSpace_of_compactSpace H.hilbert.hom
  let : IsLocallyNoetherian H.hilbert.left := P.locallyNoetherian
  let : IsNoetherian H.hilbert.left := {}
  let : NoetherianSpace H.homScheme.left :=
    H.graphInclusion.left.isOpenEmbedding.isEmbedding.isInducing.noetherianSpace
  let : NoetherianSpace (pullback (evaluateUniversalMorphism H v 0) y).left :=
    j.left.isClosedEmbedding.isEmbedding.isInducing.noetherianSpace
  let : QuasiCompact f.left := inferInstance
  apply exists_finiteExtension_point_over f.left
  exact genericPoint_mem_range_of_dominant f.left

#print axioms fixedEndpointEvaluation_locallyOfFiniteType
#print axioms exists_finiteExtension_fixedEndpointParameter

end
end Mumford.Betti
