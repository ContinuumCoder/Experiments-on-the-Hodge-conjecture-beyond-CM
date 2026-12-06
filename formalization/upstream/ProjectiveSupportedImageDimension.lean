import MumfordUpstream.AlgebraicSupportOfProjectiveImage
import MumfordUpstream.ProjectiveResolvedImageFactorization
import OAI.AlgebraicGeometry.CycleClass.Geometric.StratumClosure

/-! A projective image with prescribed codimension-one support has the
dimension bound on its scheme-theoretic image. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory Set TopologicalSpace
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.CycleClass.Geometric
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open Mumford.Coniveau

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3900000

theorem projectiveImageDimension_le_of_supported {R X : Variety} {r : ℕ}
    (D : Support X r) (f : R.toOver ⟶ X.toOver)
    (h : ∀ x : R.analyticSpace, pointsMap f x ∈ D.points) :
    projectiveImageDimension f + r ≤ X.complexDimension := by
  let _ : IsIntegral R.toOver.left := R.property
  let _ : IsIntegral X.toOver.left := X.property
  let _ : IsProper R.toOver.hom := R.presentation.isProper
  let _ : IsProper X.toOver.hom := X.presentation.isProper
  let _ : IsProper f.left := projectiveMap_isProper f
  let _ : IsIntegral f.left.image :=
    Resolution.Blowups.Integral.SchemeImage.Construction.scheme_image_isIntegral f.left
  obtain ⟨i,hi⟩ := D.schemeImage_subset_component f h
  let Z := StratumClosure.integralImageClosure f.left
  have hZ : Z ≤ (D.component i).val := by
    change closure (range f.left) ⊆ ((D.component i).val : Set X.carrier)
    apply closure_minimal _ (D.component i).val.isClosed
    rwa [← GenericPoint.range_reducedSupportι (D.component i).val]
  have hDim := (SupportDimensionDrop.supportTranscendenceDimension_strictMono X.structureMap).monotone hZ
  let e := StratumClosure.reducedImageClosureIso f.left
  have he : e.hom ≫ GenericPoint.reducedSupportι Z = f.left.imageι :=
    StratumClosure.reducedImageClosureIso_hom_inclusion f.left
  have heq := OpenFunctionField.schemeTranscendenceDimension_openImmersion e.hom
    (GenericPoint.reducedSupportι Z ≫ X.structureMap)
  rw [← Category.assoc,he] at heq
  change projectiveImageDimension f = SupportDimension.supportTranscendenceDimension Z X.structureMap at heq
  have hC := supportDimension_add_dimensionCodimension X (D.component i).val
  rw [(D.component i).property] at hC
  rw [← X.complexDimension_eq_transcendenceDimension] at hC
  have hc := D.codimension_ge i
  omega

#print axioms projectiveImageDimension_le_of_supported

end
end Mumford.Betti
