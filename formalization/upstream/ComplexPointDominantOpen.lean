import MumfordUpstream.DominantOpenImage
import MumfordUpstream.ProjectiveRationalConnectedness
import OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction

/-! The open image of a dominant morphism is surjective on complex
points. The argument uses the actual pullback along the complex point. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory Limits Set TopologicalSpace
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction.Construction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

theorem exists_complexPoint_of_mem_range
    {X Y : Over (Spec (.of ℂ))} (f : X ⟶ Y) [LocallyOfFiniteType f.left]
    (y : schemeComplexPoints Y) (hy : y.underlying ∈ range f.left) :
    ∃ z : schemeComplexPoints X, z ≫ f = y := by
  let Z := pullback y.left f.left
  let a : Z ⟶ Spec (.of ℂ) := pullback.fst y.left f.left
  let b : Z ⟶ X.left := pullback.snd y.left f.left
  have hAb : a ≫ y.left = b ≫ f.left := pullback.condition
  have hy' : y.left schemeComplexPoints.basePoint ∈ range f.left := hy
  have hPt : schemeComplexPoints.basePoint ∈ range a := by
    rw [Scheme.Pullback.range_fst]
    exact hy'
  obtain ⟨pt,_⟩ := hPt
  let : Nonempty Z := ⟨pt⟩
  let : LocallyOfFiniteType a := MorphismProperty.pullback_fst _ _ inferInstance
  let : JacobsonSpace Z := LocallyOfFiniteType.jacobsonSpace a
  have hClosed : Dense (closedPoints Z) := dense_iff_closure_eq.mpr closure_closedPoints
  obtain ⟨q,hq⟩ := hClosed.nonempty
  let j := pointOfClosedPoint a q hq
  have hJ : j ≫ a = 𝟙 _ := pointOfClosedPoint_comp a q hq
  have hF : (j ≫ b) ≫ f.left = y.left := by
    rw [Category.assoc,← hAb,← Category.assoc,hJ,Category.id_comp]
  have hBase : (j ≫ b) ≫ X.hom = 𝟙 _ := by
    rw [← f.w,← Category.assoc,hF]
    exact y.w
  exact ⟨Over.homMk (j ≫ b) hBase, Over.OverMorphism.ext hF⟩

theorem exists_open_of_dominant_surjectiveOnComplexPoints
    {X Y : Over (Spec (.of ℂ))} (f : X ⟶ Y) [IsDominant f.left]
    [LocallyOfFinitePresentation f.left] [QuasiCompact f.left]
    [CompactSpace Y.left] [QuasiSeparatedSpace Y.left] [IrreducibleSpace Y.left] :
    ∃ U : Y.left.Opens, U ≠ ⊥ ∧ ∀ y : schemeComplexPoints Y,
      y.underlying ∈ U → ∃ z : schemeComplexPoints X, z ≫ f = y := by
  obtain ⟨U,hU,hImage⟩ := exists_nonempty_open_subset_of_dominant_image f.left
  exact ⟨U,hU,fun y hy => exists_complexPoint_of_mem_range f y (hImage hy)⟩

#print axioms exists_open_of_dominant_surjectiveOnComplexPoints

end
end Mumford.Betti
