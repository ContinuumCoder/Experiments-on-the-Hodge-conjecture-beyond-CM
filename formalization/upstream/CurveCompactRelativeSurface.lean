import MumfordUpstream.CurveEtaleRelativeDimension
import MumfordUpstream.CurveCompactSurfaceCycleExtension
import MumfordUpstream.CurveCorrespondence
import OAI.AlgebraicGeometry.Comparison.Betti.Projective.IntegrationDerivedClass

/-! The curve correspondence obtained by closing and pushing a native
surface family on the actual smooth relative product. -/

namespace MumfordUpstream.CurveSmoothRelativeProductModel

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open Mumford.Betti MumfordUpstream.CurvePrincipalFiberTrace
open MumfordUpstream.ProjectiveSchemeCycleComparison MumfordUpstream.CurveCompactSurfaceCycleExtension
open Mumford.GeometricCorrespondences (nativeProduct nativeProductFst nativeProductSnd nativeProductLimit nativeProduct_dim)
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.Cycles.Functoriality
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Divisors.LineBundles.Graded.GlobalSpecialization.BundleCycles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Open.GradedOverRestriction.BundleCycles

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

private abbrev CS := Over ProjectiveSpace.complexBase

/-- The pushed closure is a native curve correspondence, with its
original two projections to the compact factors. -/
def relativeSurfaceCorrespondence {E X R : Variety} (hE : E.complexDimension = 1)
    (hX : X.complexDimension = 5) (hR : R.complexDimension = 5)
    (F : R.toOver ⟶ (nativeProduct E X).toOver) (hF : IsProper F.left)
    (w : RationalDimensionCycle R 2) : CurveCorrespondence E X where
  curveDimension := hE
  targetDimension := hX
  product := nativeProduct E X
  first := nativeProductFst E X
  second := nativeProductSnd E X
  isProduct := nativeProductLimit E X
  productDimension := (nativeProduct_dim E X).trans (by rw [hE,hX])
  cycle := UnitCap.cyclePushforward F hF 2 3 (by rw [nativeProduct_dim,hE,hX,hR]) w

variable {S : CS} [IsSeparated S.hom] {E X : Variety}
  (a : E.toOver ⟶ S) (b : X.toOver ⟶ S) (U : S.left.Opens)

private abbrev V := b.left ⁻¹ᵁ U
private abbrev B := relativeProductOpen a b (V b U)

/-- Any genuine relative surface cycle on the common smooth open extends
to a compact correspondence preserving the exact open normalization. -/
theorem exists_compactRelativeSurface_preservingProjections [IsProper a.left] [IsProper b.left]
    [IsFinite (a.left ∣_ U)] [Etale (a.left ∣_ U)] [Smooth (b.left ∣_ U)]
    [GeometricallyIntegral (b.left ∣_ U)] [Nonempty (a.left ⁻¹ᵁ U)]
    (hE : E.complexDimension = 1) (hX : X.complexDimension = 5)
    (z : SchemeDimensionCyclePoint (B a b U).hom 3 →₀ ℚ) :
    ∃ (R : Variety) (F : R.toOver ⟶ (nativeProduct E X).toOver)
      (j : B a b U ⟶ R.toOver) (hF : IsProper F.left) (hJ : IsOpenImmersion j.left)
      (hR : R.complexDimension = 5) (hN : IsNoetherian (B a b U).left) (w : RationalDimensionCycle R 2)
      (Z : CurveCorrespondence E X),
      Z = relativeSurfaceCorrespondence hE hX hR F hF w ∧
      j ≫ F = relativeProductOpenInclusion a b (V b U) ≫ relativeInclusion a b ∧
      (F ≫ nativeProductFst E X) ≫ a = (F ≫ nativeProductSnd E X) ≫ b ∧
      IsPullback (relativeProductOpenSecond a b (V b U)).left j.left (V b U).ι
        (F ≫ nativeProductSnd E X).left ∧
      @openOverGradedRestriction _ _ hN j hJ 3
        (projectiveToSchemeSurfaceCycle R 3 (hR.symm.trans R.complexDimension_eq_transcendenceDimension) w) = z := by
  obtain ⟨hFin,hEt,hS,hI⟩ := relativeProductOpen_geometry a b U
  let : IsIntegral (B a b U).left := hI
  let : Smooth (B a b U).hom := hS
  obtain ⟨R,F,j,hF,hJ,hJproj,hSover,hPB⟩ := exists_smoothRelativeProductModel a b (V b U)
  let : IsOpenImmersion j.left := hJ
  let : IsFinite (relativeProductOpenSecond a b (V b U)).left := hFin
  let : Etale (relativeProductOpenSecond a b (V b U)).left := hEt
  have hR : R.complexDimension = 5 :=
    (compactEtaleOpen_dimension j (relativeProductOpenSecond a b (V b U))).trans hX
  let : IsNoetherian R.toOver.left := R.presentation.projective.isNoetherian
  let : LocallyOfFinitePresentation j.left := inferInstance
  let : IsLocallyNoetherian (B a b U).left := LocallyOfFiniteType.isLocallyNoetherian j.left
  let : CompactSpace (B a b U).left := by
    let : QuasiCompact j.left := by
      exact QuasiCompact.of_comp j.left R.toOver.hom
    exact QuasiCompact.compactSpace_of_compactSpace j.left
  let hN : IsNoetherian (B a b U).left := ⟨⟩
  let : IsNoetherian (B a b U).left := hN
  let : MetrizableSpace (schemeComplexPoints R.toOver) :=
    Comparison.Betti.Projective.IntegrationDerivedClass.projectivePointIntegrationMetrizable R
  let : MetrizableSpace (schemeComplexPoints (B a b U)) :=
    (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion j).isEmbedding.metrizableSpace
  obtain ⟨w,hw,_⟩ := exists_compactSurfaceCycle_restrict R j 3
    (hR.symm.trans R.complexDimension_eq_transcendenceDimension) z
  exact ⟨R,F,j,hF,hJ,hR,hN,w,_,rfl,hJproj,hSover,hPB,hw⟩

/-- The compact correspondence with its original normalization on the
relative product open. -/
theorem exists_compactRelativeSurface [IsProper a.left] [IsProper b.left]
    [IsFinite (a.left ∣_ U)] [Etale (a.left ∣_ U)] [Smooth (b.left ∣_ U)]
    [GeometricallyIntegral (b.left ∣_ U)] [Nonempty (a.left ⁻¹ᵁ U)]
    (hE : E.complexDimension = 1) (hX : X.complexDimension = 5)
    (z : SchemeDimensionCyclePoint (B a b U).hom 3 →₀ ℚ) :
    ∃ (R : Variety) (F : R.toOver ⟶ (nativeProduct E X).toOver)
      (j : B a b U ⟶ R.toOver) (hF : IsProper F.left) (hJ : IsOpenImmersion j.left)
      (hR : R.complexDimension = 5) (hN : IsNoetherian (B a b U).left) (w : RationalDimensionCycle R 2)
      (Z : CurveCorrespondence E X),
      Z = relativeSurfaceCorrespondence hE hX hR F hF w ∧
      (F ≫ nativeProductFst E X) ≫ a = (F ≫ nativeProductSnd E X) ≫ b ∧
      IsPullback (relativeProductOpenSecond a b (V b U)).left j.left (V b U).ι
        (F ≫ nativeProductSnd E X).left ∧
      @openOverGradedRestriction _ _ hN j hJ 3
        (projectiveToSchemeSurfaceCycle R 3 (hR.symm.trans R.complexDimension_eq_transcendenceDimension) w) = z := by
  obtain ⟨R,F,j,hF,hJ,hR,hN,w,Z,hZ,_,hB,hP,hW⟩ :=
    exists_compactRelativeSurface_preservingProjections a b U hE hX z
  exact ⟨R,F,j,hF,hJ,hR,hN,w,Z,hZ,hB,hP,hW⟩

#print axioms exists_compactRelativeSurface_preservingProjections
#print axioms exists_compactRelativeSurface

end
end MumfordUpstream.CurveSmoothRelativeProductModel
