import MumfordUpstream.RationalCurvePencilCompactGraph
import OAI.AlgebraicGeometry.Divisors.LineBundles.Affine.DimensionBridge
import OAI.AlgebraicGeometry.Divisors.LineBundles.Finite.PointSupport

/-! The compact pencil has dimension one more than the variety
whose varying point it parametrizes. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.CycleClass.Geometric
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.Divisors.LineBundles
open OAI.PiExponent.ProjectiveLine
open Mumford.GeometricCorrespondences (nativeProduct nativeProduct_dim)
open MumfordUpstream.CyclicPeriodCompactCurve
open MumfordUpstream.GaussianAuxiliaryCurves (productTensorIso)
open scoped Polynomial MonoidalCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

private abbrev CS := Over ProjectiveSpace.complexBase
private abbrev L := compactPeriodParameterLine
private abbrev dim {X : CS} [IsIntegral X.left] :=
  TranscendenceDimension.schemeTranscendenceDimension X.hom

private local instance : IsIntegral L.left := parameterLineVariety.property
private local instance : Smooth L.hom := parameterLineVariety.presentation.smooth

theorem parameterLineVariety_dimension : parameterLineVariety.complexDimension = 1 := by
  rw [parameterLineVariety.complexDimension_eq_transcendenceDimension]
  change TranscendenceDimension.schemeTranscendenceDimension (structureMap ℂ) = 1
  rw [← OpenFunctionField.schemeTranscendenceDimension_openImmersion (chartMap ℂ false)
      (structureMap ℂ), chartMap_structureMap]
  change TranscendenceDimension.schemeTranscendenceDimension
    (Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[X]))) = 1
  rw [Affine.DimensionBridge.BundleCycles.schemeTranscendenceDimension_spec_algebra,
    Polynomial.trdeg_of_isDomain]
  simp

private theorem integral_productLine (T : CS) [IsIntegral T.left] [Smooth T.hom] :
    IsIntegral (T ⨯ L).left := by
  let e := productTensorIso T L
  let : IsIntegral (T ⊗ L).left := Albanese.Construction.Smooth.smooth_tensor_integral T L
  let : IsIso e.hom.left := ((Over.forget _).mapIso e).isIso_hom
  let : Nonempty (T ⨯ L).left := ⟨e.inv.left (genericPoint (T ⊗ L).left)⟩
  exact isIntegral_of_isOpenImmersion e.hom.left

private theorem smooth_productLine (T : CS) [Smooth T.hom] : Smooth (T ⨯ L).hom := by
  let e := productTensorIso T L
  let : IsIso e.hom.left := ((Over.forget _).mapIso e).isIso_hom
  let : Smooth (T ⊗ L).hom := inferInstanceAs (Smooth (pullback.fst T.hom L.hom ≫ T.hom))
  rw [← e.hom.w]
  infer_instance

/-- Finite étale parameters and the product with the line give the
codimension needed for the ambient principal divisor. -/
theorem rationalPencilSupport_dimension {A X : Variety}
    (D : IrreducibleCloseds (rationalPencilAmbient A X).left)
    (U : X.toOver.left.Opens) (hU : genericPoint X.carrier ∈ U)
    (T : CS) [IsIntegral T.left] (π : T ⟶ Over.mk (U.ι ≫ X.toOver.hom))
    [IsFinite π.left] [Etale π.left] (j : T ⨯ L ⟶ graphClosureOver D) [IsOpenImmersion j.left] :
    SupportDimension.supportTranscendenceDimension D (rationalPencilAmbientVariety A X).structureMap =
      X.complexDimension + 1 := by
  let V : CS := Over.mk (U.ι ≫ X.toOver.hom)
  let W := graphClosureOver D
  let : IsIntegral X.toOver.left := X.property
  let : Smooth X.toOver.hom := X.presentation.smooth
  let : Nonempty V.left := ⟨⟨genericPoint X.carrier,hU⟩⟩
  let : IsIntegral V.left := isIntegral_of_isOpenImmersion U.ι
  let : Smooth V.hom := inferInstanceAs (Smooth (U.ι ≫ X.toOver.hom))
  let : Smooth T.hom := by
    rw [← π.w]
    exact inferInstanceAs (Smooth (π.left ≫ V.hom))
  let : IsIntegral (T ⨯ L).left := integral_productLine T
  let : IsIntegral (V ⨯ L).left := integral_productLine V
  let : IsIntegral (X.toOver ⨯ L).left := integral_productLine X.toOver
  let : Smooth (V ⨯ L).hom := smooth_productLine V
  let : IsIntegral W.left := inferInstanceAs (IsIntegral (GenericPoint.reducedSupportScheme D))
  let p := prod.map π (𝟙 L)
  let : IsFinite p.left := MorphismProperty.of_isPullback (P := @IsFinite)
    (overProdMap_isPullback π).flip inferInstance
  let : Etale p.left := MorphismProperty.of_isPullback (P := @Etale)
    (overProdMap_isPullback π).flip inferInstance
  have hpDense : DenseRange p.left :=
    IsOpenMap.denseRange_of_isPreirreducibleSpace _ p.left.isOpenMap
  have hpη : p.left (genericPoint (T ⨯ L).left) = genericPoint (V ⨯ L).left := by
    have h := (genericPoint_spec (T ⨯ L).left).image p.left.continuous
    rw [Set.image_univ, hpDense.closure_range] at h
    exact h.eq (genericPoint_spec (V ⨯ L).left)
  let i := prod.map (rationalCurveOpenInclusion (X := X.toOver) U) (𝟙 L)
  let : IsOpenImmersion i.left := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (overProdMap_isPullback (rationalCurveOpenInclusion (X := X.toOver) U)).flip
    (inferInstanceAs (IsOpenImmersion U.ι))
  let m := productTensorIso X.toOver L
  let P := nativeProduct X parameterLineVariety
  let : IsIntegral P.toOver.left := P.property
  let : IsIntegral (X.toOver ⊗ L).left := P.property
  let : IsIso m.hom.left := ((Over.forget _).mapIso m).isIso_hom
  have hD : SupportDimension.supportTranscendenceDimension D (rationalPencilAmbientVariety A X).structureMap =
      dim (X := W) := rfl
  calc
    _ = dim (X := W) := hD
    _ = dim (X := T ⨯ L) := by
      change TranscendenceDimension.schemeTranscendenceDimension W.hom =
        TranscendenceDimension.schemeTranscendenceDimension (T ⨯ L).hom
      rw [← j.w]
      exact (OpenFunctionField.schemeTranscendenceDimension_openImmersion j.left W.hom).symm
    _ = dim (X := V ⨯ L) := by
      change TranscendenceDimension.schemeTranscendenceDimension (T ⨯ L).hom =
        TranscendenceDimension.schemeTranscendenceDimension (V ⨯ L).hom
      rw [← p.w]
      exact (Finite.PointSupport.BundleCycles.schemeDimension_eq_of_finite p.left hpη (V ⨯ L).hom).symm
    _ = dim (X := X.toOver ⨯ L) := by
      change TranscendenceDimension.schemeTranscendenceDimension (V ⨯ L).hom =
        TranscendenceDimension.schemeTranscendenceDimension (X.toOver ⨯ L).hom
      rw [← i.w]
      exact OpenFunctionField.schemeTranscendenceDimension_openImmersion i.left (X.toOver ⨯ L).hom
    _ = P.complexDimension := by
      rw [P.complexDimension_eq_transcendenceDimension]
      change TranscendenceDimension.schemeTranscendenceDimension (X.toOver ⨯ L).hom =
        TranscendenceDimension.schemeTranscendenceDimension P.toOver.hom
      exact (congrArg TranscendenceDimension.schemeTranscendenceDimension m.hom.w).symm.trans
        (OpenFunctionField.schemeTranscendenceDimension_openImmersion m.hom.left P.toOver.hom)
    _ = _ := (nativeProduct_dim X parameterLineVariety).trans (by rw [parameterLineVariety_dimension])

#print axioms rationalPencilSupport_dimension

end
end Mumford.Betti
