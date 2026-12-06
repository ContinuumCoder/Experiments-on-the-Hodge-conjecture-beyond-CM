import MumfordUpstream.RationalPencilDimension
import OAI.AlgebraicGeometry.Cycles.Functoriality.GenericEtale

/-! The finite étale parameter scheme has a single point above the
generic point and a positive, finite residue degree there. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory TopologicalSpace
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Cycles.Functoriality
open OAI.AlgebraicGeometry.Foundations.Scheme

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

private abbrev CS := Over ProjectiveSpace.complexBase

/-- The degree, uniqueness of the generic fibre, and dimension
comparison for the parameter of the rational-curve family. -/
theorem rationalPencilParameter_genericData (X : Variety) (U : X.toOver.left.Opens)
    (hU : genericPoint X.carrier ∈ U) (T : CS) [IsIntegral T.left]
    (π : T ⟶ Over.mk (U.ι ≫ X.toOver.hom)) [IsFinite π.left] [Etale π.left] :
    let f := π ≫ rationalCurveOpenInclusion (X := X.toOver) U
    f.left (genericPoint T.left) = genericPoint X.carrier ∧
    0 < f.left.residueDegree (genericPoint T.left) ∧
    (∀ t : T.left, f.left t = genericPoint X.carrier → t = genericPoint T.left) ∧
    TranscendenceDimension.schemeTranscendenceDimension T.hom = X.complexDimension := by
  let V : CS := Over.mk (U.ι ≫ X.toOver.hom)
  let f := π ≫ rationalCurveOpenInclusion (X := X.toOver) U
  let : IsIntegral X.toOver.left := X.property
  let : IsProper X.toOver.hom := X.presentation.isProper
  let : Nonempty V.left := ⟨⟨genericPoint X.carrier,hU⟩⟩
  let : IsIntegral V.left := isIntegral_of_isOpenImmersion U.ι
  let : IsIntegral (↑U : Scheme) := inferInstanceAs (IsIntegral V.left)
  let : LocallyOfFiniteType V.hom := inferInstanceAs (LocallyOfFiniteType (U.ι ≫ X.toOver.hom))
  have hD : DenseRange π.left :=
    IsOpenMap.denseRange_of_isPreirreducibleSpace _ π.left.isOpenMap
  have hη : π.left (genericPoint T.left) = genericPoint V.left := by
    have h := (genericPoint_spec T.left).image π.left.continuous
    rw [Set.image_univ, hD.closure_range] at h
    exact h.eq (genericPoint_spec V.left)
  have hηU : U.ι (genericPoint V.left) = genericPoint X.toOver.left :=
    genericPoint_eq_of_isOpenImmersion U.ι
  have hDim := Divisors.LineBundles.Finite.PointSupport.BundleCycles.schemeDimension_eq_of_finite π.left hη V.hom
  have hFibre := GenericFiber.Construction.genericFiber_eq_singleton π.left V.hom hη hDim
  let : Algebra V.left.functionField T.left.functionField :=
    (FunctionFields.Construction.genericFieldMap π.left hη).hom.toAlgebra
  let : Module.Finite V.left.functionField T.left.functionField :=
    FunctionFields.Construction.genericField_extension_finite π.left hη V.hom hDim
  have hPos : 0 < π.left.residueDegree (genericPoint T.left) := by
    rw [← ResidueDegree.Construction.genericFieldMap_finrank_eq_residueDegree π.left hη]
    exact Module.finrank_pos
  change (π.left ≫ U.ι) (genericPoint T.left) = genericPoint X.carrier ∧
    0 < (π.left ≫ U.ι).residueDegree (genericPoint T.left) ∧ _ ∧ _
  refine ⟨(congrArg U.ι hη).trans hηU, ?_, ?_, ?_⟩
  · rwa [ResidueDegree.Construction.residueDegree_post_immersion]
  · intro t ht
    change U.ι (π.left t) = genericPoint X.toOver.left at ht
    have h : t ∈ π.left ⁻¹' {genericPoint V.left} :=
      Set.mem_singleton_iff.mpr (U.ι.isOpenEmbedding.isEmbedding.injective (ht.trans hηU.symm))
    rw [hFibre] at h
    exact Set.mem_singleton_iff.mp h
  · rw [← π.w, ← hDim, X.complexDimension_eq_transcendenceDimension]
    exact OpenFunctionField.schemeTranscendenceDimension_openImmersion U.ι X.toOver.hom

#print axioms rationalPencilParameter_genericData

end
end Mumford.Betti
