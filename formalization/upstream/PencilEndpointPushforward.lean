import MumfordUpstream.RationalCurvePencilDiagonal
import OAI.AlgebraicGeometry.CycleClass.Geometric.StratumClosure
import OAI.AlgebraicGeometry.Cycles.Functoriality.Resolution

/-! The cycle on a right graph has coefficient one. The pushforward
of an endpoint component over its generic point multiplies that cycle
by the literal residue degree. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory CategoryTheory.CartesianMonoidalCategory TopologicalSpace
open Mumford.GeometricCorrespondences (nativeProduct nativeProductSnd nativeProduct_dim)
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.CycleClass.Geometric
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.Cycles.Functoriality

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

def projectiveRightGraphMap (X : Variety) (a : X.toOver ⟶ X.toOver) :
    X.toOver ⟶ (nativeProduct X X).toOver :=
  lift a (𝟙 X.toOver)

theorem projectiveRightGraphMap_isClosedImmersion (X : Variety) (a : X.toOver ⟶ X.toOver) :
    IsClosedImmersion (projectiveRightGraphMap X a).left := by
  let q := nativeProductSnd X X
  let j := projectiveRightGraphMap X a
  have h : j.left ≫ q.left = 𝟙 X.carrier :=
    congrArg Over.Hom.left (lift_snd a (𝟙 X.toOver))
  let : IsClosedImmersion (j.left ≫ q.left) := by
    rw [h]
    exact MorphismProperty.id_mem (W := @IsClosedImmersion) _
  let : IsProper q.left := projectiveMap_isProper q
  exact IsClosedImmersion.of_comp j.left q.left

/-- The graph cycle is the singleton of the actual graph support
with residue degree one. -/
theorem exists_projectiveRightGraphCycle_single (X : Variety) (a : X.toOver ⟶ X.toOver) :
    ∃ C : DimensionCycleSupport (nativeProduct X X) X.complexDimension,
      C.genericPoint = (projectiveRightGraphMap X a).left (genericPoint X.carrier) ∧
      projectiveRightGraphCycle X a = Finsupp.single C 1 := by
  let N := nativeProduct X X
  let j := projectiveRightGraphMap X a
  let P := Support.Construction.fullCycleSupport X
  let : IsIntegral X.toOver.left := X.property
  let : IsClosedImmersion j.left := projectiveRightGraphMap_isClosedImmersion X a
  let I := UnitCap.imageSupport j P
  have hImage : I = StratumClosure.integralImageClosure j.left := by
    apply SetLike.coe_injective
    change (UnitCap.imageSupport j P : Set N.carrier) =
      ((StratumClosure.integralImageClosure j.left : IrreducibleCloseds N.carrier) : Set N.carrier)
    rw [UnitCap.imageSupport_eq_image j (projectiveMap_isProper j), StratumClosure.integralImageClosure_coe,
      show (P.val : Set X.carrier) = Set.univ from rfl, Set.image_univ]
    exact j.left.isClosedEmbedding.isClosed_range.closure_eq.symm
  have hDim : Foundations.Scheme.SupportDimension.supportTranscendenceDimension I N.structureMap =
      Foundations.Scheme.SupportDimension.supportTranscendenceDimension P.val X.structureMap := by
    rw [hImage, ← StratumClosure.schemeTranscendenceDimension_eq_imageClosure]
    change Foundations.Scheme.TranscendenceDimension.schemeTranscendenceDimension
      (j.left ≫ N.toOver.hom) = _
    rw [j.w]
    have h := supportDimension_add_dimensionCodimension X P.val
    rw [P.property, Nat.add_zero] at h
    exact h.symm
  let hDeg : 0 + N.complexDimension = X.complexDimension + X.complexDimension := by
    rw [nativeProduct_dim, Nat.zero_add]
  let C : DimensionCycleSupport N X.complexDimension :=
    ⟨I, UnitCap.imageCodimension_eq j 0 X.complexDimension hDeg P hDim⟩
  have hPoint : C.genericPoint = j.left (genericPoint X.carrier) := by
    let e : IrreducibleCloseds N.carrier ≃o N.carrier := irreducibleSetEquivPoints
    change e (e.symm (j.left P.genericPoint)) = _
    exact (e.apply_symm_apply _).trans (congrArg j.left (Resolution.Construction.fullCycleSupport_genericPoint X))
  have hResidue : j.left.residueDegree P.genericPoint = 1 := by
    have h := ResidueDegree.Construction.residueDegree_post_immersion (𝟙 X.carrier) j.left P.genericPoint
    exact Eq.trans (by simpa only [Category.id_comp] using h)
      (Scheme.Hom.residueDegree_id P.genericPoint)
  refine ⟨C, hPoint, ?_⟩
  change UnitCap.cyclePushforward j (projectiveMap_isProper j) 0 X.complexDimension hDeg
    (Finsupp.single P 1) = _
  rw [UnitCap.cyclePushforward_single, one_smul,
    UnitCap.cyclePushforwardGenerator_of_dimension_eq j _ _ hDeg P hDim, hResidue, Nat.cast_one]

/-- A component mapping to the generic point of a right graph pushes
to the graph cycle with its actual field degree. -/
theorem cyclePushforward_single_eq_rightGraph_of_genericPoint {T X : Variety}
    (f : T.toOver ⟶ (nativeProduct X X).toOver) (a : X.toOver ⟶ X.toOver) (p : ℕ)
    (hdeg : p + (nativeProduct X X).complexDimension = X.complexDimension + T.complexDimension)
    (D : DimensionCycleSupport T p)
    (hPoint : f.left D.genericPoint =
      (projectiveRightGraphMap X a).left (genericPoint X.carrier)) :
    UnitCap.cyclePushforward f (projectiveMap_isProper f) p X.complexDimension hdeg
      (Finsupp.single D 1) = (f.left.residueDegree D.genericPoint : ℚ) •
        projectiveRightGraphCycle X a := by
  let N := nativeProduct X X
  let : IsIntegral N.carrier := N.property
  let : IsIntegral T.carrier := T.property
  obtain ⟨C, hC, hGraph⟩ := exists_projectiveRightGraphCycle_single X a
  have hImage : UnitCap.imageSupport f D = C.val := by
    let e : IrreducibleCloseds N.carrier ≃o N.carrier := irreducibleSetEquivPoints
    apply e.injective
    change e (e.symm (f.left D.genericPoint)) = C.genericPoint
    exact (e.apply_symm_apply _).trans (hPoint.trans hC.symm)
  have hDim : Foundations.Scheme.SupportDimension.supportTranscendenceDimension
      (UnitCap.imageSupport f D) N.structureMap =
      Foundations.Scheme.SupportDimension.supportTranscendenceDimension D.val T.structureMap := by
    rw [hImage]
    have hCdim := C.dimension_add_codimension
    have hDdim := D.dimension_add_codimension
    change Foundations.Scheme.SupportDimension.supportTranscendenceDimension C.val N.structureMap +
      X.complexDimension = Foundations.Scheme.TranscendenceDimension.schemeTranscendenceDimension
        N.structureMap at hCdim
    change Foundations.Scheme.SupportDimension.supportTranscendenceDimension D.val T.structureMap +
      p = Foundations.Scheme.TranscendenceDimension.schemeTranscendenceDimension
        T.structureMap at hDdim
    rw [← N.complexDimension_eq_transcendenceDimension] at hCdim
    rw [← T.complexDimension_eq_transcendenceDimension] at hDdim
    change p + N.complexDimension = X.complexDimension + T.complexDimension at hdeg
    omega
  have hSupport : (⟨UnitCap.imageSupport f D,
      UnitCap.imageCodimension_eq f p X.complexDimension hdeg D hDim⟩ :
        DimensionCycleSupport N X.complexDimension) = C := Subtype.ext hImage
  rw [UnitCap.cyclePushforward_single, one_smul,
    UnitCap.cyclePushforwardGenerator_of_dimension_eq f p X.complexDimension hdeg D hDim,
    hSupport, hGraph, Finsupp.smul_single, smul_eq_mul, mul_one]

#print axioms cyclePushforward_single_eq_rightGraph_of_genericPoint

end
end Mumford.Betti
