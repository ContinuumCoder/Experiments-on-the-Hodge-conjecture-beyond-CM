import MumfordUpstream.BettiPushforwardComposition
import OAI.AlgebraicGeometry.Cycles.Functoriality.DimensionPreserving
import OAI.AlgebraicGeometry.CycleClass.Thom.GeometricTrace
import OAI.AlgebraicGeometry.Foundations.Scheme.SupportDimensionDrop
import OAI.AlgebraicGeometry.Divisors.LineBundles.Integral.ClosedImage

/-! Any smooth compact surface generically finite over a surface support
can test its Betti pairing. No birational degree-one choice is needed. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory TopologicalSpace
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.CycleClass.Thom.GeometricTrace.Constructions.HigherThom
open OAI.AlgebraicGeometry.Cycles.Functoriality
open OAI.AlgebraicGeometry.Cycles.Functoriality.DimensionPreserving.Construction
open OAI.AlgebraicGeometry.Foundations.Scheme

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

/-- The pairing with a surface support vanishes whenever the class pulls
back to zero on a proper smooth surface dominating that support. The
actual generic residue degree is the factor in this comparison. -/
theorem pairing_surfaceSupport_eq_zero_of_pullback (R X : Variety)
    (hR : R.complexDimension = 2) (hX : X.complexDimension = 4)
    (D : DimensionCycleSupport R 0) (Z : DimensionCycleSupport X 2)
    (f : R.toOver ⟶ X.toOver) (hf : IsProper f.left)
    (hp : f.left D.genericPoint = Z.genericPoint)
    (a : X.rationalCohomology 4) (ha : pullback f 4 a = 0) :
    pairing X 4 4 (by omega) Z.rationalCycleClass a = 0 := by
  let deg := (f.left.residueDegree D.genericPoint : ℚ)
  have hdeg : 0 + X.complexDimension = 2 + R.complexDimension := by omega
  have he : UnitCap.imageSupport f D = Z.val := by
    let e : IrreducibleCloseds X.carrier ≃o X.carrier := irreducibleSetEquivPoints
    apply e.injective
    change e (e.symm (f.left D.genericPoint)) = Z.genericPoint
    exact (e.apply_symm_apply _).trans hp
  have hDim : SupportDimension.supportTranscendenceDimension (UnitCap.imageSupport f D) X.structureMap =
      SupportDimension.supportTranscendenceDimension D.val R.structureMap := by
    rw [he]
    have hDz := D.dimension_add_codimension
    have hZz := Z.dimension_add_codimension
    rw [← R.complexDimension_eq_transcendenceDimension] at hDz
    rw [← X.complexDimension_eq_transcendenceDimension] at hZz
    omega
  have hd := (ResidueDegree.Construction.residueDegree_pos_of_dimension_eq f hf D hDim).ne'
  have hz : (⟨UnitCap.imageSupport f D, UnitCap.imageCodimension_eq f 0 2 hdeg D hDim⟩ :
      DimensionCycleSupport X 2) = Z := Subtype.ext he
  have hPush := cycleClass_proper_pushforward f hf 0 2 hdeg (Finsupp.single D 1)
  rw [UnitCap.cyclePushforward_single, one_smul,
    UnitCap.cyclePushforwardGenerator_of_dimension_eq f 0 2 hdeg D hDim, hz] at hPush
  rw [← rationalCycleClassMap_eq_geometric, ← rationalCycleClassMap_eq_geometric] at hPush
  have hfDeg : UnitCap.cohomologyPushforward f hf 0 2 hdeg =
      pushforward f 0 4 4 (by omega) (by omega) :=
    Mumford.GeometricCorrespondences.evenPushforward_eq_native f hf 0 2 4 hdeg (by omega) (by omega)
  rw [hfDeg, X.rationalCycleClass_apply, R.rationalCycleClass_apply,
    Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), one_smul] at hPush
  have hPair : pairing X 4 4 (by omega) (deg • Z.rationalCycleClass) a = 0 := by
    rw [hPush, pairing_pushforward, ha]
    exact map_zero (pairingLinear R 0 4 (by omega) D.rationalCycleClass)
  change (pairingLinear X 4 4 (by omega) (deg • Z.rationalCycleClass)) a = 0 at hPair
  rw [map_smul, LinearMap.smul_apply] at hPair
  exact (smul_eq_zero.mp hPair).resolve_left (Nat.cast_ne_zero.mpr hd)

#print axioms pairing_surfaceSupport_eq_zero_of_pullback

/-- A point lying above the generic point of a surface support suffices
for the positive-degree pairing test, since the source itself is a surface. -/
theorem pairing_surfaceSupport_eq_zero_of_genericPoint_in_range (R X : Variety)
    (hR : R.complexDimension = 2) (hX : X.complexDimension = 4)
    (Z : DimensionCycleSupport X 2) (f : R.toOver ⟶ X.toOver) (hf : IsProper f.left)
    (hPt : Z.genericPoint ∈ Set.range f.left)
    (a : X.rationalCohomology 4) (ha : pullback f 4 a = 0) :
    pairing X 4 4 (by omega) Z.rationalCycleClass a = 0 := by
  let A := irreducibleSetEquivPoints.symm (genericPoint R.carrier)
  have hA : SupportDimension.supportTranscendenceDimension A R.structureMap =
      TranscendenceDimension.schemeTranscendenceDimension R.structureMap := by
    have hp : CycleClass.Geometric.StratumClosure.integralImageClosure (𝟙 R.carrier) = A := by
      apply irreducibleSetEquivPoints.injective
      rw [Divisors.LineBundles.Integral.ClosedImage.BundleCycles.integralClosedImage_genericPoint,
        irreducibleSetEquivPoints.apply_symm_apply]
      rfl
    have h := CycleClass.Geometric.StratumClosure.schemeTranscendenceDimension_eq_imageClosure
      (𝟙 R.carrier) R.structureMap
    rw [Category.id_comp, hp] at h
    exact h.symm
  let D : DimensionCycleSupport R 0 := ⟨A,by
    unfold dimensionCodimension
    rw [hA, Nat.sub_self]⟩
  have hD : D.genericPoint = genericPoint R.carrier := irreducibleSetEquivPoints.apply_symm_apply _
  obtain ⟨y,hy⟩ := hPt
  have hSp : D.genericPoint ⤳ y := by
    rw [hD,specializes_iff_mem_closure,genericPoint_spec]
    trivial
  have hSp' := hSp.map f.left.continuous
  rw [hy, specializes_iff_mem_closure] at hSp'
  have hLe : Z.val ≤ UnitCap.imageSupport f D := by
    change (Z.val : Set X.carrier) ⊆ closure {f.left D.genericPoint}
    rw [← Z.genericPoint_spec]
    exact closure_minimal (Set.singleton_subset_iff.mpr hSp') isClosed_closure
  let d := fun T => SupportDimension.supportTranscendenceDimension T X.structureMap
  have hu : d (UnitCap.imageSupport f D) ≤ 2 := by
    have h := SupportFields.Construction.imageSupport_dimension_le f hf D
    change d (UnitCap.imageSupport f D) ≤ SupportDimension.supportTranscendenceDimension A R.structureMap at h
    rwa [hA, ← R.complexDimension_eq_transcendenceDimension, hR] at h
  have hz : d Z.val = 2 := by
    have h := Z.dimension_add_codimension
    rw [← X.complexDimension_eq_transcendenceDimension, hX] at h
    change d Z.val + 2 = 4 at h
    omega
  have hm := SupportDimensionDrop.supportTranscendenceDimension_strictMono X.structureMap
  have hEq : UnitCap.imageSupport f D = Z.val := by
    by_contra hNe
    have hLt := hm (lt_of_le_of_ne hLe fun e => hNe e.symm)
    change d Z.val < d (UnitCap.imageSupport f D) at hLt
    omega
  have hp : f.left D.genericPoint = Z.genericPoint :=
    (irreducibleSetEquivPoints.apply_symm_apply _).symm.trans
      (congrArg irreducibleSetEquivPoints hEq)
  exact pairing_surfaceSupport_eq_zero_of_pullback R X hR hX D Z f hf hp a ha

#print axioms pairing_surfaceSupport_eq_zero_of_genericPoint_in_range

end
end Mumford.Betti
