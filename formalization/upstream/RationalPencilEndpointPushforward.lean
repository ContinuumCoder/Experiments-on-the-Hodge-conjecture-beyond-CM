import MumfordUpstream.RationalPencilEndpointSupport
import MumfordUpstream.PencilEndpointPushforward

/-! Pushforward of the two endpoint components has the same positive
coefficient, namely the generic degree of the finite étale parameter. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.Cycles.Functoriality
open OAI.AlgebraicGeometry.Foundations.Scheme
open Mumford.GeometricCorrespondences (nativeProduct nativeProductFst nativeProductSnd)
open MumfordUpstream.CyclicPeriodCompactCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

private abbrev CS := Over ProjectiveSpace.complexBase
private abbrev L := compactPeriodParameterLine

def rationalPencilEndpointGraph (X : Variety) (x : schemeComplexPoints X.toOver) (v : Bool) :
    X.toOver ⟶ X.toOver :=
  if v then constantPoint X x else 𝟙 X.toOver

/-- The two sections map to the diagonal and the graph of the constant
point, using the actual varying parameter as second projection. -/
theorem rationalPencilEndpoint_pairMap {A X : Variety}
    {D : IrreducibleCloseds (rationalPencilAmbient A X).left}
    {T : CS} (j : T ⨯ L ⟶ graphClosureOver D) (f : T ⟶ X.toOver)
    (x : schemeComplexPoints X.toOver)
    (hBase : j ≫ pencilGraphBase D = prod.fst ≫ f)
    (hZero : rationalPencilMarkedSection T false ≫ j ≫ graphClosureEvaluation D = f)
    (hInf : rationalPencilMarkedSection T true ≫ j ≫ graphClosureEvaluation D = rationalCurveBaseMap T ≫ x)
    (v : Bool) :
    rationalPencilEndpointEmbedding j v ≫ rationalPencilPairProjection A X =
      f ≫ projectiveRightGraphMap X (rationalPencilEndpointGraph X x v) := by
  let s := rationalPencilMarkedSection T v
  let a := rationalPencilEndpointEmbedding j v
  let p := rationalPencilPairProjection A X
  let g := rationalPencilEndpointGraph X x v
  have hl : a ≫ p ≫ nativeProductFst X X = s ≫ j ≫ graphClosureEvaluation D := by
    change a ≫ CategoryTheory.CartesianMonoidalCategory.lift _ _ ≫ nativeProductFst X X = _
    rw [CategoryTheory.CartesianMonoidalCategory.lift_fst]
    exact Category.assoc _ _ _
  have hr : a ≫ p ≫ nativeProductSnd X X = f := by
    change a ≫ CategoryTheory.CartesianMonoidalCategory.lift _ _ ≫ nativeProductSnd X X = _
    rw [CategoryTheory.CartesianMonoidalCategory.lift_snd]
    change (s ≫ j ≫ _) ≫ _ = f
    rw [Category.assoc, Category.assoc]
    change s ≫ j ≫ pencilGraphBase D = f
    rw [hBase, ← Category.assoc, prod.lift_fst, Category.id_comp]
  apply CategoryTheory.CartesianMonoidalCategory.hom_ext
  · change (a ≫ p) ≫ nativeProductFst X X = (f ≫ projectiveRightGraphMap X g) ≫ nativeProductFst X X
    rw [Category.assoc, hl, Category.assoc, projectiveRightGraphMap,
      CategoryTheory.CartesianMonoidalCategory.lift_fst]
    cases v
    · change rationalPencilMarkedSection T false ≫ j ≫ graphClosureEvaluation D =
        f ≫ 𝟙 X.toOver
      rw [Category.comp_id, hZero]
    · change rationalPencilMarkedSection T true ≫ j ≫ graphClosureEvaluation D =
        f ≫ rationalCurveBaseMap X.toOver ≫ x
      rw [hInf, ← Category.assoc]
      exact congrArg (fun z => z ≫ x)
        (Over.OverMorphism.ext f.w : f ≫ rationalCurveBaseMap X.toOver = rationalCurveBaseMap T).symm
  · change (a ≫ p) ≫ nativeProductSnd X X = (f ≫ projectiveRightGraphMap X g) ≫ nativeProductSnd X X
    rw [Category.assoc, hr, Category.assoc, projectiveRightGraphMap,
      CategoryTheory.CartesianMonoidalCategory.lift_snd, Category.comp_id]

/-- Once the endpoint support is identified, proper pushforward uses
the free endpoint's residue degree for both marked sections. -/
theorem rationalPencilEndpoint_cyclePushforward {A X : Variety}
    {D : IrreducibleCloseds (rationalPencilAmbient A X).left}
    {T : CS} [IsIntegral T.left] (j : T ⨯ L ⟶ graphClosureOver D) [IsOpenImmersion j.left]
    (f : T ⟶ X.toOver) (x : schemeComplexPoints X.toOver)
    (hη : f.left (genericPoint T.left) = genericPoint X.carrier)
    (hBase : j ≫ pencilGraphBase D = prod.fst ≫ f)
    (hZero : rationalPencilMarkedSection T false ≫ j ≫ graphClosureEvaluation D = f)
    (hInf : rationalPencilMarkedSection T true ≫ j ≫ graphClosureEvaluation D = rationalCurveBaseMap T ≫ x)
    (p : ℕ) (hdeg : p + (nativeProduct X X).complexDimension =
      X.complexDimension + (rationalPencilAmbientVariety A X).complexDimension)
    (v : Bool) (C : DimensionCycleSupport (rationalPencilAmbientVariety A X) p)
    (hC : C.genericPoint = (rationalPencilEndpointEmbedding j v).left (genericPoint T.left)) :
    UnitCap.cyclePushforward (rationalPencilPairProjection A X)
      (projectiveMap_isProper (rationalPencilPairProjection A X)) p X.complexDimension hdeg
      (Finsupp.single C 1) = (f.left.residueDegree (genericPoint T.left) : ℚ) •
        projectiveRightGraphCycle X (rationalPencilEndpointGraph X x v) := by
  let a := rationalPencilEndpointEmbedding j v
  let q := rationalPencilPairProjection A X
  let g := rationalPencilEndpointGraph X x v
  let i := projectiveRightGraphMap X g
  let w := genericPoint T.left
  let : IsImmersion a.left := rationalPencilEndpointEmbedding_isImmersion j v
  let : IsClosedImmersion i.left := projectiveRightGraphMap_isClosedImmersion X g
  have hMap : a.left ≫ q.left = f.left ≫ i.left :=
    congrArg Over.Hom.left (rationalPencilEndpoint_pairMap j f x hBase hZero hInf v)
  have hPoint : q.left C.genericPoint = i.left (genericPoint X.carrier) := by
    rw [hC]
    change (a.left ≫ q.left) w = _
    rw [hMap, Scheme.Hom.comp_apply, hη]
  have hDegree : q.left.residueDegree C.genericPoint = f.left.residueDegree w := by
    rw [hC, ← ResidueDegree.Construction.residueDegree_pre_immersion,
      hMap, ResidueDegree.Construction.residueDegree_post_immersion]
  rw [cyclePushforward_single_eq_rightGraph_of_genericPoint q g p hdeg C hPoint, hDegree]

#print axioms rationalPencilEndpoint_cyclePushforward

end
end Mumford.Betti
