import MumfordUpstream.RationalConnectedGenericCurve
import MumfordUpstream.ProperOpenGraphRestriction
import MumfordUpstream.FiniteEtaleRationalCurveFamily
import MumfordUpstream.NativeProjectiveProduct

/-! Compactify the two-pointed rational-curve family inside a product of
smooth projective varieties. Over the open where its parameter scheme is
finite étale the graph closure is exactly the original family. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.CycleClass.Geometric
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme
open MumfordUpstream.CyclicPeriodCompactCurve
open MumfordUpstream.GaussianAuxiliaryCurves (productPresentation productTensorIso)
open scoped MonoidalCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

private abbrev CS := Over ProjectiveSpace.complexBase
private abbrev L := compactPeriodParameterLine

private local instance (X : Variety) : IsIntegral X.toOver.left := X.property

abbrev rationalPencilAmbient (A X : Variety) : CS :=
  ((A.toOver ⨯ X.toOver) ⨯ L) ⨯ X.toOver

private def pencilGraphInclusion {A X : Variety}
    (D : IrreducibleCloseds (rationalPencilAmbient A X).left) :
    graphClosureOver D ⟶ rationalPencilAmbient A X :=
  Over.homMk (GenericPoint.reducedSupportι D) rfl

/-- The base point of the curve, which is its free endpoint. -/
def pencilGraphBase {A X : Variety} (D : IrreducibleCloseds (rationalPencilAmbient A X).left) :
    graphClosureOver D ⟶ X.toOver :=
  pencilGraphInclusion D ≫ prod.fst ≫ prod.fst ≫ prod.snd

/-- Projection from the graph closure to the projective line of the pencil. -/
def pencilGraphLine {A X : Variety} (D : IrreducibleCloseds (rationalPencilAmbient A X).left) :
    graphClosureOver D ⟶ L :=
  pencilGraphInclusion D ≫ prod.fst ≫ prod.snd

private theorem proper_overProdFst (S T : CS) [IsProper T.hom] :
    IsProper (prod.fst : S ⨯ T ⟶ S).left :=
  MorphismProperty.of_isPullback (P := @IsProper)
    (Over.isPullback_of_binaryFan_isLimit
      (BinaryFan.mk (prod.fst : S ⨯ T ⟶ S) (prod.snd : S ⨯ T ⟶ T)) (prodIsProd S T)).flip
    inferInstance

private theorem smooth_integral_overProd (S T : CS) [IsIntegral S.left] [IsIntegral T.left]
    [Smooth S.hom] [Smooth T.hom] :
    IsIntegral (S ⨯ T).left ∧ Smooth (S ⨯ T).hom := by
  let e := productTensorIso S T
  have hI : IsIntegral (S ⊗ T).left := Albanese.Construction.Smooth.smooth_tensor_integral S T
  let : IsIntegral (S ⊗ T).left := hI
  let : IsIso e.hom.left := ((Over.forget _).mapIso e).isIso_hom
  let : Nonempty (S ⨯ T).left := ⟨e.inv.left (genericPoint (S ⊗ T).left)⟩
  refine ⟨isIntegral_of_isOpenImmersion e.hom.left, ?_⟩
  have hSmooth : Smooth (S ⊗ T).hom := by
    change Smooth (pullback.fst S.hom T.hom ≫ S.hom)
    infer_instance
  let : Smooth (S ⊗ T).hom := hSmooth
  rw [← e.hom.w]
  infer_instance

private def categoricalProjectiveProduct (A B : Variety) : Variety := by
  let : IsIntegral A.toOver.left := A.property
  let : IsIntegral B.toOver.left := B.property
  let : Smooth A.toOver.hom := A.presentation.smooth
  let : Smooth B.toOver.hom := B.presentation.smooth
  let P := A.toOver ⨯ B.toOver
  have h := smooth_integral_overProd A.toOver B.toOver
  exact ⟨{ carrier := P.left
           structureMap := P.hom
           projective := productPresentation A.toOver B.toOver A.presentation.projective B.presentation.projective
           smooth := h.2 }, h.1⟩

/-- The graph ambient with its smooth projective presentation and its
original scheme and projections. -/
def rationalPencilAmbientVariety (A X : Variety) : Variety :=
  categoricalProjectiveProduct
    (categoricalProjectiveProduct
      (categoricalProjectiveProduct A X) parameterLineVariety) X

/-- The evaluation and the free endpoint give the proper pushforward
target for the two principal fibres. -/
def rationalPencilPairProjection (A X : Variety) :
    (rationalPencilAmbientVariety A X).toOver ⟶ (Mumford.GeometricCorrespondences.nativeProduct X X).toOver :=
  CategoryTheory.CartesianMonoidalCategory.lift (prod.snd : rationalPencilAmbient A X ⟶ X.toOver)
    (prod.fst ≫ prod.fst ≫ prod.snd : rationalPencilAmbient A X ⟶ X.toOver)

/-- The pencil line remains dominant after compactifying the family. -/
theorem pencilGraphLine_isDominant {A X : Variety} {D : IrreducibleCloseds (rationalPencilAmbient A X).left}
    {T : CS} [Nonempty T.left] (j : T ⨯ L ⟶ graphClosureOver D)
    (h : j ≫ pencilGraphLine D = prod.snd) : IsDominant (pencilGraphLine D).left := by
  let : Surjective T.hom := ⟨Function.surjective_to_subsingleton _⟩
  let : Surjective (prod.snd : T ⨯ L ⟶ L).left :=
    MorphismProperty.of_isPullback (P := @Surjective)
      (Over.isPullback_of_binaryFan_isLimit
        (BinaryFan.mk (prod.fst : T ⨯ L ⟶ T) (prod.snd : T ⨯ L ⟶ L)) (prodIsProd T L))
      inferInstance
  have h' : j.left ≫ (pencilGraphLine D).left = (prod.snd : T ⨯ L ⟶ L).left :=
    congrArg Over.Hom.left h
  let : IsDominant (j.left ≫ (pencilGraphLine D).left) := by rw [h']; infer_instance
  exact IsDominant.of_comp j.left (pencilGraphLine D).left

/-- The marked section of a product with a complex scheme is literally
the pullback of its second projection along the marked complex point. -/
theorem rationalPencilSection_isPullback {T C : CS} (u : schemeComplexPoints C) :
    IsPullback (prod.lift (𝟙 T) (rationalCurveBaseMap T ≫ u)).left T.hom
      (prod.snd : T ⨯ C ⟶ C).left u.left := by
  let s := prod.lift (𝟙 T) (rationalCurveBaseMap T ≫ u)
  have h₀ : s.left ≫ (prod.fst : T ⨯ C ⟶ T).left = 𝟙 T.left :=
    congrArg Over.Hom.left (prod.lift_fst (𝟙 T) (rationalCurveBaseMap T ≫ u))
  have h₁ : s.left ≫ (prod.snd : T ⨯ C ⟶ C).left = T.hom ≫ u.left :=
    congrArg Over.Hom.left (prod.lift_snd (𝟙 T) (rationalCurveBaseMap T ≫ u))
  have hOuter : IsPullback (s.left ≫ (prod.fst : T ⨯ C ⟶ T).left) T.hom T.hom (u.left ≫ C.hom) := by
    rw [h₀, u.w]
    change IsPullback (𝟙 T.left) T.hom T.hom (𝟙 ProjectiveSpace.complexBase)
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  exact hOuter.of_right h₁
    (Over.isPullback_of_binaryFan_isLimit
      (BinaryFan.mk (prod.fst : T ⨯ C ⟶ T) (prod.snd : T ⨯ C ⟶ C)) (prodIsProd T C))

/-- The compact pencil restricts over the target open to the product of
the finite étale parameter scheme and the projective line. The marked
endpoint evaluations remain the free point and the fixed complex point. -/
theorem exists_rationalCurvePencilClosure (X : Variety) (hX : RationallyConnected X) :
    ∃ (x : schemeComplexPoints X.toOver) (A : Variety) (U : X.toOver.left.Opens)
      (T : CS) (π : T ⟶ Over.mk (U.ι ≫ X.toOver.hom)) (F : T ⨯ L ⟶ X.toOver)
      (D : IrreducibleCloseds (rationalPencilAmbient A X).left) (j : T ⨯ L ⟶ graphClosureOver D),
      genericPoint X.toOver.left ∈ U ∧ IsIntegral T.left ∧ IsFinite π.left ∧ Etale π.left ∧
      IsOpenImmersion j.left ∧
      j ≫ pencilGraphBase D = (prod.fst : T ⨯ L ⟶ T) ≫ π ≫
        rationalCurveOpenInclusion (X := X.toOver) U ∧
      j ≫ pencilGraphLine D = prod.snd ∧ j ≫ graphClosureEvaluation D = F ∧
      prod.lift (𝟙 T) (rationalCurveBaseMap T ≫ finiteParameterPoint 0) ≫ F =
        π ≫ rationalCurveOpenInclusion (X := X.toOver) U ∧
      prod.lift (𝟙 T) (rationalCurveBaseMap T ≫ reciprocalParameterPoint 0) ≫ F =
        rationalCurveBaseMap T ≫ x ∧
      ∃ e : (T ⨯ L).left ≅ ((pencilGraphBase D).left ⁻¹ᵁ U),
        e.hom ≫ ((pencilGraphBase D).left ⁻¹ᵁ U).ι = j.left ∧
        e.hom ≫ ((pencilGraphBase D).left ∣_ U) = ((prod.fst : T ⨯ L ⟶ T) ≫ π).left := by
  obtain ⟨x, U, T, π, A, k, F, hU, hT, hFin, hEt, hk, hp, hZero, hInf⟩ :=
    exists_finiteEtale_rationalCurveFamily X hX
  let : IsIntegral T.left := hT
  let : IsFinite π.left := hFin
  let : Etale π.left := hEt
  let : Smooth X.toOver.hom := X.presentation.smooth
  let : IsProper X.toOver.hom := X.presentation.isProper
  let : IsProper L.hom := parameterLineVariety.presentation.isProper
  let : Smooth L.hom := parameterLineVariety.presentation.smooth
  let : IsIntegral L.left := parameterLineVariety.property
  let : Smooth (Over.mk (U.ι ≫ X.toOver.hom)).hom :=
    inferInstanceAs (Smooth (U.ι ≫ X.toOver.hom))
  let : Smooth T.hom := by rw [← π.w]; infer_instance
  let C := T ⨯ L
  obtain ⟨hC, hCSmooth⟩ := smooth_integral_overProd T L
  let : IsIntegral C.left := hC
  let : Smooth C.hom := hCSmooth
  let r : C ⟶ Over.mk (U.ι ≫ X.toOver.hom) := prod.fst ≫ π
  let : IsProper (prod.fst : C ⟶ T).left := proper_overProdFst T L
  let : IsProper r.left := inferInstanceAs (IsProper ((prod.fst : C ⟶ T).left ≫ π.left))
  let : NoetherianSpace X.toOver.left := X.presentation.projective.isNoetherian.noetherianSpace
  let : NoetherianSpace U := U.ι.isOpenEmbedding.isEmbedding.isInducing.noetherianSpace
  let : CompactSpace (Over.mk (U.ι ≫ X.toOver.hom)).left := inferInstanceAs (CompactSpace U)
  let : CompactSpace C.left := QuasiCompact.compactSpace_of_compactSpace r.left
  let : IsLocallyNoetherian C.left := LocallyOfFiniteType.isLocallyNoetherian C.hom
  let : IsNoetherian C.left := {}
  let i := prod.map k (𝟙 L)
  let : IsImmersion i.left := overProdMap_isImmersion k hk
  obtain ⟨D, j, hOpen, hGraph⟩ := exists_integral_familyGraphClosure i F inferInstance
  let Z := graphClosureOver D
  have hGraph' : j ≫ pencilGraphInclusion D = prod.lift i F := hGraph
  have hBase : j ≫ pencilGraphBase D = r ≫ rationalCurveOpenInclusion (X := X.toOver) U := by
    unfold pencilGraphBase
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, hGraph', prod.lift_fst,
      prod.map_fst, Category.assoc, hp, ← Category.assoc]
  have hLine : j ≫ pencilGraphLine D = prod.snd := by
    unfold pencilGraphLine
    rw [← Category.assoc, ← Category.assoc, hGraph', prod.lift_fst, prod.map_snd, Category.comp_id]
  have hEval : j ≫ graphClosureEvaluation D = F := by
    change j ≫ pencilGraphInclusion D ≫ prod.snd = F
    rw [← Category.assoc, hGraph', prod.lift_snd]
  let : IsOpenImmersion j.left := hOpen
  let : IsIntegral Z.left := inferInstanceAs (IsIntegral (GenericPoint.reducedSupportScheme D))
  let : IsSeparated (pencilGraphBase D).left := by
    have hZ : IsProper Z.hom := by
      let : IsProper (rationalPencilAmbient A X).hom :=
        (rationalPencilAmbientVariety A X).presentation.isProper
      change IsProper (GenericPoint.reducedSupportι D ≫ (rationalPencilAmbient A X).hom)
      infer_instance
    let : IsSeparated ((pencilGraphBase D).left ≫ X.toOver.hom) := (pencilGraphBase D).w.symm ▸ hZ.toIsSeparated
    exact IsSeparated.of_comp (pencilGraphBase D).left X.toOver.hom
  have hComp : j.left ≫ (pencilGraphBase D).left = r.left ≫ U.ι := congrArg Over.Hom.left hBase
  obtain ⟨e, he, he'⟩ := exists_proper_openGraph_restrictionIso j.left
    (pencilGraphBase D).left U r.left hComp
  exact ⟨x, A, U, T, π, F, D, j, hU, hT, hFin, hEt, hOpen,
    hBase, hLine, hEval, hZero, hInf, e, he, he'⟩

#print axioms exists_rationalCurvePencilClosure
#print axioms pencilGraphLine_isDominant
#print axioms rationalPencilSection_isPullback

end
end Mumford.Betti
