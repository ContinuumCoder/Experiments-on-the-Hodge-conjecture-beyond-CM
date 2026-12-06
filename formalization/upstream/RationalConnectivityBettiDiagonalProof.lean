import MumfordUpstream.RationalPencilEndpointPushforward

/-! The Betti decomposition of the diagonal obtained by closing a
two-pointed family of rational curves and comparing its principal fibres. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.CycleClass.Geometric
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.Cycles.Functoriality
open OAI.AlgebraicGeometry.Divisors.LineBundles.RationalDivisorRestriction.BundleCycles
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.PiExponent.ProjectiveLine
open Mumford.GeometricCorrespondences (nativeProduct nativeProductSnd nativeProduct_dim)
open MumfordUpstream.CyclicPeriodCompactCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5800000

private abbrev L := compactPeriodParameterLine
private local instance : IsIntegral L.left := parameterLineVariety.property

private theorem chartEndpoint_underlying (v : Bool) :
    chartMap ℂ v (MumfordUpstream.PolynomialFibrePrincipalOpen.evalPoint (0 : ℂ)
      (IsLocalRing.closedPoint ℂ)) = (rationalPencilEndpoint v).left (IsLocalRing.closedPoint ℂ) := by
  rw [rationalPencilEndpoint_on_chart, Scheme.Hom.comp_apply]
  rfl

/-- The Hodge-theoretic applications use this Betti decomposition of
the diagonal, whose remaining cycle is supported over a proper closed
subset under the second projection. -/
theorem rationalConnectivityBettiDiagonal : RationalConnectivityBettiDiagonal := by
  intro X hX
  obtain ⟨x, A, U, T, π, F, D, j, hU, hT, hFin, hEt, hOpen, hBase, hLine, hEval,
    hZero, hInf, e, he, _⟩ := exists_rationalCurvePencilClosure X hX
  let N := rationalPencilAmbientVariety A X
  let D' : IrreducibleCloseds N.carrier := D
  let W := graphClosureOver D
  let f := π ≫ rationalCurveOpenInclusion (X := X.toOver) U
  let β := pencilGraphBase D
  let q := pencilGraphLine D
  let V := β.left ⁻¹ᵁ U
  let P := rationalPencilPairProjection A X
  let s := nativeProductSnd X X
  let i : W ⟶ N.toOver := Over.homMk (GenericPoint.reducedSupportι D) rfl
  let : IsIntegral T.left := hT
  let : IsIntegral W.left := inferInstanceAs (IsIntegral (GenericPoint.reducedSupportScheme D))
  let : IsFinite π.left := hFin
  let : Etale π.left := hEt
  let : IsOpenImmersion j.left := hOpen
  let : IsProper N.toOver.hom := N.presentation.isProper
  let : IsNoetherian N.toOver.left := N.presentation.projective.isNoetherian
  let : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion (GenericPoint.reducedSupportι D))
  let : IsLocallyNoetherian W.left := LocallyOfFiniteType.isLocallyNoetherian i.left
  let : NoetherianSpace W.left := i.left.isClosedEmbedding.isEmbedding.isInducing.noetherianSpace
  let : IsNoetherian W.left := {}
  let : NoetherianSpace X.toOver.left := X.presentation.projective.isNoetherian.noetherianSpace
  let : NoetherianSpace U := U.ι.isOpenEmbedding.isEmbedding.isInducing.noetherianSpace
  let : CompactSpace (Over.mk (U.ι ≫ X.toOver.hom)).left := inferInstanceAs (CompactSpace U)
  let : IsProper X.toOver.hom := X.presentation.isProper
  let : LocallyOfFiniteType (Over.mk (U.ι ≫ X.toOver.hom)).hom :=
    inferInstanceAs (LocallyOfFiniteType (U.ι ≫ X.toOver.hom))
  let : IsLocallyNoetherian (Over.mk (U.ι ≫ X.toOver.hom)).left :=
    LocallyOfFiniteType.isLocallyNoetherian (U.ι ≫ X.toOver.hom)
  let : CompactSpace T.left := QuasiCompact.compactSpace_of_compactSpace π.left
  let : IsLocallyNoetherian T.left := LocallyOfFiniteType.isLocallyNoetherian π.left
  let : IsNoetherian T.left := {}
  obtain ⟨hη, hPositive, hUnique, hDimT⟩ := rationalPencilParameter_genericData X U hU T π
  have hDimD := rationalPencilSupport_dimension D U hU T π j
  let p := dimensionCodimension N D + 1
  have hSum := supportDimension_add_dimensionCodimension N D
  change SupportDimension.supportTranscendenceDimension D N.structureMap +
    dimensionCodimension N D = _ at hSum
  rw [hDimD, ← N.complexDimension_eq_transcendenceDimension] at hSum
  have hDim : TranscendenceDimension.schemeTranscendenceDimension T.hom + p =
      N.complexDimension := by rw [hDimT]; dsimp only [p]; omega
  have hdeg : p + (nativeProduct X X).complexDimension = X.complexDimension + N.complexDimension := by
    rw [nativeProduct_dim]
    dsimp only [p]
    omega
  choose C hC using fun v : Bool => exists_rationalPencilEndpoint_support j v p hDim
  let : IsDominant q.left := pencilGraphLine_isDominant j hLine
  have hE : e.hom ≫ V.ι ≫ q.left = (prod.snd : T ⨯ L ⟶ L).left := by
    rw [← Category.assoc, he]
    exact congrArg Over.Hom.left hLine
  let : Surjective T.hom := ⟨Function.surjective_to_subsingleton _⟩
  let : Surjective (prod.snd : T ⨯ L ⟶ L).left :=
    MorphismProperty.of_isPullback (P := @Surjective)
      (Over.isPullback_of_binaryFan_isLimit
        (BinaryFan.mk (prod.fst : T ⨯ L ⟶ T) (prod.snd : T ⨯ L ⟶ L)) (prodIsProd T L))
      inferInstance
  let : IsDominant (V.ι ≫ q.left) := by
    let : IsDominant (e.hom ≫ (V.ι ≫ q.left)) := by rw [hE]; infer_instance
    exact IsDominant.of_comp e.hom (V.ι ≫ q.left)
  obtain ⟨r, hr, hRead₀, hRead₁⟩ := exists_projectiveLine_reciprocalFunction
  let g := projectiveLinePencilRationalFunction q.left r
  have hg : g ≠ 0 := projectiveLinePencilRationalFunction_ne_zero q.left hr
  let z := principalPencilCycle N p D g
  have hCoeff (v : Bool) : z (C v) = if v then -1 else 1 := by
    let w := j.left ((rationalPencilMarkedSection T v).left (genericPoint T.left))
    have hPoint : GenericPoint.reducedSupportι D w = (C v).genericPoint := (hC v).symm
    have hMul := rationalPencilEndpoint_principalMultiplicity q.left V e hE r hr hRead₀ hRead₁ v
    change rationalPrincipalPointDivisor W.left g
      (((rationalPencilMarkedSection T v).left ≫ e.hom ≫ V.ι) (genericPoint T.left)) = _ at hMul
    rw [he] at hMul
    change rationalPrincipalPointDivisor W.left g w = _ at hMul
    rw [principalPencilCycle_apply, CycleClass.Thom.IntersectionGeometry.principalDivisorCoefficient_at_image
      N.presentation D g (C v).val w hPoint]
    exact hMul
  have hProjection : i ≫ P ≫ s = β := by
    change i ≫ CategoryTheory.CartesianMonoidalCategory.lift _ _ ≫ s = _
    rw [CategoryTheory.CartesianMonoidalCategory.lift_snd]
    rfl
  have hOnly (C' : DimensionCycleSupport N p)
      (hDom : s.left (P.left C'.genericPoint) = genericPoint X.carrier)
      (hC' : z C' ≠ 0) : ∃ v, C' = C v := by
    have hRange : C'.genericPoint ∈ Set.range i.left := by
      by_contra hNo
      have hNot : CycleClass.Thom.IntersectionGeometry.supportPoint C'.val ∉
          (D' : Set N.carrier) := by
        rw [← GenericPoint.range_reducedSupportι D']
        exact hNo
      apply hC'
      rw [principalPencilCycle_apply]
      change CycleClass.Thom.IntersectionGeometry.principalDivisorCoefficient
        N.presentation D' g C'.val = 0
      simp only [CycleClass.Thom.IntersectionGeometry.principalDivisorCoefficient, dite_eq_right hNot]
    obtain ⟨w, hw⟩ := hRange
    have hMul : rationalPrincipalPointDivisor W.left g w ≠ 0 := by
      rw [principalPencilCycle_apply, CycleClass.Thom.IntersectionGeometry.principalDivisorCoefficient_at_image
        N.presentation D g C'.val w hw] at hC'
      exact hC'
    obtain ⟨v, hv⟩ :=
      projectiveLinePencilRationalFunction_support_endpoints q.left r hr hRead₀ hRead₁ w hMul
    have hAt : β.left w = genericPoint X.carrier := by
      have hh := congrArg (fun k : W ⟶ X.toOver => k.left w) hProjection
      change s.left (P.left (i.left w)) = β.left w at hh
      rw [← hh, hw, hDom]
    have hEq := rationalPencilEndpoint_unique_above_generic π j hU hUnique hBase hLine e he v w hAt
      (hv.trans (chartEndpoint_underlying v))
    refine ⟨v, DimensionCycleSupport.genericPoint_injective ?_⟩
    rw [← hw, hEq, hC v]
    rfl
  let pos := z.mapRange (fun n : ℚ => max n 0) (max_self 0)
  let neg := z.mapRange (fun n : ℚ => max (-n) 0) (by norm_num)
  have hDiff : pos - neg = z := by
    ext E
    change max (z E) 0 - max (-(z E)) 0 = z E
    by_cases h : 0 ≤ z E
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · have h' : z E ≤ 0 := le_of_lt (lt_of_not_ge h)
      rw [max_eq_right h', max_eq_left (neg_nonneg.mpr h'), zero_sub, neg_neg]
  have hSingle (v : Bool) (C' : DimensionCycleSupport N p)
      (hDom : s.left (P.left C'.genericPoint) = genericPoint X.carrier) :
      (if v then neg else pos) C' = (Finsupp.single (C v) 1 : RationalDimensionCycle N p) C' := by
    classical
    by_cases hSame : C' = C v
    · subst C'
      rw [Finsupp.single_eq_same]
      cases v
      · change max (z (C false)) 0 = 1
        rw [hCoeff]
        norm_num
      · change max (-(z (C true))) 0 = 1
        rw [hCoeff]
        norm_num
    · rw [Finsupp.single_eq_of_ne hSame]
      by_cases hZ : z C' = 0
      · cases v
        · change max (z C') 0 = 0
          rw [hZ, max_self]
        · change max (-(z C')) 0 = 0
          rw [hZ, neg_zero, max_self]
      · obtain ⟨b, rfl⟩ := hOnly C' hDom hZ
        cases v <;> cases b
        · exact False.elim (hSame rfl)
        · change max (z (C true)) 0 = 0
          rw [hCoeff]
          norm_num
        · change max (-(z (C false))) 0 = 0
          rw [hCoeff]
          norm_num
        · exact False.elim (hSame rfl)
  let degree : ℚ := f.left.residueDegree (genericPoint T.left)
  have hDegree : degree ≠ 0 := by
    change (f.left.residueDegree (genericPoint T.left) : ℚ) ≠ 0
    exact_mod_cast (ne_of_gt hPositive)
  have hPush (v : Bool) (E : DimensionCycleSupport (nativeProduct X X) X.complexDimension)
      (hDom : s.left E.genericPoint = genericPoint X.carrier) :
      UnitCap.cyclePushforward P (projectiveMap_isProper P) p X.complexDimension hdeg
        (if v then neg else pos) E =
        degree * projectiveRightGraphCycle X (rationalPencilEndpointGraph X x v) E := by
    rw [cyclePushforward_apply_eq_of_generic_agreement P s p X.complexDimension hdeg _ _ E hDom
      (hSingle v)]
    rw [rationalPencilEndpoint_cyclePushforward j f x hη hBase
      (by rwa [hEval]) (by rwa [hEval]) p hdeg v (C v) (hC v), Finsupp.smul_apply, smul_eq_mul]
  obtain ⟨S, B, hSupport, hClass⟩ := exists_supported_diagonal_of_generic_pencil x P p hdeg D
    rfl g hg pos neg (fun E => (DFunLike.congr_fun hDiff E).trans (principalPencilCycle_apply N p D g E))
    degree hDegree (hPush false) (hPush true)
  exact ⟨x, S, B, hSupport, hClass⟩

#print axioms rationalConnectivityBettiDiagonal

end
end Mumford.Betti
