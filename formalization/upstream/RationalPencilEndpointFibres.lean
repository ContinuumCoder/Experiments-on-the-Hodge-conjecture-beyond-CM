import MumfordUpstream.RationalCurvePencilCompactGraph
import MumfordUpstream.ProjectiveLinePencilDivisor
import MumfordUpstream.IntegralPrincipalFibreMultiplicity

/-! The two endpoint sections of the pencil are the actual affine
principal fibres on the target open where the family is a product. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.PiExponent.ProjectiveLine
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.Divisors.LineBundles
open RationalDivisorRestriction.BundleCycles RegularDivisor.BundleCycles
open Principal.DivisorOpenRestriction.BundleCycles
open Principal.DivisorInverse.BundleCycles.PrincipalDivisorInverse
open MumfordUpstream.CyclicPeriodCompactCurve
open MumfordUpstream.PolynomialFibrePrincipalOpen (equation evalPoint)
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

private abbrev L := compactPeriodParameterLine
private abbrev CS := Over ProjectiveSpace.complexBase
private local instance : IsIntegral L.left := parameterLineVariety.property

def rationalPencilEndpoint (v : Bool) : schemeComplexPoints L :=
  if v then reciprocalParameterPoint 0 else finiteParameterPoint 0

theorem rationalPencilEndpoint_on_chart (v : Bool) :
    (rationalPencilEndpoint v).left = evalPoint (0 : ℂ) ≫ chartMap ℂ v := by
  have hEval : (Polynomial.aeval (0 : ℂ)).toRingHom = Polynomial.evalRingHom 0 := by
    apply Polynomial.ringHom_ext
    · intro t
      simp
    · simp
  cases v
  · change (affineComplexPointsOverEquiv ℂ[X] (Polynomial.aeval (0 : ℂ))).left ≫
      chartMap ℂ false = _
    rw [affineComplexPointsOverEquiv_left, hEval]
  · change (affineComplexPointsOverEquiv ℂ[X] (Polynomial.aeval (0 : ℂ))).left ≫
      chartMap ℂ true = _
    rw [affineComplexPointsOverEquiv_left, hEval]

/-- On a region where the pencil is the product with the projective
line, the two marked sections give Cartesian squares for the ordinary
affine zero fibre, in their respective charts. -/
theorem exists_rationalPencilEndpoint_affineFibre {Y : Scheme} {T : CS} (f : Y ⟶ L.left)
    (V : Y.Opens) (e : (T ⨯ L).left ≅ V)
    (he : e.hom ≫ V.ι ≫ f = (prod.snd : T ⨯ L ⟶ L).left)
    (v : Bool) :
    ∃ i : T.left ⟶ projectiveLinePencilChart (V.ι ≫ f) v,
      IsPullback i T.hom (projectiveLinePencilChartProjection (V.ι ≫ f) v) (evalPoint (0 : ℂ)) ∧
      i ≫ projectiveLinePencilChartInclusion (V.ι ≫ f) v =
        (prod.lift (𝟙 T) (rationalCurveBaseMap T ≫ rationalPencilEndpoint v)).left ≫ e.hom := by
  let u := rationalPencilEndpoint v
  let s := (prod.lift (𝟙 T) (rationalCurveBaseMap T ≫ u)).left
  let q := V.ι ≫ f
  let j := chartMap ℂ v
  let p : (T ⨯ L).left ⟶ L.left := (prod.snd : T ⨯ L ⟶ L).left
  have hIso : IsPullback e.hom p q (𝟙 L.left) :=
    IsPullback.of_horiz_isIso ⟨he.trans (Category.comp_id p).symm⟩
  have hWhole : IsPullback (s ≫ e.hom) T.hom q u.left := by
    have h := (rationalPencilSection_isPullback (T := T) u).paste_horiz hIso
    rw [Category.comp_id] at h
    exact h
  have hEval : u.left = evalPoint (0 : ℂ) ≫ j := rationalPencilEndpoint_on_chart v
  have hEq : (s ≫ e.hom) ≫ q = (T.hom ≫ evalPoint (0 : ℂ)) ≫ j := by
    rw [Category.assoc T.hom (evalPoint (0 : ℂ)) j, ← hEval]
    exact hWhole.w
  let i : T.left ⟶ projectiveLinePencilChart q v :=
    pullback.lift (s ≫ e.hom) (T.hom ≫ evalPoint (0 : ℂ)) hEq
  have h₀ : i ≫ projectiveLinePencilChartInclusion q v = s ≫ e.hom :=
    pullback.lift_fst _ _ _
  have h₁ : i ≫ projectiveLinePencilChartProjection q v = T.hom ≫ evalPoint (0 : ℂ) :=
    pullback.lift_snd _ _ _
  have hOuter : IsPullback (i ≫ pullback.fst q j) T.hom q (evalPoint (0 : ℂ) ≫ j) := by
    rw [h₀, ← hEval]
    exact hWhole
  exact ⟨i, hOuter.of_right h₁ (IsPullback.of_hasPullback q j), h₀⟩

/-- The two generic sections in the product open have multiplicities
`+1` and `-1` in the principal divisor on the whole pencil. -/
theorem rationalPencilEndpoint_principalMultiplicity {Y : Scheme} {T : CS}
    [IsIntegral Y] [IsNoetherian Y] [IsIntegral T.left]
    (f : Y ⟶ L.left) [IsDominant f] (V : Y.Opens) (e : (T ⨯ L).left ≅ V)
    (he : e.hom ≫ V.ι ≫ f = (prod.snd : T ⨯ L ⟶ L).left)
    [IsDominant (V.ι ≫ f)] (r : L.left.functionField) (hr : r ≠ 0)
    (h₀ : openFunctionFieldMap (chartMap ℂ false) r =
      globalFunctionFieldElement (Spec (.of ℂ[X])) (equation 0))
    (h₁ : openFunctionFieldMap (chartMap ℂ true) r⁻¹ =
      globalFunctionFieldElement (Spec (.of ℂ[X])) (equation 0))
    (v : Bool) :
    rationalPrincipalPointDivisor Y (projectiveLinePencilRationalFunction f r)
      (((prod.lift (𝟙 T) (rationalCurveBaseMap T ≫ rationalPencilEndpoint v)).left ≫
        e.hom ≫ V.ι) (genericPoint T.left)) = if v then -1 else 1 := by
  let q := V.ι ≫ f
  let s := (prod.lift (𝟙 T) (rationalCurveBaseMap T ≫ rationalPencilEndpoint v)).left
  let w := (s ≫ e.hom) (genericPoint T.left)
  let : Nonempty V := ⟨w⟩
  let : IsIntegral V := isIntegral_of_isOpenImmersion V.ι
  let : IsNoetherian (↑V : Scheme) := Open.ImmersionNoetherian.BundleCycles.openImmersion_isNoetherian V.ι
  let g := projectiveLinePencilRationalFunction f r
  let gV := projectiveLinePencilRationalFunction q r
  obtain ⟨i, hFib, hi⟩ := exists_rationalPencilEndpoint_affineFibre f V e he v
  let a := projectiveLinePencilChartParameter q v
  obtain ⟨ha, hRead⟩ := projectiveLinePencil_regularCompatibility q r hr h₀ h₁ v
  have hPoint : projectiveLinePencilChartInclusion q v (i (genericPoint T.left)) = w :=
    congrArg (fun m : T.left ⟶ V => m (genericPoint T.left)) hi
  have hLoc : rationalPrincipalPointDivisor (projectiveLinePencilChart q v)
      (globalFunctionFieldElement _ a) (i (genericPoint T.left)) = 1 :=
    integralPrincipalFibre_genericMultiplicity hFib ha
  have hRestrict := DFunLike.congr_fun (rationalPrincipalPointDivisor_openRestriction
    (projectiveLinePencilChartInclusion q v) (if v then gV⁻¹ else gV)) (i (genericPoint T.left))
  change rationalPrincipalPointDivisor V (if v then gV⁻¹ else gV)
      (projectiveLinePencilChartInclusion q v (i (genericPoint T.left))) =
    rationalPrincipalPointDivisor (projectiveLinePencilChart q v)
      (openFunctionFieldMap (projectiveLinePencilChartInclusion q v) (if v then gV⁻¹ else gV))
      (i (genericPoint T.left)) at hRestrict
  rw [hPoint, hRead, hLoc] at hRestrict
  have hField : openFunctionFieldMap V.ι g = gV :=
    projectiveLinePencilRationalFunction_openRestriction f V.ι r
  have hFieldV : openFunctionFieldMap V.ι (if v then g⁻¹ else g) = if v then gV⁻¹ else gV := by
    cases v
    · exact hField
    · change (openFunctionFieldMap V.ι).hom g⁻¹ = gV⁻¹
      rw [map_inv₀]
      exact congrArg Inv.inv hField
  have hGlobal := DFunLike.congr_fun
    (rationalPrincipalPointDivisor_openRestriction V.ι (if v then g⁻¹ else g)) w
  change rationalPrincipalPointDivisor Y (if v then g⁻¹ else g) (V.ι w) =
    rationalPrincipalPointDivisor V (openFunctionFieldMap V.ι (if v then g⁻¹ else g)) w at hGlobal
  rw [hFieldV, hRestrict] at hGlobal
  change rationalPrincipalPointDivisor Y g (V.ι w) = _
  cases v
  · exact hGlobal
  · change rationalPrincipalPointDivisor Y g⁻¹ (V.ι w) = 1 at hGlobal
    rw [rationalPrincipalPointDivisor_inv, Finsupp.neg_apply] at hGlobal
    change rationalPrincipalPointDivisor Y g (V.ι w) = (-1 : ℚ)
    exact neg_eq_iff_eq_neg.mp hGlobal

#print axioms rationalPencilEndpoint_on_chart
#print axioms exists_rationalPencilEndpoint_affineFibre
#print axioms rationalPencilEndpoint_principalMultiplicity

end
end Mumford.Betti
