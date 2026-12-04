import MumfordUpstream.GaussianParameterUnit

/-! The open charts used by the regular Gaussian parameter in the native schemes. -/

namespace MumfordUpstream.GaussianAuxiliaryCurves

open AlgebraicGeometry CategoryTheory Polynomial Set TopologicalSpace
open OAI.AlgebraicGeometry OAI.PiExponent
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open MumfordUpstream.CyclicPeriodCompactCurve

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

instance parameterUnitChartOver_isOpenImmersion : IsOpenImmersion parameterUnitChartOver.left := by
  let : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap ℂ[X] ParameterUnitRing))) :=
    IsOpenImmersion.of_isLocalization (X : ℂ[X])
  let : IsOpenImmersion (ProjectiveLine.chartMap ℂ false) := ProjectiveLine.chartMap_isOpenImmersion ℂ false
  change IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap ℂ[X] ParameterUnitRing)) ≫
    ProjectiveLine.chartMap ℂ false)
  infer_instance

/-- The algebraic open of an auxiliary curve obtained by inverting exactly
the finite marked parameter factors. -/
def auxiliaryUnmarkedChartOver (b : AuxiliaryCurve) : affineSchemeOver ℂ (AuxiliaryOpenRing b) ⟶ compactOver b :=
  affineAlgHomOverSpecEquiv ℂ _ _ (Algebra.algHom ℂ (AffineRing b) (AuxiliaryOpenRing b)) ≫
    compactFiniteChartOver b

instance auxiliaryUnmarkedChartOver_isOpenImmersion (b : AuxiliaryCurve) :
    IsOpenImmersion (auxiliaryUnmarkedChartOver b).left := by
  let : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap (AffineRing b) (AuxiliaryOpenRing b)))) :=
    IsOpenImmersion.of_isLocalization (auxiliaryOpenDenominator b)
  let : IsOpenImmersion (compactFiniteChart b) := compactFiniteChart_isOpenImmersion b
  change IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap (AffineRing b) (AuxiliaryOpenRing b))) ≫
    compactFiniteChart b)
  infer_instance

theorem nativeFiniteParameterPoint_injective : Function.Injective finiteParameterPoint := by
  let : IsOpenImmersion finiteParameterChartOver.left := ProjectiveLine.chartMap_isOpenImmersion ℂ false
  intro a b hab
  have h := (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion finiteParameterChartOver).injective hab
  have h' := (affineSchemePointEquiv ℂ[X]).injective h
  have hh := congrArg (fun x : affineComplexPoints ℂ[X] => x X) h'
  simpa only [Polynomial.aeval_X] using hh

theorem nativeFiniteParameterPoint_ne_infinity (a : ℂ) : finiteParameterPoint a ≠ reciprocalParameterPoint 0 := by
  intro h
  let p := affineSchemePointEquiv ℂ[X] (Polynomial.aeval a)
  let q := affineSchemePointEquiv ℂ[X] (Polynomial.aeval (0 : ℂ))
  have hc : schemeComplexPoints.underlying (reciprocalParameterPoint 0) ∈
      (ProjectiveLine.chartMap ℂ false).opensRange := by
    rw [← h]
    exact ⟨schemeComplexPoints.underlying p, rfl⟩
  change schemeComplexPoints.underlying q ∈
    (ProjectiveLine.chartMap ℂ true) ⁻¹ᵁ (ProjectiveLine.chartMap ℂ (!true)).opensRange at hc
  rw [ProjectiveLine.chartMap_preimage_other] at hc
  change (Polynomial.X : ℂ[X]) ∉ RingHom.ker (Polynomial.aeval (0 : ℂ)).toRingHom at hc
  rw [RingHom.mem_ker] at hc
  exact hc (Polynomial.aeval_X (0 : ℂ))

private theorem auxiliaryOpenDenominator_eval_ne_zero (b : AuxiliaryCurve) (χ : affineComplexPoints (AffineRing b)) :
    χ (auxiliaryOpenDenominator b) ≠ 0 ↔ finiteParameterPoint (χ (finiteParameterCoordinate b)) ∉ markedParameters b := by
  cases b <;> simp [auxiliaryOpenDenominator, markedParameters, mul_eq_zero, sub_eq_zero,
    nativeFiniteParameterPoint_injective.eq_iff, nativeFiniteParameterPoint_ne_infinity]

private theorem finitePointInclusion_character (b : AuxiliaryCurve) (χ : affineComplexPoints (AffineRing b)) :
    finitePointInclusion b (affinePointHomeomorph b χ) =
      schemeComplexPoints.map (compactFiniteChartOver b) (affineSchemePointEquiv _ χ) := by
  unfold finitePointInclusion finiteSchemePointHomeomorph
  simp
  rfl

theorem auxiliaryUnmarkedChartOver_character (b : AuxiliaryCurve) (χ : affineComplexPoints (AuxiliaryOpenRing b)) :
    schemeComplexPoints.map (auxiliaryUnmarkedChartOver b) (affineSchemePointEquiv _ χ) =
      finitePointInclusion b (affinePointHomeomorph b
        (χ.comp (Algebra.algHom ℂ (AffineRing b) (AuxiliaryOpenRing b)))) := by
  rw [finitePointInclusion_character]
  change affineSchemePointEquiv _ χ ≫ (_ ≫ compactFiniteChartOver b) =
    affineSchemePointEquiv _ _ ≫ compactFiniteChartOver b
  rw [← Category.assoc, ← affineSchemePointEquiv_comap]
  rfl

/-- The two affine localizations have exactly the unmarked ordinary complex
points required for the five-fold marked product. -/
theorem auxiliaryUnmarkedChartOver_pointRange (b : AuxiliaryCurve) :
    range (schemeComplexPoints.map (auxiliaryUnmarkedChartOver b)) = CompactUnmarkedSet b := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨χ, rfl⟩ := (affineSchemePointEquiv (AuxiliaryOpenRing b)).surjective y
    rw [auxiliaryUnmarkedChartOver_character]
    change schemeComplexPoints.map (compactProjectionOver b) _ ∉ markedParameters b
    rw [finitePointInclusion_projection]
    let e := affineComplexPoints.localizationPointHomeomorph (auxiliaryOpenDenominator b)
    exact (auxiliaryOpenDenominator_eval_ne_zero b (e χ).1).mp (e χ).property
  · intro hx
    let z := (compactUnmarkedHomeomorph b).symm (⟨x, hx⟩ : CompactUnmarkedSet b)
    have hz : finitePointInclusion b z.1 = x :=
      congrArg Subtype.val ((compactUnmarkedHomeomorph b).apply_symm_apply ⟨x, hx⟩)
    let θ := (affinePointHomeomorph b).symm z.1
    have ht : affinePointHomeomorph b θ = z.1 := (affinePointHomeomorph b).apply_symm_apply z.1
    have hpar : θ (finiteParameterCoordinate b) = z.1.1.1 :=
      congrArg (fun d : FinitePoint b => d.1.1) ht
    have hθ : θ (auxiliaryOpenDenominator b) ≠ 0 :=
      (auxiliaryOpenDenominator_eval_ne_zero b θ).mpr (by rw [hpar]; exact z.property)
    let e := affineComplexPoints.localizationPointHomeomorph (auxiliaryOpenDenominator b)
    let χ := e.symm ⟨θ, hθ⟩
    have hcomp : χ.comp (Algebra.algHom ℂ (AffineRing b) (AuxiliaryOpenRing b)) = θ :=
      congrArg Subtype.val (e.apply_symm_apply ⟨θ, hθ⟩)
    refine ⟨affineSchemePointEquiv _ χ, ?_⟩
    rw [auxiliaryUnmarkedChartOver_character, hcomp, ht, hz]

/-- Once its generic value agrees with the regular unit parameter, the
actual morphism sends every ordinary point of the pullback chart away from
the two omitted values in the native projective parameter line. -/
theorem generic_unitParameter_equality_avoids_boundary
    {T : Type} [CommRing T] [Algebra ℂ T] {X : Over Foundations.Scheme.ProjectiveSpace.complexBase} [IsIntegral X.left]
    (a : X ⟶ affineSchemeOver ℂ T) (φ : X ⟶ compactPeriodParameterLine) (u : Tˣ)
    (h : X.left.fromSpecStalk (genericPoint X.left) ≫ φ.left =
      X.left.fromSpecStalk (genericPoint X.left) ≫ (a ≫ unitParameterMorphism u).left)
    (x : schemeComplexPoints X) :
    schemeComplexPoints.map φ x ≠ finiteParameterPoint 0 ∧ schemeComplexPoints.map φ x ≠ reciprocalParameterPoint 0 := by
  have hφ := eq_unitParameterMorphism_of_generic a φ u h
  obtain ⟨y, hy⟩ := (affineSchemePointEquiv T).surjective (schemeComplexPoints.map a x)
  obtain ⟨hval, hNZ⟩ := unitParameterMorphism_point u y
  rw [hy] at hval
  change (x ≫ a) ≫ unitParameterMorphism u = finiteParameterPoint (y ↑u) at hval
  rw [Category.assoc, ← hφ] at hval
  change schemeComplexPoints.map φ x = _ at hval
  rw [hval]
  exact ⟨fun he => hNZ (nativeFiniteParameterPoint_injective he), nativeFiniteParameterPoint_ne_infinity _⟩

#print axioms generic_unitParameter_equality_avoids_boundary
#print axioms auxiliaryUnmarkedChartOver_pointRange

end

end MumfordUpstream.GaussianAuxiliaryCurves
