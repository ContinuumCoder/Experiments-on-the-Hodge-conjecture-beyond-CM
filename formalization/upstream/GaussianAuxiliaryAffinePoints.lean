import MumfordUpstream.GaussianAuxiliaryAffine
import OAI.AlgebraicGeometry.ComplexPoints.Analytic.Affine

/-! Ordinary complex coordinates on the native finite auxiliary curve charts. -/

namespace MumfordUpstream.GaussianAuxiliaryCurves

open AlgebraicGeometry CategoryTheory Polynomial Set TopologicalSpace
open OAI.AlgebraicGeometry OAI.PiExponent
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open MumfordUpstream.CyclicPeriodCompactCurve

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

abbrev FinitePoint (b : AuxiliaryCurve) :=
  {z : ℂ × ℂ // z.2 ^ coverDegree b = (radicand b).eval z.1}

abbrev finiteParameterCoordinate (b : AuxiliaryCurve) : AffineRing b := AdjoinRoot.of (affinePolynomial b) X

abbrev finiteRootCoordinate (b : AuxiliaryCurve) : AffineRing b := AdjoinRoot.root (affinePolynomial b)

private theorem root_relation (b : AuxiliaryCurve) :
    finiteRootCoordinate b ^ coverDegree b = AdjoinRoot.of (affinePolynomial b) (radicand b) := by
  have h : AdjoinRoot.mk (affinePolynomial b) (X ^ coverDegree b - C (radicand b)) = 0 := AdjoinRoot.mk_self
  rw [map_sub, map_pow, AdjoinRoot.mk_C] at h
  exact sub_eq_zero.mp h

private theorem aeval_eq_eval (t : ℂ) (q : ℂ[X]) : Polynomial.aeval t q = q.eval t := by
  rw [Polynomial.aeval_def]
  exact Polynomial.eval₂_id

private def restrictCharacter (b : AuxiliaryCurve) (χ : affineComplexPoints (AffineRing b)) :
    affineComplexPoints ℂ[X] := χ.comp (AdjoinRoot.ofAlgHom ℂ (affinePolynomial b))

private theorem restrictCharacter_eval (b : AuxiliaryCurve) (χ : affineComplexPoints (AffineRing b)) :
    restrictCharacter b χ = Polynomial.aeval (χ (finiteParameterCoordinate b)) := by
  apply Polynomial.algHom_ext
  rw [Polynomial.aeval_X]
  rfl

private def pointFromCharacter (b : AuxiliaryCurve) (χ : affineComplexPoints (AffineRing b)) : FinitePoint b :=
  ⟨(χ (finiteParameterCoordinate b), χ (finiteRootCoordinate b)), by
    change χ (finiteRootCoordinate b) ^ coverDegree b = (radicand b).eval (χ (finiteParameterCoordinate b))
    rw [← map_pow, root_relation]
    change restrictCharacter b χ (radicand b) = _
    rw [restrictCharacter_eval, aeval_eq_eval]⟩

private theorem finitePoint_root (b : AuxiliaryCurve) (z : FinitePoint b) :
    (affinePolynomial b).eval₂ (Polynomial.aeval z.1.1).toRingHom z.1.2 = 0 := by
  rw [affinePolynomial, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
  exact sub_eq_zero.mpr (z.property.trans (aeval_eq_eval _ _).symm)

private def characterFromPoint (b : AuxiliaryCurve) (z : FinitePoint b) : affineComplexPoints (AffineRing b) :=
  AdjoinRoot.liftAlgHom (affinePolynomial b) (Polynomial.aeval z.1.1) z.1.2 (finitePoint_root b z)

private theorem point_character (b : AuxiliaryCurve) (z : FinitePoint b) :
    pointFromCharacter b (characterFromPoint b z) = z := by
  apply Subtype.ext
  apply Prod.ext
  · change characterFromPoint b z (finiteParameterCoordinate b) = z.1.1
    rw [characterFromPoint, AdjoinRoot.liftAlgHom_of, Polynomial.aeval_X]
  · exact AdjoinRoot.liftAlgHom_root _ _ _ _

private theorem character_point (b : AuxiliaryCurve) (χ : affineComplexPoints (AffineRing b)) :
    characterFromPoint b (pointFromCharacter b χ) = χ := by
  apply AdjoinRoot.algHom_ext'
  · apply AlgHom.ext
    intro c
    change characterFromPoint b (pointFromCharacter b χ) (AdjoinRoot.of (affinePolynomial b) c) =
      restrictCharacter b χ c
    rw [characterFromPoint, AdjoinRoot.liftAlgHom_of, restrictCharacter_eval]
    rfl
  · exact AdjoinRoot.liftAlgHom_root _ _ _ _

private theorem continuous_characterFromPoint (b : AuxiliaryCurve) : Continuous (characterFromPoint b) := by
  apply (affineComplexPoints.continuous_iff (characterFromPoint b)).mpr
  intro a
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective (g := affinePolynomial b) a
  have hc : Continuous (fun z : FinitePoint b => q.eval₂ (Polynomial.aeval z.1.1).toRingHom z.1.2) := by
    induction q using Polynomial.induction_on' with
    | add q₀ q₁ h₀ h₁ =>
      apply (h₀.add h₁).congr
      intro z
      exact (eval₂_add _ _).symm
    | monomial n f =>
      have hf : Continuous (fun z : FinitePoint b => f.eval z.1.1) := f.continuous.comp continuous_subtype_val.fst
      apply (hf.mul (continuous_subtype_val.snd.pow n)).congr
      intro z
      rw [eval₂_monomial]
      change f.eval z.1.1 * z.1.2 ^ n = Polynomial.aeval z.1.1 f * z.1.2 ^ n
      rw [aeval_eq_eval]
  apply hc.congr
  intro z
  exact (AdjoinRoot.liftAlgHom_mk (affinePolynomial b) (Polynomial.aeval z.1.1) z.1.2
    (finitePoint_root b z) q).symm

/-- Native affine characters are precisely the actual parameter and root pairs. -/
def affinePointHomeomorph (b : AuxiliaryCurve) : affineComplexPoints (AffineRing b) ≃ₜ FinitePoint b where
  toFun := pointFromCharacter b
  invFun := characterFromPoint b
  left_inv := character_point b
  right_inv := point_character b
  continuous_toFun := ((affineComplexPoints.continuous_eval (finiteParameterCoordinate b)).prodMk
    (affineComplexPoints.continuous_eval (finiteRootCoordinate b))).subtype_mk _
  continuous_invFun := continuous_characterFromPoint b

def finiteSchemePointHomeomorph (b : AuxiliaryCurve) :
    schemeComplexPoints (affineSchemeOver ℂ (AffineRing b)) ≃ₜ FinitePoint b :=
  (affineSchemePointHomeomorph (AffineRing b)).symm.trans (affinePointHomeomorph b)

/-- The open immersion of the finite chart is over the original complex base. -/
def compactFiniteChartOver (b : AuxiliaryCurve) : affineSchemeOver ℂ (AffineRing b) ⟶ compactOver b :=
  Over.homMk (compactFiniteChart b) (by
    change compactFiniteChart b ≫ compactStructureMap b = Spec.map (CommRingCat.ofHom (algebraMap ℂ (AffineRing b)))
    rw [compactStructureMap, ← Category.assoc, compactFiniteChart_over_parameter,
      Category.assoc, ProjectiveLine.chartMap_structureMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    apply congrArg (fun f : ℂ →+* AffineRing b => Spec.map (CommRingCat.ofHom f))
    apply RingHom.ext
    intro c
    exact (IsScalarTower.algebraMap_apply ℂ ℂ[X] (AffineRing b) c).symm)

def finitePointInclusion (b : AuxiliaryCurve) (z : FinitePoint b) : schemeComplexPoints (compactOver b) :=
  schemeComplexPoints.map (compactFiniteChartOver b) ((finiteSchemePointHomeomorph b).symm z)

theorem finitePointInclusion_projection (b : AuxiliaryCurve) (z : FinitePoint b) :
    schemeComplexPoints.map (compactProjectionOver b) (finitePointInclusion b z) = finiteParameterPoint z.1.1 := by
  let e := affineAlgHomOverSpecEquiv ℂ ℂ[X] (AffineRing b) (AdjoinRoot.ofAlgHom ℂ (affinePolynomial b))
  have he : compactFiniteChartOver b ≫ compactProjectionOver b = e ≫ finiteParameterChartOver := by
    apply Over.OverMorphism.ext
    exact compactFiniteChart_over_parameter b
  let F := affineSchemePointEquiv (AffineRing b)
  let χ := characterFromPoint b z
  have hχ : affineComplexPoints.comap (AdjoinRoot.ofAlgHom ℂ (affinePolynomial b)) χ =
      Polynomial.aeval z.1.1 := by
    have h := restrictCharacter_eval b χ
    change affineComplexPoints.comap (AdjoinRoot.ofAlgHom ℂ (affinePolynomial b)) χ = _ at h
    rw [h]
    congr 1
    rw [show χ (finiteParameterCoordinate b) = z.1.1 by
      simpa only [χ, pointFromCharacter] using congrArg (fun w : FinitePoint b => w.1.1) (point_character b z)]
  change (F χ ≫ compactFiniteChartOver b) ≫ compactProjectionOver b =
    affineSchemePointEquiv ℂ[X] (Polynomial.aeval z.1.1) ≫ finiteParameterChartOver
  rw [Category.assoc, he, ← Category.assoc, ← affineSchemePointEquiv_comap, hχ]

theorem finitePointInclusion_isOpenEmbedding (b : AuxiliaryCurve) :
    Topology.IsOpenEmbedding (finitePointInclusion b) := by
  let : IsOpenImmersion (compactFiniteChartOver b).left := compactFiniteChart_isOpenImmersion b
  exact (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion (compactFiniteChartOver b)).comp
    (finiteSchemePointHomeomorph b).symm.isOpenEmbedding

private def parameterChartOver (i : Bool) : affineSchemeOver ℂ ℂ[X] ⟶ compactPeriodParameterLine :=
  Over.homMk (ProjectiveLine.chartMap ℂ i) (ProjectiveLine.chartMap_structureMap ℂ i)

/-- Every native projective parameter except infinity is in the finite chart. -/
theorem parameter_exists_finite_of_ne_infinity (y : schemeComplexPoints compactPeriodParameterLine)
    (hy : y ≠ reciprocalParameterPoint 0) : ∃ c : ℂ, finiteParameterPoint c = y := by
  have h : schemeComplexPoints.underlying y ∈ (⨆ i : Bool, (ProjectiveLine.chartMap ℂ i).opensRange) := by
    rw [ProjectiveLine.chartMap_cover]
    trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp h
  let : IsOpenImmersion (parameterChartOver i).left := ProjectiveLine.chartMap_isOpenImmersion ℂ i
  have hy' : y ∈ range (schemeComplexPoints.map (parameterChartOver i)) := by
    rw [schemeComplexPoints.range_map_of_isOpenImmersion]
    exact hi
  obtain ⟨z, rfl⟩ := hy'
  let u := (affineSchemePointEquiv ℂ[X]).symm z
  let t := u X
  have h₁ : Polynomial.aeval t = u := by
    apply Polynomial.algHom_ext
    rw [Polynomial.aeval_X]
  have h₂ : affineSchemePointEquiv ℂ[X] (Polynomial.aeval t) = z := by
    rw [h₁, Equiv.apply_symm_apply]
  cases i
  · exact ⟨t, congrArg (schemeComplexPoints.map (parameterChartOver false)) h₂⟩
  · have h₃ : reciprocalParameterPoint t = schemeComplexPoints.map (parameterChartOver true) z :=
      congrArg (schemeComplexPoints.map (parameterChartOver true)) h₂
    have ht : t ≠ 0 := fun h => hy (h₃.symm.trans (congrArg reciprocalParameterPoint h))
    exact ⟨t⁻¹, (finiteParameterPoint_inv_eq_reciprocal t ht).trans h₃⟩

theorem exists_finitePoint_of_projection_ne_infinity (b : AuxiliaryCurve) (x : schemeComplexPoints (compactOver b))
    (hx : schemeComplexPoints.map (compactProjectionOver b) x ≠ reciprocalParameterPoint 0) :
    ∃ z : FinitePoint b, finitePointInclusion b z = x := by
  obtain ⟨t, ht⟩ := parameter_exists_finite_of_ne_infinity _ hx
  let p := affineSchemePointEquiv ℂ[X] (Polynomial.aeval t)
  have h₁ : schemeComplexPoints.underlying (finiteParameterPoint t) ∈
      (ProjectiveLine.chartMap ℂ false).opensRange := ⟨schemeComplexPoints.underlying p, rfl⟩
  have h₂ : schemeComplexPoints.underlying x ∈ (compactFiniteChart b).opensRange := by
    rw [compactFiniteChart_opensRange]
    change schemeComplexPoints.underlying (schemeComplexPoints.map (compactProjectionOver b) x) ∈
      (ProjectiveLine.chartMap ℂ false).opensRange
    rwa [← ht]
  let : IsOpenImmersion (compactFiniteChartOver b).left := compactFiniteChart_isOpenImmersion b
  have h₃ : x ∈ range (schemeComplexPoints.map (compactFiniteChartOver b)) := by
    rw [schemeComplexPoints.range_map_of_isOpenImmersion]
    exact h₂
  obtain ⟨y, hy⟩ := h₃
  refine ⟨finiteSchemePointHomeomorph b y, ?_⟩
  rwa [finitePointInclusion, Homeomorph.symm_apply_apply]

#print axioms finiteSchemePointHomeomorph
#print axioms finitePointInclusion_projection
#print axioms parameter_exists_finite_of_ne_infinity
#print axioms exists_finitePoint_of_projection_ne_infinity

end

end MumfordUpstream.GaussianAuxiliaryCurves
