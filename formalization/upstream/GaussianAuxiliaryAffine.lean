import MumfordUpstream.GaussianAuxiliaryCurves
import Mumford.DoubleSolidScheme
import OAI.AlgebraicGeometry.FormalGeometry.Completion.SmoothLocalDomains
import OAI.NumberTheory.PiExponent.Geometry.CurveModelGenericPoint

/-! The full finite affine charts of the two Gaussian auxiliary curves. -/

namespace MumfordUpstream.GaussianAuxiliaryCurves

open Polynomial Algebra CategoryTheory AlgebraicGeometry TopologicalSpace Set
open OAI.PiExponent OAI.PiExponent.CurveNormalizationModel OAI.PiExponent.CurveZeroPole
open OAI.AlgebraicGeometry.FormalGeometry.Completion.SmoothLocalDomains.Construction
open scoped nonZeroDivisors

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option linter.style.haveILetI false

private abbrev R := ℂ[X]
private abbrev K := RatFunc ℂ

def affinePolynomial (b : AuxiliaryCurve) : R[X] := X ^ coverDegree b - C (radicand b)

abbrev AffineRing (b : AuxiliaryCurve) := AdjoinRoot (affinePolynomial b)

private theorem affinePolynomial_map (b : AuxiliaryCurve) :
    (affinePolynomial b).map (algebraMap R K) = fieldEquation b := by
  simp [affinePolynomial, fieldEquation]

private theorem affinePolynomial_monic (b : AuxiliaryCurve) : (affinePolynomial b).Monic :=
  monic_X_pow_sub_C _ (by cases b <;> decide)

def affineEmbedding (b : AuxiliaryCurve) : AffineRing b →ₐ[R] CurveField b :=
  AdjoinRoot.mapAlgHom (Algebra.ofId R K) (affinePolynomial b) (fieldEquation b)
    (dvd_of_eq (affinePolynomial_map b).symm)

theorem affineEmbedding_mk (b : AuxiliaryCurve) (f : R[X]) :
    affineEmbedding b (AdjoinRoot.mk (affinePolynomial b) f) =
      AdjoinRoot.mk (fieldEquation b) (f.map (algebraMap R K)) := by
  have h : (affineEmbedding b).toRingHom.comp (AdjoinRoot.mk (affinePolynomial b)) =
      (AdjoinRoot.mk (fieldEquation b)).comp (mapRingHom (algebraMap R K)) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [affineEmbedding, AdjoinRoot.mk_C]
    · change affineEmbedding b (AdjoinRoot.root (affinePolynomial b)) =
        AdjoinRoot.mk (fieldEquation b) ((X : R[X]).map (algebraMap R K))
      rw [map_X, AdjoinRoot.mk_X]
      exact AdjoinRoot.map_root _ _ _ (dvd_of_eq (affinePolynomial_map b).symm)
  exact RingHom.congr_fun h f

theorem affineEmbedding_injective (b : AuxiliaryCurve) : Function.Injective (affineEmbedding b) := by
  apply (injective_iff_map_eq_zero (affineEmbedding b)).mpr
  intro x hx
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [affineEmbedding_mk, AdjoinRoot.mk_eq_zero] at hx
  rw [AdjoinRoot.mk_eq_zero, ← modByMonic_eq_zero_iff_dvd (affinePolynomial_monic b)]
  apply Polynomial.map_injective (algebraMap R K) (IsFractionRing.injective R K)
  rw [Polynomial.map_zero, map_modByMonic _ (affinePolynomial_monic b), affinePolynomial_map]
  exact (modByMonic_eq_zero_iff_dvd (monic_X_pow_sub_C _ (by cases b <;> decide))).mpr hx

instance affineRing_isDomain (b : AuxiliaryCurve) : IsDomain (AffineRing b) :=
  (affineEmbedding_injective b).isDomain (affineEmbedding b).toRingHom

instance affineRing_curveFieldAlgebra (b : AuxiliaryCurve) : Algebra (AffineRing b) (CurveField b) :=
  (affineEmbedding b).toRingHom.toAlgebra

set_option backward.isDefEq.respectTransparency true in
instance affineRing_curveFieldTower (b : AuxiliaryCurve) : IsScalarTower R (AffineRing b) (CurveField b) := by
  apply IsScalarTower.of_algebraMap_eq
  intro a
  change algebraMap R (CurveField b) a = affineEmbedding b (algebraMap R (AffineRing b) a)
  exact ((affineEmbedding b).commutes a).symm

/-- The finite chart has precisely the indicated rational function field. -/
theorem affineRing_isFractionRing (b : AuxiliaryCurve) : IsFractionRing (AffineRing b) (CurveField b) := by
  change IsLocalization (AffineRing b)⁰ (CurveField b)
  rw [isLocalization_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro y
    change IsUnit (affineEmbedding b (y : AffineRing b))
    exact ((map_ne_zero_iff _ (affineEmbedding_injective b)).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp y.property)).isUnit
  · intro x
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective x
    obtain ⟨d, hd, hq⟩ := IsLocalization.integerNormalization_spec R⁰ q
    have hd₀ : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hd
    let e : (AffineRing b)⁰ := ⟨algebraMap R (AffineRing b) d,
      mem_nonZeroDivisors_iff_ne_zero.mpr (by
        intro he
        have hm := congrArg (affineEmbedding b) he
        rw [AlgHom.commutes, map_zero, IsScalarTower.algebraMap_apply R K (CurveField b)] at hm
        exact hd₀ ((IsFractionRing.injective R K).eq_iff.mp
          ((algebraMap K (CurveField b)).injective.eq_iff.mp (by simpa only [map_zero] using hm))))⟩
    refine ⟨⟨AdjoinRoot.mk (affinePolynomial b) (IsLocalization.integerNormalization R⁰ q), e⟩, ?_⟩
    change AdjoinRoot.mk (fieldEquation b) q * affineEmbedding b (algebraMap R (AffineRing b) d) =
      affineEmbedding b (AdjoinRoot.mk (affinePolynomial b) (IsLocalization.integerNormalization R⁰ q))
    rw [affineEmbedding_mk, hq, AlgHom.commutes, IsScalarTower.algebraMap_apply R K (CurveField b)]
    rw [show d • q = C (algebraMap R K d) * q by rw [Algebra.smul_def, Polynomial.algebraMap_apply]]
    rw [map_mul, AdjoinRoot.mk_C, mul_comm]
    rfl
  · intro x y hxy
    exact ⟨1, congrArg (fun z => (1 : AffineRing b) * z) ((affineEmbedding_injective b) hxy)⟩

private def boolOption : Bool ≃ Option Unit where
  toFun a := if a then none else some ()
  invFun a := a.isNone
  left_inv a := by cases a <;> rfl
  right_inv a := by cases a <;> rfl

private def separateVariables : MvPolynomial Bool ℂ ≃ₐ[ℂ] R[X] :=
  ((MvPolynomial.renameEquiv ℂ boolOption).trans (MvPolynomial.optionEquivLeft ℂ Unit)).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv ℂ Unit))

private theorem separateVariables_base :
    separateVariables (MvPolynomial.X false) = Polynomial.C Polynomial.X := by
  simp [separateVariables, boolOption]

private theorem separateVariables_root : separateVariables (MvPolynomial.X true) = Polynomial.X := by
  simp [separateVariables, boolOption]

private def binaryEquation : AuxiliaryCurve → MvPolynomial Bool ℂ
  | .E₀ => MvPolynomial.X true ^ 2 - (MvPolynomial.X false ^ 3 + MvPolynomial.X false)
  | .E_g => MvPolynomial.X true ^ 4 - MvPolynomial.X false * (MvPolynomial.X false - 1)

private theorem binaryEquation_map (b : AuxiliaryCurve) :
    separateVariables (binaryEquation b) = affinePolynomial b := by
  cases b <;> simp only [binaryEquation, affinePolynomial, coverDegree, map_sub, map_mul, map_pow, map_add, map_one,
    separateVariables_base, separateVariables_root]
  · have hx : (X : R) ^ 3 + X = radicand .E₀ := by
      change (X : R) ^ 3 + X = X * (X ^ 2 + 1)
      ring
    rw [← Polynomial.C_pow, ← Polynomial.C_add, hx]
  · rw [← Polynomial.C_1, ← Polynomial.C_sub, ← Polynomial.C_mul]
    rfl

private def binaryPresentation (b : AuxiliaryCurve) :
    Mumford.DoubleSolid.HypersurfaceAlgebra (binaryEquation b) ≃ₐ[ℂ] AffineRing b := by
  change (MvPolynomial Bool ℂ ⧸ Ideal.span (Set.range fun _ : Unit => binaryEquation b)) ≃ₐ[ℂ]
    (R[X] ⧸ Ideal.span {affinePolynomial b})
  refine Ideal.quotientEquivAlg _ _ separateVariables ?_
  rw [Ideal.map_span, ← Set.range_comp']
  simp [binaryEquation_map]

private theorem binaryEquation_smooth (b : AuxiliaryCurve) :
    Algebra.Smooth ℂ (Mumford.DoubleSolid.HypersurfaceAlgebra (binaryEquation b)) := by
  apply Mumford.DoubleSolid.hypersurfaceAlgebra_smooth
  intro a ha h
  have h₀ := h false
  have h₁ := h true
  cases b
  · simp [binaryEquation] at ha h₀ h₁
    have hx : a false * (a false ^ 2 + 1) = 0 := by
      rw [h₁] at ha
      linear_combination -ha
    rcases mul_eq_zero.mp hx with hx | hx
    · rw [hx] at h₀
      norm_num at h₀
    · have hc : (2 : ℂ) = 0 := by linear_combination h₀ + 3 * hx
      norm_num at hc
  · simp [binaryEquation] at ha h₀ h₁
    have hx : a false * (a false - 1) = 0 := by simpa [h₁] using ha
    rcases mul_eq_zero.mp hx with hx | hx
    · rw [hx] at h₀
      norm_num at h₀
    · have hx' : a false = 1 := sub_eq_zero.mp hx
      rw [hx'] at h₀
      norm_num at h₀

theorem affineRing_smooth (b : AuxiliaryCurve) : Algebra.Smooth ℂ (AffineRing b) := by
  have := binaryEquation_smooth b
  exact Algebra.Smooth.of_equiv (binaryPresentation b)

/-- The given affine equations already give normal finite charts. -/
def affineIntegralClosureEquiv (b : AuxiliaryCurve) :
    AffineRing b ≃ₐ[R] integralClosure R (CurveField b) := by
  let : IsFractionRing (AffineRing b) (CurveField b) := affineRing_isFractionRing b
  let : Algebra.Smooth ℂ (AffineRing b) := affineRing_smooth b
  let : IsIntegrallyClosed (AffineRing b) := smooth_field_domain_isIntegrallyClosed ℂ (AffineRing b)
  let : Algebra.IsIntegral R (AffineRing b) := AdjoinRoot.isIntegral_of_monic (affinePolynomial_monic b)
  let f := AlgHom.codRestrict (affineEmbedding b) (integralClosure R (CurveField b)) fun a => by
    rw [mem_integralClosure_iff]
    exact (Algebra.IsIntegral.isIntegral a).map (affineEmbedding b)
  refine AlgEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y hxy
    exact affineEmbedding_injective b (congrArg Subtype.val hxy)
  · intro ⟨y, hy⟩
    rw [mem_integralClosure_iff] at hy
    have hy' : IsIntegral (AffineRing b) y := hy.tower_top
    obtain ⟨x, hx⟩ := IsIntegrallyClosed.isIntegral_iff.mp hy'
    exact ⟨x, Subtype.ext hx⟩

private abbrev NormalizationChart (b : AuxiliaryCurve) :=
  parameterChart (parameter b) (parameter_transcendental b)

private theorem parameterAlgebraMap (b : AuxiliaryCurve) :
    (algebraMap K (CurveField b)).comp (algebraMap R K) =
      letI := parameterPolynomialAlgebra (parameter b) (parameter_transcendental b)
      algebraMap R (CurveField b) := by
  letI := parameterPolynomialAlgebra (parameter b) (parameter_transcendental b)
  apply Polynomial.ringHom_ext
  · intro c
    rw [RingHom.comp_apply, RatFunc.algebraMap_C, parameterPolynomialAlgebra_map, Polynomial.aeval_C]
    exact (IsScalarTower.algebraMap_apply ℂ K (CurveField b) c).symm
  · rw [RingHom.comp_apply, RatFunc.algebraMap_X, parameterPolynomialAlgebra_map, Polynomial.aeval_X]
    rfl

private def integralClosureChartEquiv (b : AuxiliaryCurve) :
    integralClosure R (CurveField b) ≃+* NormalizationChart b := by
  let A₀ : Algebra R (CurveField b) := inferInstance
  let A₁ := parameterPolynomialAlgebra (parameter b) (parameter_transcendental b)
  have hA : A₀ = A₁ := Algebra.algebra_ext _ _ (RingHom.congr_fun (parameterAlgebraMap b))
  change @integralClosure R (CurveField b) _ _ A₀ ≃+* @integralClosure R (CurveField b) _ _ A₁
  exact
    { toFun := fun x => ⟨x.val, hA ▸ x.prop⟩
      invFun := fun x => ⟨x.val, hA.symm ▸ x.prop⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }

private def chartEquiv (b : AuxiliaryCurve) : AffineRing b ≃+* NormalizationChart b :=
  (affineIntegralClosureEquiv b).toRingEquiv.trans (integralClosureChartEquiv b)

/-- The actual finite affine chart of the compact auxiliary scheme. -/
def compactFiniteChart (b : AuxiliaryCurve) : Spec (.of (AffineRing b)) ⟶ compactCurve b :=
  Spec.map (CommRingCat.ofHom (chartEquiv b).symm.toRingHom) ≫
    zeroChartInclusion (parameter b) (parameter_transcendental b)

instance compactFiniteChart_isOpenImmersion (b : AuxiliaryCurve) : IsOpenImmersion (compactFiniteChart b) := by
  let e := (chartEquiv b).symm
  have : IsIso (CommRingCat.ofHom e.toRingHom) := inferInstanceAs (IsIso e.toCommRingCatIso.hom)
  change IsOpenImmersion (Spec.map (CommRingCat.ofHom e.toRingHom) ≫
    zeroChartInclusion (parameter b) (parameter_transcendental b))
  infer_instance

theorem compactFiniteChart_over_parameter (b : AuxiliaryCurve) :
    compactFiniteChart b ≫ compactProjection b =
      Spec.map (CommRingCat.ofHom (algebraMap R (AffineRing b))) ≫ ProjectiveLine.chartMap ℂ false := by
  unfold compactFiniteChart compactProjection
  rw [Category.assoc, zeroChart_projection, ← Category.assoc]
  congr 1
  unfold parameterChartProjection
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun f : R →+* AffineRing b => Spec.map (CommRingCat.ofHom f))
  apply RingHom.ext
  intro c
  change (chartEquiv b).symm (algebraMap R (NormalizationChart b) c) = algebraMap R (AffineRing b) c
  apply (chartEquiv b).injective
  rw [RingEquiv.apply_symm_apply]
  change algebraMap R (NormalizationChart b) c =
    integralClosureChartEquiv b ((affineIntegralClosureEquiv b) (algebraMap R (AffineRing b) c))
  rw [AlgEquiv.commutes]
  apply Subtype.ext
  exact (RingHom.congr_fun (parameterAlgebraMap b) c).symm

/-- The actual chart covers the full inverse image of the finite base line. -/
theorem compactFiniteChart_opensRange (b : AuxiliaryCurve) :
    (compactFiniteChart b).opensRange = (compactProjection b) ⁻¹ᵁ (ProjectiveLine.chartMap ℂ false).opensRange := by
  unfold compactProjection
  rw [parameterCurveProjection_preimage_zero]
  let e := (chartEquiv b).symm
  have : IsIso (CommRingCat.ofHom e.toRingHom) := inferInstanceAs (IsIso e.toCommRingCatIso.hom)
  let f := Spec.map (CommRingCat.ofHom e.toRingHom)
  let j := zeroChartInclusion (parameter b) (parameter_transcendental b)
  have hsurj : Function.Surjective f := f.homeomorph.surjective
  apply Opens.ext
  apply Set.ext
  intro x
  change x ∈ range (f ≫ j) ↔ x ∈ range j
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨f y, rfl⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := hsurj y
    exact ⟨z, rfl⟩

theorem compactFiniteChart_generic (b : AuxiliaryCurve) :
    Spec.map (CommRingCat.ofHom (affineEmbedding b).toRingHom) ≫ compactFiniteChart b =
      compactAuxiliaryGenericPoint b := by
  unfold compactFiniteChart compactAuxiliaryGenericPoint
  rw [parameterCurveGenericPoint_eq_zeroChart,← Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp]
  congr 1
  apply congrArg (fun f : NormalizationChart b →+* CurveField b => Spec.map (CommRingCat.ofHom f))
  apply RingHom.ext
  intro z
  let w := (chartEquiv b).symm z
  change affineEmbedding b w = z.val
  rw [← show chartEquiv b w = z from (chartEquiv b).apply_symm_apply z]
  rfl

#print axioms affineRing_isFractionRing
#print axioms affineRing_smooth
#print axioms affineIntegralClosureEquiv
#print axioms compactFiniteChart_over_parameter
#print axioms compactFiniteChart_opensRange
#print axioms compactFiniteChart_generic

end

end MumfordUpstream.GaussianAuxiliaryCurves
