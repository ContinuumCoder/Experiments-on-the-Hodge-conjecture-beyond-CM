import MumfordUpstream.CyclicPeriodProjectiveFibers
import MumfordUpstream.CyclicPeriodReciprocalParameter
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-! The compact normalizations of the two Gaussian auxiliary elliptic curves. -/

namespace MumfordUpstream.GaussianAuxiliaryCurves

open AlgebraicGeometry CategoryTheory Polynomial Set
open OAI.AlgebraicGeometry OAI.PiExponent OAI.PiExponent.CurveNormalizationModel
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open MumfordUpstream.CyclicPeriodCompactCurve

noncomputable section

inductive AuxiliaryCurve
  | E₀
  | E_g

def coverDegree : AuxiliaryCurve → ℕ
  | .E₀ => 2
  | .E_g => 4

private theorem degree_ne_zero (b : AuxiliaryCurve) : coverDegree b ≠ 0 := by
  cases b <;> decide

private def simpleFactor : AuxiliaryCurve → ℂ[X]
  | .E₀ => X ^ 2 + 1
  | .E_g => X - 1

/-- On the second curve the coordinate `u` is `s(s−1)/z_g`. Its fourth
power is `s(s−1)`, giving a simple ramification factor at zero. -/
def radicand (b : AuxiliaryCurve) : ℂ[X] := X * simpleFactor b

def fieldEquation (b : AuxiliaryCurve) : (RatFunc ℂ)[X] :=
  X ^ coverDegree b - C (algebraMap ℂ[X] (RatFunc ℂ) (radicand b))

theorem fieldEquation_irreducible (b : AuxiliaryCurve) : Irreducible (fieldEquation b) := by
  let P : Ideal ℂ[X] := Ideal.span {X}
  let F : ℂ[X][X] := X ^ coverDegree b - C (radicand b)
  have hPrime : Prime (X : ℂ[X]) := irreducible_X.prime
  have hP : P.IsPrime := (Ideal.span_singleton_prime hPrime.ne_zero).mpr hPrime
  have hMonic : F.Monic := monic_X_pow_sub_C _ (degree_ne_zero b)
  have hDeg : F.natDegree = coverDegree b := by
    dsimp only [F]
    rw [natDegree_X_pow_sub_C]
  have hF : F.IsEisensteinAt P := by
    apply hMonic.isEisensteinAt_of_mem_of_notMem hP.ne_top
    · intro j hj
      rw [hDeg] at hj
      change (X ^ coverDegree b - C (radicand b) : ℂ[X][X]).coeff j ∈ P
      rw [coeff_sub, coeff_X_pow, ite_eq_right (ne_of_lt hj), zero_sub]
      by_cases h : j = 0
      · subst j
        rw [coeff_C_zero]
        exact P.neg_mem (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))
      · rw [coeff_C_of_ne_zero h]
        simp
    · change (X ^ coverDegree b - C (radicand b) : ℂ[X][X]).coeff 0 ∉ P ^ 2
      intro h
      have hF₀ : (X ^ coverDegree b - C (radicand b) : ℂ[X][X]).coeff 0 = -radicand b := by
        simp [coeff_X_pow, Ne.symm (degree_ne_zero b)]
      rw [hF₀] at h
      have hd : (X : ℂ[X]) ^ 2 ∣ radicand b := by
        apply Ideal.mem_span_singleton.mp
        rw [← Ideal.span_singleton_pow]
        simpa only [neg_neg] using (P ^ 2).neg_mem h
      have hdiv : (X : ℂ[X]) ∣ simpleFactor b := by
        rw [pow_two, radicand] at hd
        exact (mul_dvd_mul_iff_left hPrime.ne_zero).mp hd
      have hh := (X_dvd_iff.mp hdiv)
      cases b <;> norm_num [simpleFactor] at hh
  have hi := hF.irreducible hP hMonic.isPrimitive (by rw [hDeg]; cases b <;> decide)
  have hm := (hMonic.irreducible_iff_irreducible_map_fraction_map (K := RatFunc ℂ)).mp hi
  simpa [fieldEquation, F, Polynomial.map_pow] using hm

private instance (b : AuxiliaryCurve) : Fact (Irreducible (fieldEquation b)) :=
  ⟨fieldEquation_irreducible b⟩

abbrev CurveField (b : AuxiliaryCurve) := AdjoinRoot (fieldEquation b)

def parameter (b : AuxiliaryCurve) : CurveField b :=
  algebraMap (RatFunc ℂ) (CurveField b) RatFunc.X

abbrev root (b : AuxiliaryCurve) : CurveField b := AdjoinRoot.root (fieldEquation b)

theorem root_pow (b : AuxiliaryCurve) : root b ^ coverDegree b =
    (algebraMap (RatFunc ℂ) (CurveField b)).comp (algebraMap ℂ[X] (RatFunc ℂ)) (radicand b) := by
  have h : AdjoinRoot.mk (fieldEquation b)
      (X ^ coverDegree b - C (algebraMap ℂ[X] (RatFunc ℂ) (radicand b))) = 0 := AdjoinRoot.mk_self
  rw [map_sub, map_pow, AdjoinRoot.mk_C] at h
  exact sub_eq_zero.mp h

theorem ellipticEquation : root .E₀ ^ 2 = parameter .E₀ ^ 3 + parameter .E₀ := by
  change root .E₀ ^ coverDegree .E₀ = _
  rw [root_pow]
  simp only [radicand, simpleFactor, RingHom.comp_apply, map_mul, map_add, map_pow, map_one,
    RatFunc.algebraMap_X, parameter]
  ring

theorem gaussianNormalizedEquation : root .E_g ^ 4 = parameter .E_g * (parameter .E_g - 1) := by
  change root .E_g ^ coverDegree .E_g = _
  rw [root_pow]
  simp [radicand, simpleFactor, RatFunc.algebraMap_X, parameter]

private theorem normalizedProduct_ne_zero : parameter .E_g * (parameter .E_g - 1) ≠ 0 := by
  rw [← gaussianNormalizedEquation, show (4 : ℕ) = coverDegree .E_g from rfl, root_pow]
  have hr : radicand .E_g ≠ 0 := by
    change (X : ℂ[X]) * (X - 1) ≠ 0
    exact mul_ne_zero X_ne_zero (by simpa using X_sub_C_ne_zero (1 : ℂ))
  change algebraMap (RatFunc ℂ) (CurveField .E_g) (algebraMap ℂ[X] (RatFunc ℂ) (radicand .E_g)) ≠ 0
  exact (map_ne_zero_iff _ (algebraMap (RatFunc ℂ) (CurveField .E_g)).injective).mpr
    ((map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mpr hr)

/-- The original Gaussian elliptic coordinate, expressed in the normal
affine variable `u`. -/
def gaussianCoordinate : CurveField .E_g := parameter .E_g * (parameter .E_g - 1) / root .E_g

theorem gaussianEquation : gaussianCoordinate ^ 4 = parameter .E_g ^ 3 * (parameter .E_g - 1) ^ 3 := by
  unfold gaussianCoordinate
  rw [div_pow, gaussianNormalizedEquation, pow_succ, mul_div_cancel_right₀ _ normalizedProduct_ne_zero, mul_pow]

theorem root_eq_div_gaussianCoordinate :
    root .E_g = parameter .E_g * (parameter .E_g - 1) / gaussianCoordinate := by
  rw [gaussianCoordinate, div_div_eq_mul_div, mul_comm _ (root .E_g),
    mul_div_cancel_right₀ _ normalizedProduct_ne_zero]

private def baseEmbedding (b : AuxiliaryCurve) : RatFunc ℂ →ₐ[ℂ] CurveField b :=
  IsScalarTower.toAlgHom ℂ (RatFunc ℂ) (CurveField b)

theorem parameter_transcendental (b : AuxiliaryCurve) : Transcendental ℂ (parameter b) := by
  intro h
  exact RatFunc.transcendental_X
    ((isAlgebraic_algHom_iff (baseEmbedding b) (baseEmbedding b).injective).mp h)

private def baseFieldEquiv (b : AuxiliaryCurve) :
    RatFunc ℂ ≃ₐ[ℂ] IntermediateField.adjoin ℂ {parameter b} := by
  let L := IntermediateField.adjoin ℂ {(RatFunc.X : RatFunc ℂ)}
  have hL : L = ⊤ := RatFunc.adjoin_X
  have hImage : L.map (baseEmbedding b) = IntermediateField.adjoin ℂ {parameter b} := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  exact (IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq hL.symm)).trans
    ((IntermediateField.equivMap L (baseEmbedding b)).trans (IntermediateField.equivOfEq hImage))

private instance auxiliaryFieldFiniteDimensional (b : AuxiliaryCurve) :
    FiniteDimensional (IntermediateField.adjoin ℂ {parameter b}) (CurveField b) := by
  let B : Module.Basis (Fin (fieldEquation b).natDegree) (RatFunc ℂ) (CurveField b) :=
    AdjoinRoot.powerBasisAux' (monic_X_pow_sub_C _ (degree_ne_zero b))
  apply Module.Finite.of_basis (B.mapCoeffs (baseFieldEquiv b).toRingEquiv ?_)
  intro c x
  simp only [Algebra.smul_def]
  change ((baseFieldEquiv b c : IntermediateField.adjoin ℂ {parameter b}) : CurveField b) * x =
    baseEmbedding b c * x
  simp [baseFieldEquiv]

/-- The actual proper integral complex curve obtained by normalizing the
projective line in the specified auxiliary function field. -/
def compactCurve (b : AuxiliaryCurve) : Scheme :=
  parameterCurve (parameter b) (parameter_transcendental b)

def compactProjection (b : AuxiliaryCurve) : compactCurve b ⟶ ProjectiveLine.projectiveLine ℂ :=
  parameterCurveProjection (parameter b) (parameter_transcendental b)

def compactStructureMap (b : AuxiliaryCurve) : compactCurve b ⟶ Spec (.of ℂ) :=
  compactProjection b ≫ ProjectiveLine.structureMap ℂ

instance compactCurve_isIntegral (b : AuxiliaryCurve) : IsIntegral (compactCurve b) := by
  unfold compactCurve
  infer_instance

instance compactProjection_isFinite (b : AuxiliaryCurve) : IsFinite (compactProjection b) := by
  let : FiniteDimensional (IntermediateField.adjoin ℂ {parameter b}) (CurveField b) :=
    auxiliaryFieldFiniteDimensional b
  exact parameterCurveProjection_isFinite (parameter b) (parameter_transcendental b)

theorem compactStructureMap_isProper (b : AuxiliaryCurve) : IsProper (compactStructureMap b) := by
  unfold compactStructureMap
  infer_instance

theorem compactCurve_projectivePresentation_nonempty (b : AuxiliaryCurve) :
    Nonempty (Foundations.Scheme.SmoothProjective.ProjectivePresentation
      (compactCurve b) (compactStructureMap b)) := by
  let : FiniteDimensional (IntermediateField.adjoin ℂ {parameter b}) (CurveField b) :=
    auxiliaryFieldFiniteDimensional b
  let : Nonempty (compactCurve b) := ⟨genericPoint (compactCurve b)⟩
  let : IsProper (compactStructureMap b) := compactStructureMap_isProper b
  let H := parameterCurvePolarization (parameter b) (parameter_transcendental b)
  have hH : H.IsAmple := parameterCurvePolarization_ample (parameter b) (parameter_transcendental b)
  obtain ⟨n, j, hj, hj_base⟩ :=
    NumericalAmpleness.ample_finite_projective_embedding (compactStructureMap b) H hH
  exact ⟨⟨n, j, hj, hj_base⟩⟩

/-- The compact model has the original quadratic or quartic function field. -/
def compactFunctionFieldEquiv (b : AuxiliaryCurve) : (compactCurve b).functionField ≃+* CurveField b :=
  parameterCurveFunctionFieldEquiv (parameter b) (parameter_transcendental b)

def compactAuxiliaryGenericPoint (b : AuxiliaryCurve) : Spec (.of (CurveField b)) ⟶ compactCurve b :=
  parameterCurveGenericPoint (parameter b) (parameter_transcendental b)

theorem compactAuxiliaryGenericPoint_over_base (b : AuxiliaryCurve) :
    compactAuxiliaryGenericPoint b ≫ compactStructureMap b =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (CurveField b))) :=
  parameterCurveGenericPoint_over_base (parameter b) (parameter_transcendental b)

theorem compactCurve_stalkDVR (b : AuxiliaryCurve)
    (x : compactCurve b) (hx : x ≠ genericPoint (compactCurve b)) :
    IsDiscreteValuationRing ((compactCurve b).presheaf.stalk x) :=
  parameterCurve_stalkDVR (parameter b) (parameter_transcendental b) x hx

abbrev compactOver (b : AuxiliaryCurve) : Over Foundations.Scheme.ProjectiveSpace.complexBase :=
  Over.mk (compactStructureMap b)

theorem compactPoints_compactSpace (b : AuxiliaryCurve) : CompactSpace (schemeComplexPoints (compactOver b)) := by
  obtain ⟨P⟩ := compactCurve_projectivePresentation_nonempty b
  exact P.compactSpace_complexPoints

theorem compactPoints_t2Space (b : AuxiliaryCurve) : T2Space (schemeComplexPoints (compactOver b)) := by
  obtain ⟨P⟩ := compactCurve_projectivePresentation_nonempty b
  exact P.t2Space_complexPoints

def compactProjectionOver (b : AuxiliaryCurve) : compactOver b ⟶ compactPeriodParameterLine :=
  Over.homMk (compactProjection b) rfl

/-- Removing any finite set of marked base coordinates removes only finitely
many actual complex points of the compact normalization. -/
theorem finite_markedPreimage (b : AuxiliaryCurve) {F : Set (schemeComplexPoints compactPeriodParameterLine)}
    (hF : F.Finite) : (schemeComplexPoints.map (compactProjectionOver b) ⁻¹' F).Finite := by
  have he : (schemeComplexPoints.map (compactProjectionOver b) ⁻¹' F) =
      ⋃ y : F, schemeComplexPoints.map (compactProjectionOver b) ⁻¹' {y.1} := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_singleton_iff, Subtype.exists]
    constructor
    · intro hx
      exact ⟨_, hx, rfl⟩
    · rintro ⟨_, hx, rfl⟩
      exact hx
  rw [he]
  let : Finite F := hF.to_subtype
  apply finite_iUnion
  intro y
  have h := (compactProjection b).finite_preimage_singleton (schemeComplexPoints.underlying y.1)
  apply (h.preimage (schemeComplexPoints_underlying_injective (compactOver b)).injOn).subset
  intro z hz
  change schemeComplexPoints.map (compactProjectionOver b) z = y.1 at hz
  change compactProjection b (schemeComplexPoints.underlying z) = schemeComplexPoints.underlying y.1
  exact congrArg schemeComplexPoints.underlying hz

/-- The auxiliary curves are used away from the zero and pole of `x₀`,
and away from `s = 0, 1, ∞` on the second curve. -/
def markedParameters : AuxiliaryCurve → Set (schemeComplexPoints compactPeriodParameterLine)
  | .E₀ => {finiteParameterPoint 0, reciprocalParameterPoint 0}
  | .E_g => {finiteParameterPoint 0, finiteParameterPoint 1, reciprocalParameterPoint 0}

theorem finite_auxiliaryMarks (b : AuxiliaryCurve) :
    (schemeComplexPoints.map (compactProjectionOver b) ⁻¹' markedParameters b).Finite := by
  apply finite_markedPreimage
  cases b
  · exact (finite_singleton _).insert _
  · exact ((finite_singleton _).insert _).insert _

#print axioms fieldEquation_irreducible
#print axioms ellipticEquation
#print axioms gaussianEquation
#print axioms root_eq_div_gaussianCoordinate
#print axioms compactFunctionFieldEquiv
#print axioms compactCurve_projectivePresentation_nonempty
#print axioms finite_auxiliaryMarks

end

end MumfordUpstream.GaussianAuxiliaryCurves
