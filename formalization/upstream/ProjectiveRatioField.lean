import MumfordUpstream.RationalExteriorDilation

/-! The rational functions given by coordinate ratios are independent, and
their entire fraction field is fixed by simultaneous coordinate doubling. -/

namespace MumfordUpstream.ProjectiveRatioField

open MvPolynomial
open MumfordUpstream.AffinePolynomialDilation MumfordUpstream.RationalExteriorDilation

noncomputable section

set_option maxHeartbeats 900000

variable (ι : Type)

abbrev RatBase := MvPolynomial ι ℂ
abbrev RatSource := MvPolynomial (Option ι) ℂ
abbrev RatField := FractionRing (RatBase ι)
abbrev SourceField := FractionRing (RatSource ι)
abbrev chartFactor : RatSource ι := X none
abbrev RatioChart := Localization.Away (chartFactor ι)

def slicePolynomial : RatSource ι →ₐ[ℂ] RatBase ι :=
  aeval (fun i => i.elim 1 X)

@[simp] theorem slicePolynomial_None : slicePolynomial ι (chartFactor ι) = 1 := by
  simp [slicePolynomial]

private theorem sliceUnit : IsUnit (slicePolynomial ι (chartFactor ι)) := by
  rw [slicePolynomial_None]
  exact isUnit_one

def sliceChart : RatioChart ι →ₐ[ℂ] RatBase ι :=
  IsLocalization.Away.liftAlgHom (chartFactor ι)
    (f := slicePolynomial ι) (sliceUnit ι)

def ratioChart : RatBase ι →ₐ[ℂ] RatioChart ι :=
  aeval (fun i => algebraMap (RatSource ι) (RatioChart ι) (X (some i)) *
    IsLocalization.Away.invSelf (chartFactor ι))

private theorem sliceChart_algebraMap (a : RatSource ι) :
    sliceChart ι (algebraMap (RatSource ι) (RatioChart ι) a) = slicePolynomial ι a :=
  IsLocalization.Away.lift_eq (chartFactor ι) (sliceUnit ι) a

private theorem sliceChart_invSelf :
    sliceChart ι (IsLocalization.Away.invSelf (chartFactor ι)) = 1 := by
  have h := congrArg (sliceChart ι)
    (IsLocalization.Away.mul_invSelf (S := RatioChart ι) (chartFactor ι))
  simpa only [map_mul, map_one, sliceChart_algebraMap, slicePolynomial_None, one_mul] using h

/-- The normalized chart has the literal section obtained by setting
the first coordinate equal to one. -/
theorem sliceChart_comp_ratioChart :
    (sliceChart ι).comp (ratioChart ι) = AlgHom.id ℂ (RatBase ι) := by
  apply MvPolynomial.algHom_ext
  intro i
  change sliceChart ι (ratioChart ι (X i)) = X i
  simp [ratioChart, sliceChart_algebraMap, sliceChart_invSelf, slicePolynomial]

private theorem chartFactor_unit_in_field :
    IsUnit (algebraMap (RatSource ι) (SourceField ι) (chartFactor ι)) :=
  isUnit_iff_ne_zero.mpr
      (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_iff_ne_zero.mpr (X_ne_zero none)))

def ratioChartToField : RatioChart ι →ₐ[ℂ] SourceField ι :=
  IsLocalization.Away.liftAlgHom (chartFactor ι)
    (f := IsScalarTower.toAlgHom ℂ (RatSource ι) (SourceField ι)) (chartFactor_unit_in_field ι)

theorem ratioChartToField_algebraMap (a : RatSource ι) :
    ratioChartToField ι (algebraMap (RatSource ι) (RatioChart ι) a) =
      algebraMap (RatSource ι) (SourceField ι) a :=
  IsLocalization.Away.lift_eq (chartFactor ι) (chartFactor_unit_in_field ι) a

def ratioToField : RatBase ι →ₐ[ℂ] SourceField ι :=
  (ratioChartToField ι).comp (ratioChart ι)

theorem ratioChartToField_injective : Function.Injective (ratioChartToField ι) := by
  apply (IsLocalization.lift_injective_iff _).mpr
  intro x y
  constructor
  · intro h
    have he := congrArg (ratioChartToField ι) h
    rwa [ratioChartToField_algebraMap, ratioChartToField_algebraMap] at he
  · intro h
    exact congrArg (algebraMap (RatSource ι) (RatioChart ι))
      (IsFractionRing.injective (RatSource ι) (SourceField ι) h)

private theorem ratioToField_injective : Function.Injective (ratioToField ι) := by
  apply (ratioChartToField_injective ι).comp
  intro a b h
  have he := congrArg (sliceChart ι) h
  change ((sliceChart ι).comp (ratioChart ι)) a =
    ((sliceChart ι).comp (ratioChart ι)) b at he
  rw [sliceChart_comp_ratioChart] at he
  exact he

def ratioFieldMap : RatField ι →ₐ[ℂ] SourceField ι :=
  IsFractionRing.liftAlgHom (ratioToField_injective ι)

theorem ratioFieldMap_algebraMap (a : RatBase ι) :
    ratioFieldMap ι (algebraMap (RatBase ι) (RatField ι) a) = ratioToField ι a :=
  IsFractionRing.lift_algebraMap (ratioToField_injective ι) a

private theorem ratioChartToField_invSelf :
    ratioChartToField ι (IsLocalization.Away.invSelf (chartFactor ι)) =
      (algebraMap (RatSource ι) (SourceField ι) (chartFactor ι))⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  have h := congrArg (ratioChartToField ι)
    (IsLocalization.Away.mul_invSelf (S := RatioChart ι) (chartFactor ι))
  rw [map_mul, map_one, ratioChartToField_algebraMap] at h
  exact (mul_comm _ _).trans h

theorem ratioToField_X (i : ι) :
    ratioToField ι (X i) =
      algebraMap (RatSource ι) (SourceField ι) (X (some i)) /
        algebraMap (RatSource ι) (SourceField ι) (chartFactor ι) := by
  unfold ratioToField ratioChart
  rw [AlgHom.comp_apply, aeval_X, map_mul, ratioChartToField_invSelf, div_eq_mul_inv]
  congr 1
  exact ratioChartToField_algebraMap ι _

/-- Each element of the actual coordinate-ratio function field is fixed
under simultaneous doubling of the homogeneous coordinates. -/
theorem fractionDilationAlg_comp_ratioFieldMap :
    (fractionDilationAlg (ι := Option ι)).comp (ratioFieldMap ι) = ratioFieldMap ι := by
  suffices h : ((fractionDilationAlg (ι := Option ι)).comp (ratioFieldMap ι)).toRingHom =
    (ratioFieldMap ι).toRingHom from AlgHom.ext (RingHom.congr_fun h)
  refine IsFractionRing.ringHom_ext (A := RatBase ι) ?_
  intro a
  change fractionDilationAlg (ratioFieldMap ι (algebraMap (RatBase ι) (RatField ι) a)) =
    ratioFieldMap ι (algebraMap (RatBase ι) (RatField ι) a)
  rw [ratioFieldMap_algebraMap]
  have h : (fractionDilationAlg (ι := Option ι)).comp (ratioToField ι) = ratioToField ι := by
    apply MvPolynomial.algHom_ext
    intro i
    change fractionDilationAlg (ratioToField ι (X i)) = ratioToField ι (X i)
    simp only [ratioToField_X, map_div₀, fractionDilationAlg_algebraMap]
    simp only [chartFactor, dilation_X, map_mul, ← algebraMap_eq,
      ← IsScalarTower.algebraMap_apply]
    exact mul_div_mul_left _ _
      ((map_ne_zero (algebraMap ℂ (SourceField ι))).mpr two_ne_zero)
  exact DFunLike.congr_fun h a

#print axioms sliceChart_comp_ratioChart
#print axioms fractionDilationAlg_comp_ratioFieldMap

end
end MumfordUpstream.ProjectiveRatioField
