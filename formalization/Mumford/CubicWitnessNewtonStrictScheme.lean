import Mumford.CubicNativeStrictSaturation
import Mumford.CubicToricNativeLogFour
import Mumford.CubicToricChartPolynomial
import Mumford.CubicToricSchemeCover
import Mumford.CubicToricReducedBoundary
import Mumford.CubicLogBoundaryRegular
import Mathlib.Algebra.MvPolynomial.Funext

/-! In the actual corrected Newton charts the strict polynomial is
regular modulo each exceptional coordinate. Its hypersurface is the
scheme-theoretic closure from the complement of that boundary. -/

namespace Mumford.Cubic.Toric

open MvPolynomial
open scoped Polynomial

noncomputable section
set_option maxHeartbeats 5000000

private abbrev P := MvPolynomial (Fin 5) ℂ

private def exponentCharacter (d : NewtonVariable →₀ ℕ) : LatticeCharacter :=
  fun k => (d (variableIndex.symm k) : ℤ)

private theorem chartPower_cast_character (a : Fin 29) (d : NewtonVariable →₀ ℕ) (i : Fin 5) :
    (chartPower a d i : ℤ) = chartCharacterPowers a (exponentCharacter d) i := by
  rw [chartCharacterPowers_eq_pairing,chartPower,Finsupp.weight_eq_sum,Nat.cast_sum]
  unfold characterPairing
  refine Fintype.sum_equiv variableIndex _ _ ?_
  intro j
  simp [naturalWeight,exponentCharacter,nsmul_eq_mul,Nat.cast_mul,mul_comm]

private theorem strictPower_eq_of_chart_support (a : Fin 29) (d e : NewtonVariable →₀ ℕ)
    (hd : ∀ i, minimumExponent a i ≤ chartPower a d i)
    (he : ∀ i, minimumExponent a i ≤ chartPower a e i)
    (h : strictPower a d = strictPower a e) : d = e := by
  have hh : chartCharacterPowers a (exponentCharacter d) = chartCharacterPowers a (exponentCharacter e) := by
    funext i
    rw [← chartPower_cast_character, ← chartPower_cast_character]
    have h' := congrArg (fun s : Fin 5 →₀ ℕ => s i) h
    rw [strictPower_apply,strictPower_apply] at h'
    have hP : chartPower a d i = chartPower a e i := by
      have hd' := hd i
      have he' := he i
      omega
    exact_mod_cast hP
  have huv := congrArg (chartCharacterOfPowers a) hh
  rw [chartCharacterOfPowers_characterPowers,chartCharacterOfPowers_characterPowers] at huv
  ext j
  have H := congrFun huv (variableIndex j)
  exact_mod_cast (by simpa [exponentCharacter] using H : (d j : ℤ) = (e j : ℤ))

theorem strictPolynomial_coeff_of_support (a : Fin 29) (F : MvPolynomial NewtonVariable ℂ)
    (h : ∀ d ∈ F.support, ∀ i, minimumExponent a i ≤ chartPower a d i)
    (d : NewtonVariable →₀ ℕ) (hd : d ∈ F.support) :
    (strictPolynomial a F).coeff (strictPower a d) = F.coeff d := by
  unfold strictPolynomial
  rw [coeff_sum,Finset.sum_eq_single d]
  · simp
  · intro e he hne
    have hDe : strictPower a d ≠ strictPower a e :=
      fun hEq => hne (strictPower_eq_of_chart_support a d e (h d hd) (h e he) hEq).symm
    simp [coeff_monomial,Ne.symm hDe]
  · exact fun hn => (hn hd).elim

theorem normalizedStrictPolynomial_not_dvd_exceptional (κ δ : ℂ) (f : NewtonAxis → ℂ[X])
    (hκ : κ ≠ 0) (ht : QuarticFaceTests δ f) (G : MvPolynomial NewtonVariable ℂ)
    (hG : ∀ d ∈ G.support, d .z = 0 ∧ 5 ≤ ∑ i, d i)
    (a : Fin 29) (i : Fin 5) (hi : 5 ≤ ((chart a).point i).val) :
    ¬ (X i : P) ∣ strictPolynomial a (normalizedLocalPolynomial κ δ f + G) := by
  let p := (chart a).point i
  have hPos (j : NewtonVariable) : 0 < realWeight p j := by
    change (0 : ℝ) < (ray p (variableIndex j) : ℝ)
    exact_mod_cast noncoordinate_ray_positive p hi (variableIndex j)
  obtain ⟨d,hd,hAttain⟩ := (normalized_with_remainder_support_minimum hPos κ δ f hκ ht G hG).2
  have hPower : chartPower a d i = minimumExponent a i := by
    change Finsupp.weight (realWeight ((chart a).point i)) d =
      newtonMinimum (realWeight ((chart a).point i)) at hAttain
    rw [chart_minimum_eq,rayWeight_cast] at hAttain
    exact_mod_cast hAttain
  have hZero : strictPower a d i = 0 := by rw [strictPower_apply,hPower,Nat.sub_self]
  have hCoeff := strictPolynomial_coeff_of_support a (normalizedLocalPolynomial κ δ f + G)
    (fun e he j => normalized_chart_exponent_le κ δ f hκ ht G hG a j e he) d hd
  intro hDiv
  obtain ⟨Q,hQ⟩ := hDiv
  rw [hQ,coeff_X_mul',if_neg (by simpa [Finsupp.mem_support_iff,hZero])] at hCoeff
  exact (MvPolynomial.mem_support_iff.mp hd) hCoeff.symm

theorem normalizedStrictPolynomial_exceptional_regular (κ δ : ℂ) (f : NewtonAxis → ℂ[X])
    (hκ : κ ≠ 0) (ht : QuarticFaceTests δ f) (G : MvPolynomial NewtonVariable ℂ)
    (hG : ∀ d ∈ G.support, d .z = 0 ∧ 5 ≤ ∑ i, d i) (a : Fin 29) :
    IsRegular (Ideal.Quotient.mk (Ideal.span {strictPolynomial a (normalizedLocalPolynomial κ δ f + G)})
      (chartExceptionalEquation a)) := by
  rw [chartExceptionalEquation,map_prod]
  apply IsRegular.prod
  intro i hi
  apply principalQuotient_regular_of_prime (X_prime (i := i))
  exact normalizedStrictPolynomial_not_dvd_exceptional κ δ f hκ ht G hG a i
    (Finset.mem_filter.mp hi).2

def normalizedStrictPolynomial_closureIso (κ δ : ℂ) (f : NewtonAxis → ℂ[X])
    (hκ : κ ≠ 0) (ht : QuarticFaceTests δ f) (G : MvPolynomial NewtonVariable ℂ)
    (hG : ∀ d ∈ G.support, d .z = 0 ∧ 5 ≤ ∑ i, d i) (a : Fin 29) :
    (hypersurfaceOpenInAmbient (strictPolynomial a (normalizedLocalPolynomial κ δ f + G))
      (chartExceptionalEquation a)).image ≅
      AlgebraicGeometry.Spec (CommRingCat.of (hypersurfaceRing
        (strictPolynomial a (normalizedLocalPolynomial κ δ f + G)))) :=
  hypersurfaceOpenImageIso _ _
    (normalizedStrictPolynomial_exceptional_regular κ δ f hκ ht G hG a)

def witnessNewtonPolynomialPullback (a : Fin 29) : MvPolynomial NewtonVariable ℂ →+* P :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun j => monomialCoordinate a (variableIndex j))

theorem witnessNewtonPolynomialPullback_factor (κ δ : ℂ) (f : NewtonAxis → ℂ[X])
    (hκ : κ ≠ 0) (ht : QuarticFaceTests δ f) (G : MvPolynomial NewtonVariable ℂ)
    (hG : ∀ d ∈ G.support, d .z = 0 ∧ 5 ≤ ∑ i, d i) (a : Fin 29) :
    witnessNewtonPolynomialPullback a (normalizedLocalPolynomial κ δ f + G) =
      monomial (minPower a) 1 * strictPolynomial a (normalizedLocalPolynomial κ δ f + G) := by
  apply MvPolynomial.funext
  intro y
  have hEval : (MvPolynomial.eval y).comp (witnessNewtonPolynomialPullback a) =
      MvPolynomial.eval (monomialMap a y) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [witnessNewtonPolynomialPullback]
    · intro j
      simp [witnessNewtonPolynomialPullback,monomialCoordinate,eval_monomial_eq_finite_product,
        monomialMap,naturalWeight]
  have hExtract : eval y (monomial (minPower a) (1 : ℂ)) = extractMonomial a y := by
    rw [eval_monomial_eq_finite_product,one_mul]
    rfl
  change ((MvPolynomial.eval y).comp (witnessNewtonPolynomialPullback a)) _ = _
  rw [hEval,map_mul,hExtract]
  exact eval_normalized_eq_extracted_strict κ δ f hκ ht G hG a y

theorem extractedMonomial_dvd_boundaryPower (a : Fin 29) :
    ∃ n : ℕ, monomial (minPower a) (1 : ℂ) ∣ (chartExceptionalEquation a)^n := by
  let E := chartBoundaryIndices a
  let n : ℕ := ∑ i, minimumExponent a i
  refine ⟨n,?_⟩
  have hBoundary : chartExceptionalEquation a = monomial (Finsupp.indicator E (fun _ _ => 1)) 1 := by
    change ∏ i ∈ E, (X i : P) = _
    simpa using (MvPolynomial.prod_X_pow (R := ℂ) (fun _ : Fin 5 => 1) E)
  rw [hBoundary,monomial_pow,one_pow,monomial_dvd_monomial]
  refine ⟨Or.inr ?_,dvd_rfl⟩
  intro i
  change minimumExponent a i ≤ n * (Finsupp.indicator E (fun _ _ => 1)) i
  by_cases hi : i ∈ E
  · rw [Finsupp.indicator_apply,dif_pos hi,mul_one]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  · rw [chart_coordinate_minimum_zero a i (by simpa [E,chartBoundaryIndices] using hi)]
    exact Nat.zero_le _

/-- The closure of the pullback of the corrected cubic off the
exceptional boundary is the hypersurface of the strict polynomial. -/
def witnessNewtonStrictTransformIso (κ δ : ℂ) (f : NewtonAxis → ℂ[X])
    (hκ : κ ≠ 0) (ht : QuarticFaceTests δ f) (G : MvPolynomial NewtonVariable ℂ)
    (hG : ∀ d ∈ G.support, d .z = 0 ∧ 5 ≤ ∑ i, d i) (a : Fin 29) :
    (hypersurfaceOpenInAmbient (witnessNewtonPolynomialPullback a (normalizedLocalPolynomial κ δ f + G))
      (chartExceptionalEquation a)).image ≅
      AlgebraicGeometry.Spec (CommRingCat.of (hypersurfaceRing
        (strictPolynomial a (normalizedLocalPolynomial κ δ f + G)))) := by
  rw [witnessNewtonPolynomialPullback_factor κ δ f hκ ht G hG a]
  let h := extractedMonomial_dvd_boundaryPower a
  exact hypersurfaceOpenImageFactorIso _ _ _ h.choose h.choose_spec
    (normalizedStrictPolynomial_exceptional_regular κ δ f hκ ht G hG a)

def maximalFaceCharacterEquiv (a : Fin 29) :
    rayCharacterMonoid (maximalFace a) ≃+ faceMonoid a Finset.univ where
  toFun u := ⟨u.val,fun i _ => by
    rw [chartCharacterPowers_eq_pairing]
    exact u.property _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩)⟩
  invFun u := ⟨u.val,fun p hp => by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    have hh := u.property i hi
    rwa [chartCharacterPowers_eq_pairing] at hh⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

def actualNewtonChartPolynomialEquiv (a : Fin 29) : NewtonFaceRing (maximalFace a) ≃+* P :=
  (AddMonoidAlgebra.mapDomainRingEquiv ℂ (maximalFaceCharacterEquiv a)).trans (chartPolynomialEquiv a)

theorem actualNewtonChartPolynomialEquiv_ambient_X (a : Fin 29) (i : Fin 5) :
    actualNewtonChartPolynomialEquiv a (ambientRingToFace (maximalFace a) (X i)) = monomialCoordinate a i := by
  rw [actualNewtonChartPolynomialEquiv,RingEquiv.trans_apply, ← chartPullbackRing_X a i]
  congr 1
  change AddMonoidAlgebra.mapDomain (maximalFaceCharacterEquiv a)
    (AddMonoidAlgebra.mapDomain (positiveCharacterInRays (maximalFace a))
      (AddMonoidAlgebra.single (Finsupp.single i 1) 1)) =
    AddMonoidAlgebra.mapDomain (positiveCharacterInFace a Finset.univ)
      (AddMonoidAlgebra.single (Finsupp.single i 1) 1)
  simp only [AddMonoidAlgebra.mapDomain_single]
  rfl

theorem witnessNewtonPolynomialPullback_eq_actual (a : Fin 29) :
    witnessNewtonPolynomialPullback a = (actualNewtonChartPolynomialEquiv a).toRingHom.comp
      ((ambientRingToFace (maximalFace a)).comp (rename variableIndex).toRingHom) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    change witnessNewtonPolynomialPullback a (C r) =
      actualNewtonChartPolynomialEquiv a (ambientRingToFace (maximalFace a) (rename variableIndex (C r)))
    rw [witnessNewtonPolynomialPullback,eval₂Hom_C,rename_C]
    change C r = chartPolynomialEquiv a
      (AddMonoidAlgebra.mapDomain (maximalFaceCharacterEquiv a)
        (AddMonoidAlgebra.mapDomain (positiveCharacterInRays (maximalFace a)) (AddMonoidAlgebra.single 0 r)))
    rw [AddMonoidAlgebra.mapDomain_single,AddMonoidAlgebra.mapDomain_single,map_zero,map_zero]
    change _ = AddMonoidAlgebra.mapDomain (maximalExponentEquiv a) (AddMonoidAlgebra.single 0 r)
    rw [AddMonoidAlgebra.mapDomain_single,map_zero]
    rfl
  · intro j
    change witnessNewtonPolynomialPullback a (X j) =
      actualNewtonChartPolynomialEquiv a (ambientRingToFace (maximalFace a) (rename variableIndex (X j)))
    rw [witnessNewtonPolynomialPullback,eval₂Hom_X',rename_X,actualNewtonChartPolynomialEquiv_ambient_X]

private theorem chartBoundaryIndices_nonempty (a : Fin 29) : (chartBoundaryIndices a).Nonempty := by
  revert a
  decide

def witnessNewtonStrictTransformFlatIso {A : Type} [CommRing A] [Algebra P A] [Module.Flat P A]
    (κ δ : ℂ) (f : NewtonAxis → ℂ[X]) (hκ : κ ≠ 0) (ht : QuarticFaceTests δ f)
    (G : MvPolynomial NewtonVariable ℂ) (hG : ∀ d ∈ G.support, d .z = 0 ∧ 5 ≤ ∑ i, d i) (a : Fin 29) :
    let F := normalizedLocalPolynomial κ δ f + G
    (hypersurfaceOpenInAmbient (algebraMap P A (witnessNewtonPolynomialPullback a F))
      (algebraMap P A (chartExceptionalEquation a))).image ≅
      AlgebraicGeometry.Spec (CommRingCat.of (hypersurfaceRing (algebraMap P A (strictPolynomial a F)))) := by
  let F := normalizedLocalPolynomial κ δ f + G
  let g := strictPolynomial a F
  let t := chartExceptionalEquation a
  change (hypersurfaceOpenInAmbient (algebraMap P A (witnessNewtonPolynomialPullback a F)) (algebraMap P A t)).image ≅
    AlgebraicGeometry.Spec (CommRingCat.of (hypersurfaceRing (algebraMap P A g)))
  rw [show witnessNewtonPolynomialPullback a F = monomial (minPower a) 1 * g from
    witnessNewtonPolynomialPullback_factor κ δ f hκ ht G hG a,map_mul]
  have hg : IsRegular g := by
    apply (isRegular_iff_mem_nonZeroDivisors).mpr
    apply mem_nonZeroDivisors_of_ne_zero
    intro hz
    obtain ⟨i,hi⟩ := chartBoundaryIndices_nonempty a
    have hI := normalizedStrictPolynomial_not_dvd_exceptional κ δ f hκ ht G hG a i (Finset.mem_filter.mp hi).2
    apply hI
    change X i ∣ g
    rw [hz]
    exact dvd_zero _
  let h := extractedMonomial_dvd_boundaryPower a
  have hM : algebraMap P A (monomial (minPower a) 1) ∣ (algebraMap P A t)^h.choose := by
    rw [← map_pow]
    exact map_dvd _ h.choose_spec
  have hReg := flat_principal_regular_mod (B := A) g t hg
    (normalizedStrictPolynomial_exceptional_regular κ δ f hκ ht G hG a)
  exact hypersurfaceOpenImageFactorIso _ _ _ h.choose hM hReg

#print axioms normalizedStrictPolynomial_closureIso
#print axioms witnessNewtonStrictTransformIso
#print axioms witnessNewtonPolynomialPullback_eq_actual
#print axioms witnessNewtonStrictTransformFlatIso

end
end Mumford.Cubic.Toric
