import Mumford.CubicToricChartPolynomial
import Mumford.CubicToricAmpleCenter

/-! The reduced exceptional fibre of the Newton modification has the
square-free equation given by the exceptional coordinates on each
maximal chart. -/

namespace Mumford.Cubic.Toric

open MvPolynomial

noncomputable section
set_option maxHeartbeats 6800000
set_option maxRecDepth 10000

private theorem prod_X_dvd_iff {K ι : Type*} [Field K] [DecidableEq ι]
    (E : Finset ι) (P : MvPolynomial ι K) :
    (∏ i ∈ E, X i) ∣ P ↔ ∀ i ∈ E, X i ∣ P := by
  constructor
  · intro h i hi
    exact (Finset.dvd_prod_of_mem X hi).trans h
  · induction E using Finset.induction_on generalizing P with
    | empty => simp
    | @insert a E ha ih =>
      intro h
      obtain ⟨Q,rfl⟩ := h a (Finset.mem_insert_self _ _)
      rw [Finset.prod_insert ha]
      apply mul_dvd_mul_left _ (ih Q fun i hi => ?_)
      have hProd := (X_dvd_mul_iff.mp (h i (Finset.mem_insert_of_mem hi)))
      exact hProd.resolve_left (fun hX => ha ((X_dvd_X.mp hX) ▸ hi))

def chartExceptionalAxes (a : Fin 29) : Finset (Fin 5) :=
  Finset.univ.filter fun i => 5 ≤ ((chart a).point i).val

def chartExceptionalEquation (a : Fin 29) : MvPolynomial (Fin 5) ℂ :=
  ∏ i ∈ chartExceptionalAxes a, X i

def chartToNewtonBaseRing (a : Fin 29) :
    NewtonAmbientRing →+* MvPolynomial (Fin 5) ℂ :=
  (chartPolynomialEquiv a).toRingHom.comp (chartPullbackRing a Finset.univ)

private theorem oldCoordinates_leave_axis (a : Fin 29) : ∃ k : Fin 5, ∀ i : Fin 5,
    ray ((chart a).point i) k ≤ if i ∈ chartExceptionalAxes a then 3 else 0 := by
  revert a
  decide

private theorem exceptionalRay_positive (p : Fin 11) (k : Fin 5) (hp : 5 ≤ p.val) :
    ray p k ≠ 0 := by
  revert p k hp
  decide

theorem newtonChart_reducedOrigin_eq (a : Fin 29) :
    (newtonOriginIdeal.map (chartToNewtonBaseRing a)).radical =
      Ideal.span {chartExceptionalEquation a} := by
  let E := chartExceptionalAxes a
  let t := chartExceptionalEquation a
  let J := Ideal.span (Set.range (monomialCoordinate a))
  have hMap : chartToNewtonBaseRing a '' Set.range (X : Fin 5 → NewtonAmbientRing) =
      Set.range (monomialCoordinate a) := by
    ext P
    constructor
    · rintro ⟨_,⟨k,rfl⟩,rfl⟩
      exact ⟨k,(chartPullbackRing_X a k).symm⟩
    · rintro ⟨k,rfl⟩
      exact ⟨X k,⟨k,rfl⟩,chartPullbackRing_X a k⟩
  have hJ : newtonOriginIdeal.map (chartToNewtonBaseRing a) = J := by
    rw [show newtonOriginIdeal = Ideal.span (Set.range (X : Fin 5 → NewtonAmbientRing)) from rfl,
      Ideal.map_span,hMap]
  have hMul (k : Fin 5) : t ∣ monomialCoordinate a k := by
    apply (prod_X_dvd_iff E _).mpr
    intro i hi
    have hi' : 5 ≤ ((chart a).point i).val := (Finset.mem_filter.mp hi).2
    rw [monomialCoordinate,X_dvd_monomial]
    right
    change ray ((chart a).point i) k ≠ 0
    exact exceptionalRay_positive _ _ hi'
  rw [hJ]
  apply le_antisymm
  · have hJt : J ≤ Ideal.span {t} := by
      apply Ideal.span_le.mpr
      rintro _ ⟨k,rfl⟩
      exact Ideal.mem_span_singleton.mpr (hMul k)
    intro P hP
    obtain ⟨n,hn⟩ := Ideal.mem_radical_iff.mp hP
    have hD := Ideal.mem_span_singleton.mp (hJt hn)
    apply Ideal.mem_span_singleton.mpr
    apply (prod_X_dvd_iff E _).mpr
    intro i hi
    exact (X_prime (i := i)).dvd_of_dvd_pow ((Finset.dvd_prod_of_mem X hi).trans hD)
  · apply Ideal.span_le.mpr
    intro P h
    rw [Set.mem_singleton_iff.mp h]
    apply Ideal.mem_radical_iff.mpr
    obtain ⟨k,hk⟩ := oldCoordinates_leave_axis a
    refine ⟨3,?_⟩
    have hPow : t ^ 3 = monomial (Finsupp.indicator E (fun _ _ => 3)) (1 : ℂ) := by
      change (∏ i ∈ E, (X i : MvPolynomial (Fin 5) ℂ))^3 = _
      rw [← Finset.prod_pow,prod_X_pow]
    have hDvd : monomialCoordinate a k ∣ t ^ 3 := by
      rw [hPow,monomialCoordinate,monomial_one_dvd_monomial_one]
      intro i
      simpa [Finsupp.indicator_apply] using hk i
    exact Ideal.mem_of_dvd J hDvd (Ideal.subset_span (Set.mem_range_self k))

theorem newtonChart_reducedAmpleCenter_eq (a : Fin 29) :
    (ampleMonomialIdeal.map (chartToNewtonBaseRing a)).radical =
      Ideal.span {chartExceptionalEquation a} := by
  apply le_antisymm
  · rw [← newtonChart_reducedOrigin_eq]
    exact Ideal.radical_mono (Ideal.map_mono ampleMonomialIdeal_le_origin)
  · calc
      _ = (newtonOriginIdeal.map (chartToNewtonBaseRing a)).radical := (newtonChart_reducedOrigin_eq a).symm
      _ = ((newtonOriginIdeal.map (chartToNewtonBaseRing a)) ^ 90).radical :=
        (Ideal.radical_pow _ (by decide : 90 ≠ 0)).symm
      _ = ((newtonOriginIdeal ^ 90).map (chartToNewtonBaseRing a)).radical := by rw [Ideal.map_pow]
      _ ≤ _ := Ideal.radical_mono (Ideal.map_mono originIdeal_pow_le_ampleMonomialIdeal)

#print axioms newtonChart_reducedOrigin_eq
#print axioms newtonChart_reducedAmpleCenter_eq

end
end Mumford.Cubic.Toric
