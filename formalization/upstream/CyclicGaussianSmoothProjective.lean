import MumfordUpstream.CyclicGaussianBranchChart
import MumfordUpstream.CyclicPeriodProjectivePoints
import MumfordUpstream.CyclicPeriodReciprocalScheme

/-! A smooth finite chart and the reciprocal chart cover the actual
normalized projective scheme. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Polynomial Mumford.Cubic Mumford.CyclicPeriodField
open Mumford.CyclicGaussianAffineNormalization
open OAI.AlgebraicGeometry OAI.PiExponent.CurveNormalizationModel OAI.PiExponent

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

section SmoothCover

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
variable {A : Type} [CommRing A]

private theorem reciprocalBad_mem_overlap (q : PrimeSpectrum ℂ[X])
    (hq : q ∉ (PrimeSpectrum.basicOpen (coverReciprocalPolynomial b p) : Set (PrimeSpectrum ℂ[X]))) :
    q ∈ (PrimeSpectrum.basicOpen (X : ℂ[X]) : Set (PrimeSpectrum ℂ[X])) := by
  classical
  change ¬ coverReciprocalPolynomial b p ∉ q.asIdeal at hq
  change X ∉ q.asIdeal
  have hq' := not_not.mp hq
  intro hX
  have hd : (X : ℂ[X]) ∣ coverReciprocalPolynomial b p - 1 := by
    rw [X_dvd_iff, coeff_sub]
    simp [coeff_zero_eq_eval_zero, coverReciprocalPolynomial_eval_zero]
  obtain ⟨r, hr⟩ := hd
  have hQ : coverReciprocalPolynomial b p - 1 ∈ q.asIdeal := by
    rw [hr]
    exact q.asIdeal.mul_mem_right _ hX
  have h1 : (1 : ℂ[X]) ∈ q.asIdeal := by
    convert q.asIdeal.sub_mem hq' hQ using 1
    ring
  exact q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)

theorem compactPeriod_finiteReciprocal_covers (j : Spec (.of A) ⟶ compactPeriodCurve b p hp)
    (hRange : Set.range j = (compactPeriodProjection b p hp) ⁻¹'
      Set.range (ProjectiveLine.chartMap ℂ false))
    (x : compactPeriodCurve b p hp) :
    x ∈ Set.range j ∨ x ∈ Set.range (compactPeriodReciprocalOpen b p hp) := by
  let : Fact (Irreducible (coverPolynomial b p)) := ⟨coverPolynomial_irreducible b p hp⟩
  let f := parameter b p
  let hf := parameter_transcendental b p
  change (x : parameterCurve f hf) ∈ Set.range j ∨
    x ∈ Set.range (compactPeriodReciprocalOpen b p hp)
  rcases parameterCurve_twoChartCover f hf x with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · apply Or.inl
    rw [hRange]
    change zeroChartInclusion f hf y ∈ (parameterCurveProjection f hf) ⁻¹ᵁ
      (ProjectiveLine.chartMap ℂ false).opensRange
    rw [parameterCurveProjection_preimage_zero f hf]
    exact ⟨y, rfl⟩
  · let t := parameterChartProjection f⁻¹ (OAI.PiExponent.CurveZeroPole.transcendental_inverse f hf) y
    have ht : parameterCurveProjection f hf (infinityChartInclusion f hf y) =
        ProjectiveLine.chartMap ℂ true t := congrArg (fun g => g y) (infinityChart_projection f hf)
    by_cases ht' : t ∈ (PrimeSpectrum.basicOpen
      (coverReciprocalPolynomial b p) : Set (PrimeSpectrum ℂ[X]))
    · apply Or.inr
      rw [compactPeriodReciprocalOpen_range]
      exact ⟨t, ht', ht.symm⟩
    · apply Or.inl
      rw [hRange]
      change parameterCurveProjection f hf (infinityChartInclusion f hf y) ∈
        (ProjectiveLine.chartMap ℂ false).opensRange
      rw [ht]
      change t ∈ (ProjectiveLine.chartMap ℂ true) ⁻¹ᵁ
        (ProjectiveLine.chartMap ℂ (!true)).opensRange
      rw [ProjectiveLine.chartMap_preimage_other]
      exact reciprocalBad_mem_overlap b p t ht'

private def finiteReciprocalOpenCover (j₀ : Spec (.of A) ⟶ compactPeriodCurve b p hp)
    (hOpen : IsOpenImmersion j₀)
    (hRange : Set.range j₀ = (compactPeriodProjection b p hp) ⁻¹'
      Set.range (ProjectiveLine.chartMap ℂ false)) : (compactPeriodCurve b p hp).OpenCover := by
  let S : Bool → Scheme
    | false => Spec (.of A)
    | true => Spec (.of (ReciprocalOpenRing b p))
  let j : (i : Bool) → S i ⟶ compactPeriodCurve b p hp
    | false => j₀
    | true => compactPeriodReciprocalOpen b p hp
  refine Scheme.Cover.mkOfCovers _ S j ?_ ?_
  · intro x
    rcases compactPeriod_finiteReciprocal_covers b p hp j₀ hRange x with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  · intro i
    cases i
    · exact hOpen
    · exact compactPeriodReciprocalOpen_isOpenImmersion b p hp

theorem compactPeriodStructureMap_smooth_of_finiteChart [Algebra ℂ A]
    (j : Spec (.of A) ⟶ compactPeriodCurve b p hp) (hOpen : IsOpenImmersion j)
    (hRange : Set.range j = (compactPeriodProjection b p hp) ⁻¹'
      Set.range (ProjectiveLine.chartMap ℂ false))
    (hBase : j ≫ compactPeriodStructureMap b p hp = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
    (hSmooth : Algebra.Smooth ℂ A) : Smooth (compactPeriodStructureMap b p hp) := by
  apply IsZariskiLocalAtSource.of_openCover (P := @Smooth) (finiteReciprocalOpenCover b p hp j hOpen hRange)
  intro i
  cases i
  · change Smooth (j ≫ compactPeriodStructureMap b p hp)
    rw [hBase]
    apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    exact RingHom.smooth_algebraMap.mpr hSmooth
  · change Smooth (compactPeriodReciprocalOpen b p hp ≫ compactPeriodStructureMap b p hp)
    rw [compactPeriodReciprocalOpen_over_base]
    apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    exact RingHom.smooth_algebraMap.mpr (reciprocalOpenRing_smooth b p)

end SmoothCover

variable (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

/-- Smoothness holds on the actual proper Gaussian normalization, including all branch points. -/
theorem compactGaussianStructureMap_smooth :
    Smooth (compactPeriodStructureMap .gaussian p hp) :=
  compactPeriodStructureMap_smooth_of_finiteChart .gaussian p hp
    (compactGaussianAffineOpen p hp) (compactGaussianAffineOpen_isOpenImmersion p hp)
    (compactGaussianAffineOpen_range p hp) (compactGaussianAffineOpen_over_base p hp)
    (gaussianAffineRing_smooth p hp)

/-- The curve now has the actual smooth projective presentation used by the pinned Hodge APIs. -/
def compactGaussianSmoothProjectivePresentation :
    Foundations.Scheme.SmoothProjective.SmoothProjectivePresentation :=
  ⟨compactPeriodCurve .gaussian p hp, compactPeriodStructureMap .gaussian p hp,
    Classical.choice (compactPeriodProjectivePresentation_nonempty .gaussian p hp),
    compactGaussianStructureMap_smooth p hp⟩

#print axioms compactGaussianStructureMap_smooth
#print axioms compactGaussianSmoothProjectivePresentation

end

end MumfordUpstream.CyclicPeriodCompactCurve
