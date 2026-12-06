import MumfordUpstream.CubicSphereBoxRadialPeriod
import MumfordUpstream.CubicWitnessAxisPermutation
import Mathlib.Topology.Algebra.Module.PerfectSpace

/-! The top double pole on each compact weighted chart has logarithmic
order in the exceptional coordinate exactly when its numerator vanishes
at the singular point. -/

namespace MumfordUpstream.CubicWeightedPoleChart

open Complex Filter Metric Polynomial Set Topology
open Mumford.Cubic MumfordUpstream.CubicFacetPoleResidues

noncomputable section
set_option maxHeartbeats 1700000

/-- The weighted affine chart pulls back the ordinary coordinate volume
with the radial factor `s^6`. This is the coefficient multiplying `ds/s`
on the transverse radial curve after that change of volume. -/
def firstFacetLogCoefficient (F N : MvPolynomial NewtonVariable ℂ)
    (v : NewtonVariable → ℂ) (s : ℂ) : ℂ :=
  s^7 * (pullbackRadialPolynomial firstCompactFacetWeight v N).eval s /
    ((pullbackRadialPolynomial firstCompactFacetWeight v F).eval s)^2

/-- At a point of the exceptional chart away from the initial divisor,
the logarithmic coefficient extends holomorphically if and only if
the original numerator vanishes at the singular point. -/
theorem firstFacetLogCoefficient_extends_iff
    (F N : MvPolynomial NewtonVariable ℂ) (v : NewtonVariable → ℂ)
    (hF : ∀ d ∈ F.support, 4 ≤ Finsupp.weight firstCompactFacetWeight d)
    (hFace : MvPolynomial.eval v
      (MvPolynomial.weightedHomogeneousComponent firstCompactFacetWeight 4 F) ≠ 0) :
    (∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g =ᶠ[𝓝[≠] (0 : ℂ)] firstFacetLogCoefficient F N v) ↔
      N.coeff 0 = 0 := by
  let w := firstCompactFacetWeight
  let P := weightedChartQuotient w 4 v F
  let Q := pullbackRadialPolynomial w v N
  obtain ⟨hFP,hP⟩ := weightedChartQuotient_spec w 4 v F hF
  have hP₀ : P.eval 0 ≠ 0 := hP.trans_ne hFace
  have hQ₀ : Q.eval 0 = N.coeff 0 := by
    rw [pullbackRadialPolynomial_eval]
    have hZero : (fun i => (0 : ℂ)^w i * v i) = 0 := by
      funext i
      cases i <;> simp [w,firstCompactFacetWeight]
    rw [hZero,MvPolynomial.eval_zero,MvPolynomial.constantCoeff_eq]
  have hF' : pullbackRadialPolynomial w v F = X^4 * P := hFP
  have hP' : ∀ᶠ s in 𝓝[≠] (0 : ℂ), P.eval s ≠ 0 :=
    nhdsWithin_le_nhds (P.continuous.continuousAt (isOpen_ne.mem_nhds hP₀))
  have hS' : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ≠ 0 := self_mem_nhdsWithin
  have hStep : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      s*(P.eval s)^2*firstFacetLogCoefficient F N v s = Q.eval s := by
    filter_upwards [hP',hS'] with s hp hs
    change s*(P.eval s)^2*(s^7 * Q.eval s / ((pullbackRadialPolynomial w v F).eval s)^2) = _
    rw [hF',Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X]
    field_simp [hp,hs]
    <;> ring
  constructor
  · rintro ⟨g,hg,hg'⟩
    have hG : ContinuousAt (fun s : ℂ => s*(P.eval s)^2*g s) 0 :=
      (continuousAt_id.mul (P.continuous.continuousAt.pow 2)).mul hg.continuousAt
    have hT : Tendsto (fun s : ℂ => s*(P.eval s)^2*g s) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      simpa only [zero_mul] using hG.tendsto.mono_left nhdsWithin_le_nhds
    have hEq : (fun s : ℂ => s*(P.eval s)^2*g s) =ᶠ[𝓝[≠] (0 : ℂ)] Q.eval := by
      filter_upwards [hStep,hg'] with s h hs
      rwa [hs]
    have hLim : Q.eval 0 = 0 := tendsto_nhds_unique
      (Q.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (hT.congr' hEq)
    exact hQ₀.symm.trans hLim
  · intro hn
    have h₀ : Q.eval 0 = 0 := hQ₀.trans hn
    obtain ⟨A,hA⟩ := Polynomial.X_dvd_iff.mpr (by simpa [Polynomial.coeff_zero_eq_eval_zero] using h₀)
    let g (s : ℂ) := A.eval s / (P.eval s)^2
    have hAn (B : ℂ[X]) : AnalyticAt ℂ (fun s : ℂ => B.eval s) 0 :=
      (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) B) 0 (mem_univ _)
    refine ⟨g,(hAn A).div ((hAn P).pow 2) (pow_ne_zero _ hP₀),?_⟩
    filter_upwards [hP',hS',hStep] with s hp hs he
    apply (mul_left_cancel₀ (mul_ne_zero hs (pow_ne_zero _ hp)))
    rw [he,hA,Polynomial.eval_mul,Polynomial.eval_X]
    dsimp [g]
    field_simp [hp]

/-- All three compact facet charts of the specified normalized witness
equation impose the same logarithmic extension condition. -/
theorem witnessFacetLogCoefficient_extends_iff (j : Fin 2) (a : NewtonAxis)
    (G N : MvPolynomial NewtonVariable ℂ) (hG : ∀ d ∈ G.support, d .z = 0 ∧ 5 ≤ ∑ i, d i)
    (v : NewtonVariable → ℂ) :
    let H := checkedFaceCoefficients ℂ
    let F := MvPolynomial.rename (witnessNewtonPerm a)
      (normalizedLocalPolynomial (H.cubic j) (H.constant j) (H.quartic j) + G)
    let M := MvPolynomial.rename (witnessNewtonPerm a) N
    MvPolynomial.eval v (MvPolynomial.weightedHomogeneousComponent firstCompactFacetWeight 4 F) ≠ 0 →
      ((∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g =ᶠ[𝓝[≠] (0 : ℂ)] firstFacetLogCoefficient F M v) ↔ N.coeff 0 = 0) := by
  let H := checkedFaceCoefficients ℂ
  let π := witnessNewtonPerm a
  let F := MvPolynomial.rename π (normalizedLocalPolynomial (H.cubic j) (H.constant j) (H.quartic j) + G)
  let M := MvPolynomial.rename π N
  have hF : F = normalizedLocalPolynomial (H.cubic j) (H.constant j) (H.quartic j ∘ witnessAxisPerm a) +
      MvPolynomial.rename π G := by
    change MvPolynomial.rename π (normalizedLocalPolynomial (H.cubic j) (H.constant j) (H.quartic j) + G) = _
    rw [map_add,rename_witness_normalized]
  obtain ⟨hMin,_⟩ := firstFacet_minAndInitial (H.cubic j) (H.constant j)
    (H.quartic j ∘ witnessAxisPerm a) (MvPolynomial.rename π G) (rename_witness_high_order a G hG)
  rw [← hF] at hMin
  change (MvPolynomial.eval v _ ≠ 0) → _
  intro hFace
  exact (firstFacetLogCoefficient_extends_iff F M v hMin hFace).trans
    (by rw [rename_witness_coeff_zero a N])

#print axioms firstFacetLogCoefficient_extends_iff
#print axioms witnessFacetLogCoefficient_extends_iff

end
end MumfordUpstream.CubicWeightedPoleChart
