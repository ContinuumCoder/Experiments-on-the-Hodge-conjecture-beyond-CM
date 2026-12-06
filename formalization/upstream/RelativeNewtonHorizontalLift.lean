import MumfordUpstream.RelativeNewtonUniformGradient
import MumfordUpstream.HermitianNormalLift

/-! Controlled horizontal lifts in a relative Newton chart. -/

namespace MumfordUpstream.CubicAmbientTopology

open Filter Set MvPolynomial Mumford.Cubic
open scoped Topology ContDiff

noncomputable section
set_option maxHeartbeats 2700000

variable {ι : Type*} [Fintype ι]

/-- The fibre covector and base partial derivative of the relative equation. -/
def relativeNewtonFibreGradient (P : MvPolynomial ι (Polynomial ℂ)) (z : ℂ × (ι → ℂ)) : ι → ℂ :=
  fun i => eval z.2 (pderiv i (P.map (Polynomial.evalRingHom z.1)))

def relativeNewtonBasePartial (P : MvPolynomial ι (Polynomial ℂ)) (z : ℂ × (ι → ℂ)) : ℂ :=
  ∑ a ∈ P.support, (P.coeff a).derivative.eval z.1 * monomialValue z.2 a

private theorem relativeNewton_base_partial_bound
    (P : MvPolynomial ι (Polynomial ℂ)) (c : ℂ) :
    ∃ r B : ℝ, 0 < r ∧ 0 ≤ B ∧ ∀ (b : ℂ) (x : ι → ℂ), ‖b - c‖ < r →
      ‖relativeNewtonBasePartial P (b,x)‖ ≤ B * monomialScale (parameterSupport P) x := by
  let C (b : ℂ) : ℝ := ∑ a ∈ P.support, ‖(P.coeff a).derivative.eval b‖
  let B := C c + 1
  have hB : 0 ≤ B := add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) zero_le_one
  have hC : Continuous C := continuous_finsetSum _ (fun a _ => (P.coeff a).derivative.continuous.norm)
  have ht : {t : ℂ | C t < B} ∈ 𝓝 c :=
    hC.continuousAt.preimage_mem_nhds (Iio_mem_nhds (lt_add_one _))
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp ht
  refine ⟨r,B,hr,hB,fun b x hb => ?_⟩
  have hAt : C b < B := hBall (by simpa only [Metric.mem_ball,dist_eq_norm] using hb)
  rw [relativeNewtonBasePartial,monomialScale,parameterSupport_support,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (Finset.single_le_sum (f := fun d => ‖(P.coeff d).derivative.eval b‖)
    (fun _ _ => norm_nonneg _) ha).trans hAt.le

/-- Correct a base vector by a vector in the Hermitian normal line to
the fibre equation. -/
def relativeNewtonHorizontalFibreVector (P : MvPolynomial ι (Polynomial ℂ))
    (θ : ℂ) (z : ℂ × (ι → ℂ)) : ι → ℂ :=
  hermitianNormalLift (relativeNewtonFibreGradient P z) (-(θ * relativeNewtonBasePartial P z))

private theorem relativeNewton_fderiv_vector (P : MvPolynomial ι (Polynomial ℂ))
    (z v : ℂ × (ι → ℂ)) :
    fderiv ℂ (parameterPolynomialEquation P) z v =
      v.1 * relativeNewtonBasePartial P z + ∑ i, v.2 i * relativeNewtonFibreGradient P z i := by
  classical
  have h : v = v.1 • ((1 : ℂ),(0 : ι → ℂ)) +
      ∑ i, v.2 i • ((0 : ℂ),Pi.single i (1 : ℂ)) := by
    apply Prod.ext
    · simp [Prod.fst_sum]
    · ext j
      simp [Prod.snd_sum,Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul]
  conv_lhs => rw [h]
  rw [map_add,map_sum,map_smul,parameterPolynomial_fderiv_baseCoordinate]
  simp only [map_smul,smul_eq_mul,parameterPolynomial_fderiv_fibreCoordinate,
    relativeNewtonFibreGradient,relativeNewtonBasePartial]

theorem relativeNewton_horizontalVector_tangent
    (P : MvPolynomial ι (Polynomial ℂ)) (θ : ℂ) (z : ℂ × (ι → ℂ))
    (hg : relativeNewtonFibreGradient P z ≠ 0) :
    fderiv ℂ (parameterPolynomialEquation P) z (θ, relativeNewtonHorizontalFibreVector P θ z) = 0 := by
  rw [relativeNewton_fderiv_vector]
  change θ * relativeNewtonBasePartial P z +
    (∑ i, hermitianNormalLift (relativeNewtonFibreGradient P z)
      (-(θ * relativeNewtonBasePartial P z)) i * relativeNewtonFibreGradient P z i) = 0
  rw [hermitianNormalLift_pairing _ _ hg,add_neg_cancel]

/-- The controlled lift preserves the equation and has fibre component
of size at most a constant times distance from the marked section. -/
theorem relativeNewton_horizontalVector_bound
    (P : MvPolynomial ι (Polynomial ℂ)) {S : Set ℂ} (hS : IsOpen S)
    (h : ConvenientFixedNewtonFamily S P) {c : ℂ} (hc : c ∈ S) :
    ∃ r B : ℝ, 0 < r ∧ 0 ≤ B ∧ ∀ (b : ℂ) (x : ι → ℂ), b ∈ S →
      ‖b - c‖ + ‖x‖ < r → x ≠ 0 → ∀ θ : ℂ,
        fderiv ℂ (parameterPolynomialEquation P) (b,x)
          (θ,relativeNewtonHorizontalFibreVector P θ (b,x)) = 0 ∧
        ‖relativeNewtonHorizontalFibreVector P θ (b,x)‖ ≤ B * ‖θ‖ * ‖x‖ := by
  obtain ⟨r,κ,hr,hκ,hGrad⟩ := relativeNewton_fibre_gradient_lower_bound P hS h hc
  obtain ⟨s,A,hs,hA,hBase⟩ := relativeNewton_base_partial_bound P c
  refine ⟨min r s,A / κ,lt_min hr hs,div_nonneg hA hκ.le,fun b x hb hNear hx θ => ?_⟩
  let M := monomialScale (parameterSupport P) x
  let g := relativeNewtonFibreGradient P (b,x)
  let a := relativeNewtonBasePartial P (b,x)
  have hM : 0 < M := parameterSupport_scale_pos P hc h hx
  have hG : κ * M ≤ ‖x‖ * ‖g‖ := hGrad b x hb (hNear.trans_le (min_le_left _ _)) hx
  have h' : ‖b - c‖ < s := (le_add_of_nonneg_right (norm_nonneg (x))).trans_lt
      (hNear.trans_le (min_le_right _ _))
  have hB : ‖a‖ ≤ A * M := hBase b x h'
  have hg : g ≠ 0 := by
    intro he
    rw [he,norm_zero,mul_zero] at hG
    exact (not_lt_of_ge hG) (mul_pos hκ hM)
  refine ⟨relativeNewton_horizontalVector_tangent P θ (b,x) hg,?_⟩
  have hg' : 0 < ‖g‖ := norm_pos_iff.mpr hg
  have hQ : ‖a‖ / ‖g‖ ≤ (A / κ) * ‖x‖ := by
    apply (div_le_iff₀ hg').2
    calc
      _ ≤ A * M := hB
      _ = (A / κ) * (κ * M) := by field_simp
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hG (div_nonneg hA hκ.le)
  have hLift := hermitianNormalLift_norm_le g (-(θ * a)) hg
  rw [norm_neg,norm_mul,mul_div_assoc] at hLift
  exact hLift.trans (by
    simpa only [mul_assoc,mul_left_comm] using mul_le_mul_of_nonneg_left hQ (norm_nonneg θ))

#print axioms relativeNewton_horizontalVector_tangent
#print axioms relativeNewton_horizontalVector_bound

end
end MumfordUpstream.CubicAmbientTopology
