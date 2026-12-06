import MumfordUpstream.CubicPeriodAffineOpen
import Mumford.BallDensity

/-! Every marked period for the chosen Hermitian form meets the good
branch slice after a rational unitary transform, provided the period
map has the computed strict differential at one point. -/

namespace MumfordUpstream.CubicAmbientTopology

open Matrix MvPolynomial
open Mumford.CyclicPeriodField Mumford.BallPeriods

noncomputable section

private abbrev I := Mumford.BallPeriods.Index (Fin 5)

theorem rational_unitary_hits_good_branch_slice {K : Type*} [Field K] [StarRing K]
    (embedding : K →+* ℂ) (hstar : ∀ a, embedding (star a) = star (embedding a))
    (hdense : DenseRange embedding) (H Hinv : Matrix I I K)
    (hH : star H = H) (hHi : star Hinv = Hinv) (hHL : H * Hinv = 1) (hHR : Hinv * H = 1)
    (B Bi : Matrix I I ℂ) (hL : B * Bi = 1) (hR : Bi * B = 1)
    (hform : star B * embedding.mapMatrix H * B = signatureMatrix)
    (a : Fin 3 → ℂ) (lambdaValue : ℂ) (d : MvPolynomial (Fin 5) ℂ)
    (x₀ : Fin 5 → ℂ) (hx₀ : eval x₀ d ≠ 0)
    (hp : Function.Injective (fixedBranchSlice a lambdaValue x₀).points)
    (period : (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (hDerivative : HasStrictFDerivAt period
      ((periodJacobianModel (fixedBranchSlice a lambdaValue x₀).points hp).toContinuousLinearEquiv.toContinuousLinearMap) x₀)
    (hBall : radiusSq (period x₀) < 1) (x : Fin 5 → ℂ) (hx : radiusSq x < 1) :
    ∃ (V : (Matrix I I K)ˣ) (u : Fin 5 → ℂ),
      star (V : Matrix I I K) * H * (V : Matrix I I K) = H ∧ eval u d ≠ 0 ∧
      let w := (Bi * embedding.mapMatrix (V : Matrix I I K) * B).mulVec (normalized x)
      w (.inl ()) ≠ 0 ∧ affineCoordinate w = period u := by
  obtain ⟨O,hO,hxO,hPeriod⟩ := exists_open_period_image_on_good_slice a lambdaValue d x₀ hx₀ hp period hDerivative hBall
  obtain ⟨V,hV,hV0,hVO⟩ := rational_unitary_hits_affine_open embedding hstar hdense H Hinv hH hHi hHL hHR
    B Bi hL hR hform x hx O hO ⟨period x₀,hxO,hBall⟩
  have hHd : H.det ≠ 0 := by
    intro h
    have he := congrArg Matrix.det hHL
    rw [Matrix.det_mul,h,zero_mul,Matrix.det_one] at he
    exact zero_ne_one he
  have hVd : V.det ≠ 0 := by
    intro h
    have he := congrArg Matrix.det hV
    rw [Matrix.det_mul,h,mul_zero] at he
    exact hHd he.symm
  have huV : IsUnit V := (Matrix.isUnit_iff_isUnit_det V).mpr (isUnit_iff_ne_zero.mpr hVd)
  obtain ⟨_, u, hu, hu'⟩ := hPeriod _ hVO
  exact ⟨huV.unit,u,by simpa using hV,hu,by simpa using hV0,by simpa using hu'.symm⟩

#print axioms rational_unitary_hits_good_branch_slice

end

end MumfordUpstream.CubicAmbientTopology
