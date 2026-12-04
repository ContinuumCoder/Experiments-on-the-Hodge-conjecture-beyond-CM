import Mumford.PeriodDensity
import Mumford.UnitaryCayley

/-! # Rational points on the unitary Cayley chart

This is the local density input for the real unitary group's action on
the marked period ball in §§2.5–2.6. The coefficient field is embedded
densely in `ℂ` and its involution agrees with complex conjugation.
-/

namespace Mumford.HermitianDensity

noncomputable section

open Filter Matrix Topology

variable {K ι : Type*} [Field K] [StarRing K] [Fintype ι] [DecidableEq ι]

private def skewLift {R : Type*} [Ring R] [StarRing R] (Hinv A : R) : R := Hinv * (A - star A)

private theorem skewLift_skew {R : Type*} [Ring R] [StarRing R] (H Hinv A : R)
    (hHi : star Hinv = Hinv) (hLR : H * Hinv = 1) (hRL : Hinv * H = 1) :
    star (skewLift Hinv A) * H + H * skewLift Hinv A = 0 := by
  unfold skewLift
  rw [star_mul, hHi, mul_assoc, hRL, mul_one, ← mul_assoc H Hinv, hLR, one_mul,
    star_sub, star_star]
  abel

variable (embedding : K →+* ℂ) (hstar : ∀ a, embedding (star a) = star (embedding a))

include hstar in
private theorem mapMatrix_star (A : Matrix ι ι K) :
    embedding.mapMatrix (star A) = star (embedding.mapMatrix A) := by
  ext i j
  exact hstar (A j i)

include hstar in
private theorem mapMatrix_skewLift (Hinv A : Matrix ι ι K) :
    embedding.mapMatrix (skewLift Hinv A) = skewLift (embedding.mapMatrix Hinv) (embedding.mapMatrix A) := by
  unfold skewLift
  rw [map_mul, map_sub, mapMatrix_star embedding hstar]

omit [StarRing K] in
private theorem mapMatrix_inv_of_isUnit (A : Matrix ι ι K) (hA : IsUnit A) :
    embedding.mapMatrix A⁻¹ = (embedding.mapMatrix A)⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  rw [← map_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp hA), map_one]

include hstar in
/-- Every unitary matrix in the complex Cayley chart lies in the closure of
the matrices over `K` preserving the same Hermitian form. -/
theorem unitary_in_closure_on_cayleyChart
    (hdense : DenseRange embedding) (H Hinv : Matrix ι ι K)
    (hH : star H = H) (hHi : star Hinv = Hinv) (hLR : H * Hinv = 1) (hRL : Hinv * H = 1)
    (U : Matrix ι ι ℂ) (hU : star U * embedding.mapMatrix H * U = embedding.mapMatrix H)
    (hUchart : IsUnit (U + 1)) :
    U ∈ closure (embedding.mapMatrix '' {V : Matrix ι ι K | star V * H * V = H}) := by
  let Hc := embedding.mapMatrix H
  let Hic := embedding.mapMatrix Hinv
  let V := (U + 1)⁻¹
  let X := (U - 1) * V
  have hV : (U + 1) * V = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hUchart)
  have hx : star X * Hc + Hc * X = 0 := UnitaryCayley.inverseCayley_skew Hc U V hU hV
  have hHc : star Hc = Hc := by
    dsimp [Hc]
    rw [← mapMatrix_star embedding hstar, hH]
  have hHicHc : Hic * Hc = 1 := by simpa [Hc, Hic] using congrArg embedding.mapMatrix hRL
  have hxH : star (Hc * X) = -(Hc * X) := by
    rw [star_mul, hHc]
    exact eq_neg_of_add_eq_zero_left hx
  let A₀ := (1 / 2 : ℂ) • (Hc * X)
  have hcenter : skewLift Hic A₀ = X := by
    have hhalf : star (1 / 2 : ℂ) = 1 / 2 := by norm_num
    unfold skewLift A₀
    rw [star_smul, hhalf, hxH, smul_neg, sub_neg_eq_add, ← add_smul,
      show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, one_smul, ← mul_assoc, hHicHc, one_mul]
  have htwo : IsUnit (1 + 1 : Matrix ι ι ℂ) := by
    simpa only [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one] using
      (isUnit_iff_ne_zero.mpr (two_ne_zero : (2 : ℂ) ≠ 0)).map (algebraMap ℂ (Matrix ι ι ℂ))
  have hXden : IsUnit (1 - X) := by
    have he : 1 - X = (1 + 1) * V := by
      dsimp [X]
      calc
        _ = (U + 1) * V - (U - 1) * V := by rw [hV]
        _ = _ := by noncomm_ring
    rw [he]
    exact htwo.mul (Matrix.isUnit_nonsing_inv_iff.mpr hUchart)
  let f (A : Matrix ι ι ℂ) := (1 + skewLift Hic A) * (1 - skewLift Hic A)⁻¹
  have hfcenter : f A₀ = U := by
    unfold f
    rw [hcenter]
    exact UnitaryCayley.cayley_inverseCayley U V (1 - X)⁻¹ hV
      (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hXden))
  have hskewC : Continuous (skewLift Hic) := continuous_const.mul (continuous_id.sub continuous_star)
  have hdenC : Continuous (fun A => 1 - skewLift Hic A) := continuous_const.sub hskewC
  have hnz : (1 - skewLift Hic A₀).det ≠ 0 := by
    rw [hcenter]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hXden).ne_zero
  have hInvC : ContinuousAt (fun A => (1 - skewLift Hic A)⁻¹) A₀ :=
    (continuousAt_matrix_inv _ (by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hnz)).comp hdenC.continuousAt
  have hfC : ContinuousAt f A₀ := (continuous_const.add hskewC).continuousAt.mul hInvC
  rw [mem_closure_iff_nhds]
  intro W hW
  have h₁ : f ⁻¹' W ∈ 𝓝 A₀ := hfC.preimage_mem_nhds (by simpa only [hfcenter] using hW)
  have h₂ : {A : Matrix ι ι ℂ | (1 - skewLift Hic A).det ≠ 0} ∈ 𝓝 A₀ :=
    (isOpen_compl_singleton.preimage hdenC.matrix_det).mem_nhds hnz
  obtain ⟨B, hB⟩ := (PeriodDensity.dense_matrix_map hdense).mem_nhds (inter_mem h₁ h₂)
  change embedding.mapMatrix B ∈
    (f ⁻¹' W) ∩ {A : Matrix ι ι ℂ | (1 - skewLift Hic A).det ≠ 0} at hB
  let Y := skewLift Hinv B
  have hyc : embedding.mapMatrix Y = skewLift Hic (embedding.mapMatrix B) :=
    mapMatrix_skewLift embedding hstar Hinv B
  have hyunit : IsUnit (1 - Y) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply isUnit_iff_ne_zero.mpr
    intro hzero
    apply hB.2
    rw [← hyc, ← map_one embedding.mapMatrix, ← map_sub, ← RingHom.map_det, hzero, map_zero]
  let Q := (1 + Y) * (1 - Y)⁻¹
  have hQ : star Q * H * Q = H := UnitaryCayley.cayley_unitary H Y (1 - Y)⁻¹
    (skewLift_skew H Hinv B hHi hLR hRL)
    (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hyunit))
  have hmapQ : embedding.mapMatrix Q = f (embedding.mapMatrix B) := by
    unfold Q f
    rw [map_mul, mapMatrix_inv_of_isUnit embedding _ hyunit, map_add, map_sub, map_one, hyc]
  refine ⟨embedding.mapMatrix Q, ?_, ⟨Q, hQ, rfl⟩⟩
  rw [hmapQ]
  exact hB.1

end

end Mumford.HermitianDensity
