import Mumford.RankOneTorusContraction

/-! # Removing the diagonal gauge from conjugation on the two Hodge lines -/

namespace Mumford.AntidiagonalGauge

open Matrix Mumford.RankOneTorusContraction
open scoped MatrixGroups Matrix

noncomputable section

private abbrev SL₂ := SL(2, ℂ)
private abbrev Mat₂ := Matrix (Fin 2) (Fin 2) ℂ
private def twoUnit : ℂˣ := Units.mk0 (2 : ℂ) (by norm_num)
private def swapMatrix : Mat₂ := !![0, 1; 1, 0]
private def signedSwap : SL₂ := ⟨!![0, Complex.I; Complex.I, 0], by simp [Matrix.det_fin_two, Complex.I_mul_I]⟩

private theorem mulEntries (A B : Mat₂) (i j : Fin 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private theorem matrixExt {A B : Mat₂} (h₀₀ : A 0 0 = B 0 0) (h₀₁ : A 0 1 = B 0 1)
    (h₁₀ : A 1 0 = B 1 0) (h₁₁ : A 1 1 = B 1 1) : A = B := by
  ext i j
  fin_cases i <;> fin_cases j
  exacts [h₀₀, h₀₁, h₁₀, h₁₁]

/-- Intertwining the diagonal parameter 2 with its inverse already
forces the gauge to exchange the two eigenspaces. -/
theorem antidiagonal_of_intertwines_two (P : Mat₂)
    (hP : P * (diagonalUnit twoUnit).val = (diagonalUnit twoUnit⁻¹).val * P) :
    P 0 0 = 0 ∧ P 1 1 = 0 := by
  have h₀ := congrArg (fun A : Mat₂ => A 0 0) hP
  have h₁ := congrArg (fun A : Mat₂ => A 1 1) hP
  simp [mulEntries, SpecialLinearGroup.diag2_coe', twoUnit] at h₀ h₁
  constructor
  · linear_combination (2 / 3 : ℂ) * h₀
  · linear_combination (-2 / 3 : ℂ) * h₁

private theorem diagTimesSwap (z : ℂˣ) :
    (diagonalUnit z).val * swapMatrix = !![0, (z : ℂ); ((z : ℂ)⁻¹), 0] := by
  rw [SpecialLinearGroup.diag2_coe']
  apply matrixExt <;> simp [swapMatrix, mulEntries]

private theorem gauge_normalization (P : Mat₂) (hP : IsUnit P.det) (h₀ : P 0 0 = 0) (h₁ : P 1 1 = 0) :
    ∃ z : ℂˣ, ∃ c : ℂ, c ≠ 0 ∧ P = c • ((diagonalUnit z).val * swapMatrix) := by
  have hd : -(P 0 1 * P 1 0) ≠ 0 := by
    simpa [Matrix.det_fin_two, h₀, h₁] using hP.ne_zero
  have h01 : P 0 1 ≠ 0 := by intro h; simp [h] at hd
  have h10 : P 1 0 ≠ 0 := by intro h; simp [h] at hd
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (P 0 1 / P 1 0) (n := 2) (by decide)
  have hzne : z ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0)] at hz
    exact (div_ne_zero h01 h10) hz.symm
  let Z := Units.mk0 z hzne
  let c := P 1 0 * z
  refine ⟨Z, c, mul_ne_zero h10 hzne, ?_⟩
  rw [diagTimesSwap]
  have h01' : P 0 1 = c * z := by
    have h := (eq_div_iff h10).1 hz
    dsimp [c]
    linear_combination -h
  have h10' : P 1 0 = c * z⁻¹ := by
    dsimp [c]
    rw [mul_assoc, mul_inv_cancel₀ hzne, mul_one]
  apply matrixExt <;> simp [Matrix.smul_apply, Z, h₀, h₁, h01', h10']

private theorem swap_intertwines_star (a : SL₂) :
    (conjugateAndSwap a).val * swapMatrix = swapMatrix * (starRingEnd ℂ).mapMatrix a.val := by
  have h : conjugateAndSwap a * signedSwap = signedSwap * SpecialLinearGroup.map (starRingEnd ℂ) a := by
    change signedSwap * SpecialLinearGroup.map (starRingEnd ℂ) a * signedSwap⁻¹ * signedSwap = _
    simp [mul_assoc]
  have hval : (conjugateAndSwap a).val * signedSwap.val = signedSwap.val * (starRingEnd ℂ).mapMatrix a.val :=
    congrArg (fun g : SL₂ => g.val) h
  have hSwap : signedSwap.val = Complex.I • swapMatrix := by
    apply matrixExt <;> simp [signedSwap, swapMatrix]
  rw [hSwap, Matrix.mul_smul, Matrix.smul_mul] at hval
  ext i j
  exact mul_left_cancel₀ Complex.I_ne_zero (congrArg (fun M : Mat₂ => M i j) hval)

private theorem diagonal_gauge_intertwines (P : Mat₂) (hP : IsUnit P.det) (h₀ : P 0 0 = 0)
    (h₁ : P 1 1 = 0) :
    ∃ z : ℂˣ, ∀ a : SL₂,
      (diagonalUnit z * conjugateAndSwap a * (diagonalUnit z)⁻¹).val * P = P * (starRingEnd ℂ).mapMatrix a.val := by
  obtain ⟨z, c, _, rfl⟩ := gauge_normalization P hP h₀ h₁
  refine ⟨z, fun a => ?_⟩
  let d := diagonalUnit z
  let r := conjugateAndSwap a
  have h : (d * r * d⁻¹).val * d.val = d.val * r.val := by
    exact congrArg (fun g : SL₂ => g.val) (show d * r * d⁻¹ * d = d * r by simp [mul_assoc])
  rw [Matrix.mul_smul, Matrix.smul_mul]
  apply congrArg (c • ·)
  rw [← mul_assoc, h, mul_assoc, swap_intertwines_star, ← mul_assoc]

/-- If the real semilinear action in the chosen representation has any
invertible gauge exchanging the Hodge lines, conjugation by the available
diagonal torus removes that gauge from the subgroup membership statement. -/
theorem normalized_conjugation_mem (G : Subgroup SL₂) (P : Mat₂) (hUnit : IsUnit P.det)
    (hIntertwine : P * (diagonalUnit twoUnit).val = (diagonalUnit twoUnit⁻¹).val * P)
    (hT : ∀ z : ℂˣ, diagonalUnit z ∈ G)
    (hReal : ∀ a ∈ G, ∃ b ∈ G, b.val * P = P * (starRingEnd ℂ).mapMatrix a.val) :
    ∀ a ∈ G, conjugateAndSwap a ∈ G := by
  obtain ⟨h₀, h₁⟩ := antidiagonal_of_intertwines_two P hIntertwine
  obtain ⟨z, hGauge⟩ := diagonal_gauge_intertwines P hUnit h₀ h₁
  intro a ha
  obtain ⟨b, hb, hbr⟩ := hReal a ha
  let d := diagonalUnit z
  let r := conjugateAndSwap a
  have hEq : (d * r * d⁻¹).val * P = b.val * P := (hGauge a).trans hbr.symm
  have hP : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).2 hUnit
  obtain ⟨u, hu⟩ := hP
  have hc := congrArg (fun M : Mat₂ => M * (↑u⁻¹ : Mat₂)) hEq
  have hu' : P * (↑u⁻¹ : Mat₂) = 1 := by
    rw [← hu, Units.mul_inv]
  have hval : (d * r * d⁻¹).val = b.val := by
    simpa only [mul_assoc, hu', mul_one] using hc
  have he := Subtype.val_injective hval
  have he' : r = d⁻¹ * b * d := by
    rw [← he]
    simp [mul_assoc]
  change r ∈ G
  rw [he']
  exact G.mul_mem (G.mul_mem (G.inv_mem (hT z)) hb) (hT z)

#print axioms antidiagonal_of_intertwines_two
#print axioms normalized_conjugation_mem

end

end Mumford.AntidiagonalGauge
