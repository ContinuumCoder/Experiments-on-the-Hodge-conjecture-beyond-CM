import MumfordUpstream.CyclicPeriodPrimitiveUnitaryField
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-! The binary step of Hermitian classification over the primitive
deck field. The sign of the determinant is the one for the compact
curve and auxiliary Gram conventions. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open Matrix Mumford.Cubic Mumford.CyclicPeriodField
open scoped Matrix

noncomputable section

variable (b : CoverType)
private abbrev K := PrimitiveDeckField b

theorem primitiveDeck_norm_eq_star_mul (z : K b) :
    algebraMap ℚ (K b) (Algebra.norm ℚ z) = star z*z := primitiveDeck_norm b z

private theorem binary_evaluate (A : Matrix (Fin 2) (Fin 2) (K b)) (v : Fin 2 → K b) :
    star v ⬝ᵥ (A *ᵥ v) =
      star (v 0)*(A 0 0*v 0+A 0 1*v 1)+star (v 1)*(A 1 0*v 0+A 1 1*v 1) := by
  simp [dotProduct,Matrix.mulVec,Fin.sum_univ_two]

theorem primitiveHermitian_binary_completeSquare (A : Matrix (Fin 2) (Fin 2) (K b))
    (hA : A.IsHermitian) (v : Fin 2 → K b) :
    A 0 0*(star v ⬝ᵥ (A *ᵥ v)) =
      star (A 0 0*v 0+A 0 1*v 1)*(A 0 0*v 0+A 0 1*v 1)+A.det*(star (v 1)*v 1) := by
  rw [binary_evaluate,Matrix.det_fin_two,star_add,star_mul,star_mul,hA.apply 0 0,hA.apply 1 0]
  ring

/-- A nonsingular binary Hermitian form over either primitive deck
field is isotropic exactly when its negative determinant is a norm. -/
theorem primitiveHermitian_binary_isotropic_iff (A : Matrix (Fin 2) (Fin 2) (K b))
    (hA : A.IsHermitian) (hD : A.det ≠ 0) :
    (∃ v : Fin 2 → K b, v ≠ 0 ∧ star v ⬝ᵥ (A *ᵥ v) = 0) ↔
      ∃ z : K b, z ≠ 0 ∧ algebraMap ℚ (K b) (Algebra.norm ℚ z) = -A.det := by
  constructor
  · rintro ⟨v,hv,hQ⟩
    by_cases h00 : A 0 0 = 0
    · have hz : A 0 1 ≠ 0 := by
        intro hz
        exact hD (by rw [Matrix.det_fin_two,h00,hz]; simp)
      refine ⟨A 0 1,hz,?_⟩
      rw [primitiveDeck_norm_eq_star_mul,hA.apply 1 0,Matrix.det_fin_two,h00]
      ring
    · have hv₁ : v 1 ≠ 0 := by
        intro hv₁
        have ht : star (v 0)*(A 0 0*v 0)=0 := by
          have he := (binary_evaluate b A v).symm.trans hQ
          simpa only [hv₁,mul_zero,add_zero,star_zero,zero_mul] using he
        have hv₀ : v 0 = 0 := by
          rcases mul_eq_zero.mp ht with hz | hz
          · exact star_eq_zero.mp hz
          · exact (mul_eq_zero.mp hz).resolve_left h00
        apply hv
        funext j
        fin_cases j <;> assumption
      let w := A 0 0*v 0+A 0 1*v 1
      have hs : star w*w + A.det*(star (v 1)*v 1)=0 := by
        have h := primitiveHermitian_binary_completeSquare b A hA v
        rw [hQ,mul_zero] at h
        exact h.symm
      have hw : w ≠ 0 := by
        intro hw
        have h : A.det*(star (v 1)*v 1)=0 := by simpa [hw] using hs
        exact (mul_ne_zero hD (mul_ne_zero (star_ne_zero.mpr hv₁) hv₁)) h
      refine ⟨w/v 1,div_ne_zero hw hv₁,?_⟩
      rw [primitiveDeck_norm_eq_star_mul,star_div₀,div_mul_div_comm]
      apply (div_eq_iff (mul_ne_zero (star_ne_zero.mpr hv₁) hv₁)).mpr
      simpa only [neg_mul] using eq_neg_of_add_eq_zero_left hs
  · rintro ⟨z,hz,hN⟩
    by_cases h00 : A 0 0 = 0
    · let v : Fin 2 → K b := ![1,0]
      refine ⟨v,?_,?_⟩
      · intro h
        exact one_ne_zero (congrFun h 0)
      · rw [binary_evaluate]
        simp [v,h00]
    · let v : Fin 2 → K b := ![(z-A 0 1)/A 0 0,1]
      have hv₁ : v 1 = 1 := rfl
      have hv₀ : A 0 0*v 0+A 0 1*v 1 = z := by
        change A 0 0*((z-A 0 1)/A 0 0)+A 0 1*1=z
        field_simp
        ring
      refine ⟨v,?_,?_⟩
      · intro h
        exact one_ne_zero (congrFun h 1)
      · have h := primitiveHermitian_binary_completeSquare b A hA v
        have hs := (primitiveDeck_norm_eq_star_mul b z).symm.trans hN
        rw [hv₀,hv₁] at h
        simp only [star_one,mul_one,hs,neg_add_cancel] at h
        exact (mul_eq_zero.mp h).resolve_left h00

private theorem binary_zeroCorner_hyperbolic (A : Matrix (Fin 2) (Fin 2) (K b))
    (hA : A.IsHermitian) (hD : A.det ≠ 0) (h00 : A 0 0 = 0) :
    ∃ U : Matrix (Fin 2) (Fin 2) (K b), U.det ≠ 0 ∧ Uᴴ*A*U = !![0,1;1,0] := by
  let u := A 0 1
  let d := A 1 1
  have hu : u ≠ 0 := by
    intro he
    change A 0 1 = 0 at he
    exact hD (by simp [Matrix.det_fin_two,h00,he])
  have hs : star d = d := hA.apply 1 1
  have hA' : A = !![0,u;star u,d] := by
    ext i j
    fin_cases i <;> fin_cases j
    · exact h00
    · rfl
    · exact (hA.apply 1 0).symm
    · rfl
  let t := -d/(2*star u*u)
  have hUs : star u ≠ 0 := star_ne_zero.mpr hu
  have h2 : (2 : K b) ≠ 0 := by norm_num
  have ht : star t = t := by
    dsimp [t]
    rw [star_div₀,star_neg,hs,star_mul,star_mul,star_star,star_ofNat]
    congr 1
    ring
  have hDiag : t+t+(star u)⁻¹*d*u⁻¹ = 0 := by
    dsimp [t]
    field_simp [hu,hUs,h2]
    ring
  let U : Matrix (Fin 2) (Fin 2) (K b) := !![1,t;0,u⁻¹]
  have hUinv : u*u⁻¹ = 1 := mul_inv_cancel₀ hu
  have hUsinv : (star u)⁻¹*star u = 1 := inv_mul_cancel₀ hUs
  refine ⟨U,?_,?_⟩
  · rw [show U.det = u⁻¹ by simp [U,Matrix.det_fin_two_of]]
    exact inv_ne_zero hu
  · rw [hA']
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,star_inv₀,ht,hUinv,hUsinv]
    rw [add_mul,mul_assoc t u u⁻¹,hUinv,mul_one]
    linear_combination hDiag

/-- An explicit nonsingular Hermitian change of basis puts the binary
form into the normalized hyperbolic plane. -/
theorem primitiveHermitian_binary_hyperbolic_of_isotropic
    (A : Matrix (Fin 2) (Fin 2) (K b)) (hA : A.IsHermitian) (hD : A.det ≠ 0)
    (v : Fin 2 → K b) (hv : v ≠ 0) (hQ : star v ⬝ᵥ (A *ᵥ v) = 0) :
    ∃ U : Matrix (Fin 2) (Fin 2) (K b), U.det ≠ 0 ∧ Uᴴ*A*U = !![0,1;1,0] := by
  let F : Matrix (Fin 2) (Fin 2) (K b) := if v 0 = 0 then !![v 0,1;v 1,0] else !![v 0,0;v 1,1]
  have hF₀ (i : Fin 2) : F i 0 = v i := by
    by_cases h : v 0 = 0 <;> fin_cases i <;> simp [F,h]
  have hF : F.det ≠ 0 := by
    by_cases h : v 0 = 0
    · have he : v 1 ≠ 0 := by
        intro h'
        apply hv
        funext i
        fin_cases i <;> assumption
      simpa [F,h,Matrix.det_fin_two_of] using he
    · simpa [F,h,Matrix.det_fin_two_of] using h
  let B := Fᴴ*A*F
  have hB : B.IsHermitian := by
    unfold B Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hA.eq,mul_assoc]
  have hBd : B.det ≠ 0 := by
    unfold B
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_conjTranspose]
    exact mul_ne_zero (mul_ne_zero (star_ne_zero.mpr hF) hD) hF
  have hB₀ : B 0 0 = 0 := by
    have he : B 0 0 = star v ⬝ᵥ (A *ᵥ v) := by
      rw [binary_evaluate]
      simp [B, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hF₀]
      ring
    exact he.trans hQ
  obtain ⟨U,hU,hG⟩ := binary_zeroCorner_hyperbolic b B hB hBd hB₀
  refine ⟨F*U,?_ ,?_⟩
  · rw [Matrix.det_mul]
    exact mul_ne_zero hF hU
  · rw [Matrix.conjTranspose_mul,← hG]
    simp [B,mul_assoc]

theorem primitiveHermitian_binary_hyperbolic_of_negativeDetNorm
    (A : Matrix (Fin 2) (Fin 2) (K b)) (hA : A.IsHermitian) (hD : A.det ≠ 0)
    (z : K b) (hz : z ≠ 0) (hN : algebraMap ℚ (K b) (Algebra.norm ℚ z) = -A.det) :
    ∃ U : Matrix (Fin 2) (Fin 2) (K b), U.det ≠ 0 ∧ Uᴴ*A*U = !![0,1;1,0] := by
  obtain ⟨v,hv,hQ⟩ := (primitiveHermitian_binary_isotropic_iff b A hA hD).mpr ⟨z,hz,hN⟩
  exact primitiveHermitian_binary_hyperbolic_of_isotropic b A hA hD v hv hQ

#print axioms primitiveHermitian_binary_isotropic_iff
#print axioms primitiveHermitian_binary_hyperbolic_of_negativeDetNorm

end

end MumfordUpstream.CyclicPeriodCompactCurve
