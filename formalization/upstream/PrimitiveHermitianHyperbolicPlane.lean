import MumfordUpstream.CyclicPeriodPrimitiveUnitaryField
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-! Split a normalized hyperbolic plane from a nonsingular Hermitian
form over the primitive deck field once an isotropic vector is given. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open Matrix Mumford.Cubic Mumford.CyclicPeriodField
open scoped Matrix

noncomputable section

variable (b : CoverType) {ι : Type*} [Fintype ι] [DecidableEq ι]
private abbrev K := PrimitiveDeckField b

/-- A genuine isotropic vector in a nonsingular form extends to two
columns with the standard hyperbolic Gram matrix. -/
theorem primitiveHermitian_hyperbolic_plane_of_isotropic
    (A : Matrix ι ι (K b)) (hA : A.IsHermitian) (hD : A.det ≠ 0)
    (v : ι → K b) (hv : v ≠ 0) (hQ : star v ⬝ᵥ (A *ᵥ v) = 0) :
    ∃ S : Matrix ι (Fin 2) (K b), (∀ i, S i 0 = v i) ∧ Sᴴ*A*S = !![0,1;1,0] := by
  classical
  let h (x y : ι → K b) : K b := star x ⬝ᵥ (A *ᵥ y)
  have hvv : h v v = 0 := hQ
  let r := star v ᵥ* A
  have hr : r ≠ 0 := by
    intro he
    have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hD
    have hs := congrArg (fun x : ι → K b => x ᵥ* A⁻¹) he
    change (star v ᵥ* A) ᵥ* A⁻¹ = 0 ᵥ* A⁻¹ at hs
    rw [Matrix.vecMul_vecMul,Matrix.mul_nonsing_inv A hu,Matrix.vecMul_one,Matrix.zero_vecMul] at hs
    exact hv (star_eq_zero.mp hs)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hr
  let w : ι → K b := Pi.single j (r j)⁻¹
  have hvw : h v w = 1 := by
    change star v ⬝ᵥ (A *ᵥ w) = 1
    rw [Matrix.dotProduct_mulVec]
    change r ⬝ᵥ Pi.single j (r j)⁻¹ = 1
    rw [dotProduct_single,mul_inv_cancel₀ hj]
  have hs (x y : ι → K b) : star (h x y) = h y x := hA.star_dotProduct_mulVec_comm x y
  have hwv : h w v = 1 := by rw [← hs v w,hvw,star_one]
  have hadd (x y z : ι → K b) : h x (y-z) = h x y-h x z := by
    simp [h,Matrix.mulVec_sub,dotProduct_sub]
  have hsmul (x y : ι → K b) (c : K b) : h x (c • y)=c*h x y := by
    simp [h,Matrix.mulVec_smul,dotProduct_smul,smul_eq_mul]
  let c := h w w/2
  let w' := w-c • v
  have hc : star c=c := by simp [c,star_div₀,hs]
  have hvw' : h v w'=1 := by simp [w',hadd,hsmul,hvv,hvw]
  have hw'v : h w' v=1 := by rw [← hs v w',hvw',star_one]
  have hww' : h w w' = h w w-c := by simp [w',hadd,hsmul,hwv]
  have hw'w' : h w' w'=0 := by
    calc
      _ = star (h w' (w-c • v)) := (hs w' w').symm
      _ = star (h w' w-c) := by rw [hadd,hsmul,hw'v,mul_one]
      _ = (h w w-c)-c := by rw [star_sub,hs,hww',hc]
      _ = 0 := by dsimp [c]; ring
  let S := Matrix.of (fun i j => (![v i,w' i] : Fin 2 → K b) j)
  have hCol₀ : (fun i => S i 0) = v := rfl
  have hCol₁ : (fun i => S i 1) = w' := rfl
  have hGram (i j : Fin 2) : (Sᴴ*A*S) i j = h (fun k => S k i) (fun k => S k j) := by
    rw [Matrix.mul_assoc]
    simp [h,Matrix.mul_apply,Matrix.mulVec,dotProduct,Matrix.conjTranspose_apply]
  refine ⟨S,fun i => congrFun hCol₀ i,?_⟩
  ext i j
  rw [hGram]
  fin_cases i <;> fin_cases j
  · change h (fun i => S i 0) (fun i => S i 0) = 0
    rw [hCol₀,hvv]
  · change h (fun i => S i 0) (fun i => S i 1) = 1
    rw [hCol₀,hCol₁,hvw']
  · change h (fun i => S i 1) (fun i => S i 0) = 1
    rw [hCol₁,hCol₀,hw'v]
  · change h (fun i => S i 1) (fun i => S i 1) = 0
    rw [hCol₁,hw'w']

#print axioms primitiveHermitian_hyperbolic_plane_of_isotropic

end

end MumfordUpstream.CyclicPeriodCompactCurve
