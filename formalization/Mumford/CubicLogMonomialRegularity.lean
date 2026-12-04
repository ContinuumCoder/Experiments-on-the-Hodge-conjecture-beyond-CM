import Mumford.CubicLogDerivation
import Mathlib.Algebra.MvPolynomial.Division

/-! A Laurent monomial on the actual Newton torus extends to the affine
polynomial chart exactly when its coordinate exponents are nonnegative. -/

namespace Mumford.Cubic.Toric

open MvPolynomial

noncomputable section
set_option maxHeartbeats 2500000

private abbrev P := MvPolynomial (Fin 5) ℂ

def torusLaurentMonomial (a : Fin 29) (e : Fin 5 → ℤ) : NewtonChartTorus a :=
  (∏ i, torusCoordinateUnit a i ^ e i : (NewtonChartTorus a)ˣ).val

private theorem map_X_eq_torusCoordinateUnit (a : Fin 29) (i : Fin 5) :
    algebraMap P (NewtonChartTorus a) (X i) = (torusCoordinateUnit a i).val := by
  rw [torusCoordinateUnit,IsUnit.unit_spec]

theorem torusLaurentMonomial_natCast (a : Fin 29) (e : Fin 5 → ℕ) :
    torusLaurentMonomial a (fun i => (e i : ℤ)) =
      algebraMap P (NewtonChartTorus a) (∏ i, (X i : P) ^ e i) := by
  rw [torusLaurentMonomial,map_prod]
  change Units.coeHom _ (∏ i, torusCoordinateUnit a i ^ (e i : ℤ)) = _
  simp only [zpow_natCast, map_prod, map_pow, map_X_eq_torusCoordinateUnit]
  rfl

theorem torusLaurentMonomial_add (a : Fin 29) (e f : Fin 5 → ℤ) :
    torusLaurentMonomial a (e+f) = torusLaurentMonomial a e * torusLaurentMonomial a f := by
  rw [torusLaurentMonomial,torusLaurentMonomial,torusLaurentMonomial, ← Units.val_mul,
    ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl (fun i _ => zpow_add _ _ _)

theorem newtonChartTorus_injective (a : Fin 29) : Function.Injective (algebraMap P (NewtonChartTorus a)) := by
  apply IsLocalization.injective (M := Submonoid.powers
    (etalePolynomialBoundaryProduct (K := ℂ) (A := P) (Finset.univ : Finset (Fin 5))))
  apply powers_le_nonZeroDivisors_of_noZeroDivisors
  exact Finset.prod_ne_zero_iff.mpr fun i _ => X_ne_zero i

private theorem X_dvd_powProduct_iff (e : Fin 5 → ℕ) (i : Fin 5) :
    (X i : P) ∣ (∏ j, (X j : P) ^ e j) ↔ e i ≠ 0 := by
  rw [MvPolynomial.prod_X_pow,MvPolynomial.X_dvd_monomial]
  simp

theorem torusLaurentMonomial_mem_polynomial_iff (a : Fin 29) (e : Fin 5 → ℤ) :
    torusLaurentMonomial a e ∈ Set.range (algebraMap P (NewtonChartTorus a)) ↔ ∀ i, 0 ≤ e i := by
  constructor
  · rintro ⟨p,hp⟩ i
    by_contra hi
    let n (j : Fin 5) := (-e j).toNat
    let m (j : Fin 5) := (e j).toNat
    have hExp : e + (fun j => (n j : ℤ)) = fun j => (m j : ℤ) := by
      ext j
      have he : e j + ((-e j).toNat : ℤ) = ((e j).toNat : ℤ) := by omega
      exact he
    have hProd : p * (∏ j, (X j : P) ^ n j) = ∏ j, (X j : P) ^ m j := by
      apply newtonChartTorus_injective a
      rw [map_mul,hp, ← torusLaurentMonomial_natCast, ← torusLaurentMonomial_add,
        hExp,torusLaurentMonomial_natCast]
    have hd : (X i : P) ∣ p * (∏ j, (X j : P) ^ n j) := by
      apply dvd_mul_of_dvd_right ((X_dvd_powProduct_iff n i).mpr ?_) p
      dsimp [n]
      omega
    rw [hProd,X_dvd_powProduct_iff] at hd
    dsimp [m] at hd
    omega
  · intro h
    refine ⟨∏ i, (X i : P) ^ (e i).toNat, ?_⟩
    rw [← torusLaurentMonomial_natCast]
    congr 1
    funext i
    exact Int.toNat_of_nonneg (h i)

theorem torusMulConstant_mem_polynomial_iff (a : Fin 29) (w : NewtonChartTorus a) (c : ℂ) :
    w * algebraMap ℂ (NewtonChartTorus a) c ∈ Set.range (algebraMap P (NewtonChartTorus a)) ↔
      (c = 0 ∨ w ∈ Set.range (algebraMap P (NewtonChartTorus a))) := by
  let f := algebraMap P (NewtonChartTorus a)
  let g := algebraMap ℂ (NewtonChartTorus a)
  have hC (z : ℂ) : f (C z) = g z := (IsScalarTower.algebraMap_apply ℂ P (NewtonChartTorus a) z).symm
  constructor
  · rintro ⟨p,hp⟩
    by_cases hc : c = 0
    · exact Or.inl hc
    · right
      refine ⟨p * C c⁻¹,?_⟩
      change f (p * C c⁻¹) = w
      rw [map_mul,show f p = w * g c from hp,hC,mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, mul_one]
  · rintro (rfl | ⟨p,hp⟩)
    · exact ⟨0,by simp⟩
    · refine ⟨p * C c,?_⟩
      rw [map_mul]
      exact congrArg₂ (· * ·) hp (hC c)

#print axioms torusLaurentMonomial_mem_polynomial_iff

end
end Mumford.Cubic.Toric
