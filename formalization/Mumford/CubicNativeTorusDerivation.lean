import Mumford.CubicNativeLaurentCommonFrame

/-! The true Kähler derivative of a character on the common torus is
the Euler derivative in the original coordinate units. -/

namespace Mumford.Cubic

open KaehlerDifferential

noncomputable section
set_option maxHeartbeats 4000000

theorem unitLogDifferential_prod_zpow {K A ι : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (E : Finset ι) (u : ι → Aˣ) (n : ι → ℤ) :
    unitLogDifferential (K := K) (∏ i ∈ E, u i ^ n i) =
      ∑ i ∈ E, n i • unitLogDifferential (K := K) (u i) := by
  let d := unitLogDifferentialMonoidHom (K := K) (A := A)
  change Multiplicative.toAdd (d (∏ i ∈ E, u i ^ n i)) = _
  rw [map_prod]
  simp only [map_zpow,toAdd_prod,toAdd_zpow]
  rfl

namespace Toric

def characterUnit : LatticeCharacter →+ Additive LaurentRingˣ where
  toFun u := Additive.ofMul
    { val := AddMonoidAlgebra.single u 1
      inv := AddMonoidAlgebra.single (-u) 1
      val_inv := by rw [AddMonoidAlgebra.single_mul_single,add_neg_cancel,one_mul]; rfl
      inv_val := by rw [AddMonoidAlgebra.single_mul_single,neg_add_cancel,one_mul]; rfl }
  map_zero' := by
    apply Units.ext
    rfl
  map_add' u v := by
    apply Units.ext
    change AddMonoidAlgebra.single (u+v) 1 = AddMonoidAlgebra.single u 1 * AddMonoidAlgebra.single v 1
    rw [AddMonoidAlgebra.single_mul_single,one_mul]

theorem characterUnit_coordinate (k : Fin 5) :
    (characterUnit (Pi.single k 1)).toMul = originalTorusCoordinateUnit k := by
  apply Units.ext
  rfl

theorem characterUnit_eq_product (u : LatticeCharacter) :
    (characterUnit u).toMul = ∏ k, (originalTorusCoordinateUnit k) ^ u k := by
  have hU : ∑ k, u k • (Pi.single k 1 : LatticeCharacter) = u := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Pi.single_eq_of_ne (Ne.symm hij)]
    · simp
  calc
    _ = (characterUnit (∑ k, u k • (Pi.single k 1 : LatticeCharacter))).toMul := by rw [hU]
    _ = _ := by simp only [map_sum,map_zsmul,toMul_sum,toMul_zsmul,characterUnit_coordinate]

theorem native_D_character (u : LatticeCharacter) :
    D ℂ LaurentRing (AddMonoidAlgebra.single u 1) =
      (AddMonoidAlgebra.single u 1 : LaurentRing) • ∑ k, u k •
        unitLogDifferential (K := ℂ) (originalTorusCoordinateUnit k) := by
  let χ := (characterUnit u).toMul
  have hD : D ℂ LaurentRing χ.val = χ.val • unitLogDifferential (K := ℂ) χ := by
    rw [unitLogDifferential,smul_smul,Units.mul_inv,one_smul]
  dsimp only [χ] at hD
  rw [characterUnit_eq_product,unitLogDifferential_prod_zpow] at hD
  rw [← characterUnit_eq_product u] at hD
  exact hD

#print axioms native_D_character

end Toric
end
end Mumford.Cubic
