import Mumford.CubicNativeTorusDerivation
import Mumford.CubicNativeExteriorDerivative
import Mathlib.GroupTheory.Perm.Fin

/-! The actual algebraic exterior differential on the common torus
acts on the unsigned omitted logarithmic wedge by the signed Euler
derivative used in the coefficient complex. -/

namespace Mumford.Cubic.Toric

open KaehlerDifferential

noncomputable section
set_option maxHeartbeats 5000000

private abbrev R := LaurentRing

private def logCoordinateDifferential (j : Fin 5) : Ω[R⁄ℂ] :=
  unitLogDifferential (K := ℂ) (originalTorusCoordinateUnit j)

private def logOmittedWedge (k : Fin 5) : ⋀[R]^4 Ω[R⁄ℂ] :=
  exteriorPower.ιMulti R 4 (fun j => logCoordinateDifferential (k.succAbove j))

private def logVolume : ⋀[R]^5 Ω[R⁄ℂ] :=
  exteriorPower.ιMulti R 5 logCoordinateDifferential

def unsignedLaurentFourTerm (k : Fin 5) (g : LaurentRing) : ⋀[R]^4 Ω[R⁄ℂ] :=
  g • logOmittedWedge k

theorem unsignedLaurentFourTerm_eq_symbol (k : Fin 5) (g : LaurentRing) :
    unsignedLaurentFourTerm k g =
      (g * ∏ j : Fin 4, (originalTorusCoordinateUnit (k.succAbove j))⁻¹.val) •
        exteriorPower.ιMulti R 4 (fun j =>
          D ℂ R (originalTorusCoordinateUnit (k.succAbove j)).val) := by
  unfold unsignedLaurentFourTerm logOmittedWedge logCoordinateDifferential unitLogDifferential
  rw [AlternatingMap.map_smul_univ,smul_smul]

private theorem logCoordinate_mul_logOmitted (k i : Fin 5) :
    ExteriorAlgebra.ι R (logCoordinateDifferential i) * (logOmittedWedge k).val =
      if i = k then signOfOmission k • logVolume.val else 0 := by
  let v : Fin 5 → Ω[R⁄ℂ] := Fin.cons (logCoordinateDifferential i)
    (fun j => logCoordinateDifferential (k.succAbove j))
  have hv : ExteriorAlgebra.ιMulti R 5 v =
      ExteriorAlgebra.ι R (logCoordinateDifferential i) * (logOmittedWedge k).val := by
    rw [ExteriorAlgebra.ιMulti_succ_apply]
    rfl
  rw [← hv]
  by_cases hi : i = k
  · subst i
    rw [if_pos rfl]
    have h : v = logCoordinateDifferential ∘ k.cycleRange.symm := by
      funext j
      exact Fin.cases (by simp [v,Fin.cycleRange_symm_zero])
        (fun l => by simp [v,Fin.cycleRange_symm_succ]) j
    rw [h,AlternatingMap.map_perm]
    change Equiv.Perm.sign (k.cycleRange⁻¹) •
      ExteriorAlgebra.ιMulti R 5 logCoordinateDifferential = _
    rw [Equiv.Perm.sign_inv,Fin.sign_cycleRange,Units.smul_def,
      ← Int.cast_smul_eq_zsmul ℂ]
    simp [signOfOmission,logVolume]
  · rw [if_neg hi]
    obtain ⟨j,hj⟩ : i ∈ Set.range k.succAbove := by simpa using hi
    apply (ExteriorAlgebra.ιMulti R 5).map_eq_zero_of_eq v (i := 0) (j := j.succ)
    · simp [v,hj]
    · exact (Fin.succ_ne_zero j).symm

private theorem logEuler_mul_logOmitted (u : LatticeCharacter) (k : Fin 5) :
    ExteriorAlgebra.ι R (∑ i, u i • logCoordinateDifferential i) * (logOmittedWedge k).val =
      (signOfOmission k * (u k : ℂ)) • logVolume.val := by
  rw [map_sum,Finset.sum_mul,Finset.sum_eq_single k]
  · rw [map_zsmul,smul_mul_assoc,logCoordinate_mul_logOmitted,if_pos rfl,
      ← Int.cast_smul_eq_zsmul ℂ,smul_smul,mul_comm]
  · intro i _ hi
    rw [map_zsmul,smul_mul_assoc,logCoordinate_mul_logOmitted,if_neg hi,smul_zero]
  · simp

private theorem logEuler_omitted_mul_logOmitted (k : Fin 5) :
    ExteriorAlgebra.ι R (∑ j : Fin 4, (-1 : ℤ) • logCoordinateDifferential (k.succAbove j)) *
      (logOmittedWedge k).val = 0 := by
  rw [map_sum,Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_zsmul,smul_mul_assoc,logCoordinate_mul_logOmitted,if_neg (Fin.succAbove_ne _ _),smul_zero]

theorem native_D_unsignedLaurentFour_monomial (u : LatticeCharacter) (k : Fin 5) :
    nativeExteriorDerivative R 4 (unsignedLaurentFourTerm k (AddMonoidAlgebra.single u 1)) =
      intrinsicLaurentTop (AddMonoidAlgebra.single u (signOfOmission k * (u k : ℂ))) := by
  let χ := (characterUnit u).toMul
  let x (j : Fin 4) := originalTorusCoordinateUnit (k.succAbove j)
  let δ : Rˣ := ∏ j, (x j)⁻¹
  let q := χ * δ
  let dx (j : Fin 4) := D ℂ R (x j).val
  let w := exteriorPower.ιMulti R 4 dx
  have hScale : logOmittedWedge k = δ.val • w := by
    change exteriorPower.ιMulti R 4 (fun j => (x j)⁻¹.val • dx j) = δ.val • w
    rw [AlternatingMap.map_smul_univ]
    congr 1
  have hInput : unsignedLaurentFourTerm k (AddMonoidAlgebra.single u 1) = q.val • w := by
    change χ.val • logOmittedWedge k = _
    rw [hScale,smul_smul]
    rfl
  let ℓ := unitLogDifferential (K := ℂ) q
  have hDq : D ℂ R q.val = q.val • ℓ := by
    dsimp only [ℓ]
    rw [unitLogDifferential,smul_smul,Units.mul_inv,one_smul]
  have hχLog : unitLogDifferential (K := ℂ) χ = ∑ i, u i • logCoordinateDifferential i := by
    dsimp only [χ]
    rw [characterUnit_eq_product,unitLogDifferential_prod_zpow]
    rfl
  have hδLog : unitLogDifferential (K := ℂ) δ =
      ∑ j : Fin 4, (-1 : ℤ) • logCoordinateDifferential (k.succAbove j) := by
    change unitLogDifferential (K := ℂ) (∏ j, (x j)⁻¹) = _
    rw [show (∏ j, (x j)⁻¹) = ∏ j, x j ^ (-1 : ℤ) by simp,unitLogDifferential_prod_zpow]
    rfl
  have hOut :
      (nativeExteriorDerivative R 4 (unsignedLaurentFourTerm k (AddMonoidAlgebra.single u 1))).val =
        χ.val • (ExteriorAlgebra.ι R ℓ * (logOmittedWedge k).val) := by
    rw [hInput]
    change (nativeExteriorDerivative R 4 (q.val •
      exteriorPower.ιMulti R 4 (fun j => D ℂ R (x j).val))).val = _
    rw [nativeExteriorDerivative_symbol_val,hDq,map_smul,smul_mul_assoc]
    change (χ.val * δ.val) • (ExteriorAlgebra.ι R ℓ * w.val) = _
    rw [mul_smul,← mul_smul_comm, ← Submodule.coe_smul, ← hScale]
  apply Subtype.ext
  rw [hOut]
  change χ.val • (ExteriorAlgebra.ι R ℓ * (logOmittedWedge k).val) =
    (AddMonoidAlgebra.single u (signOfOmission k * (u k : ℂ)) : R) • logVolume.val
  have hEuler : ExteriorAlgebra.ι R ℓ * (logOmittedWedge k).val =
      (signOfOmission k * (u k : ℂ)) • logVolume.val := by
    dsimp only [ℓ,q]
    rw [unitLogDifferential_mul,hχLog,hδLog,map_add,add_mul,logEuler_mul_logOmitted,
      logEuler_omitted_mul_logOmitted,add_zero]
  rw [hEuler,← algebraMap_smul R (signOfOmission k * (u k : ℂ)) logVolume.val,smul_smul]
  congr 1
  change (AddMonoidAlgebra.single u (1 : ℂ)) *
      AddMonoidAlgebra.single 0 (signOfOmission k * (u k : ℂ)) = _
  rw [AddMonoidAlgebra.single_mul_single,add_zero,one_mul]

#print axioms native_D_unsignedLaurentFour_monomial

end
end Mumford.Cubic.Toric
