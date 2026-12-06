import Mumford.ProjectiveExteriorContraction
import MumfordUpstream.CubicProjectiveAmbientCharts
import MumfordUpstream.CubicProjectiveContractionEval

/-! # The contraction quotient on the intrinsic projective chart algebras -/

namespace MumfordUpstream.CubicProjectiveAmbientContraction

open CubicProjectiveEulerCharts CubicProjectiveAmbientCharts CubicProjectiveContractionEval
open Mumford.ProjectiveExteriorContraction
open Set.powersetCard

noncomputable section

private abbrev B (i : Fin 5) := (ambientChartKaehlerBasis i).exteriorPower 3

private def omittedBasisOrder (i : Fin 5) : Fin 4 ≃ Set.powersetCard (ChartIndex i) 3 :=
  (Equiv.ofBijective (chartIndexOrdered i)
    ⟨(chartIndexOrdered i).injective, chartIndexOrdered_surjective i⟩).trans (coordinateOmission i)

private theorem coefficientWedge_eq_basis (i : Fin 5) (j : Fin 4) :
    exteriorPower.ιMulti (ambientChartAlgebra i) 3
      (fun a => KaehlerDifferential.D ℂ (ambientChartAlgebra i) (ambientCoordinate i (i.succAbove (j.succAbove a)))) =
      B i (omittedBasisOrder i j) := by
  change _ = (ambientChartKaehlerBasis i).exteriorPower 3 (omitCoordinate i (chartIndexOrdered i j))
  rw [exteriorPower.basis_apply, ← ofFinEmbEquiv_affineCoordinateOmission]
  simp only [exteriorPower.ιMulti_family, Equiv.symm_apply_apply]
  apply congrArg (exteriorPower.ιMulti (ambientChartAlgebra i) 3)
  funext a
  exact (ambientChartKaehlerBasis_apply i (affineCoordinateOmission i j a)).symm

private def cofactorSign (i : Fin 5) (j : Fin 4) : ambientChartAlgebra i := (-1) ^ (i.val + j.val)

private theorem cofactorSign_squared (i : Fin 5) (j : Fin 4) :
    cofactorSign i j * cofactorSign i j = 1 := by
  unfold cofactorSign
  rw [← mul_pow]
  simp

private def cofactorCoefficient (i : Fin 5) (v : Fin 5 → ambientChartAlgebra i) (j : Fin 4) :
    ambientChartAlgebra i :=
  cofactorSign i j * (v (i.succAbove j) - ambientCoordinate i (i.succAbove j) * v i)

theorem ambientContraction_basisFormula (i : Fin 5) (v : Fin 5 → ambientChartAlgebra i) :
    coordinateContraction ℂ (ambientCoordinate i) v i =
      ∑ j : Fin 4, cofactorCoefficient i v j • B i (omittedBasisOrder i j) := by
  unfold coordinateContraction
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun z => cofactorCoefficient i v j • z) (coefficientWedge_eq_basis i j)

theorem ambientContraction_basisCoefficient (i : Fin 5) (v : Fin 5 → ambientChartAlgebra i) (j : Fin 4) :
    (B i).equivFun (coordinateContraction ℂ (ambientCoordinate i) v i) (omittedBasisOrder i j) =
      cofactorCoefficient i v j := by
  rw [ambientContraction_basisFormula, map_sum, Finset.sum_apply]
  simp only [map_smul, Pi.smul_apply, Module.Basis.equivFun_self, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ h
    simp [h]
  · simp

theorem ambientContraction_column (i : Fin 5) (j : Fin 4) :
    coordinateContraction ℂ (ambientCoordinate i) (Pi.single (i.succAbove j) 1) i =
      cofactorSign i j • B i (omittedBasisOrder i j) := by
  rw [ambientContraction_basisFormula, Finset.sum_eq_single j]
  · simp [cofactorCoefficient]
  · intro k _ h
    have hk : i.succAbove k ≠ i.succAbove j := Fin.succAbove_right_injective.ne_iff.mpr h
    simp [cofactorCoefficient, Pi.single_eq_of_ne hk]
  · simp

theorem ambientContraction_surjective (i : Fin 5) :
    Function.Surjective (coordinateContraction ℂ (ambientCoordinate i) · i) := by
  let L := coordinateContractionLinear ℂ (ambientCoordinate i) i
  change Function.Surjective L
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← (B i).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨s, rfl⟩
  obtain ⟨j, rfl⟩ := (omittedBasisOrder i).surjective s
  refine ⟨cofactorSign i j • Pi.single (i.succAbove j) 1, ?_⟩
  change coordinateContraction ℂ (ambientCoordinate i) _ i = _
  rw [coordinateContraction_smul, ambientContraction_column, smul_smul, cofactorSign_squared, one_smul]

theorem ambientContraction_eq_zero_iff (i : Fin 5) (v : Fin 5 → ambientChartAlgebra i) :
    coordinateContraction ℂ (ambientCoordinate i) v i = 0 ↔ v = v i • ambientCoordinate i := by
  have hi : ambientCoordinate i i = 1 :=
    (ambientChartAlgEquiv i).injective (by rw [ambientChartAlgEquiv_coordinate, normalizedCoordinate_self, map_one])
  constructor
  · intro h
    funext k
    by_cases hk : k = i
    · subst k
      simp [Pi.smul_apply, smul_eq_mul, hi]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq_iff.mpr hk
      have h₁ := ambientContraction_basisCoefficient i v j
      rw [h, map_zero, Pi.zero_apply] at h₁
      have hh := congrArg (fun a => cofactorSign i j * a) h₁.symm
      simp only [cofactorCoefficient, ← mul_assoc, cofactorSign_squared, one_mul, mul_zero] at hh
      exact (sub_eq_zero.mp hh).trans (mul_comm _ _)
  · intro h
    calc
      _ = coordinateContraction ℂ (ambientCoordinate i) (v i • ambientCoordinate i) i :=
        congrArg (coordinateContraction ℂ (ambientCoordinate i) · i) h
      _ = _ := by rw [coordinateContraction_smul, coordinateContraction_radial ℂ _ i hi, smul_zero]

/-- Insert the zero pivot in a vector indexed by the remaining coordinates. -/
def complementInclusion (i : Fin 5) :
    (ChartIndex i → ambientChartAlgebra i) →ₗ[ambientChartAlgebra i] (Fin 5 → ambientChartAlgebra i) where
  toFun v j := if h : j ≠ i then v ⟨j, h⟩ else 0
  map_add' u v := by funext j; by_cases h : j = i <;> simp [h]
  map_smul' a v := by funext j; by_cases h : j = i <;> simp [h]

@[simp]
theorem complementInclusion_pivot (i : Fin 5) (v : ChartIndex i → ambientChartAlgebra i) :
    complementInclusion i v i = 0 := by simp [complementInclusion]

@[simp]
theorem complementInclusion_other (i : Fin 5) (v : ChartIndex i → ambientChartAlgebra i) (j : ChartIndex i) :
    complementInclusion i v j = v j := by simp [complementInclusion, j.property]

private theorem complementInclusion_injective (i : Fin 5) : Function.Injective (complementInclusion i) := by
  intro a b h
  funext j
  simpa only [complementInclusion_other] using congrFun h j.val

def ambientComplementContraction (i : Fin 5) :
    (ChartIndex i → ambientChartAlgebra i) →ₗ[ambientChartAlgebra i] ⋀[ambientChartAlgebra i]^3 Ω[ambientChartAlgebra i⁄ℂ] :=
  (coordinateContractionLinear ℂ (ambientCoordinate i) i).comp (complementInclusion i)

theorem ambientComplementContraction_bijective (i : Fin 5) :
    Function.Bijective (ambientComplementContraction i) := by
  let x := ambientCoordinate i
  let L := coordinateContractionLinear ℂ x i
  have hi : x i = 1 :=
    (ambientChartAlgEquiv i).injective (by rw [ambientChartAlgEquiv_coordinate, normalizedCoordinate_self, map_one])
  refine ⟨?_, ?_⟩
  · intro a b h
    have hzero : L (complementInclusion i (a - b)) = 0 := by
      change ambientComplementContraction i (a - b) = 0
      rw [map_sub, h, sub_self]
    have hk := (ambientContraction_eq_zero_iff i (complementInclusion i (a - b))).mp hzero
    rw [complementInclusion_pivot, zero_smul] at hk
    apply sub_eq_zero.mp (complementInclusion_injective i (hk.trans (map_zero _).symm))
  · intro ω
    obtain ⟨v, hv⟩ := ambientContraction_surjective i ω
    let w := v - v i • x
    let z : ChartIndex i → ambientChartAlgebra i := fun j => w j
    have hz : complementInclusion i z = w := by
      funext j
      by_cases h : j = i
      · subst j
        simp [w, hi, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      · simp [complementInclusion, h, z]
    refine ⟨z, ?_⟩
    change L (complementInclusion i z) = ω
    rw [hz]
    change L (v - v i • x) = _
    rw [map_sub, map_smul]
    have hx : L x = 0 := coordinateContraction_radial ℂ x i hi
    rw [hx, smul_zero, sub_zero]
    exact hv

theorem ambientComplementContraction_columns (i : Fin 5) (v : ChartIndex i → ambientChartAlgebra i) :
    ambientComplementContraction i v =
      ∑ j : ChartIndex i, v j • coordinateContraction ℂ (ambientCoordinate i) (Pi.single j.val 1) i := by
  let L := ambientComplementContraction i
  have hv : (∑ j : ChartIndex i, v j • Pi.single j 1) = v := by
    simpa only [Pi.basisFun_equivFun, LinearEquiv.refl_apply, Pi.basisFun_apply] using
      (Pi.basisFun (ambientChartAlgebra i) (ChartIndex i)).sum_equivFun v
  have he (j : ChartIndex i) : complementInclusion i (Pi.single j 1) = Pi.single j.val 1 := by
    funext k
    by_cases hk : k = i
    · subst k
      simp [Pi.single_eq_of_ne j.property.symm]
    · simp [complementInclusion, hk, Pi.single_apply, Subtype.ext_iff]
  calc
    _ = L (∑ j : ChartIndex i, v j • Pi.single j 1) := congrArg L hv.symm
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul]
      exact congrArg (fun w => v j • coordinateContraction ℂ (ambientCoordinate i) w i) (he j)

#print axioms ambientContraction_surjective
#print axioms ambientContraction_eq_zero_iff
#print axioms ambientComplementContraction_bijective
#print axioms ambientComplementContraction_columns

end

end MumfordUpstream.CubicProjectiveAmbientContraction
