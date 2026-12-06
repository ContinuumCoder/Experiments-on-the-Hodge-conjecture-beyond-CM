import Mumford.ProjectiveVolumeContraction
import MumfordUpstream.CubicProjectiveEulerCharts

/-! # Evaluating the projective contraction in affine Kähler coordinates -/

namespace MumfordUpstream.CubicProjectiveContractionEval

open MvPolynomial Set Set.powersetCard
open CubicProjectiveEulerCharts Mumford.ProjectiveVolumeContraction

noncomputable section

def chartIndexOrdered (i : Fin 5) : Fin 4 ↪o ChartIndex i where
  toFun j := ⟨i.succAbove j, Fin.succAbove_ne i j⟩
  inj' _ _ h := Fin.succAbove_right_injective (congrArg Subtype.val h)
  map_rel_iff' := (Fin.succAboveOrderEmb i).map_rel_iff'

theorem chartIndexOrdered_surjective (i : Fin 5) :
    Function.Surjective (chartIndexOrdered i) := by
  intro j
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq_iff.mpr j.property
  exact ⟨k, Subtype.ext hk⟩

def affineCoordinateOmission (i : Fin 5) (j : Fin 4) : Fin 3 ↪o ChartIndex i :=
  (Fin.succAboveOrderEmb j).trans (chartIndexOrdered i)

theorem ofFinEmbEquiv_affineCoordinateOmission (i : Fin 5) (j : Fin 4) :
    ofFinEmbEquiv (affineCoordinateOmission i j) = omitCoordinate i (chartIndexOrdered i j) := by
  apply Subtype.ext
  ext z
  obtain ⟨k, rfl⟩ := chartIndexOrdered_surjective i z
  change (chartIndexOrdered i k) ∈ ofFinEmbEquiv (affineCoordinateOmission i j) ↔
    chartIndexOrdered i k ∈ Finset.univ.erase (chartIndexOrdered i j)
  rw [mem_ofFinEmbEquiv_iff_mem_range, Finset.mem_erase]
  have h₁ : (chartIndexOrdered i k) ∈ range (affineCoordinateOmission i j) ↔ k ≠ j := by
    change (∃ a : Fin 3, chartIndexOrdered i (j.succAbove a) = chartIndexOrdered i k) ↔ _
    simp only [(chartIndexOrdered i).injective.eq_iff, Fin.exists_succAbove_eq_iff]
  simp only [h₁, (chartIndexOrdered i).injective.ne_iff, Finset.mem_univ, and_true]

private theorem contractionParity_chartIndexOrdered (i : Fin 5) (j : Fin 4) :
    contractionParity i (chartIndexOrdered i j) = i.val + j.val := by
  fin_cases i <;> fin_cases j <;> decide

abbrev ChartDerivation (i : Fin 5) := Derivation ℂ (ChartPolynomial i) (ChartPolynomial i)

def chartThreeFormEvaluation (i : Fin 5) (D : Fin 3 → ChartDerivation i) :
    ⋀[ChartPolynomial i]^3 Ω[ChartPolynomial i⁄ℂ] →ₗ[ChartPolynomial i] ChartPolynomial i :=
  exteriorPower.pairingDual (ChartPolynomial i) Ω[ChartPolynomial i⁄ℂ] 3
    (exteriorPower.ιMulti (ChartPolynomial i) 3 (fun q => (D q).liftKaehlerDifferential))

private def tangentAt (i : Fin 5) (D : ChartDerivation i) : Fin 5 → ChartPolynomial i :=
  fun a => D (normalizedCoordinate i a)

private theorem tangentAt_pivot (i : Fin 5) (D : ChartDerivation i) : tangentAt i D i = 0 := by
  simp [tangentAt, normalizedCoordinate]

private theorem evaluation_apply_omission (i : Fin 5) (D : Fin 3 → ChartDerivation i) (j : Fin 4) :
    chartThreeFormEvaluation i D
      ((KaehlerDifferential.mvPolynomialBasis ℂ (ChartIndex i)).exteriorPower 3
        (omitCoordinate i (chartIndexOrdered i j))) =
      (tangentMinor (tangentAt i (D 0)) (tangentAt i (D 1)) (tangentAt i (D 2)) i j).det := by
  unfold chartThreeFormEvaluation
  rw [exteriorPower.basis_apply, ← ofFinEmbEquiv_affineCoordinateOmission]
  simp only [exteriorPower.ιMulti_family, Equiv.symm_apply_apply, exteriorPower.pairingDual_ιMulti_ιMulti]
  apply congrArg Matrix.det
  apply Matrix.ext
  intro a b
  change (D b).liftKaehlerDifferential
      (KaehlerDifferential.mvPolynomialBasis ℂ (ChartIndex i) (affineCoordinateOmission i j a)) = _
  rw [KaehlerDifferential.mvPolynomialBasis_apply, Derivation.liftKaehlerDifferential_comp_D]
  fin_cases b <;>
    simp [tangentAt, tangentMinor, normalizedCoordinate, affineCoordinateOmission, chartIndexOrdered] <;> rfl

/-- Evaluating the affine Euler–three-form comparison on three native
derivations is exactly contraction by the ambient five-vector volume. -/
theorem chartEulerComparison_evaluation (i : Fin 5) (D : Fin 3 → ChartDerivation i)
    (v : Fin 5 → ChartPolynomial i) :
    chartThreeFormEvaluation i D
      (chartEulerCokernelEquivThreeForms i (Submodule.Quotient.mk v)) =
    volume (normalizedCoordinate i) v (tangentAt i (D 0)) (tangentAt i (D 1)) (tangentAt i (D 2)) := by
  let V := chartEulerCokernelEquivThreeForms i (Submodule.Quotient.mk v)
  let B := (KaehlerDifferential.mvPolynomialBasis ℂ (ChartIndex i)).exteriorPower 3
  let q := Equiv.ofBijective (chartIndexOrdered i)
    ⟨(chartIndexOrdered i).injective, chartIndexOrdered_surjective i⟩
  let e := q.trans (coordinateOmission i)
  have hB : (∑ j : Fin 4, B.equivFun V (e j) • B (e j)) = V := by
    exact (Equiv.sum_comp e (fun k => B.equivFun V k • B k)).trans (B.sum_equivFun V)
  change chartThreeFormEvaluation i D V = _
  rw [← hB, map_sum,
    volume_chart_cofactors _ _ _ _ _ i (by simp [normalizedCoordinate])
      (tangentAt_pivot i _) (tangentAt_pivot i _) (tangentAt_pivot i _)]
  apply Finset.sum_congr rfl
  intro j _
  have hcoeff := chartEulerCokernelEquivThreeForms_coeff i v (chartIndexOrdered i j)
  change chartThreeFormEvaluation i D
      (B.equivFun V (omitCoordinate i (chartIndexOrdered i j)) • B (omitCoordinate i (chartIndexOrdered i j))) = _
  rw [map_smul, hcoeff, evaluation_apply_omission, smul_eq_mul, alternatingSign,
    contractionParity_chartIndexOrdered]
  have hne : i.succAbove j ≠ i := Fin.succAbove_ne i _
  simp only [normalizedCoordinate, dite_eq_right hne]
  rfl

#print axioms chartEulerComparison_evaluation

end

end MumfordUpstream.CubicProjectiveContractionEval
