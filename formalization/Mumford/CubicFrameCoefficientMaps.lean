import Mumford.CubicFrameInitial

/-! Specialization of the framed polynomial and its coordinate correction. -/

namespace Mumford.CubicPlaneConfiguration

open MvPolynomial Mumford.CubicDivisorTransition

noncomputable section

set_option maxHeartbeats 750000

variable {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S)

private theorem map_coefficients_commute_C (A : CubicCoefficients R) :
    (A.map C).map (MvPolynomial.map (σ := Fin 4) g) = (A.map g).map C := by
  cases A
  simp [CubicCoefficients.map, LinearCoefficients.map]

theorem frameLineCoefficient_map (A : CubicCoefficients R) (p : Fin 5 → R)
    (v : Fin 4 → Fin 5 → R) (n : ℕ) :
    MvPolynomial.map g (frameLineCoefficient A p v n) =
      frameLineCoefficient (A.map g) (g ∘ p) (fun i => g ∘ v i) n := by
  change MvPolynomial.map g ((linePolynomial (A.map C) (C ∘ p) (fun j => ∑ i, C (v i j) * X i)).coeff n) = _
  rw [lineCoefficient_map, map_coefficients_commute_C]
  have hp : MvPolynomial.map (σ := Fin 4) g ∘ (C ∘ p) = C ∘ (g ∘ p) := by
    funext i
    simp
  have hv : MvPolynomial.map g ∘ (fun j => ∑ i : Fin 4, C (v i j) * X i) =
      fun j => ∑ i : Fin 4, C (g (v i j)) * X i := by
    funext j
    simp
  rw [hp, hv]
  rfl

theorem equationInFrame_map (A : CubicCoefficients R) (p : Fin 5 → R) (v : Fin 4 → Fin 5 → R) :
    MvPolynomial.map g (equationInFrame A p v) =
      equationInFrame (A.map g) (g ∘ p) (fun i => g ∘ v i) := by
  rw [equationInFrame_eq_finiteEquation, equationInFrame_eq_finiteEquation, map_finiteEquation,
    map_coefficients_commute_C]
  simp [Function.comp_apply]

theorem branchCorrection_map (D : Fin 4 → BranchPolynomial R) (Q : BranchPolynomial R) :
    MvPolynomial.map g (branchCorrection D Q) =
      branchCorrection (fun i => MvPolynomial.map g (D i)) (MvPolynomial.map g Q) := by
  have h : (MvPolynomial.map g).comp (branchCorrection D).toRingHom =
      (branchCorrection (fun i => MvPolynomial.map g (D i))).toRingHom.comp (MvPolynomial.map g) := by
    apply MvPolynomial.ringHom_ext <;> intro x <;> simp [branchCorrection]
  exact RingHom.congr_fun h Q

private theorem restrictBranchCoordinates_map (I : Finset (Fin 4)) (Q : BranchPolynomial R) :
    MvPolynomial.map g (restrictBranchCoordinates I Q) = restrictBranchCoordinates I (MvPolynomial.map g Q) := by
  have h : (MvPolynomial.map g).comp (restrictBranchCoordinates I).toRingHom =
      (restrictBranchCoordinates I).toRingHom.comp (MvPolynomial.map g) := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp [restrictBranchCoordinates]
    · intro x
      by_cases hx : x ∈ I <;> simp [restrictBranchCoordinates, hx]
  exact RingHom.congr_fun h Q

theorem pureAxisPart_map (Q : BranchPolynomial R) :
    MvPolynomial.map g (pureAxisPart Q) = pureAxisPart (MvPolynomial.map g Q) := by
  simp [pureAxisPart, restrictBranchCoordinates_map]

#print axioms frameLineCoefficient_map
#print axioms equationInFrame_map
#print axioms branchCorrection_map
#print axioms pureAxisPart_map

end

end Mumford.CubicPlaneConfiguration
