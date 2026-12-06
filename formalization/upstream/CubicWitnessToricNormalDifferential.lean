import MumfordUpstream.CubicWitnessToricBoundary
import Mumford.CubicLogPoleNormalDifferential
import OAI.AlgebraicGeometry.Resolution.Blowups.Etale.DifferentialEquation

/-! Actual normal and logarithmic tangential derivatives in the
pointed étale charts of the corrected Newton transforms. -/

namespace MumfordUpstream.CubicAmbientTopology

open MvPolynomial
open Mumford.Cubic.Toric
open OAI.AlgebraicGeometry.Resolution.Blowups

noncomputable section
set_option maxHeartbeats 1600000

private theorem scaledEtalePartial_X {σ A : Type*} [DecidableEq σ] [CommRing A] [Algebra ℂ A]
    [Algebra (MvPolynomial σ ℂ) A] [Algebra.Etale (MvPolynomial σ ℂ) A]
    [IsScalarTower ℂ (MvPolynomial σ ℂ) A] (c : A) (j k : σ) :
    (c • Etale.DifferentialEquation.Construction.etaleRelativePartial (K := ℂ) j)
      (algebraMap (MvPolynomial σ ℂ) A (X k)) = if j = k then c else 0 := by
  rw [Derivation.smul_apply,smul_eq_mul,
    Etale.DifferentialEquation.Construction.etaleRelativePartial_algebraMap]
  by_cases hj : j = k
  · subst k
    simp
  · simp [hj,pderiv_X_of_ne (Ne.symm hj)]

private theorem exists_scaledEtalePartial {σ A : Type*} [DecidableEq σ] [CommRing A] [Algebra ℂ A]
    (φ : MvPolynomial σ ℂ →+* A) (hEt : φ.Etale)
    (hScalar : ∀ r : ℂ, φ (C r) = algebraMap ℂ A r)
    (scale : σ → A) :
    ∃ D : σ → Derivation ℂ A A, ∀ j k, D j (φ (X k)) = if j = k then scale j else 0 := by
  letI : Algebra (MvPolynomial σ ℂ) A := φ.toAlgebra
  letI : Algebra.Etale (MvPolynomial σ ℂ) A := hEt.toAlgebra
  letI : IsScalarTower ℂ (MvPolynomial σ ℂ) A :=
    IsScalarTower.of_algebraMap_eq (fun r => (hScalar r).symm)
  refine ⟨fun j => scale j • Etale.DifferentialEquation.Construction.etaleRelativePartial (K := ℂ) j, ?_⟩
  intro j k
  exact scaledEtalePartial_X (scale j) j k

/-- In the pointed étale chart, local derivatives are ordinary in the
strict-transform direction and logarithmic in every retained boundary
direction. The displayed quotient is the actual strict-transform
coordinate quotient in that chart. -/
theorem etaleBoundaryCoordinates_normalDifferential (y : Fin 5 → ℂ) (P : ChartPolynomials)
    (h : EtaleBoundaryCoordinates y P) :
    ∃ (i : Fin 5) (_ : y i ≠ 0)
      (f : DifferentialHypersurfaceNeighborhood.Construction.derivationNeighborhood (pderiv i) P)
      (n : ℕ) (D : BoundaryChartIndices y n → Derivation ℂ (Localization.Away f) (Localization.Away f)),
      let g := algebraMap ChartPolynomials (Localization.Away f) P
      (∀ j, D j g = if j = Sum.inr none then 1 else 0) ∧
      (∀ j (b : ↥(vanishingCoordinates y)), D j (algebraMap ChartPolynomials (Localization.Away f) (X b.val)) =
        if j = Sum.inr (some b) then algebraMap ChartPolynomials (Localization.Away f) (X b.val) else 0) ∧
      (∀ u : BoundaryChartIndices y n → Localization.Away f,
        Ideal.Quotient.mk (Ideal.span {g}) (normalPoleDifferential g D u) =
          -Ideal.Quotient.mk (Ideal.span {g}) (u (Sum.inr none))) ∧
      (∀ (u : BoundaryChartIndices y n → Localization.Away f) (v : Localization.Away f), ∃ b,
        normalPoleDifferential g D (Function.update u (Sum.inr none) (g * v)) = g * b ∧
        Ideal.Quotient.mk (Ideal.span {g}) b = ∑ j ∈ Finset.univ.erase (Sum.inr none),
          Ideal.Quotient.mk (Ideal.span {g}) (D j (u j))) := by
  classical
  obtain ⟨i,hi,f,n,φ,η,hEt,hScalar,hNormal,hBoundary,hPoint⟩ := h
  let A := Localization.Away f
  let σ := BoundaryChartIndices y n
  let scale (j : σ) : A := match j with
    | .inr (.some _) => φ (X j)
    | _ => 1
  obtain ⟨D,hCoordinate⟩ := exists_scaledEtalePartial φ hEt hScalar scale
  let g := algebraMap ChartPolynomials A P
  have hD (j : σ) : D j g = if j = Sum.inr none then 1 else 0 := by
    change D j (algebraMap ChartPolynomials A P) = _
    exact (congrArg (D j) hNormal.symm).trans (hCoordinate j _ |>.trans (by
      by_cases hj : j = Sum.inr none
      · subst j
        simp [scale]
      · simp [hj]))
  have hLog (j : σ) (b : ↥(vanishingCoordinates y)) :
      D j (algebraMap ChartPolynomials A (X b.val)) =
        if j = Sum.inr (some b) then algebraMap ChartPolynomials A (X b.val) else 0 := by
    exact (congrArg (D j) (hBoundary b).symm).trans ((hCoordinate j _).trans (by
      by_cases hj : j = Sum.inr (some b)
      · subst j
        simpa [scale] using hBoundary b
      · simp [hj]))
  exact ⟨i,hi,f,n,D,hD,hLog,normalPoleDifferential_residue g D (Sum.inr none) hD,
    logarithmicDifferential_residue g D (Sum.inr none) hD⟩

#print axioms etaleBoundaryCoordinates_normalDifferential

end
end MumfordUpstream.CubicAmbientTopology
