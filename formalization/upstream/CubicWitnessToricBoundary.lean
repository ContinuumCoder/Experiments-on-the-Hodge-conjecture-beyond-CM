import Mumford.CubicToricTransverse
import MumfordUpstream.CubicWitnessCorrectedEquation
import MumfordUpstream.CubicWitnessAxisChart
import OAI.AlgebraicGeometry.Resolution.Blowups.TransverseCoordinatesAtPoint

/-! Actual étale coordinates through points of the monomial charts over
the two corrected witness singularities. The strict-transform equation
and all boundary equations are among these coordinates. -/

namespace MumfordUpstream.CubicAmbientTopology

open MvPolynomial
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Resolution.Blowups

noncomputable section
set_option maxHeartbeats 3500000

abbrev ChartPolynomials := MvPolynomial (Fin 5) ℂ
abbrev BoundaryChartIndices (y : Fin 5 → ℂ) (n : ℕ) := Fin n ⊕ Option ↥(vanishingCoordinates y)

def chartPointIdeal (y : Fin 5 → ℂ) : Ideal ChartPolynomials := RingHom.ker (eval y)

instance chartPointIdeal_isPrime (y : Fin 5 → ℂ) : (chartPointIdeal y).IsPrime := RingHom.ker_isPrime (eval y)

/-- An étale coordinate system through the given complex point. Separate
variables give the strict transform and each coordinate divisor through
the point. -/
def EtaleBoundaryCoordinates (y : Fin 5 → ℂ) (P : ChartPolynomials) : Prop :=
  ∃ (i : Fin 5) (_ : y i ≠ 0)
    (f : DifferentialHypersurfaceNeighborhood.Construction.derivationNeighborhood (pderiv i) P)
    (n : ℕ)
    (φ : MvPolynomial (Fin n ⊕ Option ↥(vanishingCoordinates y)) ℂ →+* Localization.Away f)
    (η : Localization.Away f →+* (chartPointIdeal y).ResidueField),
    φ.Etale ∧
    (∀ r : ℂ, φ (C r) = algebraMap ℂ (Localization.Away f) r) ∧
    φ (X (Sum.inr none)) = algebraMap ChartPolynomials (Localization.Away f) P ∧
    (∀ j : ↥(vanishingCoordinates y),
      φ (X (Sum.inr (some j))) = algebraMap ChartPolynomials (Localization.Away f) (X j.val)) ∧
    ∀ p : ChartPolynomials,
      η (algebraMap ChartPolynomials (Localization.Away f) p) = algebraMap ChartPolynomials _ p

theorem etaleBoundaryCoordinates_of_transverse (y : Fin 5 → ℂ) (P : ChartPolynomials)
    (i : Fin 5) (hi : y i ≠ 0) (hP : eval y (pderiv i P) ≠ 0) : EtaleBoundaryCoordinates y P := by
  classical
  let B := ↥(vanishingCoordinates y)
  have hD (j k : B) : pderiv j.val (X k.val : ChartPolynomials) = if j = k then 1 else 0 := by
    by_cases h : j = k
    · subst k
      simp
    · exact (pderiv_X_of_ne (fun he => h ((Subtype.ext he).symm))).trans (if_neg h).symm
  have hEw (j : B) : pderiv i (X j.val : ChartPolynomials) = 0 :=
    pderiv_X_of_ne (fun h => hi ((mem_vanishingCoordinates y i).mp (h ▸ j.property)))
  have hq : pderiv i P ∉ chartPointIdeal y := fun h => hP (RingHom.mem_ker.mp h)
  obtain ⟨f,n,φ,η,h⟩ :=
    TransverseCoordinatesAtPoint.Construction.exists_boundary_preserving_transverse_coordinates_at_point
      (fun j : B => pderiv j.val) (fun j : B => X j.val) (pderiv i) P hD hEw (chartPointIdeal y) hq
  exact ⟨i,hi,f,n,φ,η,h⟩

theorem witnessCorrectedEquation_toricEtaleBoundary (j : Fin 2) :
    ∃ (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0)
      (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
      (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
      (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0),
      ∃ D : Fin 4 → BranchPolynomial ℂ, D 3 = 0 ∧ (∀ i, (D i).IsHomogeneous 2) ∧
        let F := witnessCorrectedEquation h₀ h₁ hA hdet j D
        ∀ (a : Fin 29) (y : Fin 5 → ℂ),
          (eval (monomialMap a y) F = extractMonomial a y * eval y (strictPolynomial a F)) ∧
          (monomialMap a y = 0 → eval y (strictPolynomial a F) = 0 →
            EtaleBoundaryCoordinates y (strictPolynomial a F)) := by
  obtain ⟨h₀,h₁,hA,hdet,hOpen⟩ := witness_complex_mem_configurationNewtonOpen
  obtain ⟨D,G,hD₀,hD,hG,hForm⟩ := actualFramedEquation_normalForm_on_open
    (witnessRows ℂ) 8 h₀ h₁ hA hdet hOpen j
  rw [witness_complex_checkedFace_eq h₀ h₁ hA hdet] at hForm
  let H := checkedFaceCoefficients ℂ
  obtain ⟨hκ,hTests⟩ := H.quarticFaceTests_of_certificate_ne_zero (checkedFaceCoefficients_certificate_ne_zero ℂ) j
  refine ⟨h₀,h₁,hA,hdet,D,hD₀,hD,?_⟩
  dsimp only
  rw [witnessCorrectedEquation,hForm]
  intro a y
  refine ⟨eval_normalized_eq_extracted_strict (H.cubic j) (H.constant j) (H.quartic j)
    hκ hTests G hG a y, ?_⟩
  intro hy hStrict
  obtain ⟨i,hi,hP⟩ := strictPolynomial_transverse_over_origin (H.cubic j) (H.constant j) (H.quartic j)
    hκ hTests G hG a y hy hStrict
  exact etaleBoundaryCoordinates_of_transverse y _ i hi hP

#print axioms witnessCorrectedEquation_toricEtaleBoundary

end
end MumfordUpstream.CubicAmbientTopology
