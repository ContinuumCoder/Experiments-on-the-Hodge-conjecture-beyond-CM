import MumfordUpstream.CubicWitnessAxisGeneralCube
import MumfordUpstream.CubicWitnessRadialJet

/-! The three original axis directions in each of the two ordinary
relative Betti stalks of the ordered witness. -/

namespace MumfordUpstream.CubicAnalyticJets

open Mumford.Cubic Mumford.CubicPlaneConfiguration

noncomputable section
set_option maxHeartbeats 2200000

/-- A nonzero first jet in the branch variables gives a nonzero ordinary
relative germ. The radial and all three axis tests use one correction at
each actual singular point. -/
theorem witness_doublePole_branchJet_germ_ne_zero (j : Fin 2) :
    ∃ (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0)
      (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
      (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
      (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0),
      ∃ D : Fin 4 → BranchPolynomial ℂ, D 3 = 0 ∧ (∀ i, (D i).IsHomogeneous 2) ∧
        let F := MvPolynomial.X NewtonVariable.z ^ 2 + MvPolynomial.rename branchToNewton
          (branchCorrection D (actualFramedBranchEquation (witnessRows ℂ) 8 h₀ h₁ hA hdet j))
        ∀ (r : ℝ) (hr : 0 < r) (N : MvPolynomial NewtonVariable ℂ),
          N.coeff 0 = 0 →
            (N.coeff (Finsupp.single .t 1) ≠ 0 ∨ ∃ a : NewtonAxis, N.coeff (Finsupp.single a.coordinate 1) ≠ 0) →
              sphereBoxDoublePoleRelativeGerm F N r hr ≠ 0 := by
  obtain ⟨h₀,h₁,hA,hdet,hOpen⟩ := witness_complex_mem_configurationNewtonOpen
  obtain ⟨D,G,hD₀,hD,hG,hForm⟩ := actualFramedEquation_normalForm_on_open
    (witnessRows ℂ) 8 h₀ h₁ hA hdet hOpen j
  rw [witness_complex_checkedFace_eq h₀ h₁ hA hdet] at hForm
  let H := checkedFaceCoefficients ℂ
  let F := normalizedLocalPolynomial (H.cubic j) (H.constant j) (H.quartic j) + G
  refine ⟨h₀,h₁,hA,hdet,D,hD₀,hD,?_⟩
  dsimp only
  rw [hForm]
  intro r hr N hN hJet
  exact sphereBoxDoublePoleRelativeGerm_ne_zero F N hr (fun s hs _ =>
    sphereBoxDoublePoleRelativeBettiClass_ne_zero F N s hs (by
      by_cases hNt : N.coeff (Finsupp.single .t 1) = 0
      · obtain ⟨a,ha⟩ := hJet.resolve_left (not_not_intro hNt)
        exact normalizedWitness_axisJet_betti_ne_zero j a G N hG hN hNt ha s hs
      · exact normalizedWitness_radialJet_betti_ne_zero j G N hG hN hNt s hs))

#print axioms witness_doublePole_branchJet_germ_ne_zero

end
end MumfordUpstream.CubicAnalyticJets
