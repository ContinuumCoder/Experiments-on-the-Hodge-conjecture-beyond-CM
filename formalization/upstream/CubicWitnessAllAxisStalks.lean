import MumfordUpstream.CubicWitnessAxisGeneralCube
import MumfordUpstream.CubicWitnessRadialJet
import MumfordUpstream.QuarticAxisRoots

/-! The three original axis directions in each of the two ordinary
relative Betti stalks of the ordered witness. -/

namespace MumfordUpstream.CubicAnalyticJets

open Mumford.Cubic Mumford.CubicPlaneConfiguration
open Mumford.CubicDivisorTransition
open MumfordUpstream.CubicFacetPoleResidues

noncomputable section
set_option maxHeartbeats 2200000

/-- The same ordinary relative Betti germ detects the radial jet for
both marked sections of every Newton-certified cubic. -/
theorem moving_doublePole_radialJet_germ_ne_zero
    (P : PlaneRows ℂ) (lam : ℂ)
    (h₀ : P.entries 0 2 ≠ 0) (h₁ : P.entries 1 2 ≠ 0) (hA : (coefficients P lam).a5Base ≠ 0)
    (hdet : sectionChartEvaluation P lam h₀ h₁ hA sectionFrameDeterminant ≠ 0)
    (hOpen : NewtonFaceFamily.fieldPoint (framedConfigurationPoint P lam h₀ h₁ hA hdet) ∈
      configurationNewtonFaces.principalOpen) (j : Fin 2) :
    ∃ D : Fin 4 → BranchPolynomial ℂ, D 3 = 0 ∧ (∀ i, (D i).IsHomogeneous 2) ∧
      let F := MvPolynomial.X NewtonVariable.z ^ 2 + MvPolynomial.rename branchToNewton
        (branchCorrection D (actualFramedBranchEquation P lam h₀ h₁ hA hdet j))
      ∀ (r : ℝ) (hr : 0 < r) (N : MvPolynomial NewtonVariable ℂ),
        N.coeff 0 = 0 → N.coeff (Finsupp.single .t 1) ≠ 0 →
          sphereBoxDoublePoleRelativeGerm F N r hr ≠ 0 := by
  let H := configurationNewtonAtPoint P lam h₀ h₁ hA hdet
  have hH : H.certificate ≠ 0 := (configurationNewtonFaces.fieldPoint_mem_principalOpen _).mp hOpen
  obtain ⟨hκ,hTests⟩ := H.quarticFaceTests_of_certificate_ne_zero hH j
  obtain ⟨D,G,hD₀,hD,hG,hForm⟩ := actualFramedEquation_normalForm_on_open P lam h₀ h₁ hA hdet hOpen j
  let F := normalizedLocalPolynomial (H.cubic j) (H.constant j) (H.quartic j) + G
  refine ⟨D,hD₀,hD,?_⟩
  dsimp only
  rw [hForm]
  intro r hr N hN hJet
  exact sphereBoxDoublePoleRelativeGerm_ne_zero F N hr (fun s hs _ =>
    sphereBoxDoublePoleRelativeBettiClass_ne_zero F N s hs
      (normalized_radialJet_betti_ne_zero (H.cubic j) (H.constant j) (H.quartic j)
        hκ hTests G N hG hN hJet s hs))

/-- The closed periods of the three one-variable quartics, together
with the radial test, detect the four branch jets in the ordinary
stalk of each actual moving cubic. -/
theorem moving_doublePole_branchJet_germ_ne_zero
    (P : PlaneRows ℂ) (lam : ℂ)
    (h₀ : P.entries 0 2 ≠ 0) (h₁ : P.entries 1 2 ≠ 0) (hA : (coefficients P lam).a5Base ≠ 0)
    (hdet : sectionChartEvaluation P lam h₀ h₁ hA sectionFrameDeterminant ≠ 0)
    (hOpen : NewtonFaceFamily.fieldPoint (framedConfigurationPoint P lam h₀ h₁ hA hdet) ∈
      configurationNewtonFaces.principalOpen) (j : Fin 2)
    (hPeriods : let H := configurationNewtonAtPoint P lam h₀ h₁ hA hdet
      ∀ a, HasQuarticAxisPeriod (H.constant j) (H.quartic j a)) :
    ∃ D : Fin 4 → BranchPolynomial ℂ, D 3 = 0 ∧ (∀ i, (D i).IsHomogeneous 2) ∧
      let F := MvPolynomial.X NewtonVariable.z ^ 2 + MvPolynomial.rename branchToNewton
        (branchCorrection D (actualFramedBranchEquation P lam h₀ h₁ hA hdet j))
      ∀ (r : ℝ) (hr : 0 < r) (N : MvPolynomial NewtonVariable ℂ),
        N.coeff 0 = 0 →
          (N.coeff (Finsupp.single .t 1) ≠ 0 ∨ ∃ a : NewtonAxis, N.coeff (Finsupp.single a.coordinate 1) ≠ 0) →
          sphereBoxDoublePoleRelativeGerm F N r hr ≠ 0 := by
  let H := configurationNewtonAtPoint P lam h₀ h₁ hA hdet
  have hH : H.certificate ≠ 0 := (configurationNewtonFaces.fieldPoint_mem_principalOpen _).mp hOpen
  obtain ⟨hκ,hTests⟩ := H.quarticFaceTests_of_certificate_ne_zero hH j
  obtain ⟨D,G,hD₀,hD,hG,hForm⟩ := actualFramedEquation_normalForm_on_open P lam h₀ h₁ hA hdet hOpen j
  let F := normalizedLocalPolynomial (H.cubic j) (H.constant j) (H.quartic j) + G
  refine ⟨D,hD₀,hD,?_⟩
  dsimp only
  rw [hForm]
  intro r hr N hN hJet
  exact sphereBoxDoublePoleRelativeGerm_ne_zero F N hr (fun s hs _ =>
    sphereBoxDoublePoleRelativeBettiClass_ne_zero F N s hs (by
      by_cases hNt : N.coeff (Finsupp.single .t 1) = 0
      · obtain ⟨a,ha⟩ := hJet.resolve_left (not_not_intro hNt)
        exact normalized_axisJet_betti_ne_zero (H.cubic j) (H.constant j) (H.quartic j) a
          hκ hTests (hPeriods a) G N hG hN hNt ha s hs
      · exact normalized_radialJet_betti_ne_zero (H.cubic j) (H.constant j) (H.quartic j)
          hκ hTests G N hG hN hNt s hs))

/-- The Newton open itself supplies every closed quartic period needed
to detect the four branch coefficients in the ordinary relative germ. -/
theorem moving_doublePole_branchJet_germ_ne_zero_on_Newton_open
    (P : PlaneRows ℂ) (lam : ℂ)
    (h₀ : P.entries 0 2 ≠ 0) (h₁ : P.entries 1 2 ≠ 0) (hA : (coefficients P lam).a5Base ≠ 0)
    (hdet : sectionChartEvaluation P lam h₀ h₁ hA sectionFrameDeterminant ≠ 0)
    (hOpen : NewtonFaceFamily.fieldPoint (framedConfigurationPoint P lam h₀ h₁ hA hdet) ∈
      configurationNewtonFaces.principalOpen) (j : Fin 2) :
    ∃ D : Fin 4 → BranchPolynomial ℂ, D 3 = 0 ∧ (∀ i, (D i).IsHomogeneous 2) ∧
      let F := MvPolynomial.X NewtonVariable.z ^ 2 + MvPolynomial.rename branchToNewton
        (branchCorrection D (actualFramedBranchEquation P lam h₀ h₁ hA hdet j))
      ∀ (r : ℝ) (hr : 0 < r) (N : MvPolynomial NewtonVariable ℂ),
        N.coeff 0 = 0 →
          (N.coeff (Finsupp.single .t 1) ≠ 0 ∨ ∃ a : NewtonAxis, N.coeff (Finsupp.single a.coordinate 1) ≠ 0) →
          sphereBoxDoublePoleRelativeGerm F N r hr ≠ 0 := by
  let H := configurationNewtonAtPoint P lam h₀ h₁ hA hdet
  have hH : H.certificate ≠ 0 := (configurationNewtonFaces.fieldPoint_mem_principalOpen _).mp hOpen
  have hTests := (H.quarticFaceTests_of_certificate_ne_zero hH j).2
  exact moving_doublePole_branchJet_germ_ne_zero P lam h₀ h₁ hA hdet hOpen j (quarticFace_hasAxisPeriod hTests)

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
#print axioms moving_doublePole_radialJet_germ_ne_zero
#print axioms moving_doublePole_branchJet_germ_ne_zero
#print axioms moving_doublePole_branchJet_germ_ne_zero_on_Newton_open

end
end MumfordUpstream.CubicAnalyticJets
