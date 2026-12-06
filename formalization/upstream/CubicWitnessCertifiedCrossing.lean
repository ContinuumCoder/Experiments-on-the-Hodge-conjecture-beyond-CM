import MumfordUpstream.CubicWitnessStrictSmooth
import MumfordUpstream.CubicWitnessStrictCartier
import MumfordUpstream.CubicWitnessAffineCrossingCharts
import MumfordUpstream.AlgebraicAffineResidueSheafExactness

/-! A single choice of the two Newton corrections gives the smooth
compact strict Cartier divisor and the short exact affine residue models
at both exceptional fibres. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory MvPolynomial
open CubicAmbientTopology AlgebraicExteriorModuleSheaf
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Divisors.LineBundles
open OAI.AlgebraicGeometry.Resolution.Blowups

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2700000
set_option maxRecDepth 10000

local instance certifiedCrossingIndexOrder (y : Fin 5 → ℂ) (n : ℕ) :
    LinearOrder (BoundaryChartIndices y n) :=
  LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective

/-- The two chart equations and all their face certificates arise from
one choice of corrections for the actual compact strict transform. -/
theorem exists_witnessCertifiedNewtonEquations :
    ∃ (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
      (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
      (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
      (D : Fin 2 → Fin 4 → BranchPolynomial ℂ),
      (∀ j i, (D j i).IsHomogeneous 2) ∧
      ∀ j, ∃ κ δ : ℂ, ∃ f : NewtonAxis → Polynomial ℂ, ∃ G : MvPolynomial NewtonVariable ℂ,
        κ ≠ 0 ∧ QuarticFaceTests δ f ∧ (∀ p ∈ G.support, p .z = 0 ∧ 5 ≤ ∑ i, p i) ∧
        witnessCorrectedNewtonEquation h₀ h₁ hA hdet D j = normalizedLocalPolynomial κ δ f + G := by
  obtain ⟨h₀,h₁,hA,hdet,hOpen⟩ := witness_complex_mem_configurationNewtonOpen
  let H := checkedFaceCoefficients ℂ
  have hData (j : Fin 2) : ∃ (E : Fin 4 → BranchPolynomial ℂ) (G : MvPolynomial NewtonVariable ℂ),
      (∀ i, (E i).IsHomogeneous 2) ∧ (∀ p ∈ G.support, p .z = 0 ∧ 5 ≤ ∑ i, p i) ∧
      X NewtonVariable.z ^ 2 + rename branchToNewton
        (branchCorrection E (actualFramedBranchEquation (witnessRows ℂ) 8 h₀ h₁ hA hdet j)) =
        normalizedLocalPolynomial (H.cubic j) (H.constant j) (H.quartic j) + G := by
    obtain ⟨E,G,_,hE,hG,hF⟩ := actualFramedEquation_normalForm_on_open
      (witnessRows ℂ) 8 h₀ h₁ hA hdet hOpen j
    rw [witness_complex_checkedFace_eq h₀ h₁ hA hdet] at hF
    exact ⟨E,G,hE,hG,hF⟩
  choose D G hD hG hF using hData
  refine ⟨h₀,h₁,hA,hdet,D,hD,?_⟩
  intro j
  obtain ⟨hκ,ht⟩ := H.quarticFaceTests_of_certificate_ne_zero (checkedFaceCoefficients_certificate_ne_zero ℂ) j
  exact ⟨H.cubic j,H.constant j,H.quartic j,G j,hκ,ht,hG j,hF j⟩

/-- On the same compact strict Cartier model, both exceptional fibres have
pointed affine algebraic residue sequences with the certified strict and
exceptional equations. -/
theorem exists_witnessSmoothCartier_with_affineResidues :
    ∃ (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
      (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
      (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
      (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2),
      Smooth (witnessStrictStructure h₀ h₁ hA hdet D hD) ∧
      Cartier.IdealBundle.Cycles.HasRegularPrincipalImageIdeals
        (witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD) ∧
      ∀ (j : Fin 2) (a : Fin 29) (y : Fin 5 → ℂ),
        let F := witnessCorrectedNewtonEquation h₀ h₁ hA hdet D j
        let P := strictPolynomial a F
        monomialMap a y = 0 → eval y P = 0 →
          ∃ (i : Fin 5) (f : DifferentialHypersurfaceNeighborhood.Construction.derivationNeighborhood (pderiv i) P)
            (n : ℕ) (c : AffineCrossingData (Localization.Away f) (BoundaryChartIndices y n))
            (η : Localization.Away f →+* (chartPointIdeal y).ResidueField),
            c.g = algebraMap ChartPolynomials (Localization.Away f) P ∧
            c.t = pointBoundaryEquation (Localization.Away f) y (exceptionalBoundaryThrough a y) ∧
            (∀ p : ChartPolynomials, η (algebraMap ChartPolynomials (Localization.Away f) p) =
              algebraMap ChartPolynomials (chartPointIdeal y).ResidueField p) ∧
            ∀ q, (c.logResidueShortComplex q).ShortExact := by
  obtain ⟨h₀,h₁,hA,hdet,D,hD,hForm⟩ := exists_witnessCertifiedNewtonEquations
  refine ⟨h₀,h₁,hA,hdet,D,hD,?_,?_,?_⟩
  · apply smooth_of_closedPoint_smoothLocus
    intro w hw
    by_cases hC : ((w ≫ witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD) ≫
        (witnessCompactModification h₀ h₁ hA hdet D hD).toBase) (IsLocalRing.closedPoint ℂ) ∈
        witnessCompactPoints
    · obtain ⟨j,hj⟩ := hC
      obtain ⟨κ,δ,f,G,hκ,ht,hG,hN⟩ := hForm j
      exact witnessStrictSmoothLocus_at_center_point h₀ h₁ hA hdet D hD j κ δ f hκ ht G hG hN w hw hj.symm
    · exact witnessStrictSmoothLocus_off_centers h₀ h₁ hA hdet D hD w hw hC
  · intro x
    let : IsClosedImmersion (witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD) :=
      inferInstanceAs (IsClosedImmersion (witnessGlobalStrictParameter h₀ h₁ hA hdet D hD).imageι)
    obtain ⟨U,hU,g,hg,hK⟩ := witnessStrictIdeal_locallyRegularPrincipal h₀ h₁ hA hdet D hD hForm x
    refine ⟨U,hU,g,hg,?_⟩
    rw [← Scheme.Hom.ker_apply]
    exact hK
  · intro j a y F P hy hP
    obtain ⟨κ,δ,f,G,hκ,ht,hG,hN⟩ := hForm j
    have hT : ∃ i : Fin 5, y i ≠ 0 ∧ eval y (pderiv i P) ≠ 0 := by
      dsimp [P,F] at hP ⊢
      rw [hN] at hP ⊢
      exact strictPolynomial_transverse_over_origin κ δ f hκ ht G hG a y hy hP
    obtain ⟨i,hi,hDer⟩ := hT
    obtain ⟨k,_,f',n,c,η,hg,ht',_,hη⟩ := etaleBoundaryCoordinates_affineCrossingData_contains y P
      (exceptionalBoundaryThrough a y) (etaleBoundaryCoordinates_of_transverse y P i hi hDer)
    exact ⟨k,f',n,c,η,hg,ht',hη,c.logResidueShortComplex_shortExact⟩

#print axioms exists_witnessCertifiedNewtonEquations
#print axioms exists_witnessSmoothCartier_with_affineResidues

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
