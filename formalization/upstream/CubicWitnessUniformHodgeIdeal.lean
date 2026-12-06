import MumfordUpstream.CubicWitnessNewtonHodgeApplicability
import MumfordUpstream.CubicAnalyticNewton
import MumfordUpstream.CubicNativeMovingIsolation

/-! The uniform Newton Hodge-ideal formula is used on the literal
corrected equations at the two singular points. -/

namespace MumfordUpstream.CubicAnalyticJets

open Filter MvPolynomial
open Mumford.Cubic Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.ComplexGroups.HolomorphicAlgebraicity.HolomorphicGerms.Constructions.Germs
open scoped Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

/-- The analytic local Hodge ideals of the reduced hypersurface
defined by a germ, read in the native local ring. -/
abbrev LocalHodgeIdealReadout := OriginGerm 5 → ℕ → Ideal (OriginGerm 5)

/-- Jung, Kim, Saito and Yoon, Corollary 2.8, through order one for
all equations with the certified compact Newton boundary and the
indicated coordinate order. -/
def NewtonHodgeIdealFormula (I : LocalHodgeIdealReadout) : Prop :=
  ∀ E : MvPolynomial NewtonVariable ℂ, HasCertifiedCompactNewtonBoundary E →
    let f := polynomialGerm 5 (rename newtonAnalyticIndex E)
    I f 0 = analyticShiftedNewtonIdeal 4 ∧ I f 1 = analyticDoublePoleNewtonIdeal f

private theorem certifiedGerm_mem_originIdeal_sq (E : MvPolynomial NewtonVariable ℂ)
    (hE : HasCertifiedCompactNewtonBoundary E) :
    polynomialGerm 5 (rename newtonAnalyticIndex E) ∈ (originIdeal 5)^2 := by
  have hValue : eval (0 : NewtonVariable → ℂ) E = 0 := by
    rw [eval_zero, constantCoeff_eq]
    by_contra h
    have hSupport : 0 ∈ E.support := mem_support_iff.mpr h
    let w (_ : NewtonVariable) : ℝ := 1
    have hw (i : NewtonVariable) : 0 < w i := zero_lt_one
    have hMin : newtonMinimum w ≤ 0 := by
      simpa only [map_zero] using (hE.2.1 w hw).1 0 hSupport
    exact (not_le_of_gt (newtonMinimum_supporting hw).positive) hMin
  have hDeriv : ∀ i, eval (0 : NewtonVariable → ℂ) (pderiv i E) = 0 :=
    (hE.2.2.self_of_nhds).mpr rfl
  apply (mem_originIdeal_sq_iff _).mpr
  constructor
  · rw [mem_originIdeal, polynomialGerm_value, eval_rename]
    exact hValue
  · intro i
    obtain ⟨j, rfl⟩ := newtonAnalyticIndex.surjective i
    rw [polynomialGerm_derivative, pderiv_rename newtonAnalyticIndex.injective, eval_rename]
    exact hDeriv j

/-- Every parameter on the certified open has the same two Hodge
ideals in its actual corrected Newton coordinates. -/
theorem corrected_hodge_ideals_on_Newton_open
    (I : LocalHodgeIdealReadout) (hI : NewtonHodgeIdealFormula I)
    (P : PlaneRows ℂ) (s : ℂ) (h₀ : P.entries 0 2 ≠ 0) (h₁ : P.entries 1 2 ≠ 0)
    (hA : (coefficients P s).a5Base ≠ 0)
    (hdet : sectionChartEvaluation P s h₀ h₁ hA sectionFrameDeterminant ≠ 0)
    (hOpen : NewtonFaceFamily.fieldPoint (framedConfigurationPoint P s h₀ h₁ hA hdet) ∈
      configurationNewtonFaces.principalOpen) (j : Fin 2) :
    ∃ (D : Fin 4 → BranchPolynomial ℂ) (hD : ∀ i, (D i).IsHomogeneous 2),
      let f := correctionGermPullback D hD (framedChartGerm P s h₀ h₁ hA hdet j)
      I f 0 = ⊤ ∧ I f 1 = originIdeal 5 := by
  let N := configurationNewtonAtPoint P s h₀ h₁ hA hdet
  have hCert : N.certificate ≠ 0 := (configurationNewtonFaces.fieldPoint_mem_principalOpen
    (framedConfigurationPoint P s h₀ h₁ hA hdet)).mp hOpen
  obtain ⟨hκ,hTests⟩ := N.quarticFaceTests_of_certificate_ne_zero hCert j
  obtain ⟨D,G,hD,_,hG,hf⟩ := framedChartGerm_newton_on_open P s h₀ h₁ hA hdet hOpen j
  let E := normalizedLocalPolynomial (N.cubic j) (N.constant j) (N.quartic j) + G
  have hE : HasCertifiedCompactNewtonBoundary E :=
    normalizedRemainder_has_fixedNewtonBoundary _ _ _ hκ hTests G hG
  have hPoly : correctionGermPullback D hD
      (framedChartGerm P s h₀ h₁ hA hdet j) =
      polynomialGerm 5 (rename newtonAnalyticIndex E) := by
    refine hf.trans ?_
    congr 2
    apply congrArg (fun g : NewtonVariable → Fin 5 =>
      (rename g : MvPolynomial NewtonVariable ℂ →ₐ[ℂ] MvPolynomial (Fin 5) ℂ))
    funext i
    cases i <;> rfl
  obtain ⟨hzero, hone⟩ := hI E hE
  refine ⟨D, hD, ?_⟩
  dsimp only
  rw [hPoly, hzero, hone, analyticShiftedNewtonIdeal_one,
    analyticDoublePoleNewtonIdeal_eq_originIdeal (certifiedGerm_mem_originIdeal_sq E hE)]
  exact ⟨rfl, rfl⟩

/-- The witness belongs to the certified open used by the moving
coordinate calculation. -/
theorem witness_corrected_hodge_ideals_of_Newton_formula
    (I : LocalHodgeIdealReadout) (hI : NewtonHodgeIdealFormula I) :
    ∃ (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
      (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
      (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0),
      ∀ j : Fin 2, ∃ (D : Fin 4 → BranchPolynomial ℂ)
        (hD : ∀ i, (D i).IsHomogeneous 2),
        let f := correctionGermPullback D hD
          (framedChartGerm (witnessRows ℂ) 8 h₀ h₁ hA hdet j)
        I f 0 = ⊤ ∧ I f 1 = originIdeal 5 := by
  obtain ⟨h₀,h₁,hA,hdet,hOpen⟩ := witness_complex_mem_configurationNewtonOpen
  exact ⟨h₀,h₁,hA,hdet,corrected_hodge_ideals_on_Newton_open I hI
    (witnessRows ℂ) 8 h₀ h₁ hA hdet hOpen⟩

#print axioms corrected_hodge_ideals_on_Newton_open
#print axioms witness_corrected_hodge_ideals_of_Newton_formula

end
end MumfordUpstream.CubicAnalyticJets
