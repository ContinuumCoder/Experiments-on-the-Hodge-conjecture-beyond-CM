import MumfordUpstream.CubicWitnessUniformHodgeIdeal
import MumfordUpstream.CubicWitnessNewtonHodgeTerms
import MumfordUpstream.CubicNewtonGermRingEquiv
import MumfordUpstream.CubicWitnessSingularPoints
import MumfordUpstream.CubicWitnessNeighborhood

/-! The analytic Newton charts start from the two same normalized
affine equations that occur in the native double-pole calculation. -/

namespace MumfordUpstream.CubicAnalyticJets

open Filter MvPolynomial
open Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.CubicDivisorTransition
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicAlgebraicAnalyticEquations
open OAI.AlgebraicGeometry.ComplexGroups.HolomorphicAlgebraicity.HolomorphicGerms.Constructions.Germs
open scoped Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem witness_unframedGerm_eq (j : Fin 2) :
    unframedMovingChartGerm (witnessRows ℂ) 8 j = witnessNewtonEquation j := by
  apply Subtype.ext
  rw [unframedMovingChartGerm, polynomialGerm_germ]
  have hEval (z : Coordinates 5) :
      eval z (unframedMovingEquation (witnessRows ℂ) 8 j) =
        (150 : ℂ)⁻¹ * witnessAffineEquation ((actualFramedCenter (witnessRows ℂ) 8 j) + z) := by
    have hCoeff : (witnessCoefficients.map C).map (eval z) = witnessCoefficients := by
      simp [witnessCoefficients, CubicCoefficients.map, LinearCoefficients.map]
    rw [unframedMovingEquation, coefficients_at_witness, map_finiteEquation, hCoeff]
    simp only [map_add, eval_C, eval_X, map_one, witnessAffineEquation, Pi.add_apply,
      scaledFiniteWitness]
    have hz : actualFramedCenter (witnessRows ℂ) 8 j 4 = 0 := by
      rw [witnessCenter_eq]
      fin_cases j <;> simp [witnessPoint0Coordinates, witnessPoint1Coordinates]
    rw [hz, zero_add, show Fin.last 4 = (4 : Fin 5) from rfl]
    ring
  fin_cases j
  · have h0 : witnessNewtonEquation (0 : Fin 2) = chartEquation0 := by simp [witnessNewtonEquation]
    change _ = (witnessNewtonEquation (0 : Fin 2)).val
    rw [h0, chartEquation0, polynomialGerm_germ]
    apply congrArg (fun f : Coordinates 5 → ℂ => (f : Germ (𝓝 (0 : Coordinates 5)) ℂ))
    funext z
    rw [hEval, witnessCenter_eq]
    simp [witnessAffineEquation, witnessPoint0Coordinates, normalizedLocalChart0,
      localChartEquation0, scaledCubicEquation, Pi.add_apply, map_ofNat]
  · have h1 : witnessNewtonEquation (1 : Fin 2) = chartEquation1 := by
      simp [witnessNewtonEquation]
    change _ = (witnessNewtonEquation (1 : Fin 2)).val
    rw [h1, chartEquation1, polynomialGerm_germ]
    apply congrArg (fun f : Coordinates 5 → ℂ => (f : Germ (𝓝 (0 : Coordinates 5)) ℂ))
    funext z
    rw [hEval, witnessCenter_eq]
    simp [witnessAffineEquation, witnessPoint1Coordinates, normalizedLocalChart1,
      localChartEquation1, scaledCubicEquation, Pi.add_apply, map_ofNat, map_neg]

/-- Two applications of analytic coordinate invariance of Hodge
ideals. The substitutions are the actual linear chart frame and the
quadratic local correction. -/
def HodgeIdealCoordinateInvariance (I : LocalHodgeIdealReadout) : Prop :=
  (∀ (Q : PlaneRows ℂ) (parameter : ℂ) (h₀ : Q.entries 0 2 ≠ 0) (h₁ : Q.entries 1 2 ≠ 0)
    (hA : (coefficients Q parameter).a5Base ≠ 0)
    (hdet : sectionChartEvaluation Q parameter h₀ h₁ hA sectionFrameDeterminant ≠ 0)
    (j : Fin 2) (f : OriginGerm 5) (k : ℕ),
    let e := movingFrameGermPullback Q parameter h₀ h₁ hA hdet j
    I (e f) k = Ideal.map e.toRingHom (I f k)) ∧
  (∀ (D : Fin 4 → BranchPolynomial ℂ) (hD : ∀ i, (D i).IsHomogeneous 2)
    (f : OriginGerm 5) (k : ℕ),
    let e := correctionGermRingEquiv D hD
    I (e f) k = Ideal.map e.toRingHom (I f k))

private theorem ideal_map_symm (e : OriginGerm 5 ≃+* OriginGerm 5) (J : Ideal (OriginGerm 5)) :
    Ideal.map e.symm.toRingHom (Ideal.map e.toRingHom J) = J := by
  rw [Ideal.map_map]
  have h : e.symm.toRingHom.comp e.toRingHom = RingHom.id _ := by
    apply RingHom.ext
    intro x
    exact e.symm_apply_apply x
  rw [h, Ideal.map_id]

private theorem originIdeal_map (e : OriginGerm 5 ≃+* OriginGerm 5) :
    Ideal.map e.toRingHom (originIdeal 5) = originIdeal 5 := by
  rw [originIdeal_eq_maximalIdeal]
  exact IsLocalRing.map_maximalIdeal_of_surjective e.toRingHom e.surjective

/-- The actual unframed equations at the moving sections have the
same two Hodge ideals throughout the certified open. -/
theorem moving_original_hodge_ideals (I : LocalHodgeIdealReadout)
    (hNewton : NewtonHodgeIdealFormula I) (hCov : HodgeIdealCoordinateInvariance I)
    (P : PlaneRows ℂ) (s : ℂ) (h₀ : P.entries 0 2 ≠ 0) (h₁ : P.entries 1 2 ≠ 0)
    (hA : (coefficients P s).a5Base ≠ 0)
    (hdet : sectionChartEvaluation P s h₀ h₁ hA sectionFrameDeterminant ≠ 0)
    (hOpen : NewtonFaceFamily.fieldPoint (framedConfigurationPoint P s h₀ h₁ hA hdet) ∈
      configurationNewtonFaces.principalOpen) (j : Fin 2) :
    I (unframedMovingChartGerm P s j) 0 = ⊤ ∧
      I (unframedMovingChartGerm P s j) 1 = originIdeal 5 := by
  obtain ⟨d, hd, hIdeal⟩ :=
    corrected_hodge_ideals_on_Newton_open I hNewton P s h₀ h₁ hA hdet hOpen j
  let a := unframedMovingChartGerm P s j
  let e := movingFrameGermPullback P s h₀ h₁ hA hdet j
  let f := correctionGermRingEquiv d hd
  have he : e a = framedChartGerm P s h₀ h₁ hA hdet j :=
    unframedMovingChartGerm_pullback P s h₀ h₁ hA hdet j
  have hCov' (k : ℕ) : I (f (e a)) k = Ideal.map f.toRingHom (Ideal.map e.toRingHom (I a k)) :=
    (hCov.2 d hd (e a) k).trans (congrArg (Ideal.map f.toRingHom)
      (hCov.1 P s h₀ h₁ hA hdet j a k))
  have hReflect (k : ℕ) (J : Ideal (OriginGerm 5)) (hf : I (f (e a)) k = J) :
      I a k = Ideal.map e.symm.toRingHom (Ideal.map f.symm.toRingHom J) := by
    have h := congrArg (fun P => Ideal.map e.symm.toRingHom (Ideal.map f.symm.toRingHom P))
      ((hCov' k).symm.trans hf)
    simpa only [ideal_map_symm] using h
  constructor
  · have h := hReflect 0 ⊤ (he.symm ▸ hIdeal.1)
    simpa only [Ideal.map_top] using h
  · have h := hReflect 1 (originIdeal 5) (he.symm ▸ hIdeal.2)
    simpa only [originIdeal_map] using h

theorem witness_original_hodge_ideals (I : LocalHodgeIdealReadout)
    (hNewton : NewtonHodgeIdealFormula I) (hCov : HodgeIdealCoordinateInvariance I) (j : Fin 2) :
    I (witnessNewtonEquation j) 0 = ⊤ ∧ I (witnessNewtonEquation j) 1 = originIdeal 5 := by
  obtain ⟨h₀,h₁,hA,hdet,hOpen⟩ := witness_complex_mem_configurationNewtonOpen
  rw [← witness_unframedGerm_eq]
  exact moving_original_hodge_ideals I hNewton hCov (witnessRows ℂ) 8 h₀ h₁ hA hdet hOpen j

#print axioms witness_unframedGerm_eq
#print axioms moving_original_hodge_ideals
#print axioms witness_original_hodge_ideals

end
end MumfordUpstream.CubicAnalyticJets
