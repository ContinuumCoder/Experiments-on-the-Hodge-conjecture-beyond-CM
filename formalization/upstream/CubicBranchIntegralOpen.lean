import MumfordUpstream.CubicWitnessBranchLines
import MumfordUpstream.CubicWitnessIrreducible
import Mumford.PolynomialQuotientRing

/-! The chart irreducibility tests hold on one absolute principal
open containing the reference period. -/

namespace MumfordUpstream.CubicAmbientTopology

open Set MvPolynomial
open Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.PolynomialQuotientsOn
open Mumford.CubicDivisorTransition
open MumfordUpstream.CubicWitnessIrreducible MumfordUpstream.CubicAlgebraicAnalyticEquations

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private abbrev Good := {t : CubicBranchParameter // Function.Injective t.points ∧
  t.toPlaneParameter ∈ certifiedCubicPlaneParameters}

private theorem branchIrreducibilityTest_isPolynomialQuotient (b : Bool) :
    IsPolynomialQuotient (Subtype.val : Good → CubicBranchParameter)
      (fun t => cubicIrreducibilityTest (coefficients t.val.rows t.val.gamma) b) := by
  let a : Good → CubicBranchParameter := Subtype.val
  have hC (s : Good) : (a s).toPlaneParameter ∈ certifiedCubicPlaneParameters := s.property.2
  choose h₀ h₁ hA hdet _hOpen using hC
  let u (s : Good) := framedConfigurationPoint (a s).rows (a s).gamma (h₀ s) (h₁ s) (hA s) (hdet s)
  let e := liftQuotientEvaluation a u
    (framedConfigurationPoint_isPolynomialQuotient a (fun s => s.property.1) h₀ h₁ hA hdet)
  let A := framedCoefficients.map e
  let B := if b then infinityEquation A 1 0 1 0 0 0 else finiteEquation A 1 0 1 0 0 0
  have hA' (s : Good) : A.map (quotientEvaluation a s) = coefficients (a s).rows (a s).gamma := by
    rw [← framedConfigurationPoint_coefficients (a s).rows (a s).gamma (h₀ s) (h₁ s) (hA s) (hdet s)]
    have he (c : FrameChart) : quotientEvaluation a s (e c) = u s c := rfl
    change (framedCoefficients.map e).map (quotientEvaluation a s) = framedCoefficients.map (u s)
    cases framedCoefficients
    simp only [CubicCoefficients.map,LinearCoefficients.map,he]
  have hB (s : Good) : B.val s = cubicIrreducibilityTest (coefficients (a s).rows (a s).gamma) b := by
    change quotientEvaluation a s B = _
    cases b
    · simp only [B,cubicIrreducibilityTest,Bool.false_eq_true,ite_false]
      rw [map_finiteEquation,hA']
      simp only [map_one,map_zero]
    · simp only [B,cubicIrreducibilityTest,ite_true]
      rw [map_infinityEquation,hA']
      simp only [map_one,map_zero]
  exact (funext hB) ▸ B.property

/-- Both irreducibility tests and Newton certification are detected
on a single principal open, which contains the reference period. -/
theorem exists_branchIntegralNewton_principalOpen :
    ∃ d : MvPolynomial CubicBranchParameterIndex ℂ, eval cubicWitnessBranchParameter d ≠ 0 ∧
      ∀ t : CubicBranchParameter, eval t d ≠ 0 ↔
        Function.Injective t.points ∧ t.toPlaneParameter ∈ certifiedCubicPlaneParameters ∧
          ∀ b, cubicIrreducibilityTest (coefficients t.rows t.gamma) b ≠ 0 := by
  obtain ⟨c,hc⟩ := exists_polynomial_detecting_branchNewtonCertification
  obtain ⟨p,hp⟩ := (branchIrreducibilityTest_isPolynomialQuotient false).nonzero_iff_polynomial
  obtain ⟨r,hr⟩ := (branchIrreducibilityTest_isPolynomialQuotient true).nonzero_iff_polynomial
  have h (t : CubicBranchParameter) : eval t (c*p*r) ≠ 0 ↔
      Function.Injective t.points ∧ t.toPlaneParameter ∈ certifiedCubicPlaneParameters ∧
        ∀ b, cubicIrreducibilityTest (coefficients t.rows t.gamma) b ≠ 0 := by
    simp only [map_mul,mul_ne_zero_iff]
    constructor
    · rintro ⟨⟨hC,hp'⟩,hr'⟩
      let u : Good := ⟨t,(hc t).mp hC⟩
      refine ⟨u.property.1,u.property.2,?_⟩
      intro b
      cases b
      · exact (hp u).mpr hp'
      · exact (hr u).mpr hr'
    · rintro ⟨hP,hC,hTest⟩
      let u : Good := ⟨t,hP,hC⟩
      exact ⟨⟨(hc t).mpr u.property,(hp u).mp (hTest false)⟩,(hr u).mp (hTest true)⟩
  obtain ⟨U,_,hW,hGood⟩ := exists_open_branchTwoSectionNeighborhood
  refine ⟨c*p*r,(h _).mpr ⟨(hGood _ hW).1,(hGood _ hW).2.1,fun b => ?_⟩,h⟩
  have hA : coefficients cubicWitnessBranchParameter.rows cubicWitnessBranchParameter.gamma =
      witnessCoefficients := by
    change coefficients cubicWitnessBranchParameter.toPlaneParameter.rows cubicWitnessBranchParameter.toPlaneParameter.2 = _
    rw [cubicWitnessBranchParameter_toPlane]
    exact coefficients_at_witness
  rw [hA]
  exact witness_cubicIrreducibilityTest_ne_zero b

/-- Intersecting with the absolute two-section locus gives a nonempty
principal open with all the fibre hypotheses needed for support. -/
theorem exists_branchIntegralTwoSection_Newton_principalOpen :
    ∃ d : MvPolynomial CubicBranchParameterIndex ℂ, d ≠ 0 ∧
      ∀ t : CubicBranchParameter, eval t d ≠ 0 →
        Function.Injective t.points ∧ t.toPlaneParameter ∈ certifiedCubicPlaneParameters ∧
        cubicProjectiveJacobianLocus (coefficients t.rows t.gamma) = range (movingSectionAmbientPoint t.rows t.gamma) ∧
        ∀ b, cubicIrreducibilityTest (coefficients t.rows t.gamma) b ≠ 0 := by
  obtain ⟨c,hc,hC⟩ := exists_branchIntegralNewton_principalOpen
  obtain ⟨d,hd,hD⟩ := exists_absolute_branchTwoSection_Newton_principalOpen
  refine ⟨d*c,mul_ne_zero hd (fun he => hc (he ▸ map_zero _)),fun t ht => ?_⟩
  rw [map_mul,mul_ne_zero_iff] at ht
  exact ⟨(hD t ht.1).1,(hD t ht.1).2.1,(hD t ht.1).2.2,((hC t).mp ht.2).2.2⟩

#print axioms exists_branchIntegralNewton_principalOpen
#print axioms exists_branchIntegralTwoSection_Newton_principalOpen

end
end MumfordUpstream.CubicAmbientTopology
