import MumfordUpstream.CubicBranchLineDenominators
import MumfordUpstream.CubicProjectiveCoefficientFamily

/-! Properness of the genuine compact cubic family over a certified
line through the witness. -/

namespace MumfordUpstream.CubicAmbientTopology

open Set MvPolynomial
open Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.PolynomialQuotientsOn

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem continuous_branchLine_polynomialQuotient {S : Set ℂ} (q : CubicBranchParameter)
    (f : polynomialQuotientRing (fun s : S => branchLineFromWitness q s.val)) :
    Continuous f.val := by
  obtain ⟨p,d,h⟩ := branchLine_polynomialQuotient q f
  have hp : Continuous (fun s : S => p.eval s.val) := p.continuous.comp continuous_subtype_val
  have hd : Continuous (fun s : S => d.eval s.val) := d.continuous.comp continuous_subtype_val
  exact (hp.div hd (fun s => (h s).1)).congr (fun s => (h s).2.symm)

private abbrev lineCoefficients (q : CubicBranchParameter) (s : ℂ) :=
  coefficients (branchLineFromWitness q s).rows (branchLineFromWitness q s).gamma

/-- The total analytic cubic, realized in its fixed compact ambient bundle. -/
def cubicWitnessLineTotal (q : CubicBranchParameter) (S : Set ℂ) : Set (S × CompactAmbient) :=
  {w | w.2 ∈ cubicAnalyticLocus (lineCoefficients q w.1.val)}

def cubicWitnessLineProjection (q : CubicBranchParameter) (S : Set ℂ) : cubicWitnessLineTotal q S → S :=
  fun z => z.val.1

theorem branchLine_totalCubic_isProperMap
    {S : Set ℂ} (q : CubicBranchParameter)
    (hGood : ∀ s ∈ S, Function.Injective (branchLineFromWitness q s).points ∧
      (branchLineFromWitness q s).toPlaneParameter ∈ certifiedCubicPlaneParameters) :
    IsProperMap (cubicWitnessLineProjection q S) := by
  let a (s : S) := branchLineFromWitness q s.val
  have hCert (s : S) : (a s).toPlaneParameter ∈ certifiedCubicPlaneParameters :=
    (hGood s.val s.property).2
  choose h₀ h₁ hA hdet _hOpen using hCert
  let u (s : S) := framedConfigurationPoint (a s).rows (a s).gamma (h₀ s) (h₁ s) (hA s) (hdet s)
  have hCont : Continuous (fun s : S => cubicCoefficientCoordinates (lineCoefficients q s.val)) := by
    apply continuous_pi
    intro i
    let f : polynomialQuotientRing a :=
      ⟨fun s => u s (coefficientCoordinates framedCoefficients i),
        framedConfigurationPoint_isPolynomialQuotient a (fun s => (hGood s.val s.property).1) h₀ h₁ hA hdet _⟩
    have hEq (s : S) : f.val s = cubicCoefficientCoordinates (lineCoefficients q s.val) i := by
      change u s (coefficientCoordinates framedCoefficients i) = coefficientCoordinates
        (coefficients (a s).rows (a s).gamma) i
      rw [← coefficientCoordinates_map, framedConfigurationPoint_coefficients _ _ _ _ _ _]
    exact (continuous_branchLine_polynomialQuotient q f).congr hEq
  exact cubicAnalyticFamily_isProperMap (fun s : S => lineCoefficients q s.val) hCont

#print axioms branchLine_totalCubic_isProperMap

end
end MumfordUpstream.CubicAmbientTopology

