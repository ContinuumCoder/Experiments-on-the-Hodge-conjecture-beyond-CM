import Mumford.CubicMovingPolynomialNormalForm

/-! The corrected defining polynomial on the two pointed affine charts. -/

namespace MumfordUpstream.CubicAmbientTopology

open MvPolynomial Mumford.Cubic Mumford.CubicPlaneConfiguration

noncomputable section

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)

def witnessCorrectedEquation (j : Fin 2) (D : Fin 4 → BranchPolynomial ℂ) : MvPolynomial NewtonVariable ℂ :=
  X NewtonVariable.z ^ 2 + rename branchToNewton
    (branchCorrection D (actualFramedBranchEquation (witnessRows ℂ) 8 h₀ h₁ hA hdet j))

end
end MumfordUpstream.CubicAmbientTopology
