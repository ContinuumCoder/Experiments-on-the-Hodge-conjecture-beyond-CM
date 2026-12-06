import MumfordUpstream.CubicWitnessGlobalLogForms
import MumfordUpstream.AlgebraicCartierRegularLogInclusion
import MumfordUpstream.AlgebraicExteriorToPushforward

/-! The comparison from ordinary forms on the original projective
bundle to logarithmic forms on its actual compact modification. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory
open CubicAlgebraicAmbient CubicAlgebraicFormsModel AlgebraicExteriorModuleSheaf
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev M := witnessCompactModification h₀ h₁ hA hdet D hD
private abbrev X : Over complexBase := Over.mk ((M h₀ h₁ hA hdet D hD).toBase ≫ cubicAmbientToComplex)
private abbrev p : X h₀ h₁ hA hdet D hD ⟶ cubicAmbientOverComplex :=
  Over.homMk (M h₀ h₁ hA hdet D hD).toBase rfl

/-- Ordinary algebraic forms on the original ambient space pull back
to the logarithmic forms along the actual reduced exceptional divisor. -/
def witnessCompactOrdinaryToExceptionalLogPushforward (q : ℕ) :
    exteriorModuleSheaf cubicAmbientOverComplex q ⟶
      (Scheme.Modules.pushforward (M h₀ h₁ hA hdet D hD).toBase).obj
        (witnessCompactExceptionalLogForms h₀ h₁ hA hdet D hD q) := by
  let g := p h₀ h₁ hA hdet D hD
  let E := (compactCubicExceptionalIdeal h₀ h₁ hA hdet D hD).subschemeι
  let i := regularToCartierLogModule (X h₀ h₁ hA hdet D hD) E q
    (witnessCompactExceptionalIdeal_isInvertible h₀ h₁ hA hdet D hD)
  exact exteriorModuleSheafToPushforward g q ≫ (Scheme.Modules.pushforward g.left).map i

#print axioms witnessCompactOrdinaryToExceptionalLogPushforward

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
