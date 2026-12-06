import MumfordUpstream.AlgebraicCartierLogKernel
import MumfordUpstream.CubicWitnessExceptionalCartier

/-! The sheaf of logarithmic forms on the compact pointed modification of
the cubic quotient, with poles along its reduced exceptional divisor. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory
open CubicAlgebraicAmbient CubicAlgebraicFormsModel AlgebraicExteriorModuleSheaf
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev compactModificationOver : Over complexBase :=
  Over.mk ((witnessCompactModification h₀ h₁ hA hdet D hD).toBase ≫ cubicAmbientToComplex)

theorem witnessCompactExceptionalIdeal_isInvertible :
    Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule
      (compactCubicExceptionalIdeal h₀ h₁ hA hdet D hD).subschemeι) := by
  classical
  let L := witnessCompactExceptionalIdealLineBundle h₀ h₁ hA hdet D hD
  let X := (witnessCompactModification h₀ h₁ hA hdet D hD).globalModel
  choose U hU frame using L.locallyTrivial
  refine ⟨X, U, top_unique (fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hU x⟩), ?_⟩
  intro x
  exact ⟨((Scheme.Modules.restrictFunctorIsoPullback (U x).ι).symm.app L.sheaf) ≪≫
    Classical.choice (frame x)⟩

def witnessCompactExceptionalLogForms (q : ℕ) :
    (witnessCompactModification h₀ h₁ hA hdet D hD).globalModel.Modules :=
  cartierLogModule (compactModificationOver h₀ h₁ hA hdet D hD)
    (compactCubicExceptionalIdeal h₀ h₁ hA hdet D hD).subschemeι q
    (witnessCompactExceptionalIdeal_isInvertible h₀ h₁ hA hdet D hD)

#print axioms witnessCompactExceptionalIdeal_isInvertible
#print axioms witnessCompactExceptionalLogForms

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
