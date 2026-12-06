import MumfordUpstream.CartierLogEtaleBaseChange
import MumfordUpstream.CubicWitnessExceptionalLogDirectImages
import MumfordUpstream.CubicWitnessModifiedAmbientVariety

/-! The two native exceptional logarithmic sheaves agree on the
literal common étale modification of the witness cubic. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory MvPolynomial
open AlgebraicExteriorModuleSheaf CubicAlgebraicAmbient CubicAlgebraicFormsModel
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

/-- The same reduced exceptional ideal gives the same logarithmic
coefficients on the common étale witness modification. -/
theorem witnessNewtonLogCompatibility_proved (q : ℕ) :
    WitnessNewtonLogCompatibility h₀ h₁ hA hdet D hD q := by
  intro Y a b ha hb hBase hBoundary
  let μ := (witnessCompactModification h₀ h₁ hA hdet D hD).toBase ≫ cubicAmbientToComplex
  let ν := witnessNewtonToAmbient ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ NewtonAmbientRing))
  let C : Over complexBase := Over.mk μ
  let N : Over complexBase := Over.mk ν
  let T : Over complexBase := Over.mk (a ≫ μ)
  let α : T ⟶ C := Over.homMk a rfl
  let β : T ⟶ N := Over.homMk b hBase.symm
  let : Etale a := ha
  let : Etale α.left := ha
  let : Etale β.left := hb
  let : Smooth μ := witnessModificationStructure_smooth h₀ h₁ hA hdet D hD
  let : Smooth C.hom := inferInstanceAs (Smooth μ)
  let : Smooth N.hom := witnessNewtonStructure_smooth
  let : Smooth T.hom := inferInstanceAs (Smooth (a ≫ μ))
  exact cartierLogModules_sameEtaleBoundary α β (compactCubicExceptionalIdeal h₀ h₁ hA hdet D hD)
    newtonExceptionalIdeal (witnessCompactExceptionalHasRegularPrincipalImageIdeals h₀ h₁ hA hdet D hD)
    newtonExceptionalHasRegularPrincipalImageIdeals
    (witnessCompactExceptionalIdeal_isInvertible h₀ h₁ hA hdet D hD)
    newtonExceptionalIdeal_isInvertible hBoundary q

#print axioms witnessNewtonLogCompatibility_proved

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
