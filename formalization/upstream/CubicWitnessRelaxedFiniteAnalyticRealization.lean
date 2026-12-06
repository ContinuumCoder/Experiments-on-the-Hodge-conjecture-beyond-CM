import MumfordUpstream.CubicWitnessOriginalTopFrame
import MumfordUpstream.CubicWitnessFiniteAnalyticDoublePole
import MumfordUpstream.CubicWitnessPoleDifferentialQuotient

/-! The compact relaxed top section gives its actual double pole
on the finite analytic chart and hence classes at the two marked germs. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Opposite MvPolynomial TopologicalSpace
open CubicAlgebraicAmbient CubicAmbientTopology CubicProjectiveTopology
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Divisors.LineBundles
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Open.RestrictedSectionBases

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev π := (witnessCompactModification h₀ h₁ hA hdet D hD).toBase
private abbrev L := witnessRelaxedDoublePoleModule h₀ h₁ hA hdet D hD
private abbrev J := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD
private abbrev Cartier {X Z : Scheme.{0}} (c : Z ⟶ X) :=
  Cartier.IdealBundle.Cycles.HasRegularPrincipalImageIdeals c
private abbrev U := witnessOriginalFiniteOpen

def compactRelaxedTopFiniteSection (w : Γ(L h₀ h₁ hA hdet D hD,⊤)) :=
  let f := π h₀ h₁ hA hdet D hD
  let M := L h₀ h₁ hA hdet D hD
  let N := (Scheme.Modules.pushforward f).obj M
  let hU : f ⁻¹ᵁ (⊤ : cubicAmbientScheme.Opens) = ⊤ := by simp
  let y : Γ(N,⊤) := M.val.map (eqToHom hU).op w
  (moduleRestrictTopIso N U).inv (N.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op y)

def compactRelaxedTopFinitePolynomial (hJ : Cartier (J h₀ h₁ hA hdet D hD))
    (w : Γ(L h₀ h₁ hA hdet D hD,⊤)) : NewtonAmbientRing :=
  let α := (Scheme.Modules.restrictFunctor U.ι).map
    (witnessRelaxedFivePushforwardToOriginal h₀ h₁ hA hdet D hD hJ)
  witnessOriginalFiniteNumerator (witnessFiniteOriginalVolumeFrame
    (α.app ⊤ (compactRelaxedTopFiniteSection h₀ h₁ hA hdet D hD w)))

variable (hForm : ∀ j, ∃ κ δ : ℂ, ∃ f : NewtonAxis → Polynomial ℂ, ∃ G : MvPolynomial NewtonVariable ℂ,
  κ ≠ 0 ∧ QuarticFaceTests δ f ∧ (∀ p ∈ G.support, p .z = 0 ∧ 5 ≤ ∑ i, p i) ∧
  witnessCorrectedNewtonEquation h₀ h₁ hA hdet D j = normalizedLocalPolynomial κ δ f + G)

include hForm in
theorem compactRelaxedTopFinitePolynomial_vanishes (hJ : Cartier (J h₀ h₁ hA hdet D hD))
    (w : Γ(L h₀ h₁ hA hdet D hD,⊤)) :
    ∀ j, eval (actualFramedCenter (witnessRows ℂ) 8 j)
      (compactRelaxedTopFinitePolynomial h₀ h₁ hA hdet D hD hJ w) = 0 := by
  unfold compactRelaxedTopFinitePolynomial
  exact witnessRelaxedFivePushforwardToOriginal_finiteNumerator_vanishes h₀ h₁ hA hdet D hD hForm hJ
    witnessFiniteOriginalVolumeFrame (compactRelaxedTopFiniteSection h₀ h₁ hA hdet D hD w)

def compactRelaxedTopFiniteAnalyticPole (hJ : Cartier (J h₀ h₁ hA hdet D hD))
    (w : Γ(L h₀ h₁ hA hdet D hD,⊤)) :
    ambientPoleFormsOnOpen 5 2 singularSupport witnessFiniteAnalyticOpen :=
  witnessFiniteAnalyticDoublePoleFromPolynomial (compactRelaxedTopFinitePolynomial h₀ h₁ hA hdet D hD hJ w)
    (compactRelaxedTopFinitePolynomial_vanishes h₀ h₁ hA hdet D hD hForm hJ w)

/-- Integrate the literal finite analytic pole at either marked point
into the relative cochain stalk used for the compact witness. -/
def compactRelaxedTopFiniteCochainStalk (hJ : Cartier (J h₀ h₁ hA hdet D hD))
    (w : Γ(L h₀ h₁ hA hdet D hD,⊤)) (i : Fin 2) : WitnessRelativeCochainPointStalk i := by
  let V := chartPreimageOpen finiteEChart witnessFiniteAnalyticOpen
  have hx : witnessPointInPoleChart i ∈ V := by
    change ambientChartParametrization finiteEChart (witnessPointInPoleChart i) ∈ witnessFiniteAnalyticOpen
    rw [← witnessPointInPoleChart_eq]
    apply singularSupport_subset_witnessFiniteAnalyticOpen
    refine ⟨compactWitnessSingularPoint i,?_,rfl⟩
    fin_cases i <;> simp [compactWitnessSingularPoint,CubicProjectiveTopology.compactWitnessPoints]
  let P := compactRelaxedTopFinitePolynomial h₀ h₁ hA hdet D hD hJ w
  let n := witnessFinitePoleAnalyticNumerator P
    (compactRelaxedTopFinitePolynomial_vanishes h₀ h₁ hA hdet D hD hForm hJ w)
  exact chartRelativeClassToWitnessCochainStalk i finiteEChart V
    ⟨_,hx,(witnessPointInPoleChart_eq i).symm⟩
    (chartHolomorphicTopClass finiteEChart V (affinePoleOnOpen finiteEChart 5 2 V n.val))

#print axioms compactRelaxedTopFiniteAnalyticPole
#print axioms compactRelaxedTopFiniteCochainStalk

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
