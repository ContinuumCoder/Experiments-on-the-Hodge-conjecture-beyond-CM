import MumfordUpstream.CubicWitnessCommonComplementPoints
import MumfordUpstream.CubicWitnessOriginalGlobalHolomorphic
import MumfordUpstream.CubicWitnessRelaxedBettiClass
import MumfordUpstream.NativeHolomorphicExteriorPullback

/-! The exact open-point maps commute with the analytic pullback
used for global holomorphic forms. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace
open CubicAlgebraicAmbient CubicAmbientTopology
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open MumfordUpstream.NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

private abbrev O := ambientComplement
private abbrev U :=
  Open.AffineIsoEvaluation.analyticOpen witnessOriginalComplementOver (⊤ : witnessOriginalComplementOver.left.Opens)

def witnessOriginalComplementTopPoint (x : O) : U :=
  ⟨witnessOriginalComplementHomeomorph x,trivial⟩

theorem witnessOriginalComplementTopPoint_holomorphic :
    ContMDiff 𝓘(ℂ,AmbientModel) 𝓘(ℂ,RegularSmoothness.NativeModel witnessOriginalComplementOver) ∞
      witnessOriginalComplementTopPoint := by
  exact witnessOriginalComplementComparisonOnTop_holomorphic.comp toWholeComplement_holomorphic

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev r := witnessCompactModificationAnalyticProjection h₀ h₁ hA hdet D hD
private abbrev T := witnessModificationComplementOver h₀ h₁ hA hdet D hD
private abbrev p := witnessModificationComplementProjection h₀ h₁ hA hdet D hD

def witnessModificationComplementTopPoint (x : r h₀ h₁ hA hdet D hD ⁻¹' (O : Set ambientTop)) :
    Open.AffineIsoEvaluation.analyticOpen (T h₀ h₁ hA hdet D hD) ⊤ :=
  ⟨witnessModificationComplementPointHomeomorph h₀ h₁ hA hdet D hD x,trivial⟩

theorem witnessModificationComplementTopPoint_continuous :
    Continuous (witnessModificationComplementTopPoint h₀ h₁ hA hdet D hD) :=
  (witnessModificationComplementPointHomeomorph h₀ h₁ hA hdet D hD).continuous.subtype_mk _

theorem witnessModificationComplementTopPoint_projection
    (x : r h₀ h₁ hA hdet D hD ⁻¹' (O : Set ambientTop)) :
    analyticOpenRestriction (p h₀ h₁ hA hdet D hD) U
      (witnessModificationComplementTopPoint h₀ h₁ hA hdet D hD x) =
    witnessOriginalComplementTopPoint ⟨r h₀ h₁ hA hdet D hD x.val,x.property⟩ := by
  apply Subtype.ext
  exact witnessModificationComplementPointHomeomorph_projection h₀ h₁ hA hdet D hD x

#print axioms witnessOriginalComplementTopPoint_holomorphic
#print axioms witnessModificationComplementTopPoint_projection

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
