import MumfordUpstream.CubicWitnessLocalModification
import MumfordUpstream.CubicAmbientAffinePatchComparison
import MumfordUpstream.CubicWitnessCenterComplexPoints
import MumfordUpstream.CyclicPeriodProjectiveFibers

/-! The ordinary points of the compact modification and the analytic
projection to the compact ambient bundle. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open CubicAlgebraicAmbient CubicAmbientTopology CubicProjectiveTopology
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev M := witnessCompactModification h₀ h₁ hA hdet D hD

def witnessCompactModificationOver : Over (Spec (.of ℂ)) :=
  Over.mk ((M h₀ h₁ hA hdet D hD).toBase ≫ compactAmbientSchemeOver.hom)

private abbrev Y := witnessCompactModificationOver h₀ h₁ hA hdet D hD

def witnessCompactModificationProjection : Y h₀ h₁ hA hdet D hD ⟶ compactAmbientSchemeOver :=
  Over.homMk (M h₀ h₁ hA hdet D hD).toBase rfl

def witnessCompactModificationAnalyticProjection :
    TopCat.of (schemeComplexPoints (Y h₀ h₁ hA hdet D hD)) ⟶ ambientTop :=
  let p := witnessCompactModificationProjection h₀ h₁ hA hdet D hD
  TopCat.ofHom ⟨compactAmbientPointHomeomorph.symm ∘ schemeComplexPoints.map p,
    compactAmbientPointHomeomorph.symm.continuous.comp (schemeComplexPoints.continuous_map p)⟩

theorem underlying_eq_center (x : schemeComplexPoints compactAmbientSchemeOver) (j : Fin 2) :
    schemeComplexPoints.underlying x = witnessFiniteAffineEmbedding (witnessFinitePoint j) ↔
      compactAmbientPointHomeomorph.symm x = compactWitnessAmbientSingularPoint j := by
  let u := witnessFiniteAmbientEvaluation (actualFramedCenter (witnessRows ℂ) 8 j)
  have hu : u.left witnessComplexBasePoint = witnessFinitePoint j := rfl
  have ha := (witnessFiniteAmbientAnalyticPatch_center_iff u j).mp hu
  have hc := compactAmbientPointHomeomorph_witnessAffine u
  rw [ha] at hc
  have hz : schemeComplexPoints.underlying
      (compactAmbientPointHomeomorph (compactWitnessAmbientSingularPoint j)) =
        witnessFiniteAffineEmbedding (witnessFinitePoint j) := by
    rw [hc]
    change witnessFiniteAmbientOpenOver.left (u.left witnessComplexBasePoint) = _
    rw [hu]
    exact congrArg (fun f => f (witnessFinitePoint j)) witnessFiniteAmbientAffineIso_embedding
  constructor
  · intro hx
    apply compactAmbientPointHomeomorph.injective
    rw [Homeomorph.apply_symm_apply]
    apply CyclicPeriodCompactCurve.schemeComplexPoints_underlying_injective compactAmbientSchemeOver
    exact hx.trans hz.symm
  · intro hx
    have he := (congrArg (fun a => schemeComplexPoints.underlying (compactAmbientPointHomeomorph a)) hx).trans hz
    rw [Homeomorph.apply_symm_apply] at he
    exact he

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
