import MumfordUpstream.CubicWitnessRegularAnalyticToCommon
import MumfordUpstream.CubicWitnessOrdinaryToAnalyticCommonOpen

/-! The ordinary common-complement cochain and the full-complement
readout use the same extension iso in each degree. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace
open CubicAlgebraicAmbient CubicAlgebraicFormsModel
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open MumfordUpstream.AdditiveHolomorphicBettiReadout MumfordUpstream.NativeHolomorphicSheafPullback
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev U := witnessModificationComplementOver h₀ h₁ hA hdet D hD
private abbrev V := Open.AffineIsoEvaluation.analyticOpen (U h₀ h₁ hA hdet D hD) ⊤
private abbrev M := RegularSmoothness.NativeModel (U h₀ h₁ hA hdet D hD)
private abbrev f := witnessCommonComplementToZariski h₀ h₁ hA hdet D hD

theorem witnessOrdinaryAnalyticDegreeRead_eq_holomorphicDegreeRead (q : ℕ) :
    witnessOrdinaryAnalyticDegreeRead h₀ h₁ hA hdet D hD q =
      (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (f h₀ h₁ hA hdet D hD)).map
        (additiveHolomorphicDegreeRead (M := ↥(V h₀ h₁ hA hdet D hD))
          (E := M h₀ h₁ hA hdet D hD) q).hom := by
  rfl

#print axioms witnessOrdinaryAnalyticDegreeRead_eq_holomorphicDegreeRead

theorem witnessOrdinaryAnalyticDegreeRead_eq_shared (q : ℕ) :
    witnessOrdinaryAnalyticDegreeRead h₀ h₁ hA hdet D hD q =
      witnessCommonOriginalDegreeRead h₀ h₁ hA hdet D hD q :=
  witnessOrdinaryAnalyticDegreeRead_eq_holomorphicDegreeRead h₀ h₁ hA hdet D hD q

#print axioms witnessOrdinaryAnalyticDegreeRead_eq_shared

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
