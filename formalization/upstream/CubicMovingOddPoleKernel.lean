import MumfordUpstream.CubicMovingFinitePoleCoefficient
import MumfordUpstream.CubicMovingPoleExt
import MumfordUpstream.CubicMovingGlobalJets

/-! The two ordinary local relative classes detect an odd global
double pole on every certified moving cubic. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory TopologicalSpace Set
open Mumford.Cubic Mumford.CubicPlaneConfiguration
open MumfordUpstream.CubicProjectiveTopology MumfordUpstream.CubicAnalyticJets
open MumfordUpstream.ProjectiveHypersurfaceFilteredPoles
open OAI.AlgebraicGeometry.Comparison.Betti

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3600000

private abbrev A (q : CubicPlaneParameter) := movingCubicDivisorAtlas q
private abbrev O (q : CubicPlaneParameter) := (⊤ : Opens ambientTop) ⊓ movingCubicComplement q

/-- Having zero ordinary relative class on a neighborhood of each mark
forces an actual odd global double-pole form to be zero. -/
theorem movingOddDoublePole_eq_zero_of_local_relative_zero
    (c : CertifiedCubicPlaneParameter)
    (form : Holomorphic.DeRhamComplex.forms AmbientModel (O c.val) 5)
    (h : PoleTest (A c.val) 5 2 (movingMarks c.val) ⊤ form)
    (hOdd : movingGlobalComplementSign c.val 5 form = -form)
    (hLocal : ∀ j : Fin 2, ∃ W : Opens AmbientModel,
      witnessAffineToAmbientModel (actualFramedCenter c.val.rows c.val.2 j) ∈ W ∧
        movingChartHolomorphicTopClass c.val W (movingFinitePoleChartForm c.val form W) = 0) :
    form = 0 := by
  let q := c.val
  let S := movingMarks q
  obtain ⟨h₀,h₁,hA,hdet,hOpen⟩ := c.property
  obtain ⟨N,hN⟩ := movingOddDoublePoleNumerator_exists q S form h hOdd
  have hJets (j : Fin 2) :
      let x := actualFramedCenter q.rows q.2 j
      N.firstJet (x 0) (x 3) (x 1) (x 2) = 0 := by
    obtain ⟨W,hW,hW0⟩ := hLocal j
    have hMark : movingSectionAmbientPoint q.rows q.2 j ∈ S := mem_range_self j
    have hZero := movingOddAffineNumerator_value_zero q S form h N hN j hMark
    have hCoef := movingFinitePoleChart_coefficients q S form h N hN W j
    have hJet := movingPole_analyticPointIdeal_of_local_relative_zero q h₀ h₁ hA hdet hOpen j W hW
      (movingFinitePoleChartForm q form W) (witnessOddAffineNumerator N (actualFramedCenter q.rows q.2 j))
      hZero hCoef hW0
    rw [witnessOddAffineNumerator_germ] at hJet
    exact (analyticNumerator_mem_pointIdeal_iff N _ _ _ _).mp hJet
  have hJ₀ : N.firstJet 0 0 0 0 = 0 := by
    simpa [actualFramedCenter] using hJets (0 : Fin 2)
  have hJ₁ : N.firstJet (framedSecondSectionRoot q.rows q.2) 1 0 (-1) = 0 := by
    simpa [actualFramedCenter,secondSectionCoordinates] using hJets (1 : Fin 2)
  have hRoot := framedSecondSectionRoot_ne_zero_on_newtonOpen q.rows q.2 h₀ h₁ hA hdet hOpen
  obtain ⟨ha₀,ha₁,ha₂,hb₀,hb₁,hb₂,hc₀,hc₁,hd₀,hd₁⟩ := N.coefficients_eq_zero_of_jets hRoot hJ₀ hJ₁
  apply movingDoublePole_eq_zero_of_finiteNumerator_eq_zero q S form h
  funext x
  change (movingDoublePoleCharts q S form h).finite (x.1,x.2) = 0
  rw [hN]
  simp [OddNumerator.A,OddNumerator.B,OddNumerator.C,OddNumerator.D,
    ha₀,ha₁,ha₂,hb₀,hb₁,hb₂,hc₀,hc₁,hd₀,hd₁]

#print axioms movingOddDoublePole_eq_zero_of_local_relative_zero

end
end MumfordUpstream.CubicAmbientTopology
