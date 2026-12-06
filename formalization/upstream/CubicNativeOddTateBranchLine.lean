import MumfordUpstream.CubicBranchTangentLine
import MumfordUpstream.CubicCertifiedLineScalar
import MumfordUpstream.Mumford1969NativeGaussianEndpoint
import Mathlib.Topology.LocallyConstant.Basic

/-! A local marked comparison along the certified line spreads the
Tate property from the explicit witness to the original branch parameters. -/

namespace MumfordUpstream.CubicAmbientTopology

open Set MvPolynomial Topology
open Mumford.CubicPlaneConfiguration Mumford.MumfordSquare

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem exists_cofiniteNativeCubicTate_of_localBranchLineTransport
    (hWitness : CubicNativeOddTate cubicWitnessPlaneParameter)
    (hLine : ∀ (q : CubicBranchParameter) (f : Polynomial ℂ),
      f.eval 0 ≠ 0 → f.eval 1 ≠ 0 →
      (∀ s, f.eval s ≠ 0 → CertifiedCubicTangentFibre (branchLineFromWitness q s)) →
      IsLocallyConstant (fun s : {s : ℂ // f.eval s ≠ 0} =>
        CubicNativeOddTate (branchLineFromWitness q s.val).toPlaneParameter)) :
    ∃ r : PeriodBranchRestriction, CofiniteNativeCubicTate r := by
  obtain ⟨d,hd,hD⟩ := exists_branchLine_principalOpen_with_tangentCharts
  apply exists_cofiniteNativeCubicTate_of_jointOpen d hd
  intro q hq
  obtain ⟨f,h₀,h₁,hPath,hF⟩ := hD q hq
  let S := {s : ℂ | f.eval s ≠ 0}
  letI : PathConnectedSpace S := isPathConnected_iff_pathConnectedSpace.mp hPath
  letI : PreconnectedSpace S := inferInstance
  let c : LocallyConstant S Prop := ⟨_,hLine q f h₀ h₁ hF⟩
  have h := c.apply_eq_of_preconnectedSpace ⟨0,h₀⟩ ⟨1,h₁⟩
  change CubicNativeOddTate (branchLineFromWitness q 0).toPlaneParameter =
    CubicNativeOddTate (branchLineFromWitness q 1).toPlaneParameter at h
  rw [branchLineFromWitness_zero,branchLineFromWitness_one,cubicWitnessBranchParameter_toPlane] at h
  exact h ▸ hWitness

/-- The explicit reference fibre determines the Tate condition on the
cofinite original Gaussian family through the actual marked line. -/
theorem exists_cofiniteNativeCubicTate_of_witness
    (hWitness : CubicNativeOddTate cubicWitnessPlaneParameter) :
    ∃ r : PeriodBranchRestriction, CofiniteNativeCubicTate r :=
  exists_cofiniteNativeCubicTate_of_localBranchLineTransport hWitness fun q f h₀ _ hF =>
    isLocallyConstant_nativeTate_on_certifiedBranchLine q f h₀ hF

#print axioms exists_cofiniteNativeCubicTate_of_localBranchLineTransport
#print axioms exists_cofiniteNativeCubicTate_of_witness

end
end MumfordUpstream.CubicAmbientTopology
