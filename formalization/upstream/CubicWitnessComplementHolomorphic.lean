import MumfordUpstream.CubicAmbientNativeHolomorphic
import MumfordUpstream.CubicWitnessAlgebraicComplement
import OAI.AlgebraicGeometry.Cycles.Functoriality.ImageOpen

/-! Holomorphic comparison on the literal divisor complement. -/

namespace MumfordUpstream.CubicAlgebraicAmbient

open AlgebraicGeometry CategoryTheory Filter TopologicalSpace
open CubicAmbientTopology
open OAI.AlgebraicGeometry.Comparison.Betti.RegularSmoothness
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Cycles.Functoriality.ImageOpen.Construction
open scoped Manifold ContDiff Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

private abbrev U := witnessOriginalComplementOver
private abbrev j := witnessOriginalComplementInclusion
private abbrev e := witnessOriginalComplementHomeomorph
private abbrev X := compactAmbientSchemeOver
private abbrev M := AmbientModel

theorem witnessOriginalComplementHomeomorph_contMDiff :
    ContMDiff 𝓘(ℂ,M) 𝓘(ℂ,NativeModel U) ω e := by
  intro x
  let g := schemeComplexPoints.map j
  have hg := isLocalDiffeomorph_nativeScheme_openImmersion j (e x)
  change IsLocalDiffeomorphAt 𝓘(ℂ,NativeModel U) 𝓘(ℂ,NativeModel X) ω g (e x) at hg
  have h := (compactAmbientPointHomeomorph_contMDiff.comp
      (contMDiff_subtype_val : ContMDiff 𝓘(ℂ,M) 𝓘(ℂ,M) ω (Subtype.val : ambientComplement → ambientTop)))
  have hEq : g ∘ e = compactAmbientPointHomeomorph ∘ Subtype.val :=
    funext witnessOriginalComplementHomeomorph_inclusion
  rw [← hEq] at h
  have hloc : ContMDiffAt 𝓘(ℂ,NativeModel X) 𝓘(ℂ,NativeModel U) ω hg.localInverse ((g ∘ e) x) :=
    hg.localInverse_contMDiffAt
  exact (hloc.comp x h.contMDiffAt).congr_of_eventuallyEq
    (hg.localInverse_eventuallyEq_left.comp_tendsto (e.continuous.continuousAt (x := x))).symm

#print axioms witnessOriginalComplementHomeomorph_contMDiff

end
end MumfordUpstream.CubicAlgebraicAmbient
