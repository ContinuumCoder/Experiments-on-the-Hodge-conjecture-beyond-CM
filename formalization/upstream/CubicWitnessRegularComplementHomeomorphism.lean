import MumfordUpstream.CubicWitnessRegularLocalizationOrientation
import MumfordUpstream.CubicWitnessRegularComplementScheme
import MumfordUpstream.AnalyticOpenModuleRestriction
import OAI.AlgebraicGeometry.Cycles.Functoriality.ImageOpen

/-! The actual analytic complement of the regular witness pair is the
complex manifold of the corresponding open subscheme. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace
open CubicAlgebraicAmbient
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.RegularSmoothness
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.IntrinsicSmoothSchemeMaps
open OAI.AlgebraicGeometry.Cycles.Functoriality.ImageOpen.Construction
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

private abbrev Y := witnessRegularAmbientOver
private abbrev W := witnessOriginalComplementOver
private abbrev D := witnessOriginalRegularOver
private abbrev j := witnessOriginalComplementInRegular
private abbrev U : Opens (schemeComplexPoints Y) :=
  ⟨(Set.range (schemeComplexPoints.map witnessRegularDivisorInclusion))ᶜ,
    (schemeComplexPoints.isClosedEmbedding_map_of_isClosedImmersion witnessRegularDivisorInclusion).isClosed_range.isOpen_compl⟩

local instance regularAmbientSchemeIntegral : IsIntegral compactAmbientSchemeOver.left := cubicAmbientScheme_isIntegral
local instance regularAmbientHasPoint : Nonempty Y.left := Nonempty.map witnessRegularDivisorInclusion.left
  (inferInstance : Nonempty D.left)
local instance regularAmbientSchemeRegularIntegral : IsIntegral Y.left :=
  isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left

private theorem complement_eq_image :
    Set.range (schemeComplexPoints.map j) = (U : Set (schemeComplexPoints Y)) :=
  witnessOriginalComplementInRegular_range

def witnessRegularComplementPointHomeomorphism : schemeComplexPoints W ≃ₜ (↥U) :=
  (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion j).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr complement_eq_image)

theorem witnessRegularComplementPointHomeomorphism_apply (x : schemeComplexPoints W) :
    (witnessRegularComplementPointHomeomorphism x).val = schemeComplexPoints.map j x := rfl

theorem witnessRegularComplementPointHomeomorphism_contMDiff :
    ContMDiff 𝓘(ℂ,NativeModel W) 𝓘(ℂ,NativeModel Y) ∞ witnessRegularComplementPointHomeomorphism := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact contMDiff_nativeScheme_map j ∞

theorem witnessRegularComplementPointHomeomorphism_symm_contMDiff :
    ContMDiff 𝓘(ℂ,NativeModel Y) 𝓘(ℂ,NativeModel W) ω witnessRegularComplementPointHomeomorphism.symm := by
  intro x
  let e := witnessRegularComplementPointHomeomorphism
  let g := schemeComplexPoints.map j
  have hg := isLocalDiffeomorph_nativeScheme_openImmersion j (e.symm x)
  have hEq : g ∘ e.symm = (Subtype.val : U → schemeComplexPoints Y) := by
    funext z
    exact congrArg Subtype.val (e.apply_symm_apply z)
  have hj : ContMDiff 𝓘(ℂ,NativeModel Y) 𝓘(ℂ,NativeModel Y) ω (g ∘ e.symm) := by
    rw [hEq]
    exact contMDiff_subtype_val
  have hInv : ContMDiffAt 𝓘(ℂ,NativeModel Y) 𝓘(ℂ,NativeModel W) ω hg.localInverse ((g ∘ e.symm) x) := by
    first | exact hg.contMDiffAt_localInverse | exact hg.localInverse_contMDiffAt
  exact (hInv.comp x hj.contMDiffAt).congr_of_eventuallyEq
    (hg.localInverse_eventuallyEq_left.comp_tendsto (e.symm.continuous.continuousAt (x := x))).symm

#print axioms witnessRegularComplementPointHomeomorphism_apply
#print axioms witnessRegularComplementPointHomeomorphism_contMDiff
#print axioms witnessRegularComplementPointHomeomorphism_symm_contMDiff

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
