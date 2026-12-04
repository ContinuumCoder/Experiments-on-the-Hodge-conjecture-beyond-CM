import MumfordUpstream.CubicAnalyticSimplePoleZeroCochains
import MumfordUpstream.CubicGlobalPoleExt

/-! # No global sections of the native analytic simple-pole sheaf -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory CategoryTheory.Limits
open OAI.AlgebraicGeometry.Comparison.Betti

noncomputable section

set_option maxHeartbeats 1200000 in
theorem globallyRepresentedSimplePole_eq_zero (z : GloballyRepresentedPoleForms 4 1 ∅) :
    z = 0 := by
  apply Subtype.ext
  apply complementForm_eq_zero_of_chart_pullbacks 4 z.val
  rintro ⟨b, p⟩
  rw [globalChartNumerator_fraction]
  have hn : (globalChartNumerator (b, p) 4 1 ∅ z).val = 0 := by
    let U := chartPreimageOpen (b, p) ⊤
    apply (Holomorphic.CoefficientMem.holomorphicCoefficientsEquivForms U 4).symm.injective
    apply Subtype.ext
    funext x
    apply ContinuousAlternatingMap.ext
    intro t
    have h := volumeDualSection_evaluation (normalizedPatchFrame p) U (globalChartNumerator (b, p) 4 1 ∅ z).val x t
    change _ = (normalizedPatchFrame p).det (Fin.cons ((globalSimplePoleVelocity b p z).val x) t) at h
    have hV : (globalSimplePoleVelocity b p z).val x = 0 := globalSimplePoleVelocity_zero b p z x.val
    rw [hV] at h
    exact h.trans ((normalizedPatchFrame p).det.map_coord_zero (m := Fin.cons 0 t) (0 : Fin 5) rfl)
  rw [hn, map_zero]

/-- The degree-zero condition for the pole-complex comparison holds for
the actual global holomorphic simple-pole four-forms. -/
theorem ambientSimplePoleGlobalSections_isZero :
    IsZero (ambientGlobalSections.obj ambientSimplePoleFourForms) := by
  let e := globalPoleSectionsIso 4 1 ∅
  have hz : IsZero (ModuleCat.of ℂ (GloballyRepresentedPoleForms 4 1 ∅)) := by
    apply (IsZero.iff_id_eq_zero _).mpr
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact globallyRepresentedSimplePole_eq_zero z
  exact hz.of_iso e

#print axioms globallyRepresentedSimplePole_eq_zero
#print axioms ambientSimplePoleGlobalSections_isZero

end

end MumfordUpstream.CubicAmbientTopology
