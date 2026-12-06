import MumfordUpstream.ProperGlobalFormVanishing
import MumfordUpstream.ProjectiveRatioExterior

/-! Any actual positive-degree form on a proper complex scheme pulls back
to zero at every point over a purely transcendental function field. -/

namespace MumfordUpstream.ProperRationalPointForms

open AlgebraicGeometry CategoryTheory
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open MumfordUpstream.NativeGlobalFormPullback MumfordUpstream.AffineNativeForms
open MumfordUpstream.RationalExteriorDilation MumfordUpstream.ProperGlobalFormVanishing
open MumfordUpstream.ProjectiveRatioField MumfordUpstream.ProjectiveRatioExterior

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

/-- This applies in particular to the actual generic point of any proper
complex scheme together with an explicit rational function-field chart. -/
theorem positive_form_pullback_at_rational_function_field_eq_zero
    (ι : Type) [LinearOrder ι] [Fintype ι] {Y : Over complexBase} [IsProper Y.hom]
    (g : affineOver (RatField ι) ⟶ Y) (k : ℕ) (hk : 0 < k)
    (ω : FormSection Y (k : ℤ)) : pullbackToLocalExterior g k ω = 0 := by
  classical
  let : LinearOrder (Option ι) := linearOrderOfSTO WellOrderingRel
  let r := ratioFieldMap ι
  let G := affineOverMap r ≫ g
  have hG : affineOverMap (fractionDilation (Option ι)).hom ≫ G = G := by
    change affineOverMap (fractionDilationAlg (ι := Option ι)) ≫
      (affineOverMap r ≫ g) = affineOverMap r ≫ g
    rw [← Category.assoc, ← affineOverMap_comp, fractionDilationAlg_comp_ratioFieldMap]
  have h := proper_globalForm_pullback_eq_zero_of_dilation G hG k hk ω
  have he := ConcreteCategory.congr_hom (pullbackToLocalExterior_comp r g k) ω
  apply formsMap_ratioField_injective ι k
  exact he.symm.trans (h.trans (map_zero _).symm)

#print axioms positive_form_pullback_at_rational_function_field_eq_zero

end
end MumfordUpstream.ProperRationalPointForms
