import MumfordUpstream.ManifoldOpenIntegrationComparison
import OAI.AlgebraicTopology.DeRham.Comparison.CechTotalFunctor

/-! Degree five in the Čech comparison. The native top form and
the correction on pairwise overlaps have the signs of the ordinary
de Rham Čech totalization. -/

namespace MumfordUpstream.CubicDegreeFiveCechRealization

open CategoryTheory TopologicalSpace
open OAI.AlgebraicTopology.DeRham.Comparison
open CechTotalFunctor SmoothCech SmoothCechDoubleComplex

noncomputable section

variable {M ι : Type} [TopologicalSpace M] (U : ι → Opens M)

private abbrev Coeff := ModuleCat.{0} ℂ
private abbrev P := CochainComplex ((Opens M)ᵒᵖ ⥤ Coeff) ℕ

/-- The actual degree-five Čech cochain represented by top forms on
the charts and four-form corrections on their overlaps. -/
def degreeFiveCechPair (K : P (M := M)) (w : CechCochain (K.X 5) U 0)
    (z : CechCochain (K.X 4) U 1) :
    (cechTotalComplex U K).X 5 :=
  cechTotalInclusion U K 0 5 5 rfl w + cechTotalInclusion U K 1 4 5 rfl z

/-- The three signed components of the actual cocycle condition. -/
theorem degreeFiveCechPair_closed (K : P (M := M))
    (w : CechCochain (K.X 5) U 0) (z : CechCochain (K.X 4) U 1)
    (hδ : cechDelta (K.X 4) U 1 z = 0)
    (hW : cechCoefficientMap U (K.d 5 6) 0 w = 0)
    (hZ : cechCoefficientMap U (K.d 4 5) 1 z = cechDelta (K.X 5) U 0 w) :
    (cechTotalComplex U K).d 5 6 (degreeFiveCechPair U K (w := w) (z := z)) = 0 := by
  have hw := congrArg (fun f => ModuleCat.Hom.hom f w) (cechTotalInclusion_d U K 0 5 5 rfl)
  have hz := congrArg (fun f => ModuleCat.Hom.hom f z) (cechTotalInclusion_d U K 1 4 5 rfl)
  simp only [ModuleCat.hom_comp, ModuleCat.hom_add, ModuleCat.hom_ofHom,
    LinearMap.comp_apply, LinearMap.add_apply,
    pow_zero, one_zsmul, pow_one, neg_one_zsmul] at hw hz
  change _ = cechTotalInclusion U K 1 5 6 rfl (cechDelta (K.X 5) U 0 w) +
    (cechTotalInclusion U K 0 6 6 rfl (cechCoefficientMap U (K.d 5 6) 0 w)) at hw
  change _ = cechTotalInclusion U K 2 4 6 rfl (cechDelta (K.X 4) U 1 z) +
    -(cechTotalInclusion U K 1 5 6 rfl (cechCoefficientMap U (K.d 4 5) 1 z)) at hz
  rw [hW, map_zero, add_zero] at hw
  rw [hδ, map_zero, zero_add, hZ] at hz
  unfold degreeFiveCechPair
  rw [map_add, hw, hz, add_neg_cancel]

/-- The natural comparison on actual cochains realizes both parts
of the degree-five representative on the same cover. -/
theorem degreeFiveCechPair_map {K L : P (M := M)} (φ : K ⟶ L)
    (w : CechCochain (K.X 5) U 0) (z : CechCochain (K.X 4) U 1) :
    (cechTotalMap U φ).f 5 (degreeFiveCechPair U K w z) =
      degreeFiveCechPair U L (cechCoefficientMap U (φ.f 5) 0 w)
        (cechCoefficientMap U (φ.f 4) 1 z) := by
  have hw := ConcreteCategory.congr_hom (cechTotalInclusion_map U φ 0 5 5 rfl) w
  have hz := ConcreteCategory.congr_hom (cechTotalInclusion_map U φ 1 4 5 rfl) z
  unfold degreeFiveCechPair
  rw [map_add]
  exact congrArg₂ (· + ·) hw hz

#print axioms degreeFiveCechPair_closed
#print axioms degreeFiveCechPair_map

end
end MumfordUpstream.CubicDegreeFiveCechRealization
