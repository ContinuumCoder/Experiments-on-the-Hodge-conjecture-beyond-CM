import MumfordUpstream.FilteredHolomorphicBettiRealization
import MumfordUpstream.CubicWitnessNativeFilteredTerms

/-! Local holomorphic numerator descriptions of the fourth filtered
de Rham complex, on the actual charts of a compact hypersurface pair. -/

namespace MumfordUpstream.ProjectiveHypersurfaceFilteredPoles

open CategoryTheory TopologicalSpace Opposite
open OAI.AlgebraicGeometry.Comparison.Betti
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

abbrev Model := Fin 5 → ℂ

variable (X : TopCat.{0}) (O : Opens X)
  [ChartedSpace Model X] [IsManifold 𝓘(ℂ, Model) ∞ X]

/-- A cover by holomorphic affine coordinates equipped with actual
defining equations. The ambient complement is the nonzero locus
of those equations on each chart. -/
structure DivisorAtlas where
  Index : Type
  chart : Index → Model → X
  chartOpen (a : Index) : Topology.IsOpenEmbedding (chart a)
  chartHolomorphic (a : Index) : ContMDiff 𝓘(ℂ, Model) 𝓘(ℂ, Model) ∞ (chart a)
  equation : Index → Model → ℂ
  equationHolomorphic (a : Index) : ContDiff ℂ ∞ (equation a)
  equationComplement (a : Index) (x : Model) : equation a x ≠ 0 ↔ chart a x ∈ O
  covers (q : X) : ∃ a : Index, q ∈ Set.range (chart a)

variable {X O}

private def chartPreimage (A : DivisorAtlas X O) (a : A.Index) (W : Opens X) : Opens Model :=
  ⟨A.chart a ⁻¹' (W : Set X), W.isOpen.preimage (A.chartOpen a).continuous⟩

private def chartComplement (A : DivisorAtlas X O) (a : A.Index) : Opens Model :=
  ⟨{x | A.equation a x ≠ 0},
    (isClosed_eq (A.equationHolomorphic a).continuous continuous_const).isOpen_compl⟩

private def chartOnComplement (A : DivisorAtlas X O) (a : A.Index) (W : Opens X)
    (V : Opens Model) (hV : V ≤ chartPreimage A a W) :
    ↥(V ⊓ chartComplement A a) → ↥(W ⊓ O) :=
  fun x => ⟨A.chart a x.val, hV x.property.1, (A.equationComplement a x.val).mp x.property.2⟩

private theorem chartOnComplement_holomorphic
    (A : DivisorAtlas X O) (a : A.Index) (W : Opens X) (V : Opens Model)
    (hV : V ≤ chartPreimage A a W) :
    ContMDiff 𝓘(ℂ, Model) 𝓘(ℂ, Model) ∞ (chartOnComplement A a W V hV) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact (A.chartHolomorphic a).comp contMDiff_subtype_val

private def reciprocal (A : DivisorAtlas X O) (a : A.Index) :
    C^∞⟮𝓘(ℂ, Model), ↥(chartComplement A a); 𝓘(ℂ), ℂ⟯ := by
  refine ⟨fun x => (A.equation a x.val)⁻¹, ?_⟩
  have h : ContDiffOn ℂ ∞ (fun x => (A.equation a x)⁻¹) (chartComplement A a : Set Model) :=
    (A.equationHolomorphic a).contDiffOn.inv (fun _ hx => hx)
  intro x
  have hc := ((h x.val x.property).contDiffAt ((chartComplement A a).isOpen.mem_nhds x.property)).contMDiffAt
  exact (contMDiffAt_subtype_iff (I := 𝓘(ℂ, Model)) (I' := 𝓘(ℂ)) (U := chartComplement A a)
    (f := fun y : Model => (A.equation a y)⁻¹) (x := x)).mpr hc

private def divideByEquation (A : DivisorAtlas X O) (a : A.Index) (p k : ℕ) (V : Opens Model) :
    Holomorphic.DeRhamComplex.forms Model V p →ₗ[ℂ]
      Holomorphic.DeRhamComplex.forms Model (↥(V ⊓ chartComplement A a)) p :=
  let r := (reciprocal A a).comp ⟨Opens.inclusion inf_le_right, contMDiff_inclusion inf_le_right⟩
  (Holomorphic.FunctionMultiplication.multiplyByHolomorphicFunction (r ^ k) p).comp
    (Holomorphic.HolomorphicPullback.pullback (Opens.inclusion inf_le_left) (contMDiff_inclusion inf_le_left) p)

/-- The literal pole test on the affine divisor equations. At a
prescribed point the holomorphic numerator is required to vanish. -/
def PoleTest (A : DivisorAtlas X O) (p k : ℕ) (S : Set X) (W : Opens X)
    (form : Holomorphic.DeRhamComplex.forms Model (↥(W ⊓ O)) p) : Prop :=
  ∀ a x, x ∈ chartPreimage A a W →
    ∃ (V : Opens Model) (hx : x ∈ V) (hV : V ≤ chartPreimage A a W)
      (η : Holomorphic.DeRhamComplex.forms Model V p),
      Holomorphic.HolomorphicPullback.pullback (chartOnComplement A a W V hV)
          (chartOnComplement_holomorphic A a W V hV) p form =
        divideByEquation A a p k V η ∧
      (A.chart a x ∈ S → Holomorphic.DeRhamComplex.inclusion Model V p η ⟨x, hx⟩ = 0)

open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicProjectiveTopology

def compactWitnessDivisorAtlas : DivisorAtlas ambientTop ambientComplement where
  Index := AmbientChartIndex
  chart := ambientChartParametrization
  chartOpen := ambientChartParametrization_isOpenEmbedding
  chartHolomorphic := ambientChartParametrization_contMDiff
  equation := ambientDefiningFunction
  equationHolomorphic := fun a => ambientDefiningFunction_contDiff a ∞
  equationComplement := fun a x =>
    (not_congr (ambientDefiningFunction_zero_iff a x)).trans Iff.rfl
  covers q := by
    obtain ⟨a, ha⟩ := ambientAnalyticCharts_cover q
    rw [ambientAnalyticChart_source] at ha
    exact ⟨a, ha⟩

/-- The general chartwise test is exactly the previously verified
test of the native holomorphic pole complex on the original witness. -/
theorem compactWitnessPoleTest_iff
    (p k : ℕ) (S : Set ambientTop) (W : Opens ambientTop)
    (form : HolomorphicFormsOnAmbientComplementOpen W p) :
    PoleTest compactWitnessDivisorAtlas p k S W form ↔ PoleNumeratorGermTest p k S W form := by
  constructor
  · intro h a x hx
    obtain ⟨V, h₀, hV, η, hη, hS⟩ := h a x hx
    let r : LocalPoleRepresentation a p k ∅ W form x :=
      ⟨V, h₀, hV, ⟨η, fun _ hz => False.elim hz⟩, hη⟩
    exact ⟨r, hS⟩
  · intro h a x hx
    obtain ⟨r, hr⟩ := h a x hx
    exact ⟨r.domain, r.point_mem, r.le_preimage, r.numerator.val, r.pullback_eq, hr⟩

#print axioms compactWitnessDivisorAtlas
#print axioms compactWitnessPoleTest_iff

end
end MumfordUpstream.ProjectiveHypersurfaceFilteredPoles
