import MumfordUpstream.CubicMovingPoleNumeratorOverlap
import MumfordUpstream.CubicTopNumeratorTransition

/-! Top numerator coefficients and their transformation for a chartwise
collection of holomorphic numerators. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory TopologicalSpace Set
open Mumford.CubicPlaneConfiguration
open MumfordUpstream.ProjectiveHypersurfaceFilteredPoles
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section

set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev V (a : AmbientChartIndex) := chartPreimageOpen a ⊤

abbrev TopChartNumerators :=
  ∀ a : AmbientChartIndex, Holomorphic.DeRhamComplex.forms AmbientModel (V a) 5

def chartTopNumeratorValue (η : TopChartNumerators) (a : AmbientChartIndex)
    (v : Fin 5 → AmbientModel) (x : AmbientModel) : ℂ :=
  (holomorphicChartCoefficients (V a) 5 (η a)).val ⟨x,trivial⟩ v

private def evalCoefficients (v : Fin 5 → AmbientModel) : Basic.FormValue AmbientModel 5 →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun form : Basic.FormValue AmbientModel 5 => form v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (∏ i, ‖v i‖) (fun form => by
      change ‖form v‖ ≤ (∏ i, ‖v i‖) * ‖form‖
      rw [mul_comm]
      exact form.le_opNorm v)

theorem chartTopNumeratorValue_top_of_basis (η : TopChartNumerators) (a : AmbientChartIndex)
    (e : Module.Basis (Fin 5) ℂ AmbientModel) (v : Fin 5 → AmbientModel) (x : AmbientModel) :
    chartTopNumeratorValue η a v x = chartTopNumeratorValue η a e x * e.det v := by
  let c := holomorphicChartCoefficients (V a) 5 (η a)
  let y : V a := ⟨x,trivial⟩
  obtain ⟨b,hb⟩ := MumfordUpstream.ComplexCovectorType.exists_complexAlternating_of_pure (c.val y) (c.property.1 y)
  change c.val y v = c.val y e * e.det v
  rw [← hb v,← hb e]
  exact congrArg (fun z : AmbientModel [⋀^Fin 5]→ₗ[ℂ] ℂ => z v) (AlternatingMap.eq_smul_basis_det e b)

theorem chartTopNumeratorValue_contDiff (η : TopChartNumerators) (a : AmbientChartIndex)
    (v : Fin 5 → AmbientModel) : ContDiff ℂ ∞ (chartTopNumeratorValue η a v) := by
  let c := holomorphicChartCoefficients (V a) 5 (η a)
  have h : Set.univ ⊆ (V a : Set AmbientModel) := fun _ _ => trivial
  have hc : ContDiff ℂ ∞ (OpenD.openFormExtension (V a) c.val) := contDiffOn_univ.mp (c.property.2.mono h)
  have hfun : (evalCoefficients v) ∘ OpenD.openFormExtension (V a) c.val =
      chartTopNumeratorValue η a v := by
    funext x
    change (evalCoefficients v) (OpenD.openFormExtension (V a) c.val x) = _
    rw [OpenD.openFormExtension_apply (V a) c.val (⟨x,trivial⟩ : V a)]
    rfl
  rw [← hfun]
  exact (evalCoefficients v).contDiff.comp hc

/-- The scalar transformation law of the coefficients of a top form
after a double pole has been cleared. -/
def TopChartNumeratorTransition (η : TopChartNumerators) : Prop :=
  ∀ (a b : AmbientChartIndex) (x : transitionOpen a b) (v : Fin 5 → AmbientModel),
    chartTopNumeratorValue η b (fun i => fderiv ℂ (chartTransition a b) x.val (v i))
      (chartTransition a b x.val) = (ambientDefiningFactor a b x.val)^2 * chartTopNumeratorValue η a v x.val

theorem topChartNumeratorTransition_of_overlap (η : TopChartNumerators)
    (h : ∀ a b : AmbientChartIndex,
      Holomorphic.HolomorphicPullback.pullback (transitionOnOpen a b) (transitionOnOpen_contMDiff a b) 5 (η b) =
        (transitionFactorOnOpen a b ^ 2) • holomorphicOpenRestriction (V := V a)
          (U := transitionOpen a b) (fun _ _ => trivial) 5 (η a)) :
    TopChartNumeratorTransition η := by
  intro a b x v
  let U := transitionOpen a b
  let hU : U ≤ V a := fun _ _ => trivial
  have hf : DifferentiableAt ℂ (chartTransition a b) x.val :=
    ((ambientAnalyticChart_transition_contDiffOn a b 1 x.val x.property).contDiffAt
      (U.isOpen.mem_nhds x.property)).differentiableAt (by norm_num)
  have he := congrArg (fun f : Holomorphic.DeRhamComplex.forms AmbientModel U 5 =>
    (holomorphicChartCoefficients U 5 f).val x v) (h a b)
  rw [holomorphicChartCoefficients_pullback (transitionOnOpen a b) (transitionOnOpen_contMDiff a b)
    (chartTransition a b) (fun _ => rfl) 5 _ x hf v,holomorphicChartCoefficients_function_smul,
    holomorphicChartCoefficients_restrict hU] at he
  change chartTopNumeratorValue η b (fun i => fderiv ℝ (chartTransition a b) x.val (v i))
      (chartTransition a b x.val) = (ambientDefiningFactor a b x.val)^2 * chartTopNumeratorValue η a v x.val at he
  rw [(hf.hasFDerivAt.restrictScalars ℝ).fderiv] at he
  exact he

/-- The actual global moving double-pole numerator in each projective chart. -/
def movingTopChartNumerators (q : CubicPlaneParameter) (S : Set CompactAmbient)
    (form : Holomorphic.DeRhamComplex.forms AmbientModel (↥((⊤ : Opens ambientTop) ⊓ movingCubicComplement q)) 5)
    (h : PoleTest (movingCubicDivisorAtlas q) 5 2 S ⊤ form) : TopChartNumerators :=
  fun a => movingGlobalChartNumerator q a 5 2 S form h

theorem movingTopChartNumerators_transition (q : CubicPlaneParameter) (S : Set CompactAmbient)
    (form : Holomorphic.DeRhamComplex.forms AmbientModel (↥((⊤ : Opens ambientTop) ⊓ movingCubicComplement q)) 5)
    (h : PoleTest (movingCubicDivisorAtlas q) 5 2 S ⊤ form) :
    TopChartNumeratorTransition (movingTopChartNumerators q S form h) :=
  topChartNumeratorTransition_of_overlap _ (fun a b => movingGlobalChartNumerator_overlap q a b 5 2 S form h)

#print axioms movingTopChartNumerators_transition

end
end MumfordUpstream.CubicAmbientTopology
