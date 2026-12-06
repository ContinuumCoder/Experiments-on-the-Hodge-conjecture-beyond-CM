import MumfordUpstream.CubicMovingSaitoGeometry
import MumfordUpstream.CubicChartNumeratorOverlap

/-! The cleared numerator of a moving pole has the same transition
factor as the fixed cubic, since all these cubics define divisors in
the same line bundle. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory TopologicalSpace Set
open Mumford.CubicPlaneConfiguration
open MumfordUpstream.ProjectiveHypersurfaceFilteredPoles
open OAI.AlgebraicGeometry.Comparison.Betti
open scoped ContDiff Manifold

noncomputable section

set_option maxHeartbeats 3300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev A (q : CubicPlaneParameter) := movingCubicDivisorAtlas q
private abbrev V (q : CubicPlaneParameter) (a : AmbientChartIndex) := divisorChartPreimage (A q) a ⊤
private abbrev T (q : CubicPlaneParameter) (a : AmbientChartIndex) := divisorChartComplement (A q) a
private abbrev Form (q : CubicPlaneParameter) (p : ℕ) :=
  Holomorphic.DeRhamComplex.forms AmbientModel (↥(⊤ ⊓ movingCubicComplement q : Opens ambientTop)) p

/-- A moving global pole has an actual holomorphic numerator in every
full ambient chart, including the charts containing its prescribed singular points. -/
def movingGlobalChartNumerator (q : CubicPlaneParameter) (a : AmbientChartIndex)
    (p k : ℕ) (S : Set ambientTop) (form : Form q p) (h : PoleTest (A q) p k S ⊤ form) :
    Holomorphic.DeRhamComplex.forms AmbientModel (V q a) p :=
  (PoleTest.chartNumerator (A q) a (movingCubic_chartComplement_dense q a) h).exists.choose

theorem movingGlobalChartNumerator_fraction (q : CubicPlaneParameter) (a : AmbientChartIndex)
    (p k : ℕ) (S : Set ambientTop) (form : Form q p) (h : PoleTest (A q) p k S ⊤ form) :
    divisorChartPullback (A q) a ⊤ (V q a) le_rfl p form =
      divisorChartPole (A q) a p k (V q a) (movingGlobalChartNumerator q a p k S form h) :=
  ((PoleTest.chartNumerator (A q) a (movingCubic_chartComplement_dense q a) h).exists.choose_spec).1

theorem movingGlobalChartNumerator_vanishes (q : CubicPlaneParameter) (a : AmbientChartIndex)
    (p k : ℕ) (S : Set ambientTop) (form : Form q p) (h : PoleTest (A q) p k S ⊤ form) (x : V q a)
    (hx : (A q).chart a x.val ∈ S) :
    Holomorphic.DeRhamComplex.inclusion AmbientModel (V q a) p (movingGlobalChartNumerator q a p k S form h) x = 0 :=
  ((PoleTest.chartNumerator (A q) a (movingCubic_chartComplement_dense q a) h).exists.choose_spec).2 x hx

private def movingTransitionOnComplement (q : CubicPlaneParameter) (a b : AmbientChartIndex) :
    ↥(transitionOpen a b ⊓ T q a) → ↥(V q b ⊓ T q b) := fun x =>
  ⟨chartTransition a b x.val,trivial,by
    change cubicAnalyticEquation (coefficients q.rows q.2) b (chartTransition a b x.val) ≠ 0
    rw [cubicAnalyticEquation_overlap _ _ _ _ x.property.1]
    exact mul_ne_zero (ambientDefiningFactor_ne_zero a b x.val x.property.1) x.property.2⟩

private theorem movingTransitionOnComplement_contMDiff (q : CubicPlaneParameter) (a b : AmbientChartIndex) :
    ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ (movingTransitionOnComplement q a b) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  let i : ↥(transitionOpen a b ⊓ T q a) → transitionOpen a b := Opens.inclusion inf_le_left
  have hi : ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ i := contMDiff_inclusion _
  have hCoer : ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞
      (Subtype.val : chartPreimageOpen b ⊤ → AmbientModel) := contMDiff_subtype_val
  change ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞
    (fun x : ↥(transitionOpen a b ⊓ T q a) => chartTransition a b x.val)
  exact hCoer.comp ((transitionOnOpen_contMDiff a b).comp hi)

private theorem chartTransition_parametrization_eq (a b : AmbientChartIndex) (x : transitionOpen a b) :
    ambientChartParametrization a x.val = ambientChartParametrization b (chartTransition a b x.val) := by
  symm
  have hx := x.property
  change x.val ∈ ((ambientAnalyticChart a).symm.trans (ambientAnalyticChart b)).source at hx
  rw [OpenPartialHomeomorph.trans_source,mem_inter_iff,mem_preimage,ambientAnalyticChart_symm_apply] at hx
  rw [OpenPartialHomeomorph.trans_apply,ambientAnalyticChart_symm_apply,← ambientAnalyticChart_symm_apply b]
  exact (ambientAnalyticChart b).left_inv hx.2

/-- The full-chart moving numerators transform with the fixed cubic's
line-bundle transition. The dependence on the family is confined to
the chosen local equations used to clear the poles. -/
theorem movingGlobalChartNumerator_overlap (q : CubicPlaneParameter) (a b : AmbientChartIndex)
    (p k : ℕ) (S : Set ambientTop) (form : Form q p) (hF : PoleTest (A q) p k S ⊤ form) :
    Holomorphic.HolomorphicPullback.pullback (transitionOnOpen a b) (transitionOnOpen_contMDiff a b) p
      (movingGlobalChartNumerator q b p k S form hF) = (transitionFactorOnOpen a b ^ k) •
        holomorphicOpenRestriction (V := V q a) (U := transitionOpen a b) (fun _ _ => trivial) p
          (movingGlobalChartNumerator q a p k S form hF) := by
  let U := transitionOpen a b
  let h : U ≤ V q a := fun _ _ => trivial
  let η := movingGlobalChartNumerator q a p k S form hF
  let ξ := movingGlobalChartNumerator q b p k S form hF
  let g := transitionOnOpen a b
  let hg := transitionOnOpen_contMDiff a b
  let g' := movingTransitionOnComplement q a b
  let hg' := movingTransitionOnComplement_contMDiff q a b
  let u := transitionFactorOnOpen a b
  let D := U ⊓ T q a
  let D' := V q b ⊓ T q b
  let j : D → U := Opens.inclusion inf_le_left
  let hj : ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ j := contMDiff_inclusion _
  let m := (u ^ k).comp ⟨j,hj⟩
  have hA : divisorChartPullback (A q) a ⊤ U h p form =
      divisorChartPole (A q) a p k U (holomorphicOpenRestriction h p η) := by
    have hR := divisorChartPullback_restrict (A q) a p (le_rfl : (⊤ : Opens ambientTop) ≤ ⊤) h le_rfl h form
    have hId : holomorphicOpenRestriction (inf_le_inf_right (movingCubicComplement q)
        (le_rfl : (⊤ : Opens ambientTop) ≤ ⊤)) p form = form :=
      Holomorphic.HolomorphicPullback.pullback_id p form
    rw [hId,movingGlobalChartNumerator_fraction q a p k S form hF,divisorChartPole_restrict] at hR
    exact hR
  have hB := divisorChartPullback_eq_pullback_of_chartEq (A q) a b h le_rfl g' hg'
    (fun x => chartTransition_parametrization_eq a b ⟨x.val,x.property.1⟩) p form
  rw [movingGlobalChartNumerator_fraction q b p k S form hF] at hB
  have hPoly :
      divisorChartPole (A q) a p k U (Holomorphic.HolomorphicPullback.pullback g hg p ξ) =
        m • Holomorphic.HolomorphicPullback.pullback g' hg' p (divisorChartPole (A q) b p k (V q b) ξ) := by
    rw [divisorChartPole_eq_divideHolomorphicForm (A q) a p k U,
      divisorChartPole_eq_divideHolomorphicForm (A q) b p k (V q b)]
    exact divideHolomorphicForm_pullback_of_factor ((A q).equation a) ((A q).equationHolomorphic a)
      (show D ≤ U from inf_le_left) (fun _ x => x.2)
      ((A q).equation b) ((A q).equationHolomorphic b)
      (show D' ≤ V q b from inf_le_left) (fun _ x => x.2) g g' hg hg' rfl u
      (fun x => ambientDefiningFactor_ne_zero a b x.val x.property)
      (fun x => cubicAnalyticEquation_overlap (coefficients q.rows q.2) a b x.val x.property) p k ξ
  have hSmul :
      divisorChartPole (A q) a p k U ((u ^ k) • holomorphicOpenRestriction h p η) =
        m • divisorChartPole (A q) a p k U (holomorphicOpenRestriction h p η) := by
    rw [divisorChartPole_eq_divideHolomorphicForm]
    exact divideHolomorphicForm_smul ((A q).equation a) ((A q).equationHolomorphic a)
      (show D ≤ U from inf_le_left) (fun _ x => x.2) p k (u ^ k) (holomorphicOpenRestriction h p η)
  apply divisorChartPole_injective (A q) a (movingCubic_chartComplement_dense q a) p k U
  change divisorChartPole (A q) a p k U (Holomorphic.HolomorphicPullback.pullback g hg p ξ) =
    divisorChartPole (A q) a p k U ((u ^ k) • holomorphicOpenRestriction h p η)
  rw [hPoly,hSmul]
  exact congrArg (fun t : Holomorphic.DeRhamComplex.forms AmbientModel D p => m • t) (hB.symm.trans hA)

#print axioms movingGlobalChartNumerator_overlap

end
end MumfordUpstream.CubicAmbientTopology
