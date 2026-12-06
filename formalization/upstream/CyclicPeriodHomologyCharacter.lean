import MumfordUpstream.CyclicPeriodCompactHomology
import MumfordUpstream.CyclicPeriodAnalyticDeckCocycle
import MumfordUpstream.CyclicPeriodSingularWordNaturality
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! The character projector preserves the periods of closed paths. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.EvaluationNaturality
open scoped TensorProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable (K : Subfield ℂ)

/-- Extend a complex-valued rational period functional to a coefficient subfield. -/
def extendedPeriodFunctional {V : Type} [AddCommGroup V] [Module ℚ V]
    (f : V →ₗ[ℚ] ℂ) : K ⊗[ℚ] V →ₗ[K] ℂ :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun a => a • f
      map_add' := fun a b => add_smul a b f
      map_smul' := fun a b => mul_smul a b f }

@[simp]
private theorem extendedPeriodFunctional_tmul {V : Type} [AddCommGroup V] [Module ℚ V]
    (f : V →ₗ[ℚ] ℂ) (a : K) (v : V) :
    extendedPeriodFunctional K f (a ⊗ₜ[ℚ] v) = a • f v := by
  simp [extendedPeriodFunctional]

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

private theorem word_evaluation_rotated {b : CoverType} {p : IncidenceIndex → ℂ}
    {X : TopCat.{0}} (j : unbranchedPeriodSpace b p ⟶ X)
    (c : Representatives.singularCocycles (ModuleCat.of ℚ ℂ) X 1)
    (hc : RestrictsToPeriodPrimitives j c (fun _ => 1))
    (ζ : ℂ) (hζ : ζ^b.coverDegree = 1) {x y : unbranchedCover b p}
    (W : CoverPeriodWord x y) :
    let L := ChainDual.singularDegreewiseChainDualEquiv (ModuleCat.of ℚ ℂ) X 1 c.val
    L (W.singularChain (unbranchedPeriodRotate b p ζ hζ ≫ j)) =
      ζ⁻¹ * L (W.singularChain j) := by
  induction W with
  | nil => simp [CoverPeriodWord.singularChain]
  | segment γ =>
    have h := periodPathCocycleValue_deckRotate ζ hζ j c (fun _ => 1)
      (fun _ _ => differentiableAt_const _) hc γ.toTopPath
    change periodPathCocycleValue (unbranchedPeriodRotate b p ζ hζ ≫ j) c γ.toTopPath =
      ζ⁻¹ * periodPathCocycleValue j c γ.toTopPath
    unfold periodPathCocycleValue at h ⊢
    rw [Category.assoc] at h
    exact h
  | append W Z hW hZ =>
    simp only [CoverPeriodWord.singularChain, map_add]
    rw [hW,hZ,mul_add]
  | reverse W hW =>
    simp only [CoverPeriodWord.singularChain, map_neg]
    rw [hW,mul_neg]

/-- The inverse-character projection retains the actual (dt/y) periods of
the rational closed words. Evaluation is extended from rational chains. -/
theorem compactPeriodInverseHomologyProjection_evaluation (z : K) (hz : (z : ℂ)^b.coverDegree = 1)
    (c : Representatives.singularCocycles (ModuleCat.of ℚ ℂ)
      (schemePointSpace (compactPeriodOver b p hp)) 1)
    (hc : RestrictsToPeriodPrimitives (unbranchedPeriodInclusion b p hp) c (fun _ => 1))
    (W : ClosedPeriodWord b p) :
    let P := schemePointSpace (compactPeriodOver b p hp)
    let j := unbranchedPeriodInclusion b p hp
    let E := extendedPeriodFunctional K
      (Evaluation.singularEvaluation (ModuleCat.of ℚ ℂ) P 1
        (Representatives.singularClass (ModuleCat.of ℚ ℂ) P 1 c))
    E (compactPeriodInverseHomologyProjection K b p hp z hz ((1 : K) ⊗ₜ[ℚ] W.singularClass j)) =
      W.2.integralOne := by
  let Q := ModuleCat.of ℚ ℂ
  let P := schemePointSpace (compactPeriodOver b p hp)
  let j := unbranchedPeriodInclusion b p hp
  let α := Representatives.singularClass Q P 1 c
  let E := extendedPeriodFunctional K (Evaluation.singularEvaluation Q P 1 α)
  let v : compactPeriodScalarH1 K b p hp := (1 : K) ⊗ₜ[ℚ] W.singularClass j
  have he : E v = W.2.integralOne := by
    rw [show v = (1 : K) ⊗ₜ[ℚ] W.singularClass j from rfl, extendedPeriodFunctional_tmul, one_smul]
    exact W.singularEvaluation_eq_integralOne j c hc
  have hz0 : z ≠ 0 := by
    intro h
    simp only [h, ZeroMemClass.coe_zero, zero_pow b.coverDegree_ne_zero, zero_ne_one] at hz
  have hPowers (k : ℕ) : E ((compactPeriodHomologyDeck K b p hp z hz ^ k) v) = (z⁻¹)^k • E v := by
    rw [compactPeriodHomologyDeck_pow]
    let u := (z : ℂ)^k
    have hu : u^b.coverDegree = 1 := by dsimp [u]; rw [pow_right_comm, hz, one_pow]
    change E (compactPeriodHomologyDeck K b p hp u hu ((1 : K) ⊗ₜ[ℚ] W.singularClass j)) =
      (z⁻¹)^k • E v
    rw [compactPeriodHomologyDeck, LinearMap.baseChange_tmul, extendedPeriodFunctional_tmul, one_smul]
    change Evaluation.singularEvaluation Q P 1 α
        (singularHomologyPushforward (R := ℚ) (compactPeriodDeckPointMap b p hp u hu) 1
          (W.singularClass j)) = _
    rw [W.singularClass_pushforward]
    change Evaluation.singularEvaluation Q P 1 α
        (W.singularClass (unbranchedPeriodInclusion b p hp ≫
          schemeComplexPointsFunctor.map (compactPeriodDeckOver b p hp u hu).hom)) = _
    rw [unbranchedPeriodInclusion_deck]
    have hr (f : unbranchedPeriodSpace b p ⟶ P) :
        Evaluation.singularEvaluation Q P 1 α (W.singularClass f) =
          ChainDual.singularDegreewiseChainDualEquiv Q P 1 c.val (W.2.singularChain f) := by
      rw [ClosedPeriodWord.singularClass, Evaluation.singularEvaluation_class_class]
      rfl
    have h := word_evaluation_rotated j c hc u hu W.2
    have hv : E v = Evaluation.singularEvaluation Q P 1 α (W.singularClass j) := by
      simp only [E, v, extendedPeriodFunctional_tmul, one_smul]
      rfl
    have hScalar : (((z⁻¹)^k : K) : ℂ) = u⁻¹ := by
      change K.subtype ((z⁻¹)^k) = u⁻¹
      rw [map_pow, map_inv₀, inv_pow]
      rfl
    change _ = (((z⁻¹)^k : K) : ℂ) * E v
    rw [hr, hScalar, hv, hr]
    exact h
  exact (cyclicAverage_preserves_functional K _ b.coverDegree_ne_zero z hz0 E v hPowers).trans he

#print axioms compactPeriodInverseHomologyProjection_evaluation

end

end MumfordUpstream.CyclicPeriodCompactCurve
