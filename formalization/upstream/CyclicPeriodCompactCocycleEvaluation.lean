import MumfordUpstream.CyclicPeriodDiskSubdivision
import MumfordUpstream.CubicCertifiedCompactPaths

/-! Comparing compact Betti evaluation with path integration reduces to a
local cochain identity in genuine covering charts. -/

namespace Mumford.CyclicPeriodField

open CategoryTheory Mumford.Cubic Set
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {b : CoverType} {p : IncidenceIndex → ℂ} {X : TopCat.{0}}
variable {R : Type} [CommRing R] [Module R ℂ]

private abbrev M := ModuleCat.of R ℂ

/-- The value of an actual singular cocycle on the image of one path. -/
def periodPathCocycleValue (j : TopCat.of (unbranchedCover b p) ⟶ X)
    (c : Representatives.singularCocycles (M (R := R)) X 1) (γ : TopCat.I ⟶ TopCat.of (unbranchedCover b p)) : ℂ :=
  ChainDual.singularDegreewiseChainDualEquiv (M (R := R)) X 1 c.val
    (ChainDual.simplexChain (TopCat.toSSet.obj X) (TopCat.toSSetObj₁Equiv.symm (γ ≫ j)))

/-- The restriction of the cocycle to any chart is the singular coboundary
of a local primitive of the prescribed holomorphic differential. -/
def RestrictsToPeriodPrimitives (j : TopCat.of (unbranchedCover b p) ⟶ X)
    (c : Representatives.singularCocycles (M (R := R)) X 1) (q : ℂ → ℂ) : Prop :=
  ∀ (D : UnbranchedAnalyticDisk b p) (F : ℂ → ℂ),
    (∀ z ∈ Metric.ball D.center D.radius, HasDerivAt F (q z/D.root z) z) →
    ∀ γ : TopCat.I ⟶ TopCat.of (unbranchedCover b p),
      (∀ s : TopCat.I, γ s ∈ D.sheet) →
      periodPathCocycleValue j c γ = F (γ 1).val.1 - F (γ 0).val.1

/-- Under the chart restriction identity, evaluation on a path equals its
actual interval integral. The cocycle kills the explicit native subdivision boundary. -/
theorem CoverIntervalPath.singularCocycle_evaluation (P : CoverIntervalPath b p)
    (j : TopCat.of (unbranchedCover b p) ⟶ X)
    (c : Representatives.singularCocycles (M (R := R)) X 1)
    (q : ℂ → ℂ) (hq : ∀ z ∉ range p, DifferentiableAt ℂ q z)
    (hLocal : RestrictsToPeriodPrimitives j c q) :
    ChainDual.singularDegreewiseChainDualEquiv (M (R := R)) X 1 c.val
      ((CoverPeriodWord.segment P).singularChain j) = P.integral q := by
  obtain ⟨t,n,D,F,_,_,_,hLocalData,hInt,z,hz⟩ := P.exists_primitive_sum_and_singular_boundary q hq (R := R) j
  let L := ChainDual.singularDegreewiseChainDualEquiv (M (R := R)) X 1 c.val
  have hKill := Evaluation.cocycle_evaluation_boundary (TopCat.toSSet.obj X) (M (R := R)) 1 2 c z
  change L ((Evaluation.singularScalarChains (R := R) X).d 2 1 z) = 0 at hKill
  rw [hz,map_sub,map_sum,sub_eq_zero] at hKill
  change L ((CoverPeriodWord.segment P).singularChain j) = _
  rw [← hKill,hInt,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  exact hLocal (D k) (F k) (hLocalData k).2
    (P.reparametrize (t k) (t (k.val+1))).toTopPath (hLocalData k).1

private theorem CoverPeriodWord.singularCocycle_evaluation_one
    (j : TopCat.of (unbranchedCover b p) ⟶ X)
    (c : Representatives.singularCocycles (M (R := R)) X 1)
    (hLocal : RestrictsToPeriodPrimitives j c (fun _ => 1))
    {x y : unbranchedCover b p} (W : CoverPeriodWord x y) :
    ChainDual.singularDegreewiseChainDualEquiv (M (R := R)) X 1 c.val (W.singularChain j) =
      W.integralOne := by
  induction W with
  | nil x => simp [CoverPeriodWord.singularChain,CoverPeriodWord.integralOne]
  | segment P => exact P.singularCocycle_evaluation j c (fun _ => 1) (fun _ _ => differentiableAt_const _) hLocal
  | append P Q hP hQ =>
    simp only [CoverPeriodWord.singularChain, CoverPeriodWord.integralOne, map_add]
    exact congrArg₂ (· + ·) hP hQ
  | reverse P hP =>
    simp only [CoverPeriodWord.singularChain, CoverPeriodWord.integralOne, map_neg]
    exact congrArg Neg.neg hP

/-- The chart restriction comparison identifies the native Betti pairing
on the exact closed word with the first-eigenform period used in the ratios.
One can take `R = ℚ` for the rational classes in the proper curve. -/
theorem ClosedPeriodWord.singularEvaluation_eq_integralOne (W : ClosedPeriodWord b p)
    (j : TopCat.of (unbranchedCover b p) ⟶ X)
    (c : Representatives.singularCocycles (M (R := R)) X 1)
    (hLocal : RestrictsToPeriodPrimitives j c (fun _ => 1)) :
    Evaluation.singularEvaluation (M (R := R)) X 1
      (Representatives.singularClass (M (R := R)) X 1 c) (W.singularClass j) = W.2.integralOne := by
  rw [ClosedPeriodWord.singularClass,Evaluation.singularEvaluation_class_class]
  exact W.2.singularCocycle_evaluation_one j c hLocal

#print axioms CoverIntervalPath.singularCocycle_evaluation
#print axioms ClosedPeriodWord.singularEvaluation_eq_integralOne

end

end Mumford.CyclicPeriodField

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

/-- For the proper algebraic normalization, the comparison evaluates on
the rational compact class used in the closed-word marking. -/
theorem compactPeriodWordClass_evaluation (b : CoverType) (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (W : ClosedPeriodWord b p)
    (c : Representatives.singularCocycles (ModuleCat.of ℚ ℂ)
      (TopCat.of (schemeComplexPoints (compactPeriodOver b p hp))) 1)
    (hLocal : RestrictsToPeriodPrimitives (compactPeriodPathInclusion b p hp) c (fun _ => 1)) :
    Evaluation.singularEvaluation (ModuleCat.of ℚ ℂ) _ 1
      (Representatives.singularClass (ModuleCat.of ℚ ℂ) _ 1 c)
      (compactPeriodWordClass b p hp W) = W.2.integralOne :=
  W.singularEvaluation_eq_integralOne _ c hLocal

#print axioms compactPeriodWordClass_evaluation

end

end MumfordUpstream.CyclicPeriodCompactCurve
