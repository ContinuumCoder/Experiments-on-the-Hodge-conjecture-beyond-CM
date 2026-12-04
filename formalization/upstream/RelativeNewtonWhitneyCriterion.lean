import MumfordUpstream.CubicBranchWhitneyPolynomial

/-! The isolated Newton criterion for Whitney (b), with its analytic
condition written as convergence of the normalized normal secant
component. The Newton hypotheses are checked for the actual cubic. -/

namespace MumfordUpstream.CubicAmbientTopology

open Set Filter Topology MvPolynomial
open Mumford.Cubic Mumford.CubicPlaneConfiguration
open Mumford.PolynomialQuotientsOn
open MumfordUpstream.CubicAnalyticJets

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

/-- The actual total equation associated with a polynomial in one
parameter and finitely many fibre coordinates. -/
def parameterPolynomialEquation {ι : Type*} (P : MvPolynomial ι (Polynomial ℂ))
    (x : ℂ × (ι → ℂ)) : ℂ :=
  eval x.2 (P.map (Polynomial.evalRingHom x.1))

/-- A degree-bounded family with constant compact Newton boundary,
nondegenerate compact faces, and isolated singular section at zero. -/
def ConvenientFixedNewtonFamily {ι : Type*} [Fintype ι]
    (S : Set ℂ) (P : MvPolynomial ι (Polynomial ℂ)) : Prop :=
  ∃ minimum : (ι → ℝ) → ℝ, ∀ s ∈ S,
    let F := P.map (Polynomial.evalRingHom s)
    eval (0 : ι → ℂ) F = 0 ∧
    (∀ i, ∃ k : ℕ, 0 < k ∧ Finsupp.single i k ∈ F.support) ∧
    (∀ (w : ι → ℝ), (∀ i, 0 < w i) →
      (∀ d ∈ F.support, minimum w ≤ Finsupp.weight w d) ∧
      (∃ d ∈ F.support, Finsupp.weight w d = minimum w) ∧
      ∀ x : ι → ℂ, (∀ i, x i ≠ 0) →
        ∃ i, eval x (pderiv i (weightedHomogeneousComponent w (minimum w) F)) ≠ 0) ∧
    ∀ᶠ x : ι → ℂ in 𝓝 0, (∀ i, eval x (pderiv i F) = 0) ↔ x = 0

/-- Whitney (b) for the smooth part and the section in the polynomial
chart. The normalized functional measures the distance of each secant
direction from the tangent hyperplane. -/
def PolynomialSectionWhitneyB {ι : Type*} [Fintype ι] (S : Set ℂ)
    (P : MvPolynomial ι (Polynomial ℂ)) : Prop :=
  ∀ s ∈ S, ∀ (x : ℕ → ℂ × (ι → ℂ)) (u : ℕ → ℂ),
    Tendsto x atTop (𝓝 (s,0)) → Tendsto u atTop (𝓝 s) →
    (∀ᶠ n in atTop, (x n).1 ∈ S ∧ u n ∈ S ∧ parameterPolynomialEquation P (x n) = 0 ∧
      (x n).2 ≠ 0 ∧ fderiv ℂ (parameterPolynomialEquation P) (x n) ≠ 0) →
    Tendsto (fun n =>
      ‖(fderiv ℂ (parameterPolynomialEquation P) (x n)) (x n - (u n, 0))‖ /
        (‖fderiv ℂ (parameterPolynomialEquation P) (x n)‖ * ‖x n - (u n,0)‖)) atTop (𝓝 0)

/-- The one-parameter isolated case of the Eyral–Oka Whitney theorem.
The implication is a classical input, expressed for arbitrary
polynomial equations in these coordinates. -/
def EyralOkaIsolatedNewtonWhitneyB : Prop :=
  ∀ {ι : Type} [Fintype ι] (S : Set ℂ) (P : MvPolynomial ι (Polynomial ℂ)),
    IsOpen S → ConvenientFixedNewtonFamily S P → PolynomialSectionWhitneyB S P

/-- The checked compact-face certificate supplies the literal
hypotheses of the classical Newton theorem, with no smoothness or
equisingularity assumption on the cubic fibers. -/
theorem convenientFixedNewtonFamily_of_certifiedBoundary
    {S : Set ℂ} (P : MvPolynomial NewtonVariable (Polynomial ℂ))
    (h : ∀ s ∈ S, HasCertifiedCompactNewtonBoundary (P.map (Polynomial.evalRingHom s))) :
    ConvenientFixedNewtonFamily S P := by
  refine ⟨newtonMinimum,fun s hs => ?_⟩
  let F := P.map (Polynomial.evalRingHom s)
  obtain ⟨hAxis,hFaces,hIsolated⟩ := h s hs
  refine ⟨?_,fun i => ⟨axisVertexDegree i,?_,hAxis i⟩,hFaces,hIsolated⟩
  · rw [eval_zero,constantCoeff_eq]
    by_contra h0
    have hP : 0 ∈ F.support := mem_support_iff.mpr h0
    let w : NewtonVariable → ℝ := fun _ => 1
    have hp (i : NewtonVariable) : 0 < w i := zero_lt_one
    have hMin := (hFaces w hp).1 0 hP
    rw [map_zero] at hMin
    exact not_lt_of_ge hMin (newtonMinimum_supporting hp).positive
  · cases i <;> decide

/-- The explicit corrected polynomial of either actual cubic section
satisfies Whitney (b) after applying the general published criterion. -/
theorem branchLine_section_polynomialWhitneyB
    (classical : EyralOkaIsolatedNewtonWhitneyB)
    {S : Set ℂ} (hS : IsOpen S) (q : CubicBranchParameter)
    (hGood : ∀ s ∈ S, Function.Injective (branchLineFromWitness q s).points ∧
      (branchLineFromWitness q s).toPlaneParameter ∈ certifiedCubicPlaneParameters)
    (j : Fin 2) :
    ∃ (D : Fin 4 → BranchPolynomial (polynomialQuotientRing (fun s : S => branchLineFromWitness q s.val)))
      (P : MvPolynomial NewtonVariable (Polynomial ℂ)) (b : Polynomial ℂ),
      PolynomialSectionWhitneyB S P ∧ D 3 = 0 ∧ (∀ i, (D i).IsHomogeneous 2) ∧ ∀ s : S,
        b.eval s.val ≠ 0 ∧ HasCertifiedCompactNewtonBoundary (P.map (Polynomial.evalRingHom s.val)) ∧
          ∃ (h₀ : (branchLineFromWitness q s.val).rows.entries 0 2 ≠ 0)
            (h₁ : (branchLineFromWitness q s.val).rows.entries 1 2 ≠ 0)
            (hA : (coefficients (branchLineFromWitness q s.val).rows (branchLineFromWitness q s.val).gamma).a5Base ≠ 0)
            (hdet : sectionChartEvaluation (branchLineFromWitness q s.val).rows (branchLineFromWitness q s.val).gamma
              h₀ h₁ hA sectionFrameDeterminant ≠ 0),
            let t := branchLineFromWitness q s.val
            let e := quotientEvaluation (fun u : S => branchLineFromWitness q u.val) s
            let L := movingFrameEquiv t.rows t.gamma h₀ h₁ hA hdet j
            ∀ x : Coordinates 5,
              eval (x ∘ newtonAnalyticIndex) (P.map (Polynomial.evalRingHom s.val)) =
                b.eval s.val * cubicAnalyticEquation (coefficients t.rows t.gamma) finiteEChart
                  (movingSectionChart t.rows t.gamma j (L (correctionFive (fun i => (D i).map e) x))) := by
  obtain ⟨D,P,b,hD3,hD,hP⟩ := branchLine_has_Newton_polynomial q hGood j
  refine ⟨D,P,b,classical S P hS ?_,hD3,hD,hP⟩
  exact convenientFixedNewtonFamily_of_certifiedBoundary P (fun s hs => (hP ⟨s,hs⟩).2.1)

#print axioms branchLine_section_polynomialWhitneyB

end
end MumfordUpstream.CubicAmbientTopology

