import Mumford.CubicMovingPolynomialNormalForm
import Mumford.CubicAnalyticCorrection
import MumfordUpstream.CubicAnalyticJets

/-! The moving Newton normal form is an identity in the same analytic local
ring used for the cubic pole filtration. -/

namespace MumfordUpstream.CubicAnalyticJets

open Filter MvPolynomial
open Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.CubicDivisorTransition
open OAI.AlgebraicGeometry.Comparison.Betti
open scoped Topology ContDiff

noncomputable section

private def firstFour : Coordinates 5 →L[ℂ] Coordinates 4 :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) i.castSucc)

/-- The quadratic correction fixes the distinguished square coordinate. -/
def correctionFive (D : Fin 4 → BranchPolynomial ℂ) (x : Coordinates 5) : Coordinates 5 :=
  Fin.snoc (analyticCorrection D (firstFour x)) (x (Fin.last 4))

@[simp] theorem correctionFive_last (D : Fin 4 → BranchPolynomial ℂ) (x : Coordinates 5) :
    correctionFive D x (Fin.last 4) = x (Fin.last 4) := Fin.snoc_last _ _

@[simp] theorem correctionFive_castSucc (D : Fin 4 → BranchPolynomial ℂ) (x : Coordinates 5) (i : Fin 4) :
    correctionFive D x i.castSucc = analyticCorrection D (firstFour x) i := Fin.snoc_castSucc _ _ _

theorem analyticAt_correctionFive (D : Fin 4 → BranchPolynomial ℂ) (x : Coordinates 5) :
    AnalyticAt ℂ (correctionFive D) x := by
  apply AnalyticAt.pi
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp_rw [correctionFive_last]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (Fin.last 4)).analyticAt x
  · simp_rw [correctionFive_castSucc]
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) j).analyticAt _).comp
      ((analyticAt_analyticCorrection D (firstFour x)).comp (firstFour.analyticAt x))

theorem correctionFive_zero (D : Fin 4 → BranchPolynomial ℂ) (hD : ∀ i, (D i).IsHomogeneous 2) :
    correctionFive D 0 = 0 := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact correctionFive_last D 0
  · rw [correctionFive_castSucc, map_zero, analyticCorrection_zero D hD]
    rfl

private theorem differentiable_correctionFive (D : Fin 4 → BranchPolynomial ℂ) :
    Differentiable ℂ (correctionFive D) := fun x => (analyticAt_correctionFive D x).differentiableAt

theorem correctionFive_hasFDerivAt (D : Fin 4 → BranchPolynomial ℂ)
    (hD : ∀ i, (D i).IsHomogeneous 2) : HasFDerivAt (correctionFive D)
      (ContinuousLinearEquiv.refl ℂ (Coordinates 5) : Coordinates 5 →L[ℂ] Coordinates 5) 0 := by
  rw [hasFDerivAt_pi']
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [correctionFive_last, ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.comp_id]
    exact (hasStrictFDerivAt_apply (𝕜 := ℂ) (Fin.last 4) (0 : Coordinates 5)).hasFDerivAt
  · simp only [correctionFive_castSucc, ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.comp_id]
    have hFirst := firstFour.hasFDerivAt (x := (0 : Coordinates 5))
    have hA := analyticCorrection_hasFDerivAt D hD
    rw [← map_zero firstFour] at hA
    have hC := hA.comp (0 : Coordinates 5) hFirst
    have hj := (hasStrictFDerivAt_apply (𝕜 := ℂ) j (analyticCorrection D (firstFour 0))).hasFDerivAt
    convert hj.comp (0 : Coordinates 5) hC using 1
    all_goals rfl

/-- The exact five-variable substitution inducing the germ pullback is an
analytic local isomorphism at the origin. -/
theorem correctionFive_localEquiv (D : Fin 4 → BranchPolynomial ℂ)
    (hD : ∀ i, (D i).IsHomogeneous 2) :
    ∃ U : OpenPartialHomeomorph (Coordinates 5) (Coordinates 5),
      0 ∈ U.source ∧ 0 ∈ U.target ∧ (U : Coordinates 5 → Coordinates 5) = correctionFive D ∧
        AnalyticAt ℂ (U.symm : Coordinates 5 → Coordinates 5) 0 := by
  let hc : ContDiffAt ℂ ω (correctionFive D) 0 := (analyticAt_correctionFive D 0).contDiffAt
  let hd := correctionFive_hasFDerivAt D hD
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by decide
  let U := hc.toOpenPartialHomeomorph (correctionFive D) hd hn
  refine ⟨U, hc.mem_toOpenPartialHomeomorph_source hd hn, ?_, rfl, ?_⟩
  · simpa only [correctionFive_zero D hD] using hc.image_mem_toOpenPartialHomeomorph_target hd hn
  · change AnalyticAt ℂ (hc.localInverse hd hn) 0
    simpa only [correctionFive_zero D hD] using (hc.to_localInverse hd hn).analyticAt

/-- Pullback on the actual holomorphic local ring by the indicated
polynomial correction. -/
def correctionGermPullback (D : Fin 4 → BranchPolynomial ℂ) (hD : ∀ i, (D i).IsHomogeneous 2) :
    OriginGerm 5 →+* OriginGerm 5 :=
  GermCoordinateEquiv.AnalyticLocal.holomorphicPullbackAt (correctionFive D)
    (differentiable_correctionFive D) 0 0 (correctionFive_zero D hD)

/-- The normalized chart equation and its polynomial pullback represent
exactly the asserted analytic germs. -/
theorem correctionGermPullback_polynomial (D : Fin 4 → BranchPolynomial ℂ)
    (hD : ∀ i, (D i).IsHomogeneous 2) (Q : BranchPolynomial ℂ) :
    correctionGermPullback D hD (polynomialGerm 5 (X (Fin.last 4) ^ 2 + rename Fin.castSucc Q)) =
      polynomialGerm 5 (X (Fin.last 4) ^ 2 + rename Fin.castSucc (branchCorrection D Q)) := by
  apply Subtype.ext
  rw [correctionGermPullback, GermCoordinateEquiv.AnalyticLocal.holomorphicPullbackAt_val
      (correctionFive D) (differentiable_correctionFive D) 0 0 (correctionFive_zero D hD),
    polynomialGerm_germ, polynomialGerm_germ]
  apply congrArg (fun f : Coordinates 5 → ℂ => (f : Germ (𝓝 (0 : Coordinates 5)) ℂ))
  funext x
  simp only [map_add, map_pow, eval_X, correctionFive_last, eval_rename, Function.comp_apply]
  have hL : correctionFive D x ∘ Fin.castSucc = analyticCorrection D (firstFour x) := by
    funext i
    exact correctionFive_castSucc D x i
  have hR : x ∘ Fin.castSucc = firstFour x := rfl
  rw [hL, hR, eval_branchCorrection]

private def newtonToAnalytic : NewtonVariable → Fin 5
  | .z => Fin.last 4
  | .t => 3
  | .p => 0
  | .q => 1
  | .r => 2

private theorem newtonToAnalytic_comp : newtonToAnalytic ∘ branchToNewton = Fin.castSucc := by
  funext i
  fin_cases i <;> rfl

variable (P : PlaneRows ℂ) (lambdaValue : ℂ)
  (h₀ : P.entries 0 2 ≠ 0) (h₁ : P.entries 1 2 ≠ 0)
  (hA : (coefficients P lambdaValue).a5Base ≠ 0)
  (hdet : sectionChartEvaluation P lambdaValue h₀ h₁ hA sectionFrameDeterminant ≠ 0)

/-- The actual framed equation as an element of the analytic local ring. -/
def framedChartGerm (j : Fin 2) : OriginGerm 5 :=
  polynomialGerm 5 (X (Fin.last 4) ^ 2 + rename Fin.castSucc
    (actualFramedBranchEquation P lambdaValue h₀ h₁ hA hdet j))

/-- The actual moving finite chart acquires its Newton expression in the
existing ring of holomorphic germs. -/
theorem framedChartGerm_newton_on_open
    (hOpen : NewtonFaceFamily.fieldPoint (framedConfigurationPoint P lambdaValue h₀ h₁ hA hdet) ∈
      configurationNewtonFaces.principalOpen) (j : Fin 2) :
    ∃ (D : Fin 4 → BranchPolynomial ℂ) (G : MvPolynomial NewtonVariable ℂ) (hD : ∀ i, (D i).IsHomogeneous 2),
      D 3 = 0 ∧ (∀ d ∈ G.support, d .z = 0 ∧ 5 ≤ ∑ i, d i) ∧
      let F := configurationNewtonAtPoint P lambdaValue h₀ h₁ hA hdet
      correctionGermPullback D hD (framedChartGerm P lambdaValue h₀ h₁ hA hdet j) =
        polynomialGerm 5 (rename newtonToAnalytic (normalizedLocalPolynomial (F.cubic j) (F.constant j) (F.quartic j) + G)) := by
  obtain ⟨D, G, hT, hD, hG, hForm⟩ :=
    actualFramedEquation_normalForm_on_open P lambdaValue h₀ h₁ hA hdet hOpen j
  refine ⟨D, G, hD, hT, hG, ?_⟩
  dsimp only
  rw [framedChartGerm, correctionGermPullback_polynomial]
  have h := congrArg (rename newtonToAnalytic) hForm
  rw [map_add (rename newtonToAnalytic), map_pow (rename newtonToAnalytic), rename_X,
    rename_rename, newtonToAnalytic_comp] at h
  exact congrArg (polynomialGerm 5) h

#print axioms correctionGermPullback_polynomial
#print axioms correctionFive_localEquiv
#print axioms framedChartGerm_newton_on_open

end

end MumfordUpstream.CubicAnalyticJets
