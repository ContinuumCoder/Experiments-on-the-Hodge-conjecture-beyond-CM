import Mumford.CubicFramedSectionSpecialization
import Mumford.ConvergentComplexCoefficients

/-! Coherent evaluation of the localized configuration chart along a
convergent sequence of plane configurations. -/

namespace Mumford.CubicPlaneConfiguration

open Mumford.Cubic Mumford.CubicDivisorTransition MvPolynomial Filter
open scoped Topology

noncomputable section

set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

private theorem tendsto_localization_eval {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (S : Submonoid A) [IsLocalization S B]
    (e : Option ℕ → B →+* ℂ)
    (h : ∀ a : A, Tendsto (fun n => e (some n) (algebraMap A B a)) atTop
      (𝓝 (e none (algebraMap A B a)))) (b : B) :
    Tendsto (fun n => e (some n) b) atTop (𝓝 (e none b)) := by
  obtain ⟨a,s,rfl⟩ := IsLocalization.exists_mk'_eq S b
  have hn (j : Option ℕ) : e j (algebraMap A B (s : A)) ≠ 0 :=
    (IsLocalization.map_units B s).map (e j) |>.ne_zero
  have hr (j : Option ℕ) : e j (IsLocalization.mk' B a s) =
      e j (algebraMap A B a) / e j (algebraMap A B (s : A)) := by
    apply (eq_div_iff (hn j)).mpr
    have he := congrArg (e j) (IsLocalization.mk'_spec B a s)
    simpa only [map_mul] using he
  have hdiv := (h a).div (h (s : A)) (hn none)
  change Tendsto (fun n => e (some n) (algebraMap A B a) / e (some n) (algebraMap A B (s : A))) atTop _ at hdiv
  simpa only [hr] using hdiv

variable (P : Option ℕ → PlaneRows ℂ) (lambdaValue : Option ℕ → ℂ)
  (h₀ : ∀ j, (P j).entries 0 2 ≠ 0) (h₁ : ∀ j, (P j).entries 1 2 ≠ 0)
  (hA : ∀ j, (coefficients (P j) (lambdaValue j)).a5Base ≠ 0)
  (hdet : ∀ j, sectionChartEvaluation (P j) (lambdaValue j) (h₀ j) (h₁ j) (hA j) sectionFrameDeterminant ≠ 0)

private def evaluationAt (j : Option ℕ) : ConfigurationRing →+* ℂ :=
  eval₂Hom (Rat.castHom ℂ) (Sum.elim (fun x => (P j).entries x.1 x.2) (fun _ => lambdaValue j))

set_option backward.isDefEq.respectTransparency true in
private theorem evaluationAt_tendsto
    (hP : ∀ i j, Tendsto (fun n => (P (some n)).entries i j) atTop (𝓝 ((P none).entries i j)))
    (hlambda : Tendsto (fun n => lambdaValue (some n)) atTop (𝓝 (lambdaValue none)))
    (p : ConfigurationRing) : Tendsto (fun n => evaluationAt P lambdaValue (some n) p) atTop
      (𝓝 (evaluationAt P lambdaValue none p)) := by
  refine MvPolynomial.induction_on (motive := fun f => Tendsto
    (fun n => evaluationAt P lambdaValue (some n) f) atTop
    (𝓝 (evaluationAt P lambdaValue none f))) p ?_ ?_ ?_
  · intro c
    simp [evaluationAt]
  · intro p q hp hq
    have h (j : Option ℕ) : evaluationAt P lambdaValue j (p + q) =
        evaluationAt P lambdaValue j p + evaluationAt P lambdaValue j q :=
      (evaluationAt P lambdaValue j).map_add p q
    simpa only [h] using hp.add hq
  · intro p x hp
    have hx : Tendsto (fun n => evaluationAt P lambdaValue (some n) (X x)) atTop
        (𝓝 (evaluationAt P lambdaValue none (X x))) := by
      cases x with
      | inl u => simpa [evaluationAt] using hP u.1 u.2
      | inr u => simpa [evaluationAt] using hlambda
    have h (j : Option ℕ) : evaluationAt P lambdaValue j (p * X x) =
        evaluationAt P lambdaValue j p * evaluationAt P lambdaValue j (X x) :=
      (evaluationAt P lambdaValue j).map_mul p (X x)
    simpa only [h] using hp.mul hx

private theorem configurationEvaluation_map_evalAt (j : Option ℕ) (p : ConfigurationRing) :
    configurationEvaluation (P j) (lambdaValue j) (h₀ j) (h₁ j)
      (algebraMap ConfigurationRing ConfigurationChart p) = evaluationAt P lambdaValue j p := by
  rw [configurationEvaluation, IsLocalization.Away.lift_eq]
  rfl

/-- Evaluation at a convergent sequence of plane configurations on the pivot chart. -/
theorem configurationEvaluation_tendsto
    (hP : ∀ i j, Tendsto (fun n => (P (some n)).entries i j) atTop (𝓝 ((P none).entries i j)))
    (hlambda : Tendsto (fun n => lambdaValue (some n)) atTop (𝓝 (lambdaValue none)))
    (a : ConfigurationChart) : Tendsto (fun n => configurationEvaluation (P (some n))
      (lambdaValue (some n)) (h₀ (some n)) (h₁ (some n)) a) atTop
      (𝓝 (configurationEvaluation (P none) (lambdaValue none) (h₀ none) (h₁ none) a)) := by
  let e (j : Option ℕ) := configurationEvaluation (P j) (lambdaValue j) (h₀ j) (h₁ j)
  refine tendsto_localization_eval (Submonoid.powers pivotProduct) e ?_ a
  intro p
  simpa only [e, configurationEvaluation_map_evalAt] using evaluationAt_tendsto P lambdaValue hP hlambda p

/-- Every actual rational expression on the localization of the frame
chart converges under a convergent sequence of configurations with its
limit in the same chart. -/
theorem framedConfigurationPoint_tendsto
    (hP : ∀ i j, Tendsto (fun n => (P (some n)).entries i j) atTop (𝓝 ((P none).entries i j)))
    (hlambda : Tendsto (fun n => lambdaValue (some n)) atTop (𝓝 (lambdaValue none)))
    (a : FrameChart) : Tendsto (fun n => framedConfigurationPoint (P (some n)) (lambdaValue (some n))
      (h₀ (some n)) (h₁ (some n)) (hA (some n)) (hdet (some n)) a) atTop
      (𝓝 (framedConfigurationPoint (P none) (lambdaValue none) (h₀ none) (h₁ none) (hA none) (hdet none) a)) := by
  let e₀ (j : Option ℕ) := configurationEvaluation (P j) (lambdaValue j) (h₀ j) (h₁ j)
  let e₁ (j : Option ℕ) := sectionChartEvaluation (P j) (lambdaValue j) (h₀ j) (h₁ j) (hA j)
  let e₂ (j : Option ℕ) := framedConfigurationPoint (P j) (lambdaValue j) (h₀ j) (h₁ j) (hA j) (hdet j)
  have hE₀ (b : ConfigurationChart) : Tendsto (fun n => e₀ (some n) b) atTop (𝓝 (e₀ none b)) :=
    configurationEvaluation_tendsto P lambdaValue h₀ h₁ hP hlambda b
  have hE₁ (b : SecondSectionChart) : Tendsto (fun n => e₁ (some n) b) atTop (𝓝 (e₁ none b)) := by
    refine tendsto_localization_eval (Submonoid.powers universalCubicCoefficients.a5Base) e₁ ?_ b
    intro p
    simpa only [e₁, e₀, sectionChartEvaluation_algebraMap] using hE₀ p
  refine tendsto_localization_eval (Submonoid.powers sectionFrameDeterminant) e₂ ?_ a
  intro p
  change Tendsto (fun n => e₂ (some n) (frameChartMap p)) atTop (𝓝 (e₂ none (frameChartMap p)))
  simpa only [e₂, e₁, framedConfigurationPoint, frameChartEvaluation_map] using hE₁ p

/-- An actual convergent sequence of configurations induces a single
ring homomorphism from the localized configuration chart. -/
def convergentFramedConfigurationPoint
    (hP : ∀ i j, Tendsto (fun n => (P (some n)).entries i j) atTop (𝓝 ((P none).entries i j)))
    (hlambda : Tendsto (fun n => lambdaValue (some n)) atTop (𝓝 (lambdaValue none))) :
    FrameChart →+* ConvergentComplexCoefficients where
  toFun a := ⟨fun j => framedConfigurationPoint (P j) (lambdaValue j) (h₀ j) (h₁ j) (hA j) (hdet j) a,
    framedConfigurationPoint_tendsto P lambdaValue h₀ h₁ hA hdet hP hlambda a⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_one' := Subtype.ext (funext fun _ => map_one _)
  map_add' a b := Subtype.ext (funext fun _ => map_add _ a b)
  map_mul' a b := Subtype.ext (funext fun _ => map_mul _ a b)

/-- Coordinates consisting of the three scalar coefficients and the five linear forms. -/
def coefficientCoordinates {R : Type*} (A : CubicCoefficients R) : (Fin 3 ⊕ (Fin 5 × Fin 6)) → R
  | .inl i => ![A.lambda, A.a5, A.a5Base] i
  | .inr (j,i) =>
    let L := ![A.u, A.v, A.a6, A.j7, A.j8] j
    ![L.e, L.eBase, L.b, L.f, L.x, L.xBase] i

theorem coefficientCoordinates_map {R S : Type*} [CommRing R] [CommRing S]
    (A : CubicCoefficients R) (f : R →+* S) (i : Fin 3 ⊕ (Fin 5 × Fin 6)) :
    coefficientCoordinates (A.map f) i = f (coefficientCoordinates A i) := by
  rcases i with i | ⟨j,i⟩
  · fin_cases i <;> rfl
  · fin_cases j <;> fin_cases i <;> rfl

include h₀ h₁ in
/-- The coefficients of the actual cubic family converge when the plane rows
and parameter converge and the sequence stays in the pivot chart. -/
theorem coefficientCoordinates_tendsto
    (hP : ∀ i j, Tendsto (fun n => (P (some n)).entries i j) atTop (𝓝 ((P none).entries i j)))
    (hlambda : Tendsto (fun n => lambdaValue (some n)) atTop (𝓝 (lambdaValue none))) :
    Tendsto (fun n => coefficientCoordinates (coefficients (P (some n)) (lambdaValue (some n)))) atTop
      (𝓝 (coefficientCoordinates (coefficients (P none) (lambdaValue none)))) := by
  have h (j : Option ℕ) := universalCubicCoefficients_specialize (P j) (lambdaValue j) (h₀ j) (h₁ j)
  apply tendsto_pi_nhds.mpr
  intro i
  simp only [← h, coefficientCoordinates_map]
  exact configurationEvaluation_tendsto P lambdaValue h₀ h₁ hP hlambda (coefficientCoordinates universalCubicCoefficients i)

#print axioms framedConfigurationPoint_tendsto
#print axioms convergentFramedConfigurationPoint
#print axioms coefficientCoordinates_tendsto

end

end Mumford.CubicPlaneConfiguration
