import MumfordUpstream.CubicMovingPoleJets
import Mumford.CubicGlobalJets

/-! The global coefficient calculation and the local meromorphic jets use
the same moving points. Their finite charts differ by a coordinate permutation. -/

namespace MumfordUpstream.CubicAnalyticJets

open MvPolynomial
open Mumford.Cubic Mumford.CubicPlaneConfiguration

noncomputable section

private def coefficientChartPermutation : Fin 5 ≃ Fin 5 :=
  (Equiv.swap 1 3).trans (Equiv.swap 1 2)

private def branchChartPermutation : Fin 4 ≃ Fin 4 :=
  (Equiv.swap 1 3).trans (Equiv.swap 1 2)

private theorem coefficientChartPermutation_castSucc (i : Fin 4) :
    coefficientChartPermutation i.castSucc = (branchChartPermutation i).castSucc := by
  fin_cases i <;> decide

private theorem polynomialGerm_rename_mem_analyticPointIdeal (p : JetPolynomial ℂ) :
    polynomialGerm 5 (rename coefficientChartPermutation p) ∈ analyticPointIdeal ↔ p ∈ jetVanishingIdeal ℂ := by
  rw [polynomialGerm_mem_analyticPointIdeal, mem_jetVanishingIdeal_iff]
  have hz : (0 : Coordinates 5) ∘ coefficientChartPermutation = 0 := rfl
  have ho : p ∈ Mumford.Cubic.originIdeal ℂ ↔ eval (0 : Coordinates 5) p = 0 := by
    rw [Mumford.Cubic.mem_originIdeal, eval_zero, constantCoeff_eq]
  rw [ho, eval_rename, hz]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h i
    have hi := h (branchChartPermutation i)
    rw [← coefficientChartPermutation_castSucc, pderiv_rename coefficientChartPermutation.injective,
      eval_rename, hz] at hi
    exact hi
  · intro h i
    obtain ⟨i, rfl⟩ := branchChartPermutation.surjective i
    rw [← coefficientChartPermutation_castSucc, pderiv_rename coefficientChartPermutation.injective, eval_rename, hz]
    exact h i

variable (P : PlaneRows ℂ) (lambdaValue : ℂ)

def movingNumeratorGerm (A B C D : Polynomial ℂ) (j : Fin 2) : OriginGerm 5 :=
  let q := actualFramedCenter P lambdaValue j
  polynomialGerm 5 (rename coefficientChartPermutation
    (translatedGlobalNumerator A B C D (q 0) (q 3) (q 1) (q 2)))

/-- A numerator with zero value at a moving section defines a genuine
meromorphic double-pole germ at that section. -/
def movingDoublePole (A B C D : Polynomial ℂ) (j : Fin 2)
    (h : movingNumeratorGerm P lambdaValue A B C D j ∈ originIdeal 5) :
    doublePoleSpace (unframedMovingChartGerm P lambdaValue j) :=
  numeratorToDoublePole (unframedMovingChartGerm_ne_zero P lambdaValue j)
    ⟨movingNumeratorGerm P lambdaValue A B C D j, h⟩

/-- The two moving meromorphic jet maps kill no nonzero odd numerator
satisfying the global pole transition. -/
theorem movingOddDoublePoleNumerator_eq_zero (A B C D : Polynomial ℂ)
    (hregular : globalDoublePoleTransition A B C D 0)
    (hroot : framedSecondSectionRoot P lambdaValue ≠ 0)
    (h : ∀ j, movingNumeratorGerm P lambdaValue A B C D j ∈ originIdeal 5)
    (hjets : ∀ j, doublePoleJet (unframedMovingChartGerm_ne_zero P lambdaValue j)
      (movingDoublePole P lambdaValue A B C D j (h j)) = 0)
    (x b f : ℂ) : A + Polynomial.C x * B + Polynomial.C b * C + Polynomial.C f * D = 0 := by
  apply regularZFreePoleNumerator_eq_zero A B C D hregular hroot _ _ x b f
  · have hj := (doublePoleJet_eq_zero_iff (unframedMovingChartGerm_ne_zero P lambdaValue 0)
      ⟨movingNumeratorGerm P lambdaValue A B C D 0, h 0⟩).mp (hjets 0)
    exact (polynomialGerm_rename_mem_analyticPointIdeal _).mp hj
  · have hj := (doublePoleJet_eq_zero_iff (unframedMovingChartGerm_ne_zero P lambdaValue 1)
      ⟨movingNumeratorGerm P lambdaValue A B C D 1, h 1⟩).mp (hjets 1)
    exact (polynomialGerm_rename_mem_analyticPointIdeal _).mp hj

/-- The second section has nonzero base coordinate on the same certified
open used for the Newton normal forms. -/
theorem framedSecondSectionRoot_ne_zero_on_newtonOpen
    (h₀ : P.entries 0 2 ≠ 0) (h₁ : P.entries 1 2 ≠ 0)
    (hA : (coefficients P lambdaValue).a5Base ≠ 0)
    (hdet : sectionChartEvaluation P lambdaValue h₀ h₁ hA sectionFrameDeterminant ≠ 0)
    (hOpen : NewtonFaceFamily.fieldPoint (framedConfigurationPoint P lambdaValue h₀ h₁ hA hdet) ∈
      configurationNewtonFaces.principalOpen) : framedSecondSectionRoot P lambdaValue ≠ 0 := by
  let e := framedConfigurationPoint P lambdaValue h₀ h₁ hA hdet
  let F := configurationNewtonAtPoint P lambdaValue h₀ h₁ hA hdet
  have hCertificate : F.certificate ≠ 0 := (configurationNewtonFaces.fieldPoint_mem_principalOpen e).mp hOpen
  have hn := (F.quarticFaceTests_of_certificate_ne_zero hCertificate 1).1
  change (configurationNewtonAtPoint P lambdaValue h₀ h₁ hA hdet).cubic 1 ≠ 0 at hn
  rw [configurationNewtonFaces_atPoint_cubic] at hn
  intro h
  exact hn (by simp [actualFramedCubic, h])

#print axioms movingOddDoublePoleNumerator_eq_zero
#print axioms framedSecondSectionRoot_ne_zero_on_newtonOpen

end

end MumfordUpstream.CubicAnalyticJets
