import Mumford.CubicFrameConvergence
import Mumford.CubicConvergentCorrections
import Mumford.CubicMovingIsolation

/-! A common polynomial correction for actual convergent configurations. -/

namespace Mumford.CubicPlaneConfiguration

open Mumford.Cubic Mumford.CubicDivisorTransition Filter MvPolynomial
open scoped Topology Polynomial

noncomputable section

set_option maxHeartbeats 1700000
set_option maxRecDepth 4096

private abbrev R := ConvergentComplexCoefficients

private theorem polynomial_eq_of_specializations {ν : Type*} (a b : MvPolynomial ν R)
    (h : ∀ j, a.map (convergentComplexEval j) = b.map (convergentComplexEval j)) : a = b := by
  apply MvPolynomial.ext
  intro d
  apply Subtype.ext
  funext j
  change convergentComplexEval j (a.coeff d) = convergentComplexEval j (b.coeff d)
  rw [← coeff_map, ← coeff_map, h]

variable (P : Option ℕ → PlaneRows ℂ) (lambdaValue : Option ℕ → ℂ)
  (h₀ : ∀ j, (P j).entries 0 2 ≠ 0) (h₁ : ∀ j, (P j).entries 1 2 ≠ 0)
  (hA : ∀ j, (coefficients (P j) (lambdaValue j)).a5Base ≠ 0)
  (hdet : ∀ j, sectionChartEvaluation (P j) (lambdaValue j) (h₀ j) (h₁ j) (hA j) sectionFrameDeterminant ≠ 0)

/-- For any convergent sequence of actual configurations on the certificate
open, a single coherent correction of either moving frame excludes a
sequence of nonzero corrected critical points tending to the section. -/
theorem actual_convergent_frames_no_coalescence
    (hP : ∀ i j, Tendsto (fun n => (P (some n)).entries i j) atTop (𝓝 ((P none).entries i j)))
    (hlambda : Tendsto (fun n => lambdaValue (some n)) atTop (𝓝 (lambdaValue none)))
    (hOpen : ∀ j, NewtonFaceFamily.fieldPoint (framedConfigurationPoint (P j) (lambdaValue j)
      (h₀ j) (h₁ j) (hA j) (hdet j)) ∈ configurationNewtonFaces.principalOpen) (k : Fin 2) :
    ∃ D : Fin 4 → BranchPolynomial R, D 3 = 0 ∧ (∀ i, (D i).IsHomogeneous 2) ∧
      ∀ (x : ℕ → NewtonVariable → ℂ), Tendsto x atTop (𝓝 0) →
        (∀ᶠ n in atTop, x n ≠ 0 ∧ ∀ i, eval (x n) (pderiv i (X .z ^ 2 + rename branchToNewton
          (branchCorrection (fun j => (D j).map (convergentComplexEval (some n)))
            (actualFramedBranchEquation (P (some n)) (lambdaValue (some n))
              (h₀ (some n)) (h₁ (some n)) (hA (some n)) (hdet (some n)) k)))) = 0) → False := by
  let e := convergentFramedConfigurationPoint P lambdaValue h₀ h₁ hA hdet hP hlambda
  let F (j : Option ℕ) := configurationNewtonAtPoint (P j) (lambdaValue j) (h₀ j) (h₁ j) (hA j) (hdet j)
  let A := framedCoefficients.map e
  let p : Fin 5 → R := e ∘ framedCentre k
  let v : Fin 4 → Fin 5 → R := fun i => e ∘ framedAxis k i
  let c := e (configurationNewtonFaces.cubic k)
  have hTest (j : Option ℕ) : (F j).cubic k ≠ 0 ∧ QuarticFaceTests ((F j).constant k) ((F j).quartic k) :=
    (F j).quarticFaceTests_of_certificate_ne_zero
      ((configurationNewtonFaces.fieldPoint_mem_principalOpen _).mp (hOpen j)) k
  have hc (j : Option ℕ) : convergentComplexEval j c ≠ 0 := (hTest j).1
  let κ := convergentComplexUnit c hc
  have hA' (j : Option ℕ) : A.map (convergentComplexEval j) = coefficients (P j) (lambdaValue j) :=
    framedConfigurationPoint_coefficients (P j) (lambdaValue j) (h₀ j) (h₁ j) (hA j) (hdet j)
  have hp (j : Option ℕ) : convergentComplexEval j ∘ p = actualFramedCenter (P j) (lambdaValue j) k :=
    framedCentre_atPoint (P j) (lambdaValue j) (h₀ j) (h₁ j) (hA j) (hdet j) k
  have hv (j : Option ℕ) (i : Fin 4) : convergentComplexEval j ∘ v i =
      actualFramedAxis (P j) (lambdaValue j) (h₀ j) (h₁ j) (hA j) (hdet j) k i :=
    framedAxis_atPoint (P j) (lambdaValue j) (h₀ j) (h₁ j) (hA j) (hdet j) k i
  have hv' (j : Option ℕ) : (fun i => convergentComplexEval j ∘ v i) =
      actualFramedAxis (P j) (lambdaValue j) (h₀ j) (h₁ j) (hA j) (hdet j) k := funext (hv j)
  have hc' (j : Option ℕ) : convergentComplexEval j (κ : R) = actualFramedCubic (P j) (lambdaValue j) k :=
    configurationNewtonFaces_atPoint_cubic (P j) (lambdaValue j) (h₀ j) (h₁ j) (hA j) (hdet j) k
  have hLow (n : ℕ) (hn : n < 3) : frameLineCoefficient A p v n = 0 := by
    apply polynomial_eq_of_specializations
    intro j
    rw [map_zero, frameLineCoefficient_map, hA', hp, hv']
    exact (actualFramedTaylor_leading (P j) (lambdaValue j) (h₀ j) (h₁ j) (hA j) (hdet j) k).1 n hn
  have hThree : frameLineCoefficient A p v 3 = C (κ : R) * X 0 * X 1 * X 2 := by
    apply polynomial_eq_of_specializations
    intro j
    rw [frameLineCoefficient_map, hA', hp, hv']
    simp only [map_mul, map_C, map_X, hc']
    exact (actualFramedTaylor_leading (P j) (lambdaValue j) (h₀ j) (h₁ j) (hA j) (hdet j) k).2
  have hTests (j : Option ℕ) : QuarticFaceTests
      ((linePolynomial (A.map (convergentComplexEval j)) (convergentComplexEval j ∘ p) (convergentComplexEval j ∘ v 3)).coeff 4)
      (fun a => nonconstantAxisQuartic (A.map (convergentComplexEval j)) (convergentComplexEval j ∘ p)
        (convergentComplexEval j ∘ v (branchAxisIndex a).castSucc) (convergentComplexEval j ∘ v 3)) := by
    simp only [hA', hp, hv]
    have hd : (F j).constant k = (linePolynomial (coefficients (P j) (lambdaValue j))
        (actualFramedCenter (P j) (lambdaValue j) k)
        (actualFramedAxis (P j) (lambdaValue j) (h₀ j) (h₁ j) (hA j) (hdet j) k 3)).coeff 4 :=
      configurationNewtonFaces_atPoint_constant (P j) (lambdaValue j) (h₀ j) (h₁ j) (hA j) (hdet j) k
    have hq : (F j).quartic k = fun a => nonconstantAxisQuartic (coefficients (P j) (lambdaValue j))
        (actualFramedCenter (P j) (lambdaValue j) k)
        (actualFramedAxis (P j) (lambdaValue j) (h₀ j) (h₁ j) (hA j) (hdet j) k (branchAxisIndex a).castSucc)
        (actualFramedAxis (P j) (lambdaValue j) (h₀ j) (h₁ j) (hA j) (hdet j) k 3) := by
      funext a
      rw [configurationNewtonFaces_atPoint_quartic (P j) (lambdaValue j) (h₀ j) (h₁ j) (hA j) (hdet j) k a]
      cases a <;> rfl
    rw [← hd, ← hq]
    exact (hTest j).2
  obtain ⟨D,hD₃,hD,hNo⟩ := convergent_frames_coherent_correction_no_coalescence A p v κ hLow hThree hTests
  refine ⟨D,hD₃,hD,fun x hx hcrit => hNo x hx ?_⟩
  filter_upwards [hcrit] with n hn
  refine ⟨hn.1,fun i => ?_⟩
  simp only [map_add, map_pow, map_X, map_rename, branchCorrection_map, equationInFrame_map, hA', hp, hv']
  simpa only [map_add,actualFramedBranchEquation] using hn.2 i

#print axioms actual_convergent_frames_no_coalescence

end

end Mumford.CubicPlaneConfiguration
