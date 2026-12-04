import Mumford.ConvergentComplexCoefficients
import Mumford.CubicFrameCoefficientMaps
import Mumford.CubicMovingNoCoalescence

/-! One simultaneous quartic correction for a convergent sequence of frames. -/

namespace Mumford.CubicPlaneConfiguration

open Mumford.Cubic Mumford.CubicDivisorTransition MvPolynomial Filter
open scoped Topology Polynomial

noncomputable section

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

private abbrev R := ConvergentComplexCoefficients

private theorem branchToNewton_injective : Function.Injective branchToNewton := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | cases h

private theorem branchToNewton_z_not_mem : NewtonVariable.z ∉ Set.range branchToNewton := by
  rintro ⟨i, h⟩
  fin_cases i <;> cases h

private theorem specialize_renamed_tail (T : BranchPolynomial R)
    (hT : ∀ d ∈ T.support, 5 ≤ d.degree) (j : Option ℕ) :
    ∀ d ∈ ((rename branchToNewton T).map (convergentComplexEval j)).support,
      d .z = 0 ∧ 5 ≤ ∑ i, d i := by
  intro d hd
  have h := convergentPolynomial_support (rename branchToNewton T) j hd
  rw [support_rename_of_injective branchToNewton_injective] at h
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
  exact ⟨Finsupp.mapDomain_of_notMem_range a NewtonVariable.z branchToNewton_z_not_mem,
    by simpa only [← Finsupp.degree_eq_sum, Finsupp.degree_mapDomain] using hT a ha⟩

private theorem complex_frame_after_correction {S : Type*} [CommRing S]
    (e : S →+* ℂ) (A : CubicCoefficients S) (p : Fin 5 → S) (v : Fin 4 → Fin 5 → S)
    (κ : S) (D : Fin 4 → BranchPolynomial S) (T : BranchPolynomial S)
    (h : branchCorrection D (equationInFrame A p v) =
      C κ * X 0 * X 1 * X 2 + pureAxisPart (frameLineCoefficient A p v 4) + T) :
    MvPolynomial.map e (X .z ^ 2 + rename branchToNewton (branchCorrection D (equationInFrame A p v))) =
      normalizedLocalPolynomial (e κ) ((linePolynomial (A.map e) (e ∘ p) (e ∘ v 3)).coeff 4)
        (fun a => nonconstantAxisQuartic (A.map e) (e ∘ p) (e ∘ v (branchAxisIndex a).castSucc) (e ∘ v 3)) +
          MvPolynomial.map e (rename branchToNewton T) := by
  rw [h]
  simp only [map_add,map_pow,map_X,map_rename,map_mul,map_C,rename_C,rename_X,
    pureAxisPart_map,frameLineCoefficient_map]
  rw [pureAxisPart_frame_eq_newton]
  unfold normalizedLocalPolynomial cubicFaceMonomial
  simp only [show branchToNewton 0 = .p from rfl, show branchToNewton 1 = .q from rfl,
    show branchToNewton 2 = .r from rfl]
  ring

/-- The same ring-valued quadratic substitution corrects every frame in
the sequence, including the limit. Hence the actual corrected polynomials
have common finite support and cannot acquire extra critical points
converging to their prescribed origin. -/
theorem convergent_frames_coherent_correction_no_coalescence
    (A : CubicCoefficients R) (p : Fin 5 → R) (v : Fin 4 → Fin 5 → R) (κ : Rˣ)
    (hlow : ∀ n < 3, frameLineCoefficient A p v n = 0)
    (hthree : frameLineCoefficient A p v 3 = C (κ : R) * X 0 * X 1 * X 2)
    (hTest : ∀ j : Option ℕ,
      let e := convergentComplexEval j
      let A' := A.map e
      let p' := e ∘ p
      let v' := fun i => e ∘ v i
      QuarticFaceTests ((linePolynomial A' p' (v' 3)).coeff 4)
        (fun a => nonconstantAxisQuartic A' p' (v' (branchAxisIndex a).castSucc) (v' 3))) :
    ∃ D : Fin 4 → BranchPolynomial R, D 3 = 0 ∧ (∀ i, (D i).IsHomogeneous 2) ∧
      let E : MvPolynomial NewtonVariable R := X .z ^ 2 + rename branchToNewton (branchCorrection D (equationInFrame A p v))
      ∀ (x : ℕ → NewtonVariable → ℂ), Tendsto x atTop (𝓝 0) →
        (∀ᶠ n in atTop, x n ≠ 0 ∧ ∀ i, eval (x n) (pderiv i (E.map (convergentComplexEval (some n)))) = 0) → False := by
  let Q := frameLineCoefficient A p v 4
  let C₃ : BranchPolynomial R := C (κ : R) * X 0 * X 1 * X 2
  obtain ⟨G,hG,hform⟩ := equationInFrame_remainder A p v (κ : R) hlow hthree
  change equationInFrame A p v = C₃ + Q + G at hform
  obtain ⟨D,hD₃,hD,hremove⟩ := quartic_correction_with_higher_terms κ Q (frameLineCoefficient_isHomogeneous A p v 4)
  refine ⟨D,hD₃,hD,?_⟩
  dsimp only
  intro x hx hcrit
  let T := branchCorrection D (equationInFrame A p v) - (C₃ + pureAxisPart Q)
  have hT : ∀ d ∈ T.support, 5 ≤ d.degree := by
    change ∀ d ∈ (branchCorrection D (equationInFrame A p v) - (C₃ + pureAxisPart Q)).support, 5 ≤ d.degree
    rw [hform]
    exact hremove G hG
  have hSplit : branchCorrection D (equationInFrame A p v) = C₃ + pureAxisPart Q + T := by
    dsimp only [T]
    ring
  let E : MvPolynomial NewtonVariable R := X .z ^ 2 + rename branchToNewton (branchCorrection D (equationInFrame A p v))
  let κ' (j : Option ℕ) := convergentComplexEval j (κ : R)
  let δ (j : Option ℕ) :=
    (linePolynomial (A.map (convergentComplexEval j)) (convergentComplexEval j ∘ p) (convergentComplexEval j ∘ v 3)).coeff 4
  let q (j : Option ℕ) (a : NewtonAxis) := nonconstantAxisQuartic (A.map (convergentComplexEval j))
    (convergentComplexEval j ∘ p) (convergentComplexEval j ∘ v (branchAxisIndex a).castSucc) (convergentComplexEval j ∘ v 3)
  let T' (j : Option ℕ) := (rename branchToNewton T).map (convergentComplexEval j)
  have hκ' (j : Option ℕ) : κ' j ≠ 0 :=
    (isUnit_iff_ne_zero.mp (κ.isUnit.map (convergentComplexEval j)))
  have hE (j : Option ℕ) : E.map (convergentComplexEval j) = normalizedLocalPolynomial (κ' j) (δ j) (q j) + T' j := by
    exact complex_frame_after_correction (convergentComplexEval j) A p v (κ : R) D T hSplit
  refine normalized_moving_polynomials_no_coalescence κ' δ q T' hκ' hTest (specialize_renamed_tail T hT)
    E.support (fun j => ?_) (fun d => ?_) x hx ?_
  · rw [← hE j]
    exact convergentPolynomial_support E j
  · simpa only [hE] using convergentPolynomial_coefficient_tendsto E d
  · filter_upwards [hcrit] with n hn
    refine ⟨hn.1,fun i => ?_⟩
    rw [← hE (some n)]
    exact hn.2 i

#print axioms convergent_frames_coherent_correction_no_coalescence

end

end Mumford.CubicPlaneConfiguration
