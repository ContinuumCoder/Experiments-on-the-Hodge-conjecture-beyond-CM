import MumfordUpstream.CubicMovingToricBoundary
import Mumford.CubicFrameCoefficientMaps

/-! A single coefficient-ring correction gives the transverse charts in every complex specialization. -/

namespace MumfordUpstream.CubicAmbientTopology

open MvPolynomial Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open Mumford.CubicDivisorTransition

noncomputable section

set_option maxHeartbeats 3400000

private theorem branchToNewton_injective : Function.Injective branchToNewton := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | cases h

private theorem branchToNewton_ne_z : NewtonVariable.z ∉ Set.range branchToNewton := by
  rintro ⟨i,h⟩
  fin_cases i <;> cases h

variable {R : Type*} [CommRing R]

/-- The quartic correction can be chosen over the parameter ring. Each
specialization preserves the completed square and the order-five bound. -/
theorem exists_relativeFrameCorrection (A : CubicCoefficients R) (p : Fin 5 → R) (v : Fin 4 → Fin 5 → R)
    (κ : Rˣ) (hlow : ∀ n < 3, frameLineCoefficient A p v n = 0)
    (hthree : frameLineCoefficient A p v 3 = C (κ : R) * X 0 * X 1 * X 2) :
    ∃ (D : Fin 4 → BranchPolynomial R), D 3 = 0 ∧ (∀ i, (D i).IsHomogeneous 2) ∧
      ∀ e : R →+* ℂ, ∃ G : MvPolynomial NewtonVariable ℂ,
        (∀ d ∈ G.support, d .z = 0 ∧ 5 ≤ ∑ i, d i) ∧
        let P := (A.map e)
        let a := e ∘ p
        let b := fun i => e ∘ v i
        X .z ^ 2 + rename branchToNewton (branchCorrection
          (fun i => (D i).map e) (equationInFrame P a b)) =
          normalizedLocalPolynomial (e (κ : R)) ((linePolynomial P a (b 3)).coeff 4)
            (fun i => nonconstantAxisQuartic P a (b (branchAxisIndex i).castSucc) (b 3)) + G := by
  let Q := frameLineCoefficient A p v 4
  let C₃ : BranchPolynomial R := C (κ : R) * X 0 * X 1 * X 2
  obtain ⟨G,hG,hF⟩ := equationInFrame_remainder A p v (κ : R) hlow hthree
  change equationInFrame A p v = C₃ + Q + G at hF
  obtain ⟨D,hD₃,hD,hRemove⟩ := quartic_correction_with_higher_terms κ Q (frameLineCoefficient_isHomogeneous A p v 4)
  let T := branchCorrection D (equationInFrame A p v) - (C₃ + pureAxisPart Q)
  have hT : ∀ d ∈ T.support, 5 ≤ d.degree := by
    dsimp only [T]
    rw [hF]
    exact hRemove G hG
  have hSplit : branchCorrection D (equationInFrame A p v) = C₃ + pureAxisPart Q + T := by
    dsimp only [T]
    ring
  refine ⟨D,hD₃,hD,fun e => ⟨(rename branchToNewton T).map e,?_,?_⟩⟩
  · intro d hd
    have h := MvPolynomial.support_map_subset e (rename branchToNewton T) hd
    rw [support_rename_of_injective branchToNewton_injective] at h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
    exact ⟨Finsupp.mapDomain_of_notMem_range a NewtonVariable.z branchToNewton_ne_z,
      by simpa only [← Finsupp.degree_eq_sum, Finsupp.degree_mapDomain] using hT a ha⟩
  · have hMap := congrArg (MvPolynomial.map (σ := Fin 4) e) hSplit
    simp only [branchCorrection_map,equationInFrame_map,map_add,pureAxisPart_map,
      C₃,map_mul,map_C,map_X] at hMap
    dsimp only
    rw [hMap]
    simp only [map_add,map_mul,rename_C,rename_X,← map_rename]
    rw [show Q = frameLineCoefficient A p v 4 from rfl, frameLineCoefficient_map,
      pureAxisPart_frame_eq_newton]
    unfold normalizedLocalPolynomial cubicFaceMonomial
    simp only [show branchToNewton 0 = .p from rfl, show branchToNewton 1 = .q from rfl,
      show branchToNewton 2 = .r from rfl]
    ring

#print axioms exists_relativeFrameCorrection

end
end MumfordUpstream.CubicAmbientTopology
