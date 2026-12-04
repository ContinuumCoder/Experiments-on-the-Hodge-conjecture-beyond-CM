import Mumford.CubicMovingFrames

/-! # The linear frame in the two moving Newton calculations -/

namespace Mumford.CubicPlaneConfiguration

open Mumford.Cubic Mumford.CubicDivisorTransition

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

private def directionOfVector (v : Fin 4 → K) : Direction K := ⟨v 0, v 1, v 2, v 3⟩
private def directionVector (d : Direction K) : Fin 4 → K := ![d.h, d.b, d.f, d.x]
private def newtonVector (w : NewtonCoordinates K) : Fin 4 → K := ![w.p, w.q, w.r, w.t]

private theorem directionOfVector_directionVector (d : Direction K) : directionOfVector (directionVector d) = d := by
  cases d
  rfl

private theorem newtonVector_tuple (v : Fin 4 → K) : newtonVector ⟨v 0, v 1, v 2, v 3⟩ = v := by
  funext i
  fin_cases i <;> rfl

/-- The moving coordinate change at the first singular section. -/
def firstSectionLinearFrame (C₀ : PlaneRows K) : (Fin 4 → K) →ₗ[K] (Fin 4 → K) where
  toFun v := newtonVector (firstSectionFrame C₀ (directionOfVector v))
  map_add' v w := by
    funext i
    fin_cases i <;> simp [newtonVector, firstSectionFrame, directionOfVector, branchDirection, finiteLinearDirection] <;> ring
  map_smul' a v := by
    funext i
    fin_cases i <;> simp [newtonVector, firstSectionFrame, directionOfVector, branchDirection, finiteLinearDirection,
      smul_eq_mul] <;> ring

/-- The moving coordinate change at the second singular section. -/
def secondSectionLinearFrame (C₀ : PlaneRows K) (h : K) : (Fin 4 → K) →ₗ[K] (Fin 4 → K) where
  toFun v := newtonVector (secondSectionFrame C₀ h (directionOfVector v))
  map_add' v w := by
    funext i
    fin_cases i <;> simp [newtonVector, secondSectionFrame, directionOfVector, branchDirection, finiteLinearDirection] <;> ring
  map_smul' a v := by
    funext i
    fin_cases i <;> simp [newtonVector, secondSectionFrame, directionOfVector, branchDirection, finiteLinearDirection,
      smul_eq_mul] <;> ring

/-- Each frame is invertible at the witness point. -/
theorem sectionLinearFrames_witness_bijective :
    Function.Bijective (firstSectionLinearFrame (witnessRows K)) ∧
      Function.Bijective (secondSectionLinearFrame (witnessRows K) (-5)) := by
  obtain ⟨h₀, h₁⟩ := sectionFrames_witness_surjective (K := K)
  have ha : Function.Surjective (firstSectionLinearFrame (witnessRows K)) := by
    intro v
    obtain ⟨d, hd⟩ := h₀ ⟨v 0, v 1, v 2, v 3⟩
    refine ⟨directionVector d, ?_⟩
    change newtonVector (firstSectionFrame (witnessRows K) (directionOfVector (directionVector d))) = v
    rw [directionOfVector_directionVector, hd, newtonVector_tuple]
  have hb : Function.Surjective (secondSectionLinearFrame (witnessRows K) (-5)) := by
    intro v
    obtain ⟨d, hd⟩ := h₁ ⟨v 0, v 1, v 2, v 3⟩
    refine ⟨directionVector d, ?_⟩
    change newtonVector (secondSectionFrame (witnessRows K) (-5) (directionOfVector (directionVector d))) = v
    rw [directionOfVector_directionVector, hd, newtonVector_tuple]
  exact ⟨⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).2 ha, ha⟩,
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).2 hb, hb⟩⟩

#print axioms sectionLinearFrames_witness_bijective

end

end Mumford.CubicPlaneConfiguration
