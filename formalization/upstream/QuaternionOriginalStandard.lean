import Mumford.QuaternionNormalizedPeriod
import Mumford.CorestrictionStandard
import MumfordUpstream.QuaternionWeightOneCorrespondences
import OAI.AlgebraicGeometry.AbelianVariety.BettiNumbers

/-! # Comparing the original fourfold with the fixed quaternion standard -/

namespace Mumford.QuaternionTensor

open Module Mumford.CorestrictionNorm Mumford.QuadraticSemilinearDescent
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.AlgebraicGeometry.AbelianVariety.BettiNumbers.Constructions.ExteriorCohomology
open scoped TensorProduct

noncomputable section

set_option maxRecDepth 4096

private abbrev H1 (A : AbelianVariety) := A.variety.rationalCohomology 1

variable {K E : Type*} [Field K] [Field E] [Algebra ℚ K] [Algebra ℚ E] [Algebra K E]
  [IsScalarTower ℚ K E] [FiniteDimensional ℚ K] [FiniteDimensional K E]

/-- With the original fourfold marked by the rational corestriction action,
its actual first Betti group is the fixed tensor standard as a module over
the whole commuting quaternion algebra. -/
theorem exists_original_period_comparison (A : AbelianVariety) (hA : A.variety.complexDimension = 4)
    (g : K ≃ₐ[ℚ] K) (T : TensorModule K E →ₛₗ[g.toRingHom] TensorModule K E)
    (hT : Function.Involutive T) (hK : finrank ℚ K = 2) (hE : finrank K E = 3)
    (a : K) (ha : a ≠ 0) (hga : g a = -a)
    (ρ : commutingEnd g T →+* End ℚ (H1 A)) :
    ∃ e : H1 A ≃ₗ[ℚ] fixedVectors g T, ∀ (m : commutingEnd g T) v,
      e (ρ m v) = restrictEnd g T m (e v) := by
  let W := fixedVectors g T
  let : FiniteDimensional ℚ (TensorModule K E) := FiniteDimensional.trans ℚ K _
  have h8 : finrank ℚ W = 8 := by
    rw [finrank_fixedVectors g T hT hK a ha hga]
    simp [TensorModule, Module.finrank_prod, hE]
  let b := Module.finBasisOfFinrankEq ℚ W h8
  let m := LinearMap.toMatrixAlgEquiv b
  let split : commutingEnd g T ≃+* Matrix (Fin 8) (Fin 8) ℚ :=
    (commutingEndEquiv g T hT hK a ha hga).trans m.toRingEquiv
  let S := (ρ.comp split.symm.toRingHom).toRatAlgHom
  let R := m.symm.toAlgHom
  have hV : finrank ℚ (H1 A) = Fintype.card (Fin 8) := by
    rw [abelian_h1_finrank, hA]
    decide
  have hW : finrank ℚ W = Fintype.card (Fin 8) := by simpa using h8
  let : Nontrivial (H1 A) := Module.nontrivial_of_finrank_pos (R := ℚ) (by rw [hV]; decide)
  let : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℚ) (by rw [h8]; decide)
  obtain ⟨e, he⟩ := exists_equiv_of_splitMatrixActions S R 0 hV hW
  refine ⟨e, fun op v => ?_⟩
  have h := he (split op) v
  change e (ρ (split.symm (split op)) v) =
    m.symm (m ((commutingEndEquiv g T hT hK a ha hga) op)) (e v) at h
  rw [RingEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply] at h
  exact h

omit [IsScalarTower ℚ K E] [FiniteDimensional ℚ K] [FiniteDimensional K E] in
/-- The comparison intertwines a complex linear combination of rational
quaternion operators after scalar extension. This applies to the active
Weil operator in the marked period. -/
theorem original_period_comparison_complexAction {ι : Type*} [Fintype ι]
    (A : AbelianVariety) (g : K ≃ₐ[ℚ] K) (T : TensorModule K E →ₛₗ[g.toRingHom] TensorModule K E)
    (ρ : commutingEnd g T →+* End ℚ (H1 A)) (e : H1 A ≃ₗ[ℚ] fixedVectors g T)
    (he : ∀ (m : commutingEnd g T) v, e (ρ m v) = restrictEnd g T m (e v))
    (c : ι → ℂ) (m : ι → commutingEnd g T) (v : ℂ ⊗[ℚ] H1 A) :
    let L := e.baseChange ℚ ℂ _ _
    L (∑ j, c j • (ρ (m j)).baseChange ℂ v) =
      ∑ j, c j • (restrictEnd g T (m j)).baseChange ℂ (L v) := by
  let L := e.baseChange ℚ ℂ _ _
  have hc (t : commutingEnd g T) :
      e.toLinearMap.comp (ρ t) = (restrictEnd g T t).comp e.toLinearMap :=
    LinearMap.ext (he t)
  have ht (t : commutingEnd g T) : L ((ρ t).baseChange ℂ v) =
      (restrictEnd g T t).baseChange ℂ (L v) := by
    have h := congrArg (LinearMap.baseChange ℂ) (hc t)
    rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at h
    exact LinearMap.congr_fun h v
  change L (∑ j, c j • (ρ (m j)).baseChange ℂ v) =
    ∑ j, c j • (restrictEnd g T (m j)).baseChange ℂ (L v)
  simp only [map_sum, map_smul, ht]

#print axioms exists_original_period_comparison
#print axioms original_period_comparison_complexAction

end

end Mumford.QuaternionTensor
