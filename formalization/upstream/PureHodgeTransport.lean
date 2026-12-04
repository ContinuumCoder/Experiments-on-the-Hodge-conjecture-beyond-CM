import MumfordUpstream.HodgeFiltrationVariation
import Mathlib.Algebra.DirectSum.Module

/-! Pure Hodge structures and the negative filtration under a rational
linear equivalence. -/

namespace MumfordUpstream.PureHodgeTransport

open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure
open MumfordUpstream.HodgeFiltrationVariation
open scoped TensorProduct

noncomputable section

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

/-- Extension of the rational linear equivalence to the complexification. -/
def complexifyEquiv (e : V ≃ₗ[ℚ] W) : (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] (ℂ ⊗[ℚ] W) where
  toLinearMap := e.toLinearMap.baseChange ℂ
  invFun := e.symm.toLinearMap.baseChange ℂ
  left_inv x := by
    have h := congrArg (LinearMap.baseChange ℂ) e.symm.comp_symm
    rw [LinearMap.baseChange_comp, LinearMap.baseChange_id] at h
    exact DFunLike.congr_fun h x
  right_inv x := by
    have h := congrArg (LinearMap.baseChange ℂ) e.comp_symm
    rw [LinearMap.baseChange_comp, LinearMap.baseChange_id] at h
    exact DFunLike.congr_fun h x

theorem complexifyEquiv_conjugate (e : V ≃ₗ[ℚ] W) (x : ℂ ⊗[ℚ] V) :
    complexifyEquiv e (conjugate V x) = conjugate W (complexifyEquiv e x) := by
  refine TensorProduct.inductionOn (motive := fun y =>
    complexifyEquiv e (conjugate V y) = conjugate W (complexifyEquiv e y)) x ?_ ?_
  · intro z v
    change e.toLinearMap.baseChange ℂ (conjugate V (z ⊗ₜ[ℚ] v)) =
      conjugate W (e.toLinearMap.baseChange ℂ (z ⊗ₜ[ℚ] v))
    rw [conjugate_tmul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, conjugate_tmul]
  · intro x y hx hy
    simp only [map_add, hx, hy]

/-- Pull back the specified pure Hodge structure by the given rational
linear equivalence, including its Hodge decomposition and conjugation. -/
def pullbackPure {n : ℕ} (e : V ≃ₗ[ℚ] W) (H : Pure W n) : Pure V n where
  piece p q := (Submodule.orderIsoMapComap (complexifyEquiv e)).symm (H.piece p q)
  piece_eq_bot_of_add_ne p q h := by
    rw [H.piece_eq_bot_of_add_ne p q h, OrderIso.map_bot]
  isInternal := by
    let A := (Submodule.orderIsoMapComap (complexifyEquiv e)).symm
    have h := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp H.isInternal
    apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    · exact (iSupIndep_map_orderIso_iff A).mpr h.1
    · change (⨆ pq : ℕ × ℕ, A (H.piece pq.1 pq.2)) = ⊤
      rw [← A.map_iSup, h.2, A.map_top]
  conjugate_mem_iff p q x := by
    change complexifyEquiv e (conjugate V x) ∈ H.piece p q ↔
      complexifyEquiv e x ∈ H.piece q p
    rw [complexifyEquiv_conjugate]
    exact H.conjugate_mem_iff p q _

theorem pullbackPure_filtration {n : ℕ} (e : V ≃ₗ[ℚ] W) (H : Pure W n) (k : ℤ) :
    pureFiltration (pullbackPure e H) k =
      (Submodule.orderIsoMapComap (complexifyEquiv e)).symm (pureFiltration H k) := by
  simp only [pureFiltration, pullbackPure, OrderIso.map_iSup]

/-- Vanishing on the negative intersection transports across a rational
equivalence which intertwines the two endomorphisms. -/
theorem oddFiltration_eq_bot_of_pullback {n : ℕ} (e : V ≃ₗ[ℚ] W) (H : Pure W n)
    (s : Module.End ℚ V) (t : Module.End ℚ W) (h : e.toLinearMap.comp s = t.comp e.toLinearMap)
    (k : ℤ) (hz : pureFiltration (pullbackPure e H) k ⊓
      (s.baseChange ℂ + LinearMap.id).ker = ⊥) :
    pureFiltration H k ⊓ (t.baseChange ℂ + LinearMap.id).ker = ⊥ := by
  let E := complexifyEquiv e
  let A := (Submodule.orderIsoMapComap E).symm
  have hc := congrArg (LinearMap.baseChange ℂ) h
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at hc
  have ho : (s.baseChange ℂ + LinearMap.id).ker = A ((t.baseChange ℂ + LinearMap.id).ker) := by
    ext x
    change (s.baseChange ℂ) x + x = 0 ↔ (t.baseChange ℂ) (E x) + E x = 0
    have hx : E (s.baseChange ℂ x) = t.baseChange ℂ (E x) := DFunLike.congr_fun hc x
    rw [← hx, ← map_add, ← E.map_zero]
    exact E.injective.eq_iff.symm
  apply A.injective
  rw [A.map_bot, A.map_inf, ← ho, ← pullbackPure_filtration]
  exact hz

#print axioms pullbackPure
#print axioms oddFiltration_eq_bot_of_pullback

end
end MumfordUpstream.PureHodgeTransport
