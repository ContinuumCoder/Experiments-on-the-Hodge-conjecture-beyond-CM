import MumfordUpstream.NormalChartExteriorDifferential
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! In a product with a one-dimensional normal direction, a form is
determined by its tangential and normal coefficients. -/

namespace MumfordUpstream.LogarithmicMeridian

open ContinuousAlternatingMap

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The two coefficient projections detect equality of ordinary forms
in the full ambient chart. -/
theorem ambientForm_eq_zero_of_coefficients {n : ℕ}
    (ω : (E × ℂ) [⋀^Fin (n + 1)]→L[ℂ] ℂ)
    (hₜ : ambientTangentialCoefficient ω = 0) (hₙ : ambientNormalCoefficient ω = 0) :
    ω = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace ℂ E
  let B := b.prod (Module.Basis.singleton Unit ℂ)
  have hBₗ (i) : B (Sum.inl i) = (b i,0) := by ext <;> simp [B]
  have hBᵣ (i : Unit) : B (Sum.inr i) = (0,1) := by ext <;> simp [B]
  suffices H : ω.toAlternatingMap = 0 by
    ext v
    exact DFunLike.congr_fun H v
  apply Module.Basis.ext_alternating B
  intro v hv
  change ω (B ∘ v) = 0
  by_cases h : ∃ i : Fin (n + 1), v i = Sum.inr ()
  · obtain ⟨i,hi⟩ := h
    let s := Equiv.swap (0 : Fin (n + 1)) i
    have hfirst : (B ∘ v ∘ s) 0 = (0,1) := by
      change B (v (s 0)) = _
      simp [s,hi,hBᵣ]
    have htail (j : Fin n) : ∃ a, v (s j.succ) = Sum.inl a := by
      cases he : v (s j.succ) with
      | inl a => exact ⟨a,rfl⟩
      | inr q =>
        have hq : q = () := Subsingleton.elim _ _
        have hj : s j.succ = i := hv (by rw [he,hq,hi])
        have hsi : s 0 = i := Equiv.swap_apply_left _ _
        have hzero : j.succ = 0 := s.injective (hj.trans hsi.symm)
        exact (Fin.succ_ne_zero j hzero).elim
    choose a ha using htail
    have hinputs : B ∘ v ∘ s = Fin.cons (0,1) (fun j => (b (a j),0)) := by
      funext j
      refine Fin.cases hfirst (fun k => ?_) j
      change B (v (s k.succ)) = _
      rw [ha,Fin.cons_succ,hBₗ]
    have hnormal : ω ((B ∘ v) ∘ s) = 0 := by
      rw [show (B ∘ v) ∘ s = B ∘ v ∘ s by rfl,hinputs]
      exact DFunLike.congr_fun hₙ (fun j => b (a j))
    have hsign := ω.toAlternatingMap.map_perm ((B ∘ v) ∘ s) s.symm
    have hswap : ((B ∘ v) ∘ s) ∘ s.symm = B ∘ v := by
      funext j
      simp only [Function.comp_apply,Equiv.apply_symm_apply]
    change ω (((B ∘ v) ∘ s) ∘ s.symm) = _ • ω ((B ∘ v) ∘ s) at hsign
    rw [hswap,hnormal,smul_zero] at hsign
    exact hsign
  · have hvₗ (i : Fin (n + 1)) : ∃ a, v i = Sum.inl a := by
      cases he : v i with
      | inl a => exact ⟨a,rfl⟩
      | inr q =>
        have hq : q = () := Subsingleton.elim _ _
        exact (h ⟨i,he.trans (congrArg Sum.inr hq)⟩).elim
    choose a ha using hvₗ
    have hin : B ∘ v = fun j => (b (a j),0) := by
      funext j
      simp only [Function.comp_apply,ha,hBₗ]
    rw [hin]
    exact DFunLike.congr_fun hₜ (fun j => b (a j))

#print axioms ambientForm_eq_zero_of_coefficients

end
end MumfordUpstream.LogarithmicMeridian
