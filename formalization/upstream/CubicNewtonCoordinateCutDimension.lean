import MumfordUpstream.CubicNewtonCoordinateCuts
import Mathlib.RingTheory.KrullDimension.Polynomial

/-! A nonempty coordinate cut through the exceptional fibre of a
certified Newton chart has the expected upper bound on its dimension. -/

namespace MumfordUpstream.CubicNewtonCoordinateCuts

open MvPolynomial Mumford.Cubic Mumford.Cubic.Toric
open scoped nonZeroDivisors

noncomputable section

set_option backward.isDefEq.respectTransparency false

theorem cutRing_krullDim_add_one_le (S : Finset (Fin 5)) (P : Chart)
    (hP : coordinateCut S P ≠ 0) :
    ringKrullDim (cutRing S P) + 1 ≤ ((5 - S.card : ℕ) : WithBot ℕ∞) := by
  have hc : Nat.card (Retained S) = 5 - S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
    simp
  have hNZ : coordinateCut S P ∈ (FacePolynomial S)⁰ := mem_nonZeroDivisors_iff_ne_zero.mpr hP
  have h := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hNZ
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field, zero_add, hc] at h
  rw [ringKrullDim_eq_of_ringEquiv (cutQuotientEquiv S P).toRingEquiv]
  exact h

theorem strictCutRing_krullDim_add_one_le_of_point_over_origin
    (κ δ : ℂ) (f : NewtonAxis → Polynomial ℂ) (hκ : κ ≠ 0) (ht : QuarticFaceTests δ f)
    (G : MvPolynomial NewtonVariable ℂ) (hG : ∀ p ∈ G.support, p .z = 0 ∧ 5 ≤ ∑ i, p i)
    (k : Fin 29) (S : Finset (Fin 5)) (y : Fin 5 → ℂ) (hS : ∀ j ∈ S, y j = 0)
    (hO : monomialMap k y = 0)
    (hP : eval y (strictPolynomial k (normalizedLocalPolynomial κ δ f + G)) = 0) :
    ringKrullDim (cutRing S (strictPolynomial k (normalizedLocalPolynomial κ δ f + G))) + 1 ≤
      ((5 - S.card : ℕ) : WithBot ℕ∞) := by
  obtain ⟨_,i,hi⟩ := coordinateCut_transverse_over_origin κ δ f hκ ht G hG k S y hS hO hP
  apply cutRing_krullDim_add_one_le S
  intro h
  exact hi (by simp only [h, map_zero])

#print axioms strictCutRing_krullDim_add_one_le_of_point_over_origin

end
end MumfordUpstream.CubicNewtonCoordinateCuts
