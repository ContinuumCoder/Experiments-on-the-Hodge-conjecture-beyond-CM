import Mumford.CyclicPeriodCompatibleMarking
import Mumford.CyclicPeriodInfinityTransport

/-! One choice of marking controls the genuine path integrals, the
deck action and the local cyclic charts of the two moving covers. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic Filter Topology Set Metric

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem coverMarking_intertwines_rotate (b : CoverType) (p q : IncidenceIndex → ℂ)
    (Φ v : ℂ → ℂ) (H : unbranchedCover b p ≃ₜ unbranchedCover b q)
    (hH : ∀ z, (H z).val = (Φ z.val.1,v z.val.1*z.val.2))
    (ζ : ℂ) (hζ : ζ^b.coverDegree = 1) (z : unbranchedCover b p) :
    H (rotateCoverPoint b p ζ hζ z) = rotateCoverPoint b q ζ hζ (H z) := by
  apply Subtype.ext
  have h := hH (rotateCoverPoint b p ζ hζ z)
  change (H (rotateCoverPoint b p ζ hζ z)).val = (Φ z.val.1,v z.val.1*(ζ*z.val.2)) at h
  rw [h]
  change _ = ((H z).val.1,ζ*(H z).val.2)
  rw [hH]
  congr 1
  ring

/-- The specified compact path transport is the restriction of a common
deck-equivariant marking, whose finite and reciprocal chart lifts are
given by the same parameter and the same cyclic root multiplier. -/
theorem eventually_branchCoverMarking_with_charts {E : Type*} [NormedAddCommGroup E]
    (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (P : E → IncidenceIndex → ℂ) (hP : ContinuousAt P 0) (hP₀ : P 0 = p)
    (K : Set ℂ) (hK : IsCompact K) (hAvoid : K ⊆ (range p)ᶜ)
    (δ : ℝ) (hδ : 0 < δ) (u : E × ℂ → ℂ)
    (hU : ContinuousOn u (Metric.ball (0:E) δ ×ˢ K)) (hOne : ∀ t ∈ K, u (0,t) = 1)
    (hRoot : ∀ e ∈ Metric.ball (0:E) δ, ∀ t ∈ K, u (e,t)^b.coverDegree *
      (coverBranchPolynomial b p).eval t = (coverBranchPolynomial b (P e)).eval t) :
    ∀ᶠ e in 𝓝 (0:E), ∃ (Φ : ℂ ≃ₜ ℂ) (v : ℂ → ℂ)
      (H : unbranchedCover b p ≃ₜ unbranchedCover b (P e)),
      (∀ t ∈ K, Φ t = t ∧ v t = u (e,t)) ∧
      (∀ z, (H z).val = (Φ z.val.1,v z.val.1*z.val.2)) ∧
      (∀ ζ (hζ : ζ^b.coverDegree = 1) z, H (rotateCoverPoint b p ζ hζ z) =
        rotateCoverPoint b (P e) ζ hζ (H z)) ∧
      (∀ i, ∃ A B : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ ContinuousAt B 0 ∧ A 0 ≠ 0 ∧ B 0 ≠ 0 ∧
        ∀ᶠ s in 𝓝[≠] (0:ℂ),
          let t := branchParameter b p i s
          let t' := branchParameter b (P e) i s
          Φ t = t' ∧ B s = v t*A s ∧ ∀ ζ : ℂ, ζ^b.coverDegree = 1 →
            (ζ*(s*A s))^b.coverDegree = (coverBranchPolynomial b p).eval t ∧
            (ζ*(s*B s))^b.coverDegree = (coverBranchPolynomial b (P e)).eval t') ∧
      ∃ V A B : ℂ → ℂ, AnalyticAt ℂ V 0 ∧ V 0 = 1 ∧ AnalyticAt ℂ A 0 ∧ AnalyticAt ℂ B 0 ∧
        A 0 = B 0 ∧ A 0 ≠ 0 ∧ ∀ᶠ s in 𝓝[≠] (0:ℂ),
          Φ s⁻¹ = s⁻¹ ∧ V s = v s⁻¹ ∧ B s = v s⁻¹*A s ∧ ∀ ζ : ℂ, ζ^b.coverDegree = 1 →
            (ζ*(A s/s^2))^b.coverDegree = (coverBranchPolynomial b p).eval s⁻¹ ∧
            (ζ*(B s/s^2))^b.coverDegree = (coverBranchPolynomial b (P e)).eval s⁻¹ := by
  obtain ⟨r,hr,h⟩ := eventually_branchCoverMarking_agrees_on_compact b p hp P hP hP₀ K hK hAvoid
    δ hδ u hU hOne hRoot
  filter_upwards [h] with e he
  obtain ⟨Φ,v,hAgree,hv,_,hTranslate,hOutside,hV,⟨H,hH⟩,f,hf,hf₁,hForm⟩ := he
  exact ⟨Φ,v,H,hAgree,hH,coverMarking_intertwines_rotate b p (P e) Φ v H hH,
    branchChart_transport_preserves_parameter b p (P e) hp Φ v hv hr hTranslate hV,
    infinityChart_transport_preserves_parameter b p (P e) Φ v f hf hf₁ hForm hr hOutside hV⟩

#print axioms coverMarking_intertwines_rotate
#print axioms eventually_branchCoverMarking_with_charts

end

end Mumford.CyclicPeriodField
