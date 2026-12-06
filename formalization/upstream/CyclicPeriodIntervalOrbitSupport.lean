import MumfordUpstream.CyclicPeriodBranchDeckOrbit
import MumfordUpstream.GaussianIntervalOrbitSupport

/-! Two different deck sheets of a straight interval are disjoint
over the unbranched interior on either compact cyclic cover. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Set Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

private abbrev X := schemePointSpace (compactPeriodOver b p hp)

theorem compactPeriodPositiveDeck_injective_unbranched
    (x : unbranchedCover b p) (n k : ℕ) (hn : n < b.coverDegree) (hk : k < b.coverDegree)
    (h : compactPeriodPositiveDeck b p hp n (compactPeriodPathInclusion b p hp x) =
      compactPeriodPositiveDeck b p hp k (compactPeriodPathInclusion b p hp x)) : n = k := by
  unfold compactPeriodPositiveDeck at h
  change schemeComplexPoints.map (compactPeriodDeckOver b p hp ((positivePrimitiveDeckRoot b)^n) _).hom
      (compactPeriodPathInclusion b p hp x) =
    schemeComplexPoints.map (compactPeriodDeckOver b p hp ((positivePrimitiveDeckRoot b)^k) _).hom
      (compactPeriodPathInclusion b p hp x) at h
  rw [deckPoint_pathInclusion,deckPoint_pathInclusion] at h
  have hX := (compactPeriodPathInclusion_isOpenEmbedding b p hp).injective h
  have hVal : x.val.2 ≠ 0 := by
    intro hz
    have h₀ := x.property.2
    rw [hz,zero_pow b.coverDegree_ne_zero] at h₀
    exact unbranched_coverEvaluation_ne_zero b p _ x.property.1 h₀.symm
  exact (positivePrimitiveDeckRoot_isPrimitive b).pow_inj hn hk
    (mul_right_cancel₀ hVal (congrArg (fun y : unbranchedCover b p => y.val.2) hX))

/-- Clipping a translated lift to two interior times makes its range
disjoint from the entire curve above any other sheet of the same
straight interval. -/
theorem compactPeriodIntervalOrbit_disjoint_interior
    (a : TopCat.I ⟶ X b p hp) (P : ℂ) (σ : ℝ) (hσ : σ ≠ 0)
    (ha : ∀ t : TopCat.I, schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (a t) =
      finiteParameterPoint (P+(t.down.val : ℂ)*σ))
    (hFree : ∀ t ∈ Ioo (0 : ℝ) 1, P+(t : ℂ)*σ ∉ range p)
    (n k : ℕ) (hn : n < b.coverDegree) (hk : k < b.coverDegree) (hnk : n ≠ k)
    (s t : unitInterval) (hs : 0 < s.val) (ht : t.val < 1) (hST : s ≤ t) :
    Disjoint (range (a ≫ compactPeriodPositiveDeck b p hp n))
      (range (affineTimePath s t ≫ a ≫ compactPeriodPositiveDeck b p hp k)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨v,rfl⟩ ⟨w,hw⟩
  let w' := affineTimePath s t w
  let d := compactPeriodPositiveDeck b p hp
  change d k (a w') = d n (a v) at hw
  have hπ (j : ℕ) (x : X b p hp) :
      schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (d j x) =
        schemeComplexPoints.map (compactPeriodProjectionOver b p hp) x :=
    compactPeriodDeckPoint_projection b p hp _ _ x
  have he := congrArg (schemeComplexPoints.map (compactPeriodProjectionOver b p hp)) hw
  rw [hπ,hπ,ha,ha] at he
  have hσ' : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ
  have hwv : w' = v := ULift.ext _ _
    (Subtype.ext (Complex.ofReal_injective (mul_right_cancel₀ hσ' (add_left_cancel
      (finiteParameterPoint_injective he)))))
  have hInterior : w'.down.val ∈ Ioo (0 : ℝ) 1 := by
    obtain ⟨h₁,h₂⟩ := affineTimePath_between s t hST w
    change s.val ≤ w'.down.val at h₁
    change w'.down.val ≤ t.val at h₂
    exact ⟨hs.trans_le h₁,h₂.trans_lt ht⟩
  obtain ⟨x,hx⟩ := compactPeriodPathInclusion_mem_of_finite_unbranched b p hp (a w') _
    (hFree w'.down.val hInterior) (ha w')
  rw [← hwv,← hx] at hw
  exact hnk (compactPeriodPositiveDeck_injective_unbranched b p hp x n k hn hk hw.symm)

#print axioms compactPeriodPositiveDeck_injective_unbranched
#print axioms compactPeriodIntervalOrbit_disjoint_interior

end

end MumfordUpstream.CyclicPeriodCompactCurve
