import MumfordUpstream.CubicAnalyticRelativeEuler

/-! # Čech primitives in the analytic radial quotient -/

namespace MumfordUpstream.CubicAnalyticRelativeEulerCech

open CubicAnalyticRelativeCech CubicAnalyticRelativeEuler

noncomputable section

variable {I : Type} [Fintype I] [LinearOrder I]

private theorem cochain_zero_of_components_zero (b : Bool) (d : ℤ) (q : ℕ)
    (v : relativeCochains (I := I) b d q)
    (h : ∀ i, eulerCochainComponent b d q i v = 0) : v = 0 := by
  funext t
  have ht : t 0 ∈ Finset.univ.image t := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
  apply (coordinatePivotEquiv b (Finset.univ.image t) d (t 0) ht).injective
  have hx := congrFun (h (t 0)) t
  refine hx.trans ?_
  exact ((coordinatePivotEquiv b (Finset.univ.image t) d (t 0) ht).map_zero).symm

abbrev negativeEulerComponent (b : Bool) (q : ℕ) (i : I)
    (z : relativeCochains (I := I) b (-2) q) : relativeCochains (I := I) b (-1) q :=
  eulerCochainComponent b (-2) q i z

private theorem negativeEulerComponent_differential (b : Bool) (q : ℕ) (i : I)
    (z : relativeCochains (I := I) b (-2) q) :
    relativeCechDifferential b (-1) q (negativeEulerComponent b q i z) =
      negativeEulerComponent b (q + 1) i (relativeCechDifferential b (-2) q z) :=
  eulerCochainComponent_differential b (-2) q i z

set_option maxHeartbeats 650000 in
private theorem correctLift (b : Bool) (q : ℕ) (hq : q + 2 ≠ Fintype.card I)
    (z : I → relativeCochains (I := I) b (-1) q)
    (w : relativeCochains (I := I) b (-2) (q + 1))
    (h : ∀ i, relativeCechDifferential b (-1) q (z i) = negativeEulerComponent b (q + 1) i w) :
    ∃ v : relativeCochains (I := I) b (-2) q,
      ∀ i, relativeCechDifferential b (-1) q (z i - negativeEulerComponent b q i v) = 0 := by
  let δ₂ := relativeCechDifferential (I := I) b (-2) (q + 1)
  let δ₁ := relativeCechDifferential (I := I) b (-1) (q + 1)
  have hz : δ₂ w = 0 := by
    apply cochain_zero_of_components_zero
    intro i
    calc
      negativeEulerComponent b (q + 2) i (δ₂ w) =
          δ₁ (negativeEulerComponent b (q + 1) i w) :=
        (negativeEulerComponent_differential b (q + 1) i w).symm
      _ = δ₁ (relativeCechDifferential b (-1) q (z i)) := congrArg δ₁ (h i).symm
      _ = 0 := relativeCechDifferential_square b (-1) q (z i)
  obtain ⟨v, hv⟩ := positiveRelativeCechCocycle_boundary b (-2) q hq w
    (fun t => congrFun hz t)
  refine ⟨v, fun i => ?_⟩
  rw [relativeCechDifferential_sub, h i, negativeEulerComponent_differential,
    hv]
  exact sub_self (negativeEulerComponent b (q + 1) i w)

/-- Every degree-zero cocycle in the analytic radial quotient is zero
when the projective fibre has at least three coordinates. -/
theorem zeroEulerQuotientCocycle_radial [Nontrivial I] (b : Bool) (hq : 2 ≠ Fintype.card I)
    (z : I → relativeCochains (I := I) b (-1) 0)
    (w : relativeCochains (I := I) b (-2) 1)
    (h : ∀ i, relativeCechDifferential b (-1) 0 (z i) = negativeEulerComponent b 1 i w) :
    ∃ v : relativeCochains (I := I) b (-2) 0, ∀ i, z i = negativeEulerComponent b 0 i v := by
  obtain ⟨v, hv⟩ := correctLift b 0 hq z w h
  refine ⟨v, fun i => ?_⟩
  apply sub_eq_zero.mp
  funext t
  exact negativeRelativeCechZeroCocycle_zero b (d := -1) (by decide)
    (z i - negativeEulerComponent b 0 i v) (fun u => congrFun (hv i) u) t

/-- Every positive-degree cocycle in the analytic radial quotient is a
boundary when its degree and the next one avoid the top fibre degree. -/
theorem positiveEulerQuotientCocycle_boundary (b : Bool) (q : ℕ)
    (h₁ : q + 2 ≠ Fintype.card I) (h₂ : q + 3 ≠ Fintype.card I)
    (z : I → relativeCochains (I := I) b (-1) (q + 1))
    (w : relativeCochains (I := I) b (-2) (q + 2))
    (h : ∀ i, relativeCechDifferential b (-1) (q + 1) (z i) = negativeEulerComponent b (q + 2) i w) :
    ∃ v : relativeCochains (I := I) b (-2) (q + 1), ∃ a : I → relativeCochains (I := I) b (-1) q,
      ∀ i, relativeCechDifferential b (-1) q (a i) = z i - negativeEulerComponent b (q + 1) i v := by
  obtain ⟨v, hv⟩ := correctLift b (q + 1) h₂ z w h
  have hex (i : I) : ∃ a : relativeCochains (I := I) b (-1) q,
      relativeCechDifferential b (-1) q a = z i - negativeEulerComponent b (q + 1) i v :=
    positiveRelativeCechCocycle_boundary b (-1) q h₁ _ (fun t => congrFun (hv i) t)
  exact ⟨v, fun i => (hex i).choose, fun i => (hex i).choose_spec⟩

#print axioms zeroEulerQuotientCocycle_radial
#print axioms positiveEulerQuotientCocycle_boundary

end

end MumfordUpstream.CubicAnalyticRelativeEulerCech
