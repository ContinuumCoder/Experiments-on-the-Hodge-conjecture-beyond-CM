import Mumford.CyclicPeriodAnalyticPotential
import Mumford.CyclicCharacterProjection
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Average a single-valued primitive on the actual unbranched cover to
the reciprocal deck character. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic Set Metric Module

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

def rotateCoverPoint (b : CoverType) (p : IncidenceIndex → ℂ) (a : ℂ)
    (hA : a^b.coverDegree = 1) (z : unbranchedCover b p) : unbranchedCover b p :=
  ⟨(z.val.1,a*z.val.2),z.property.1,by rw [mul_pow,hA,one_mul,z.property.2]⟩

private theorem pow_isCoveringRoot (b : CoverType) (a : ℂ) (ha : a^b.coverDegree = 1) (j : ℕ) :
    (a^j)^b.coverDegree = 1 := by
  rw [←pow_mul,Nat.mul_comm,pow_mul,ha,one_pow]

private def rotateFunction (b : CoverType) (p : IncidenceIndex → ℂ) (a : ℂ)
    (ha : a^b.coverDegree = 1) : End ℂ (unbranchedCover b p → ℂ) where
  toFun f := f ∘ rotateCoverPoint b p a ha
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem rotateFunction_pow_apply (b : CoverType) (p : IncidenceIndex → ℂ) (a : ℂ)
    (ha : a^b.coverDegree = 1) (j : ℕ) (f : unbranchedCover b p → ℂ) (z : unbranchedCover b p) :
    ((rotateFunction b p a ha)^j) f z = f (rotateCoverPoint b p (a^j) (pow_isCoveringRoot b a ha j) z) := by
  induction j generalizing z with
  | zero =>
    simp only [pow_zero,End.one_apply]
    congr 1
    apply Subtype.ext
    simp [rotateCoverPoint]
  | succ j ih =>
    rw [pow_succ',End.mul_apply]
    change ((rotateFunction b p a ha)^j) f (rotateCoverPoint b p a ha z) = _
    rw [ih]
    congr 1
    apply Subtype.ext
    simp only [rotateCoverPoint,pow_succ,mul_assoc]

private theorem rotateFunction_order (b : CoverType) (p : IncidenceIndex → ℂ) (a : ℂ)
    (ha : a^b.coverDegree = 1) : (rotateFunction b p a ha)^b.coverDegree = 1 := by
  ext f z
  rw [rotateFunction_pow_apply]
  change f (rotateCoverPoint b p (a^b.coverDegree) _ z) = f z
  congr 1
  apply Subtype.ext
  simp [rotateCoverPoint,ha]

private def rotateDisk {b : CoverType} {p : IncidenceIndex → ℂ} (D : UnbranchedAnalyticDisk b p)
    (a : ℂ) (ha : a^b.coverDegree = 1) : UnbranchedAnalyticDisk b p where
  center := D.center
  radius := D.radius
  radius_pos := D.radius_pos
  root t := a*D.root t
  root_analytic t ht := analyticAt_const.mul (D.root_analytic t ht)
  avoids_branches := D.avoids_branches
  covering_eq t ht := by rw [mul_pow,ha,one_mul,D.covering_eq t ht]

private theorem rotateDisk_point_eq {b : CoverType} {p : IncidenceIndex → ℂ} (D : UnbranchedAnalyticDisk b p)
    (a : ℂ) (ha : a^b.coverDegree = 1) (t : ℂ) (ht : t ∈ Metric.ball D.center D.radius) :
    (rotateDisk D a ha).point t ht = rotateCoverPoint b p a ha (D.point t ht) := rfl

/-- The average of an analytic primitive on the actual unbranched
curve has inverse deck character and the same derivative on all charts. -/
theorem exists_deckCharacter_analytic_primitive_of_closed_periods_zero (b : CoverType)
    (p : IncidenceIndex → ℂ) (q : ℂ → ℂ) (hQ : DifferentiableOn ℂ q (Set.range p)ᶜ)
    (hZero : ∀ x : unbranchedCover b p, ∀ c : ℂ, CoverPeriodChain q x x c → c = 0)
    (a : ℂ) (ha : IsPrimitiveRoot a b.coverDegree) :
    ∃ U : unbranchedCover b p → ℂ,
      (∀ z, U (rotateCoverPoint b p a ha.pow_eq_one z) = a⁻¹*U z) ∧
      ∀ D : UnbranchedAnalyticDisk b p,
        ∃ G : ℂ → ℂ, ∀ t, ∀ ht : t ∈ Metric.ball D.center D.radius,
          U (D.point t ht) = G t ∧ HasDerivAt G (q t / D.root t) t := by
  obtain ⟨U,hU⟩ := exists_unbranched_analytic_primitive_of_closed_periods_zero b p q hQ hZero
  let n := b.coverDegree
  let T := rotateFunction b p a ha.pow_eq_one
  let W := cyclicCharacterProjection n a T U
  have ha₀ := ha.ne_zero b.coverDegree_ne_zero
  have hn : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr b.coverDegree_ne_zero
  have hEig := cyclicCharacterProjection_eigen n a T U ha.pow_eq_one
    (rotateFunction_order b p a ha.pow_eq_one) ha₀
  refine ⟨W,?_ ,?_⟩
  · intro z
    have h := congrArg (fun F : unbranchedCover b p → ℂ => F z) hEig
    exact h
  · intro D
    let D' (j : ℕ) := rotateDisk D (a^j) (pow_isCoveringRoot b a ha.pow_eq_one j)
    let A (j : ℕ) : ℂ → ℂ := Classical.choose (hU (D' j))
    have hA (j : ℕ) (t : ℂ) (ht : t ∈ Metric.ball D.center D.radius) :=
      Classical.choose_spec (hU (D' j)) t ht
    let G (t : ℂ) := (n:ℂ)⁻¹*∑ j ∈ Finset.range n, a^j*A j t
    refine ⟨G,fun t ht => ⟨?_,?_⟩⟩
    · change (n:ℂ)⁻¹ * (∑ j ∈ Finset.range n, (a^j • (T^j) U)) (D.point t ht) = _
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,T,rotateFunction_pow_apply,
        ←rotateDisk_point_eq]
      dsimp only [G]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      change a^j * U ((D' j).point t ht) = a^j * A j t
      exact congrArg (a^j * ·) (hA j t ht).1
    · have hJ (j : ℕ) : HasDerivAt (fun w : ℂ => a^j*A j w) (q t / D.root t) t := by
        have h := ((hA j t ht).2).const_mul (a^j)
        change HasDerivAt (fun w : ℂ => a^j*A j w) (a^j*(q t / (a^j*D.root t))) t at h
        convert h using 1
        field_simp [pow_ne_zero _ ha₀,D.root_ne_zero ht]
      have hSum := HasDerivAt.fun_sum (u := Finset.range n) (fun j _ => hJ j)
      have hG := hSum.const_mul ((n:ℂ)⁻¹)
      simpa [G,Finset.sum_const,Finset.card_range,nsmul_eq_mul,←mul_assoc,inv_mul_cancel₀ hn] using hG

#print axioms exists_deckCharacter_analytic_primitive_of_closed_periods_zero

end

end Mumford.CyclicPeriodField
