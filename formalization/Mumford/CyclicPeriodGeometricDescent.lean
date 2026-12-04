import Mumford.CyclicPeriodGeometricCharacter
import Mumford.CyclicPeriodAnalyticChart

/-! Multiplication by the covering coordinate descends an actual
inverse-character primitive to the punctured base line. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic Filter Topology Set Metric

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

private theorem pow_cover_character_root (b : CoverType) (a : ℂ) (ha : a^b.coverDegree = 1) (j : ℕ) :
    (a^j)^b.coverDegree = 1 := by
  rw [←pow_mul,Nat.mul_comm,pow_mul,ha,one_pow]

private theorem rotate_power_primitive (b : CoverType) (p : IncidenceIndex → ℂ)
    (a : ℂ) (ha : IsPrimitiveRoot a b.coverDegree) (U : unbranchedCover b p → ℂ)
    (hU : ∀ z, U (rotateCoverPoint b p a ha.pow_eq_one z) = a⁻¹*U z)
    (j : ℕ) (z : unbranchedCover b p) :
    U (rotateCoverPoint b p (a^j) (pow_cover_character_root b a ha.pow_eq_one j) z) = (a^j)⁻¹*U z := by
  induction j with
  | zero =>
    have h : rotateCoverPoint b p (a^0) (pow_cover_character_root b a ha.pow_eq_one 0) z = z := by
      apply Subtype.ext
      simp [rotateCoverPoint]
    rw [h,pow_zero,inv_one,one_mul]
  | succ j ih =>
    have h : rotateCoverPoint b p (a^(j+1)) (pow_cover_character_root b a ha.pow_eq_one (j+1)) z =
        rotateCoverPoint b p a ha.pow_eq_one
          (rotateCoverPoint b p (a^j) (pow_cover_character_root b a ha.pow_eq_one j) z) := by
      apply Subtype.ext
      simp [rotateCoverPoint,pow_succ',mul_assoc]
    rw [h,hU,ih,pow_succ',mul_inv_rev]
    ring

private theorem values_agree_over_base (b : CoverType) (p : IncidenceIndex → ℂ)
    (a : ℂ) (ha : IsPrimitiveRoot a b.coverDegree) (U : unbranchedCover b p → ℂ)
    (hU : ∀ z, U (rotateCoverPoint b p a ha.pow_eq_one z) = a⁻¹*U z)
    (x y : unbranchedCover b p) (hxy : x.val.1 = y.val.1) : x.val.2*U x = y.val.2*U y := by
  have hx : x.val.2 ≠ 0 := by
    intro e
    have h := x.property.2
    rw [e,zero_pow b.coverDegree_ne_zero] at h
    exact unbranched_coverEvaluation_ne_zero b p _ x.property.1 h.symm
  let z := y.val.2 / x.val.2
  have hz : z^b.coverDegree = 1 := by
    dsimp only [z]
    rw [div_pow,x.property.2,y.property.2,hxy]
    exact div_self (unbranched_coverEvaluation_ne_zero b p _ y.property.1)
  let : NeZero b.coverDegree := ⟨b.coverDegree_ne_zero⟩
  obtain ⟨j,_,hPow⟩ := ha.eq_pow_of_pow_eq_one hz
  have hy : rotateCoverPoint b p (a^j) (pow_cover_character_root b a ha.pow_eq_one j) x = y := by
    apply Subtype.ext
    apply Prod.ext
    · exact hxy
    · change a^j*x.val.2 = y.val.2
      rw [hPow]
      exact div_mul_cancel₀ _ hx
  have hY : y.val.2 = a^j*x.val.2 := (congrArg (fun z : unbranchedCover b p => z.val.2) hy).symm
  have hU' := rotate_power_primitive b p a ha U hU j x
  rw [hy] at hU'
  rw [hU',hY]
  field_simp [pow_ne_zero _ (ha.ne_zero b.coverDegree_ne_zero)]

theorem exists_unbranchedCover_point (b : CoverType) (p : IncidenceIndex → ℂ)
    (t : ℂ) (ht : t ∉ Set.range p) : ∃ x : unbranchedCover b p, x.val.1 = t := by
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq ((coverBranchPolynomial b p).eval t)
    (Nat.pos_of_ne_zero b.coverDegree_ne_zero)
  exact ⟨⟨(t,y),ht,hy⟩,rfl⟩

/-- The function `y·U` descends along the actual covering projection.
On every unbranched base disk it has the indicated analytic comparison. -/
theorem exists_descended_geometric_primitive_numerator (b : CoverType) (p : IncidenceIndex → ℂ)
    (q : ℂ → ℂ) (hQ : DifferentiableOn ℂ q (Set.range p)ᶜ)
    (hZero : ∀ x : unbranchedCover b p, ∀ c : ℂ, CoverPeriodChain q x x c → c = 0) :
    ∃ (U : unbranchedCover b p → ℂ) (h : ℂ → ℂ),
      (∀ x, h x.val.1 = x.val.2 * U x) ∧
      (∀ D : UnbranchedAnalyticDisk b p, ∃ G : ℂ → ℂ,
        ∀ t, ∀ ht : t ∈ Metric.ball D.center D.radius,
          U (D.point t ht) = G t ∧ HasDerivAt G (q t / D.root t) t) ∧
      ∀ t ∉ Set.range p, ∃ (y G : ℂ → ℂ),
        AnalyticAt ℂ y t ∧ y t ≠ 0 ∧
        ((fun s => y s ^ b.coverDegree) =ᶠ[𝓝 t] fun s => (coverBranchPolynomial b p).eval s) ∧
        HasDerivAt G (q t / y t) t ∧ ((fun s => y s*G s) =ᶠ[𝓝 t] h) := by
  classical
  let a := Complex.exp (2 * (Real.pi:ℂ) * Complex.I / b.coverDegree)
  have ha : IsPrimitiveRoot a b.coverDegree := Complex.isPrimitiveRoot_exp _ b.coverDegree_ne_zero
  obtain ⟨U,hU,hCharts⟩ := exists_deckCharacter_analytic_primitive_of_closed_periods_zero b p q hQ hZero a ha
  let lift (t : ℂ) (ht : t ∉ Set.range p) := Classical.choose (exists_unbranchedCover_point b p t ht)
  have hLift (t : ℂ) (ht : t ∉ Set.range p) : (lift t ht).val.1 = t :=
    Classical.choose_spec (exists_unbranchedCover_point b p t ht)
  let h (t : ℂ) := if ht : t ∉ Set.range p then (lift t ht).val.2 * U (lift t ht) else 0
  have hBase (x : unbranchedCover b p) : h x.val.1 = x.val.2 * U x := by
    change (if ht : x.val.1 ∉ Set.range p then
      (lift x.val.1 ht).val.2 * U (lift x.val.1 ht) else 0) = _
    have hx : x.val.1 ∉ Set.range p := x.property.1
    rw [dite_eq_left hx]
    exact values_agree_over_base b p a ha U hU (lift x.val.1 hx) x (hLift x.val.1 hx)
  refine ⟨U,h,hBase,hCharts,?_⟩
  intro t ht
  obtain ⟨D,hD⟩ := exists_unbranchedAnalyticDisk_through b p (lift t ht)
  have htC : D.center = t :=
    (congrArg (fun z : unbranchedCover b p => z.val.1) hD).trans (hLift t ht)
  have htB : t ∈ Metric.ball D.center D.radius := htC ▸ Metric.mem_ball_self D.radius_pos
  obtain ⟨G,hG⟩ := hCharts D
  refine ⟨D.root,G,D.root_analytic t htB,D.root_ne_zero htB,?_,(hG t htB).2,?_⟩
  · filter_upwards [Metric.isOpen_ball.mem_nhds htB] with s hs
    exact D.covering_eq s hs
  · filter_upwards [Metric.isOpen_ball.mem_nhds htB] with s hs
    have hb := hBase (D.point s hs)
    change h s = D.root s * U (D.point s hs) at hb
    rw [hb,(hG s hs).1]

#print axioms exists_descended_geometric_primitive_numerator

end

end Mumford.CyclicPeriodField
