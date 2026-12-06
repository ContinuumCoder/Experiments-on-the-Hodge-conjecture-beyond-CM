import MumfordUpstream.PeriodIntervalChainNaturality

/-! The projector applied to the difference of two actual lifted edges
gives the original regularized interval, with its exact scalar. -/

namespace MumfordUpstream

open CategoryTheory Finset Function
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.EvaluationNaturality

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

private theorem weighted_shift_sum {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (z : K) (hz : z ≠ 0) (n : ℕ) (hN : z^n = 1)
    (a : ℕ → V) (ha : a n = a 0) :
    (∑ k ∈ range n, z^k • a (k+1)) = z⁻¹ • ∑ k ∈ range n, z^k • a k := by
  let f (k : ℕ) := z^k • a k
  have hEnds : f n = f 0 := by simp [f, hN, ha]
  have hShift : (∑ k ∈ range n, f (k+1)) = ∑ k ∈ range n, f k := by
    have he := sum_range_succ' f n
    rw [sum_range_succ, hEnds] at he
    exact add_right_cancel he.symm
  calc
    _ = ∑ k ∈ range n, z⁻¹ • f (k+1) := by
      apply sum_congr rfl
      intro k _
      simp only [f, smul_smul, pow_succ' z k, inv_mul_cancel_left₀ hz]
    _ = _ := by rw [← smul_sum, hShift]

variable {K : Type} [Field K] {X : TopCat}

private abbrev C := Evaluation.singularScalarChains (R := K) X

/-- At the level of actual singular homology, the two-step difference
has primitive projection `(z⁻² - 1)` times the regularized edge. -/
theorem primitiveIntervalCharacterCycle_projected_difference
    (a : TopCat.I ⟶ X) (d : X ⟶ X) (z : K) (n : ℕ)
    (hn : 0 < n) (hz : z^2 ≠ 1) (hOrder : z^(2*n) = 1)
    (hDeck : d.hom^[2*n] = id)
    (h₀ : d (d (a 0)) = a 0) (h₁ : d (d (a 1)) = a 1) :
    ((2*n : ℕ) : K)⁻¹ • ∑ k ∈ range (2*n), z^k •
      singularHomologyPushforward (R := K)
        (TopCat.ofHom ⟨d.hom^[k], d.hom.continuous.iterate k⟩) 1
        (ChainRepresentatives.chainClass _ 1 (periodEdgeDifference (R := K) a (d ≫ d) h₀ h₁)) =
    ((z⁻¹)^2 - 1) • ChainRepresentatives.chainClass _ 1
      (primitiveIntervalCharacterCycle a d z n hz hOrder h₀ h₁) := by
  let H (k : ℕ) : X ⟶ X := TopCat.ofHom ⟨d.hom^[k], d.hom.continuous.iterate k⟩
  let D := periodEdgeDifference (R := K) a (d ≫ d) h₀ h₁
  let P := primitiveIntervalCharacterCycle a d z n hz hOrder h₀ h₁
  let v (k : ℕ) : (C (K := K) (X := X)).X 1 :=
    periodEdge (R := K) (periodEdgeIterate a d k)
  let Z (k : ℕ) := chainCycleMap (singularScalarChainMap (R := K) (H k)) 1 D
  have hMap (k : ℕ) : (Z k).val = v (k+2) - v k := by
    change (singularScalarChainMap (R := K) (H k)).f 1
      (periodEdge (R := K) (a ≫ (d ≫ d)) - periodEdge (R := K) a) = _
    rw [map_sub, periodEdge_pushforward, periodEdge_pushforward]
    change periodEdge (R := K) ((a ≫ (d ≫ d)) ≫ H k) - periodEdge (R := K) (a ≫ H k) = _
    have hA : ((a ≫ (d ≫ d)) ≫ H k) = periodEdgeIterate a d (k+2) := by
      apply TopCat.ext
      intro t
      change (d.hom^[k]) (d (d (a t))) = (d.hom^[k+2]) (a t)
      rw [iterate_add_apply]
      rfl
    rw [hA]
    rfl
  have hEnd (j : ℕ) : v (2*n+j) = v j := by
    apply congrArg (periodEdge (R := K))
    apply TopCat.ext
    intro t
    change (d.hom^[2*n+j]) (a t) = (d.hom^[j]) (a t)
    rw [iterate_add_apply, hDeck, id_eq]
  have hz0 : z ≠ 0 := by
    intro he
    rw [he, zero_pow (Nat.mul_ne_zero (by decide) hn.ne')] at hOrder
    exact zero_ne_one hOrder
  have hShift : (∑ k ∈ range (2*n), z^k • v (k+2)) =
      (z⁻¹)^2 • ∑ k ∈ range (2*n), z^k • v k := by
    have ha := weighted_shift_sum z hz0 (2*n) hOrder v (hEnd 0)
    have hb := weighted_shift_sum z hz0 (2*n) hOrder (fun k => v (k+1)) (hEnd 1)
    rw [pow_two, ← smul_smul, ← ha, ← hb]
  change (((2*n : ℕ) : K)⁻¹ • ∑ k ∈ range (2*n), z^k •
    singularHomologyPushforward (R := K) (H k) 1 (ChainRepresentatives.chainClass _ 1 D)) = _
  simp_rw [singularHomologyPushforward_class]
  change ((2*n : ℕ) : K)⁻¹ • ∑ k ∈ range (2*n), z^k • ChainRepresentatives.chainClass _ 1 (Z k) =
    ((z⁻¹)^2 - 1) • ChainRepresentatives.chainClass _ 1 P
  simp_rw [← map_smul (ChainRepresentatives.chainClass _ 1), ← map_sum]
  rw [← map_smul (ChainRepresentatives.chainClass _ 1)]
  apply congrArg (ChainRepresentatives.chainClass _ 1)
  apply Subtype.ext
  let i := (ChainRepresentatives.chainCycles (C (K := K) (X := X)) 1).subtype
  change i (((2*n : ℕ) : K)⁻¹ • ∑ k ∈ range (2*n), z^k • Z k) =
    i (((z⁻¹)^2 - 1) • P)
  rw [map_smul, map_sum, map_smul]
  have hZi (k : ℕ) : i (Z k) = v (k+2) - v k := hMap k
  simp only [map_smul, hZi]
  change ((2*n : ℕ) : K)⁻¹ • ∑ k ∈ range (2*n), z^k • (v (k+2) - v k) =
    ((z⁻¹)^2 - 1) • (((2*n : ℕ) : K)⁻¹ • ∑ k ∈ range (2*n), z^k • v k)
  simp only [smul_sub, sum_sub_distrib]
  rw [hShift]
  simp only [smul_smul]
  rw [mul_comm (((2 * n : ℕ) : K)⁻¹) ((z⁻¹)^2), ← sub_smul, sub_mul, one_mul]

#print axioms primitiveIntervalCharacterCycle_projected_difference

end

end MumfordUpstream
