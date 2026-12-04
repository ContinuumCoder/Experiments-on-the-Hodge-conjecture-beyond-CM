import MumfordUpstream.NativeFactorwiseRationalCycle
import Mumford.SeparabilityTensor

/-! # The rational trace-dual coincidence correspondence -/

namespace Mumford.AbelianProducts

open Module OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicTopology.Products.CupCohomology
open Mumford.GeometricCorrespondences
open Mumford.Betti (pushforward pullback)
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1850000

/-- The rational class of an endocorrespondence acts linearly in its cycle kernel. -/
def endocycleActionLinear (X : Variety) (r n : ℕ) (h : r + n = 2 * X.complexDimension) :
    RationalDimensionCycle (nativeProduct X X) X.complexDimension →ₗ[ℚ] Module.End ℚ (X.rationalCohomology r) where
  toFun z := rationalGradedCycleAction (nativeProductFst X X) (nativeProductSnd X X) X.complexDimension
    r r n (by rw [nativeProduct_dim]; omega) h z
  map_add' x y := by
    apply LinearMap.ext
    intro a
    let P := nativeProduct X X
    let c := X.complexDimension
    have hP : (c + c + r) + n = 2 * P.complexDimension := by
      have hd : P.complexDimension = c + c := nativeProduct_dim X X
      have hc : r + n = 2 * c := h
      omega
    let S := pushforward (nativeProductSnd X X) (c + c + r) r n hP h
    let C := singularCohomologyCup (R := ℚ) (TopCat.of P.analyticSpace) (c + c) r
    let v := pullback (nativeProductFst X X) r a
    change S (C (P.rationalCycleClass c (x + y)) v) =
      S (C (P.rationalCycleClass c x) v) + S (C (P.rationalCycleClass c y) v)
    rw [map_add, map_add, LinearMap.add_apply, map_add]
  map_smul' t z := LinearMap.ext fun a => rationalGradedCycleAction_smul _ _ _ _ _ _ _ _ z t a

open Classical in
/-- The basis and its trace dual define a single rational algebraic
correspondence. On the genuine geometric word for any tuple of embedding
eigenvectors, it keeps the word exactly when the indicated two labels agree. -/
theorem exists_traceDual_coincident_label_cycle (m : ℕ) (A : Fin (m + 1) → AbelianVariety)
    {L ι : Type*} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L] [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℚ L) (ρ : ∀ i, L →ₐ[ℚ] RationalGroupEnd (A i))
    (p q : Fin (m + 1)) (hpq : p ≠ q) (n : ℕ)
    (hn : m + 1 + n = 2 * (finiteProduct m A).variety.complexDimension) :
    let X := (finiteProduct m A).variety
    ∃ z : RationalDimensionCycle (nativeProduct X X) X.complexDimension,
      ∀ (K : Type*) [Field K] [Algebra ℚ K] [IsAlgClosed K]
        (σ : Fin (m + 1) → L →ₐ[ℚ] K) (v : ∀ i, K ⊗[ℚ] (A i).variety.rationalCohomology 1),
        (∀ i a, (MulOpposite.unop (rationalGroupEndH1 (A i) (ρ i a))).baseChange K (v i) = σ i a • v i) →
        (rationalGradedCycleAction (nativeProductFst X X) (nativeProductSnd X X) X.complexDimension
          (m + 1) (m + 1) n (by
            have h' : m + 1 + n = 2 * X.complexDimension := hn
            rw [nativeProduct_dim]
            omega) hn z).baseChange K (nativeH1ProductClass K m A v) =
          if σ p = σ q then nativeH1ProductClass K m A v else 0 := by
  classical
  let X := (finiteProduct m A).variety
  let t (i : ι) (j : Fin (m + 1)) := if j = p then b i else if j = q then b.traceDual i else 1
  choose z hz using fun i => exists_factorwise_rational_cycle m A (fun j => ρ j (t i j)) n hn
  refine ⟨∑ i, z i, ?_⟩
  intro K _ _ _ σ v hv
  let Z := endocycleActionLinear X (m + 1) n hn
  let Q := (LinearMap.baseChangeHom ℚ K (X.rationalCohomology (m + 1)) (X.rationalCohomology (m + 1))).comp Z
  change Q (∑ i, z i) (nativeH1ProductClass K m A v) = _
  rw [map_sum, LinearMap.sum_apply]
  have hAct (i : ι) : Q (z i) (nativeH1ProductClass K m A v) =
      (σ p (b i) * σ q (b.traceDual i)) • nativeH1ProductClass K m A v := by
    have h₁ := hz i K v
    change Q (z i) (nativeH1ProductClass K m A v) = _ at h₁
    rw [h₁]
    simp only [hv, nativeH1ProductClass_smul]
    have ht (j : Fin (m + 1)) :
        σ j (t i j) = (if j = p then σ p (b i) else 1) * (if j = q then σ q (b.traceDual i) else 1) := by
      by_cases h : j = p
      · subst j
        simp [t, hpq]
      by_cases h' : j = q
      · subst j
        simp [t, hpq.symm]
      · simp [t, h, h']
    simp only [ht, Finset.prod_mul_distrib, Fintype.prod_ite_eq']
  simp only [hAct, ← Finset.sum_smul]
  have hSep : (∑ i, σ p (b i) * σ q (b.traceDual i)) = if σ p = σ q then 1 else 0 := by
    simpa [Mumford.SeparabilityTensor.separabilityTensor] using
      Mumford.SeparabilityTensor.separabilityTensor_evaluate b (σ p) (σ q)
  rw [hSep]
  split <;> simp

open Classical in
/-- Simultaneously remove coincidences along any finite set of pairs of
geometric factors. The product of the complementary trace-dual masks
is realized by one rational algebraic cycle. -/
theorem exists_distinct_labels_cycle (m : ℕ) (A : Fin (m + 1) → AbelianVariety)
    {L ι I : Type*} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L] [Fintype ι] [DecidableEq ι] [Fintype I]
    (b : Basis ι ℚ L) (S : Finset (Fin (m + 1))) (ρ : ∀ i ∈ S, L →ₐ[ℚ] RationalGroupEnd (A i))
    (p q : I → S) (hpq : ∀ e, p e ≠ q e) (n : ℕ)
    (hn : m + 1 + n = 2 * (finiteProduct m A).variety.complexDimension) :
    let X := (finiteProduct m A).variety
    ∃ z : RationalDimensionCycle (nativeProduct X X) X.complexDimension,
      ∀ (K : Type*) [Field K] [Algebra ℚ K] [IsAlgClosed K]
        (σ : Fin (m + 1) → L →ₐ[ℚ] K) (v : ∀ i, K ⊗[ℚ] (A i).variety.rationalCohomology 1),
        (∀ i hi a, (MulOpposite.unop (rationalGroupEndH1 (A i) (ρ i hi a))).baseChange K (v i) = σ i a • v i) →
        (rationalGradedCycleAction (nativeProductFst X X) (nativeProductSnd X X) X.complexDimension
          (m + 1) (m + 1) n (by
            have h' : m + 1 + n = 2 * X.complexDimension := hn
            rw [nativeProduct_dim]
            omega) hn z).baseChange K (nativeH1ProductClass K m A v) =
          (∏ e, if σ (p e) = σ (q e) then (0 : K) else 1) • nativeH1ProductClass K m A v := by
  let X := (finiteProduct m A).variety
  let t (e : I) : Option ι → Fin (m + 1) → L
    | none, _ => 1
    | some i, j => if j = p e then b i else if j = q e then b.traceDual i else 1
  let c : Option ι → ℚ
    | none => 1
    | some _ => -1
  let T (s : I → Option ι) (j : Fin (m + 1)) := ∏ e, t e (s e) j
  let C (s : I → Option ι) := ∏ e, c (s e)
  let γ (s : I → Option ι) (j : Fin (m + 1)) : RationalGroupEnd (A j) :=
    if hj : j ∈ S then ρ j hj (T s j) else 1
  choose z hz using fun s => exists_factorwise_rational_cycle m A (γ s) n hn
  refine ⟨∑ s, C s • z s, ?_⟩
  intro K _ _ _ σ v hv
  let Z := endocycleActionLinear X (m + 1) n hn
  let Q := (LinearMap.baseChangeHom ℚ K (X.rationalCohomology (m + 1)) (X.rationalCohomology (m + 1))).comp Z
  let w := nativeH1ProductClass K m A v
  let a (e : I) (i : Option ι) : K := algebraMap ℚ K (c i) * (∏ j, σ j (t e i j))
  have hne (e : I) : (p e : Fin (m + 1)) ≠ (q e : Fin (m + 1)) := fun h => hpq e (Subtype.ext h)
  have hScalar (s : I → Option ι) (j : Fin (m + 1)) :
      (MulOpposite.unop (rationalGroupEndH1 (A j) (γ s j))).baseChange K (v j) = σ j (T s j) • v j := by
    by_cases hj : j ∈ S
    · simpa [γ, hj] using hv j hj (T s j)
    · have hT : T s j = 1 := by
        apply Finset.prod_eq_one
        intro e _
        have hp : j ≠ (p e : Fin (m + 1)) := fun h => hj (h.symm ▸ (p e).property)
        have hq : j ≠ (q e : Fin (m + 1)) := fun h => hj (h.symm ▸ (q e).property)
        cases s e <;> simp [t, hp, hq]
      simp [γ, hj, hT]
  change Q (∑ s, C s • z s) w = _
  rw [map_sum, LinearMap.sum_apply]
  have hAct (s : I → Option ι) : Q (C s • z s) w = (∏ e, a e (s e)) • w := by
    have h₁ := hz s K v
    change Q (z s) w = _ at h₁
    rw [map_smul, LinearMap.smul_apply, h₁]
    simp only [hScalar, nativeH1ProductClass_smul]
    rw [← IsScalarTower.algebraMap_smul K (C s), smul_smul]
    congr 1
    change algebraMap ℚ K (∏ e, c (s e)) * (∏ j, σ j (∏ e, t e (s e) j)) = _
    simp only [map_prod]
    rw [Finset.prod_comm (f := fun j e => σ j (t e (s e) j))]
    exact (Finset.prod_mul_distrib).symm
  simp only [hAct, ← Finset.sum_smul]
  have ha (e : I) : (∑ i, a e i) = if σ (p e) = σ (q e) then 0 else 1 := by
    have hLocal (i : ι) : a e (some i) = -(σ (p e) (b i) * σ (q e) (b.traceDual i)) := by
      have ht (j : Fin (m + 1)) :
          σ j (t e (some i) j) =
            (if j = p e then σ (p e) (b i) else 1) * (if j = q e then σ (q e) (b.traceDual i) else 1) := by
        by_cases h : j = (p e : Fin (m + 1))
        · subst j
          simp [t, hne e]
        by_cases h' : j = (q e : Fin (m + 1))
        · subst j
          simp [t, (hne e).symm]
        · simp [t, h, h']
      simp only [a, c, map_neg, map_one, ht, Finset.prod_mul_distrib, Fintype.prod_ite_eq', neg_mul, one_mul]
    have hSep : (∑ i, σ (p e) (b i) * σ (q e) (b.traceDual i)) =
        if σ (p e) = σ (q e) then 1 else 0 := by
      simpa [Mumford.SeparabilityTensor.separabilityTensor] using
        Mumford.SeparabilityTensor.separabilityTensor_evaluate b (σ (p e)) (σ (q e))
    rw [Fintype.sum_option]
    simp only [hLocal, Finset.sum_neg_distrib, hSep]
    simp only [a, c, t, map_one, Finset.prod_const_one, mul_one]
    split <;> simp
  have hProd : (∑ s : I → Option ι, ∏ e, a e (s e)) = ∏ e, ∑ i, a e i := by
    simpa using (Finset.prod_univ_sum (fun _ : I => (Finset.univ : Finset (Option ι))) a).symm
  simp only [hProd, ha]
  rfl

#print axioms exists_traceDual_coincident_label_cycle
#print axioms exists_distinct_labels_cycle

end

end Mumford.AbelianProducts
