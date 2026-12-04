import Mumford.CyclicPeriodParameterVelocity
import Mathlib.Topology.UniformSpace.HeineCantor

/-! An unbranched compact part of the cyclic covering has a uniform
local trivialization under motion of the eight branch points. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic Filter Topology Set Metric

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

theorem exists_analytic_unitRootAtOne (n : ℕ) (hn : 0 < n) :
    ∃ r : ℂ → ℂ, AnalyticAt ℂ r 1 ∧ r 1 = 1 ∧ ∀ᶠ z in 𝓝 (1:ℂ), r z ^ n = z := by
  obtain ⟨u,hu,hu₀,hEq⟩ := exists_analytic_nth_root_at (fun z : ℂ => z) 1 n analyticAt_id
    one_ne_zero hn
  have hPow : u 1 ^ n = 1 := hEq.self_of_nhds
  let r (z : ℂ) := u z / u 1
  refine ⟨r,hu.div analyticAt_const hu₀,div_self hu₀,?_⟩
  filter_upwards [hEq] with z hz
  change (u z / u 1)^n = z
  rw [div_pow,hz,hPow,div_one]

theorem coverEvaluation_product (b : CoverType) (p : IncidenceIndex → ℂ)
    (t : ℂ) : (coverBranchPolynomial b p).eval t =
      ∏ i : IncidenceIndex, (t - p i)^branchExponent b i := by
  rw [Fintype.prod_sum_type]
  change (evalRingHom t) _ = _
  rw [coverBranchPolynomial,map_mul,map_pow,firstBranchPolynomial,lastBranchPolynomial,map_prod,map_prod,
    ← Finset.prod_pow]
  simp [coe_evalRingHom,branchExponent]

private theorem coverEvaluation_ne_zero (b : CoverType) (p : IncidenceIndex → ℂ) (t : ℂ)
    (ht : t ∉ Set.range p) : (coverBranchPolynomial b p).eval t ≠ 0 := by
  rw [coverEvaluation_product]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _
    (sub_ne_zero.mpr (fun h => ht ⟨i,h.symm⟩)))

/-- One analytic root of the moving branch ratio transports the actual
unbranched cover uniformly on any compact subset of the central base. -/
theorem exists_compact_configuration_root_transport {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [ProperSpace E] (b : CoverType) (p : E → IncidenceIndex → ℂ)
    (hPanalytic : ∀ ε : E, ∀ i : IncidenceIndex, AnalyticAt ℂ (fun ζ => p ζ i) ε)
    (K : Set ℂ) (hK : IsCompact K) (hAvoid : ∀ t ∈ K, t ∉ Set.range (p 0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ u : E × ℂ → ℂ,
      ContinuousOn u (Metric.ball (0:E) δ ×ˢ K) ∧
      (∀ t ∈ K, u (0,t) = 1 ∧ AnalyticAt ℂ (fun ε : E => u (ε,t)) 0) ∧
      (∀ ε ∈ Metric.ball (0:E) δ, ∀ t ∈ K,
        u (ε,t) ≠ 0 ∧ u (ε,t)^b.coverDegree * (coverBranchPolynomial b (p 0)).eval t =
          (coverBranchPolynomial b (p ε)).eval t) ∧
      ∀ ε ∈ Metric.ball (0:E) δ, ∀ t ∈ K, AnalyticAt ℂ (fun ζ : E => u (ζ,t)) ε := by
  let F (ε : E) (t : ℂ) := (coverBranchPolynomial b (p ε)).eval t
  let P (q : E × ℂ) := F q.1 q.2 / F 0 q.2
  have hCont (i : IncidenceIndex) : Continuous (fun ζ : E => p ζ i) :=
    continuous_iff_continuousAt.mpr (fun ζ => (hPanalytic ζ i).continuousAt)
  have hF : Continuous (fun q : E × ℂ => F q.1 q.2) := by
    simp only [F,coverEvaluation_product]
    have hEach (i : IncidenceIndex) : Continuous (fun q : E × ℂ => (q.2-p q.1 i)^branchExponent b i) :=
      (continuous_snd.sub ((hCont i).comp continuous_fst)).pow _
    exact continuous_finsetProd _ (fun i _ => hEach i)
  have hF₀ (t : ℂ) (ht : t ∈ K) : F 0 t ≠ 0 := by
    exact coverEvaluation_ne_zero b (p 0) t (hAvoid t ht)
  have hP : ContinuousOn P (Metric.closedBall (0:E) 1 ×ˢ K) := by
    exact hF.continuousOn.div (hF.comp (continuous_const.prodMk continuous_snd)).continuousOn
      (fun q hq => hF₀ q.2 hq.2)
  have hP₀ (t : ℂ) (ht : t ∈ K) : P (0,t) = 1 := div_self (hF₀ t ht)
  obtain ⟨r,hr,hr₁,hRoot⟩ := exists_analytic_unitRootAtOne b.coverDegree (Nat.pos_of_ne_zero b.coverDegree_ne_zero)
  have hrNe : ∀ᶠ z in 𝓝 (1:ℂ), r z ≠ 0 :=
    hr.continuousAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds (by rw [hr₁]; exact one_ne_zero))
  obtain ⟨ρ,hρ,hR⟩ := Metric.eventually_nhds_iff.mp (hRoot.and (hr.eventually_analyticAt.and hrNe))
  have hU := ((isCompact_closedBall (0:E) 1).prod hK).uniformContinuousOn_of_continuous hP
  obtain ⟨η,hη,hEta⟩ := Metric.uniformContinuousOn_iff.mp hU ρ hρ
  let δ := min 1 η
  have hδ : 0 < δ := lt_min zero_lt_one hη
  have hB : Metric.ball (0:E) δ ⊆ Metric.closedBall (0:E) 1 := fun x hx =>
    Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hx).le.trans (min_le_left _ _))
  have hRng (ε : E) (hε : ε ∈ Metric.ball (0:E) δ) (t : ℂ) (ht : t ∈ K) :
      P (ε,t) ∈ Metric.ball (1:ℂ) ρ := by
    have hdist : dist ((ε,t) : E × ℂ) (0,t) < η := by
      rw [Prod.dist_eq,dist_self,max_lt_iff]
      exact ⟨(Metric.mem_ball.mp hε).trans_le (min_le_right _ _),hη⟩
    have hp := hEta (ε,t) ⟨hB hε,ht⟩ (0,t)
      ⟨Metric.mem_closedBall_self zero_le_one,ht⟩ hdist
    exact Metric.mem_ball.mpr (hP₀ t ht ▸ hp)
  let u := r ∘ P
  have hAnalytic (ε : E) (hε : ε ∈ Metric.ball (0:E) δ) (t : ℂ) (ht : t ∈ K) :
      AnalyticAt ℂ (fun ζ : E => u (ζ,t)) ε := by
    have hPt : AnalyticAt ℂ (fun ζ : E => P (ζ,t)) ε := by
      change AnalyticAt ℂ (fun ζ : E => F ζ t / F 0 t) ε
      have hNumerator : AnalyticAt ℂ (fun ζ : E => F ζ t) ε := by
        classical
        let f (i : IncidenceIndex) (ζ : E) := (t-p ζ i)^branchExponent b i
        have hFin (I : Finset IncidenceIndex) : AnalyticAt ℂ (fun ζ : E => ∏ i ∈ I, f i ζ) ε := by
          induction I using Finset.induction_on with
          | empty => simpa only [Finset.prod_empty] using (analyticAt_const : AnalyticAt ℂ (fun _ : E => (1:ℂ)) ε)
          | insert i I hi hI =>
            simp only [Finset.prod_insert hi]
            have hOne : AnalyticAt ℂ (f i) ε :=
              (analyticAt_const.sub (hPanalytic ε i)).pow _
            exact hOne.mul hI
        simpa only [F,f,coverEvaluation_product] using hFin Finset.univ
      exact hNumerator.div analyticAt_const (hF₀ t ht)
    have hrPt : AnalyticAt ℂ r (P (ε,t)) := (hR (Metric.mem_ball.mp (hRng ε hε t ht))).2.1
    exact AnalyticAt.comp (f := fun ζ : E => P (ζ,t)) hrPt hPt
  refine ⟨δ,hδ,u,?_,?_,?_,hAnalytic⟩
  · have hrC : ContinuousOn r (Metric.ball (1:ℂ) ρ) := fun x hx => (hR (Metric.mem_ball.mp hx)).2.1.continuousAt.continuousWithinAt
    exact hrC.comp (hP.mono (Set.prod_mono hB Subset.rfl)) (fun q hq => hRng q.1 hq.1 q.2 hq.2)
  · intro t ht
    exact ⟨by change r (P (0,t)) = 1; rw [hP₀ t ht,hr₁],hAnalytic 0 (Metric.mem_ball_self hδ) t ht⟩
  · intro ε hε t ht
    have he := hR (Metric.mem_ball.mp (hRng ε hε t ht))
    refine ⟨he.2.2,?_⟩
    change r (P (ε,t)) ^ b.coverDegree * F 0 t = F ε t
    rw [he.1]
    change (F ε t / F 0 t) * _ = _
    rw [div_mul_cancel₀ _ (hF₀ t ht)]

/-- The one-dimensional transport along an actual marked-branch velocity. -/
theorem exists_compact_unbranched_root_transport (b : CoverType) (p v : IncidenceIndex → ℂ)
    (K : Set ℂ) (hK : IsCompact K) (hAvoid : ∀ t ∈ K, t ∉ Set.range p) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ u : ℂ × ℂ → ℂ,
      ContinuousOn u (Metric.ball (0:ℂ) δ ×ˢ K) ∧
      (∀ t ∈ K, u (0,t) = 1 ∧ AnalyticAt ℂ (fun ε : ℂ => u (ε,t)) 0) ∧
      (∀ ε ∈ Metric.ball (0:ℂ) δ, ∀ t ∈ K,
        u (ε,t) ≠ 0 ∧ u (ε,t)^b.coverDegree * (coverBranchPolynomial b p).eval t =
          (coverBranchPolynomial b (fun i => p i+ε*v i)).eval t) ∧
      ∀ ε ∈ Metric.ball (0:ℂ) δ, ∀ t ∈ K, AnalyticAt ℂ (fun ζ : ℂ => u (ζ,t)) ε := by
  let q (ε : ℂ) (i : IncidenceIndex) := p i+ε*v i
  have hQ (ε : ℂ) (i : IncidenceIndex) : AnalyticAt ℂ (fun ζ => q ζ i) ε :=
    analyticAt_const.add (analyticAt_id.mul analyticAt_const)
  have hQ₀ : q 0 = p := by funext i; simp [q]
  have h := exists_compact_configuration_root_transport b q hQ K hK (hQ₀.symm ▸ hAvoid)
  simpa only [q,hQ₀] using h

/-- Explicit point set of the unbranched covering over the chosen base
subset, with its inherited topology. -/
abbrev coverOver (b : CoverType) (p : IncidenceIndex → ℂ) (K : Set ℂ) :=
  {z : ℂ × ℂ // z.1 ∈ K ∧ z.2^b.coverDegree = (coverBranchPolynomial b p).eval z.1}

/-- Multiplication by the analytic unit gives an actual homeomorphism
between the two restrictions of the cover, over the identity of the base. -/
def coverOver_transport (b : CoverType) (p q : IncidenceIndex → ℂ) (K : Set ℂ)
    (u : ℂ → ℂ) (hu : ContinuousOn u K) (hu₀ : ∀ t ∈ K, u t ≠ 0)
    (h : ∀ t ∈ K, (u t)^b.coverDegree * (coverBranchPolynomial b p).eval t =
      (coverBranchPolynomial b q).eval t) : coverOver b p K ≃ₜ coverOver b q K where
  toFun z := ⟨(z.val.1,u z.val.1*z.val.2),z.property.1,by rw [mul_pow,z.property.2,h _ z.property.1]⟩
  invFun z := ⟨(z.val.1,z.val.2/u z.val.1),z.property.1,by
    rw [div_pow,z.property.2,← h _ z.property.1,mul_div_cancel_left₀ _ (pow_ne_zero _ (hu₀ _ z.property.1))]⟩
  left_inv z := by ext <;> simp [mul_div_cancel_left₀ _ (hu₀ _ z.property.1)]
  right_inv z := by ext <;> simp [←mul_div_assoc,mul_div_cancel_left₀ _ (hu₀ _ z.property.1)]
  continuous_toFun := by
    have h₁ : Continuous (fun z : coverOver b p K => z.val.1) := continuous_subtype_val.fst
    have h₂ : Continuous (fun z : coverOver b p K => z.val.2) := continuous_subtype_val.snd
    have hU : Continuous (fun z : coverOver b p K => u z.val.1) :=
      continuousOn_univ.mp (hu.comp h₁.continuousOn (fun z _ => z.property.1))
    exact (h₁.prodMk (hU.mul h₂)).subtype_mk _
  continuous_invFun := by
    have h₁ : Continuous (fun z : coverOver b q K => z.val.1) := continuous_subtype_val.fst
    have h₂ : Continuous (fun z : coverOver b q K => z.val.2) := continuous_subtype_val.snd
    have hU : Continuous (fun z : coverOver b q K => u z.val.1) :=
      continuousOn_univ.mp (hu.comp h₁.continuousOn (fun z _ => z.property.1))
    exact (h₁.prodMk (h₂.div hU (fun z => hu₀ _ z.property.1))).subtype_mk _

abbrev movingCoverOver (b : CoverType) (p v : IncidenceIndex → ℂ) (K : Set ℂ) (δ : ℝ) :=
  {z : ℂ × (ℂ × ℂ) // z.1 ∈ Metric.ball (0:ℂ) δ ∧ z.2.1 ∈ K ∧ z.2.2^b.coverDegree =
    (coverBranchPolynomial b (fun i => p i+z.1*v i)).eval z.2.1}

abbrev coverTransportDomain (b : CoverType) (p : IncidenceIndex → ℂ) (K : Set ℂ) (δ : ℝ) :=
  ↥(Metric.ball (0:ℂ) δ) × coverOver b p K

/-- Over a compact unbranched base set, the actual moving family has a
simultaneous topological trivialization preserving the parameter and base
coordinate. The trivialization restricts to the identity at zero. -/
theorem exists_compact_unbranched_trivialization (b : CoverType) (p v : IncidenceIndex → ℂ)
    (K : Set ℂ) (hK : IsCompact K) (hAvoid : ∀ t ∈ K, t ∉ Set.range p) :
    ∃ (δ : ℝ) (_ : 0 < δ), ∃ H : coverTransportDomain b p K δ ≃ₜ movingCoverOver b p v K δ,
      (∀ z : coverTransportDomain b p K δ, (H z).val.1 = z.1.val ∧ (H z).val.2.1 = z.2.val.1) ∧
      ∀ z : coverTransportDomain b p K δ, z.1.val = 0 → (H z).val.2 = z.2.val := by
  obtain ⟨δ,hδ,u,hU,hOne,hRoot,_⟩ := exists_compact_unbranched_root_transport b p v K hK hAvoid
  let A := coverTransportDomain b p K δ
  let B := movingCoverOver b p v K δ
  let μA (z : A) := u (z.1.val,z.2.val.1)
  let μB (z : B) := u (z.val.1,z.val.2.1)
  let forward (z : A) : B := ⟨(z.1.val,z.2.val.1,μA z*z.2.val.2),z.1.property,z.2.property.1,by
    simp only [mul_pow,z.2.property.2,μA]
    exact (hRoot _ z.1.property _ z.2.property.1).2⟩
  let backward (z : B) : A := ⟨⟨z.val.1,z.property.1⟩,⟨(z.val.2.1,z.val.2.2/μB z),z.property.2.1,by
    have hNe : (μB z)^b.coverDegree ≠ 0 := pow_ne_zero _ (hRoot _ z.property.1 _ z.property.2.1).1
    rw [div_pow,z.property.2.2]
    exact (eq_div_iff hNe).mpr (by
      simpa only [mul_comm] using (hRoot _ z.property.1 _ z.property.2.1).2) |>.symm⟩⟩
  have hA₁ : Continuous (fun z : A => z.1.val) := continuous_subtype_val.comp continuous_fst
  have hA₂ : Continuous (fun z : A => z.2.val.1) := (continuous_subtype_val.comp continuous_snd).fst
  have hA₃ : Continuous (fun z : A => z.2.val.2) := (continuous_subtype_val.comp continuous_snd).snd
  have hB₁ : Continuous (fun z : B => z.val.1) := continuous_subtype_val.fst
  have hB₂ : Continuous (fun z : B => z.val.2.1) := continuous_subtype_val.snd.fst
  have hB₃ : Continuous (fun z : B => z.val.2.2) := continuous_subtype_val.snd.snd
  have hμA : Continuous μA := continuousOn_univ.mp
    (hU.comp (hA₁.prodMk hA₂).continuousOn (fun z _ => ⟨z.1.property,z.2.property.1⟩))
  have hμB : Continuous μB := continuousOn_univ.mp
    (hU.comp (hB₁.prodMk hB₂).continuousOn (fun z _ => ⟨z.property.1,z.property.2.1⟩))
  let H : A ≃ₜ B :=
    { toFun := forward
      invFun := backward
      left_inv := fun z => by
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          apply Prod.ext
          · rfl
          · exact mul_div_cancel_left₀ _ (hRoot _ z.1.property _ z.2.property.1).1
      right_inv := fun z => by
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · apply Prod.ext
          · rfl
          · change μB z * (z.val.2.2/μB z) = z.val.2.2
            rw [←mul_div_assoc,mul_div_cancel_left₀ _ (hRoot _ z.property.1 _ z.property.2.1).1]
      continuous_toFun := (hA₁.prodMk (hA₂.prodMk (hμA.mul hA₃))).subtype_mk _
      continuous_invFun := (hB₁.subtype_mk _).prodMk
        ((hB₂.prodMk (hB₃.div hμB (fun z => (hRoot _ z.property.1 _ z.property.2.1).1))).subtype_mk _) }
  refine ⟨δ,hδ,H,fun _ => ⟨rfl,rfl⟩,?_⟩
  intro z hz
  apply Prod.ext
  · rfl
  · change u (z.1.val,z.2.val.1) * z.2.val.2 = z.2.val.2
    rw [hz,(hOne _ z.2.property.1).1,one_mul]

#print axioms exists_compact_unbranched_root_transport
#print axioms exists_compact_configuration_root_transport
#print axioms coverOver_transport
#print axioms exists_compact_unbranched_trivialization

end

end Mumford.CyclicPeriodField
