import MumfordUpstream.RelativeNewtonMarkedFlow

/-! Restrict the marked Newton motion to an arbitrarily small open
coordinate chart, keeping the equation and the marked section. -/

namespace MumfordUpstream.CubicAmbientTopology

open Function Set Filter Metric MvPolynomial
open Mumford.Cubic
open scoped Topology NNReal

noncomputable section

variable {ι : Type*} [Fintype ι]

private abbrev E (ι : Type*) := ℂ × (ι → ℂ)

set_option maxHeartbeats 3600000 in
theorem exists_relativeNewton_markedFlow_restricted
    (P : MvPolynomial ι (Polynomial ℂ)) {S : Set ℂ} (hS : IsOpen S)
    (h : ConvenientFixedNewtonFamily S P) {c : ℂ} (hc : c ∈ S) (θ : ℂ)
    {U : Set (E ι)} (hU : IsOpen U) (hU₀ : (c,0) ∈ U) (hUS : U ⊆ Prod.fst ⁻¹' S) :
    ∃ (V : Set (E ι)) (_ : IsOpen V) (_ : (c,0) ∈ V) (T : ℝ) (_ : 0 < T)
      (Φ : V → ℝ → E ι),
      ContinuousOn (fun p : V × ℝ => Φ p.1 p.2) (univ ×ˢ Ioo (-T) T) ∧
      (∀ x : V, Φ x 0 = x.val) ∧
      ∀ (x : V) (t : ℝ) (_ : t ∈ Ioo (-T) T), let z := Φ x t;
        z ∈ U ∧ z.1 = x.val.1 + t • θ ∧ (z.2 = 0 ↔ x.val.2 = 0) ∧
        (parameterPolynomialEquation P x.val = 0 → parameterPolynomialEquation P z = 0) ∧
        (x.val.2 ≠ 0 →
          relativeNewtonFibreGradient P z ≠ 0 ∧
          HasDerivAt (Φ x) (θ,relativeNewtonHorizontalFibreVector P θ z) t) := by
  obtain ⟨r,hr,a,ha,C,hC,F,hF₀,hFlow⟩ := exists_relativeNewton_markedFlow P hS h hc θ
  let D := closedBall ((c,0) : E ι) (r : ℝ)
  let I := Ioo (-a) a
  have hI₀ : (0 : ℝ) ∈ I := ⟨by linarith,ha⟩
  let x₀ : D := ⟨(c,0),mem_closedBall_self r.property⟩
  have hF₀' : F (x₀,(⟨0,hI₀⟩ : I)) ∈ U := by
    rw [hF₀]
    exact hU₀
  have hN : F ⁻¹' U ∈ 𝓝 (x₀,(⟨0,hI₀⟩ : I)) :=
    F.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds hF₀')
  obtain ⟨d,hd,hd'⟩ := Metric.mem_nhds_iff.mp hN
  let V := ball ((c,0) : E ι) (min d (r : ℝ))
  let T := min d a
  let J := Ioo (-T) T
  have hT : 0 < T := lt_min hd ha
  have hJI : J ⊆ I := Ioo_subset_Ioo (neg_le_neg (min_le_right d a)) (min_le_right d a)
  let ρ (x : V) : D := ⟨x.val,((mem_ball.mp x.property).trans_le (min_le_right _ _)).le⟩
  have hρ : Continuous ρ := continuous_subtype_val.subtype_mk _
  let Φ (x : V) (t : ℝ) : E ι := if ht : t ∈ I then F (ρ x,⟨t,ht⟩) else (ρ x).val
  have hΦ (x : V) (t : ℝ) (ht : t ∈ I) : Φ x t = F (ρ x,⟨t,ht⟩) := dite_eq_left ht
  refine ⟨V,isOpen_ball,mem_ball_self (lt_min hd hr),T,hT,Φ,?_,fun x => (hΦ x 0 hI₀).trans (hF₀ _),?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    let incl (p : (univ : Set V) ×ˢ J) : D × I := (ρ p.val.1,⟨p.val.2,hJI p.property.2⟩)
    have hi : Continuous incl := (hρ.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    exact (F.continuous.comp hi).congr (fun p => (hΦ p.val.1 p.val.2 (hJI p.property.2)).symm)
  · intro x t ht z
    have ht' := hJI ht
    have he : z = F (ρ x,⟨t,ht'⟩) := hΦ x t ht'
    have hzU : z ∈ U := by
      rw [he]
      apply hd'
      rw [mem_ball,Prod.dist_eq,max_lt_iff]
      have hdt₁ : -d < t := (neg_le_neg (min_le_left d a)).trans_lt ht.1
      have hdt₂ : t < d := ht.2.trans_le (min_le_left d a)
      exact ⟨(mem_ball.mp x.property).trans_le (min_le_left _ _),
        by change dist t 0 < d; rw [Real.dist_eq,sub_zero,abs_lt]; exact ⟨hdt₁,hdt₂⟩⟩
    have hh := hFlow (ρ x) ⟨t,ht'⟩
    rw [← he] at hh
    refine ⟨hzU,hh.1,hh.2.1,?_,fun hx => ?_⟩
    · intro h0
      by_cases hx : x.val.2 = 0
      · have hz : z.2 = 0 := hh.2.1.mpr hx
        have hZ : z = (z.1,0) := Prod.ext rfl hz
        obtain ⟨m,hm⟩ := h
        rw [hZ]
        exact (hm z.1 (hUS hzU)).1
      · exact (hh.2.2.2 hx).1.trans h0
    · obtain ⟨_,_,hG,hD⟩ := hh.2.2.2 hx
      exact ⟨hG,hD⟩

#print axioms exists_relativeNewton_markedFlow_restricted

end
end MumfordUpstream.CubicAmbientTopology
