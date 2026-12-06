import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique

/-! Uniqueness and reversal require differentiability of the vector
field only along the trajectories under consideration. -/

namespace Mumford.Cubic

open Set Function Filter
open scoped Manifold Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I 1 M]
  [BoundarylessManifold I M]

omit [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M] in
theorem manifoldIntegralCurveOn_congr {v : (x : M) → TangentSpace I x}
    {γ η : ℝ → M} {J : Set ℝ} (hγ : IsMIntegralCurveOn γ v J) (h : EqOn γ η J) :
    IsMIntegralCurveOn η v J := by
  intro t ht
  have he := h ht
  have hd := (hγ t ht).congr_mono (fun u hu => (h hu).symm) he.symm (Subset.rfl : J ⊆ J)
  apply hd.congr_mfderiv
  generalize γ t = x, η t = y at he ⊢
  subst y
  ext w
  rfl

/-- Local regularity along one of two equal initial-value trajectories
suffices for their equality on the entire interval. -/
theorem manifoldIntegralCurveOn_eqOn_of_contMDiffAlong
    {v : (x : M) → TangentSpace I x} {γ η : ℝ → M} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    (hγ : IsMIntegralCurveOn γ v (Ioo a b)) (hη : IsMIntegralCurveOn η v (Ioo a b))
    (hv : ∀ t ∈ Ioo a b, CMDiffAt 1 (fun x ↦ (⟨x,v x⟩ : TangentBundle I M)) (γ t))
    (h₀ : γ t₀ = η t₀) :
    EqOn γ η (Ioo a b) := by
  let J := Ioo a b
  let S := {t | γ t = η t} ∩ J
  suffices h : J ⊆ S from fun t ht => (h ht).1
  apply isPreconnected_Ioo.subset_of_closure_inter_subset (s := J) (u := S) _
    ⟨t₀,⟨ht₀,h₀,ht₀⟩⟩
  · intro t ht
    refine ⟨?_,ht.2⟩
    by_contra hn
    have hJ := Ioo_mem_nhds ht.2.1 ht.2.2
    have hγt := (hγ.continuousWithinAt ht.2).continuousAt hJ
    have hηt := (hη.continuousWithinAt ht.2).continuousAt hJ
    have hNt : {u | γ u ≠ η u} ∈ 𝓝 t :=
      (hγt.prodMk hηt).preimage_mem_nhds
        ((isClosed_eq continuous_fst continuous_snd).isOpen_compl.mem_nhds hn)
    obtain ⟨u,hu,hu'⟩ := mem_closure_iff_nhds.mp ht.1 _ hNt
    exact hu hu'.1
  · rw [isOpen_iff_mem_nhds]
    intro t ht
    have hmem := Ioo_mem_nhds ht.2.1 ht.2.2
    have heq : γ =ᶠ[𝓝 t] η := isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless
      (hv t ht.2) (hγ.isMIntegralCurveAt hmem) (hη.isMIntegralCurveAt hmem) ht.1
    exact (heq.and hmem).mono fun _ hu => hu

/-- Turning back along an autonomous vector field retraces the initial
trajectory whenever the two time intervals overlap. -/
theorem manifoldIntegralCurveOn_retrace
    {v : (x : M) → TangentSpace I x} {γ η : ℝ → M} {a t : ℝ}
    (ha : 0 < a) (ht : t ∈ Ioo (-a) a)
    (hγ : IsMIntegralCurveOn γ v (Ioo (-a) a)) (hη : IsMIntegralCurveOn η v (Ioo (-a) a))
    (hv : ∀ u ∈ Ioo (-a) a, CMDiffAt 1 (fun x ↦ (⟨x,v x⟩ : TangentBundle I M)) (γ u))
    (h₀ : η 0 = γ t) : η (-t) = γ 0 := by
  let L := max (-a) (-a - t)
  let R := min a (a - t)
  have h₁ : Ioo L R ⊆ Ioo (-a) a := Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)
  have h₂ (u : ℝ) (hu : u ∈ Ioo L R) : u + t ∈ Ioo (-a) a := by
    have hL := (le_max_right (-a) (-a-t)).trans_lt hu.1
    have hR := hu.2.trans_le (min_le_right a (a-t))
    constructor <;> linarith
  have h0 : (0 : ℝ) ∈ Ioo L R := by
    change max (-a) (-a-t) < 0 ∧ 0 < min a (a-t)
    rw [max_lt_iff,lt_min_iff]
    exact ⟨⟨by linarith,by linarith [ht.1]⟩,ha,by linarith [ht.2]⟩
  have hn : -t ∈ Ioo L R := by
    change max (-a) (-a-t) < -t ∧ -t < min a (a-t)
    rw [max_lt_iff,lt_min_iff]
    exact ⟨⟨by linarith [ht.2],by linarith⟩,by linarith [ht.1],by linarith⟩
  have h := manifoldIntegralCurveOn_eqOn_of_contMDiffAlong h0
    ((hγ.comp_add t).mono (fun u hu => h₂ u hu)) (hη.mono h₁)
    (fun u hu => hv (u+t) (h₂ u hu)) (by simpa only [comp_apply,zero_add] using h₀.symm) hn
  simpa only [comp_apply,neg_add_cancel] using h.symm

#print axioms manifoldIntegralCurveOn_eqOn_of_contMDiffAlong
#print axioms manifoldIntegralCurveOn_retrace

end Mumford.Cubic
