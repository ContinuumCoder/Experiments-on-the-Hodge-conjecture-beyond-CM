import MumfordUpstream.CompactFlowGluing
import MumfordUpstream.ManifoldIntegralCurveUniqueness

/-! Compatible local motions of the regular locus and marked sections
give a reversible motion on a common neighborhood of a compact fibre. -/

namespace Mumford.Cubic

open Function Set Filter
open scoped Manifold Topology

noncomputable section

variable {E H M X J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I 1 M]
  [BoundarylessManifold I M] [TopologicalSpace X]

/-- A local motion follows the given vector field on the regular stratum
and preserves the base velocity and the label of every stratum. -/
structure MarkedLocalMotion (b : X → ℂ) (mark : X → Option J)
    (g : X → M) (v : (x : M) → TangentSpace I x) (θ : ℂ) where
  source : Set X
  isOpen_source : IsOpen source
  time : ℝ
  time_pos : 0 < time
  motion : source → ℝ → X
  continuousOn_motion : ContinuousOn (fun p : source × ℝ => motion p.1 p.2)
    (univ ×ˢ Ioo (-time) time)
  initial (x : source) : motion x 0 = x.val
  base_motion (x : source) (t : ℝ) (ht : t ∈ Ioo (-time) time) :
    b (motion x t) = b x.val + t • θ
  mark_motion (x : source) (t : ℝ) (ht : t ∈ Ioo (-time) time) :
    mark (motion x t) = mark x.val
  integral_motion (x : source) (hx : mark x.val = none) :
    IsMIntegralCurveOn (g ∘ motion x) v (Ioo (-time) time)

variable (b : X → ℂ) (mark : X → Option J) (g : X → M)
  (v : (x : M) → TangentSpace I x) (θ : ℂ)
  (hg : Injective g)
  (hm : ∀ x y : X, mark x = mark y → mark x ≠ none → b x = b y → x = y)
  (hv : ∀ x, mark x = none → CMDiffAt 1 (fun y ↦ (⟨y,v y⟩ : TangentBundle I M)) (g x))

include hg hm hv in
theorem MarkedLocalMotion.agree
    (F G : MarkedLocalMotion b mark g v θ) (x : F.source) (y : G.source) (hxy : x.val = y.val) :
    EqOn (F.motion x) (G.motion y) (Ioo (-min F.time G.time) (min F.time G.time)) := by
  let T := min F.time G.time
  have hT : 0 < T := lt_min F.time_pos G.time_pos
  have h0 : (0 : ℝ) ∈ Ioo (-T) T := ⟨by linarith,hT⟩
  have hF : Ioo (-T) T ⊆ Ioo (-F.time) F.time :=
    Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have hG : Ioo (-T) T ⊆ Ioo (-G.time) G.time :=
    Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
  by_cases hx : mark x.val = none
  · have hy : mark y.val = none := hxy ▸ hx
    have h₀ : (g ∘ F.motion x) 0 = (g ∘ G.motion y) 0 := by
      dsimp only [comp_apply]
      rw [F.initial,G.initial,hxy]
    have h := manifoldIntegralCurveOn_eqOn_of_contMDiffAlong h0
      ((F.integral_motion x hx).mono hF) ((G.integral_motion y hy).mono hG)
      (fun t ht => hv (F.motion x t) ((F.mark_motion x t (hF ht)).trans hx)) h₀
    exact fun t ht => hg (h ht)
  · intro t ht
    have hFM := F.mark_motion x t (hF ht)
    have hGM := G.mark_motion y t (hG ht)
    apply hm _ _ (hFM.trans ((congrArg mark hxy).trans hGM.symm)) (fun he => hx (hFM.symm.trans he))
    rw [F.base_motion x t (hF ht),G.base_motion y t (hG ht),hxy]

include hg hm hv in
theorem MarkedLocalMotion.retrace (F : MarkedLocalMotion b mark g v θ)
    (x y : F.source) {t : ℝ} (ht : t ∈ Ioo (-F.time) F.time)
    (h : y.val = F.motion x t) : F.motion y (-t) = x.val := by
  have hneg : -t ∈ Ioo (-F.time) F.time := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  by_cases hx : mark x.val = none
  · have hy : mark y.val = none :=
      (congrArg mark h).trans ((F.mark_motion x t ht).trans hx)
    have h₀ : (g ∘ F.motion y) 0 = (g ∘ F.motion x) t := congrArg g ((F.initial y).trans h)
    have hrev := manifoldIntegralCurveOn_retrace F.time_pos ht (F.integral_motion x hx)
      (F.integral_motion y hy)
      (fun u hu => hv (F.motion x u) ((F.mark_motion x u hu).trans hx)) h₀
    exact (hg hrev).trans (F.initial x)
  · have hmy : mark y.val = mark x.val := (congrArg mark h).trans (F.mark_motion x t ht)
    have hn : mark (F.motion y (-t)) = mark x.val := (F.mark_motion y (-t) hneg).trans hmy
    apply hm _ _ hn (fun he => hx (hn.symm.trans he))
    rw [F.base_motion y (-t) hneg,h,F.base_motion x t ht,neg_smul,add_neg_cancel_right]

include hg hm hv in
/-- The local motions can be joined on an open neighborhood of a compact
set with a common positive time interval. -/
theorem exists_gluedMarkedLocalMotion (K : Set X) (hK : IsCompact K)
    (F : X → MarkedLocalMotion b mark g v θ) (hF : ∀ x ∈ K, x ∈ (F x).source) :
    ∃ P : MarkedLocalMotion b mark g v θ, K ⊆ P.source := by
  obtain ⟨W,hW,hWK,a,ha,Φ,hΦ,hRep⟩ :=
    compact_glue_local_motions K hK (fun x => (F x).source) (fun x => (F x).isOpen_source) hF
      (fun x => (F x).time) (fun x => (F x).time_pos) (fun x => (F x).motion)
      (fun x => (F x).continuousOn_motion)
      (fun i j x y h => MarkedLocalMotion.agree b mark g v θ hg hm hv (F i) (F j) x y h)
  let P : MarkedLocalMotion b mark g v θ :=
    { source := W
      isOpen_source := hW
      time := a
      time_pos := ha
      motion := Φ
      continuousOn_motion := hΦ
      initial := ?_
      base_motion := ?_
      mark_motion := ?_
      integral_motion := ?_ }
  · exact ⟨P,hWK⟩
  · intro x
    obtain ⟨i,hi,_,h⟩ := hRep x
    exact (h (show (0 : ℝ) ∈ Ioo (-a) a from ⟨by linarith,ha⟩)).trans ((F i).initial ⟨x.val,hi⟩)
  · intro x t ht
    obtain ⟨i,hi,hai,h⟩ := hRep x
    rw [h ht]
    exact (F i).base_motion ⟨x.val,hi⟩ _ (Ioo_subset_Ioo (neg_le_neg hai) hai ht)
  · intro x t ht
    obtain ⟨i,hi,hai,h⟩ := hRep x
    rw [h ht]
    exact (F i).mark_motion ⟨x.val,hi⟩ _ (Ioo_subset_Ioo (neg_le_neg hai) hai ht)
  · intro x hx
    obtain ⟨i,hi,hai,h⟩ := hRep x
    apply manifoldIntegralCurveOn_congr
      (((F i).integral_motion ⟨x.val,hi⟩ hx).mono (Ioo_subset_Ioo (neg_le_neg hai) hai))
    exact fun t ht => congrArg g (h ht).symm

#print axioms MarkedLocalMotion.agree
#print axioms MarkedLocalMotion.retrace
#print axioms exists_gluedMarkedLocalMotion

end
end Mumford.Cubic
