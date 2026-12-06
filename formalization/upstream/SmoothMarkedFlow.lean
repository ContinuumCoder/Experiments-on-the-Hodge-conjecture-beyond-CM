import MumfordUpstream.CompactMarkedManifoldFlow

/-! A smooth vector field gives uniqueness and reversibility of
marked motions also when the marked strata have positive dimension. -/

namespace Mumford.Cubic

open Function Set
open scoped Manifold

noncomputable section

variable {E H M X J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I 1 M]
  [BoundarylessManifold I M] [TopologicalSpace X]
  {b : X → ℂ} {mark : X → Option J} {g : X → M}
  {v : (x : M) → TangentSpace I x} {θ : ℂ}

def MarkedLocalMotion.FollowsEverywhere (A : MarkedLocalMotion b mark g v θ) : Prop :=
  ∀ x : A.source, IsMIntegralCurveOn (g ∘ A.motion x) v (Ioo (-A.time) A.time)

theorem MarkedLocalMotion.agree_of_smooth
    (hg : Injective g) (hv : ∀ x, CMDiffAt 1 (fun y ↦ (⟨y,v y⟩ : TangentBundle I M)) (g x))
    (A B : MarkedLocalMotion b mark g v θ) (hA : A.FollowsEverywhere) (hB : B.FollowsEverywhere)
    (x : A.source) (y : B.source) (hxy : x.val = y.val) :
    EqOn (A.motion x) (B.motion y) (Ioo (-min A.time B.time) (min A.time B.time)) := by
  let T := min A.time B.time
  have hT : 0 < T := lt_min A.time_pos B.time_pos
  have h0 : (0 : ℝ) ∈ Ioo (-T) T := ⟨by linarith,hT⟩
  have hA' : Ioo (-T) T ⊆ Ioo (-A.time) A.time :=
    Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have hB' : Ioo (-T) T ⊆ Ioo (-B.time) B.time :=
    Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
  have h₀ : (g ∘ A.motion x) 0 = (g ∘ B.motion y) 0 := by
    dsimp only [comp_apply]
    rw [A.initial,B.initial,hxy]
  have he := manifoldIntegralCurveOn_eqOn_of_contMDiffAlong h0
    ((hA x).mono hA') ((hB y).mono hB') (fun t _ => hv (A.motion x t)) h₀
  exact fun _ ht => hg (he ht)

theorem MarkedLocalMotion.retrace_of_smooth
    (hg : Injective g) (hv : ∀ x, CMDiffAt 1 (fun y ↦ (⟨y,v y⟩ : TangentBundle I M)) (g x))
    (A : MarkedLocalMotion b mark g v θ) (hA : A.FollowsEverywhere)
    (x y : A.source) {t : ℝ} (ht : t ∈ Ioo (-A.time) A.time) (h : y.val = A.motion x t) :
    A.motion y (-t) = x.val := by
  have h₀ : (g ∘ A.motion y) 0 = (g ∘ A.motion x) t := congrArg g ((A.initial y).trans h)
  have hr := manifoldIntegralCurveOn_retrace A.time_pos ht (hA x) (hA y)
    (fun u _ => hv (A.motion x u)) h₀
  exact (hg hr).trans (A.initial x)

theorem exists_gluedSmoothMarkedLocalMotion
    (hg : Injective g) (hv : ∀ x, CMDiffAt 1 (fun y ↦ (⟨y,v y⟩ : TangentBundle I M)) (g x))
    (K : Set X) (hK : IsCompact K)
    (F : X → MarkedLocalMotion b mark g v θ) (hF : ∀ x ∈ K, x ∈ (F x).source)
    (hInt : ∀ x, (F x).FollowsEverywhere) :
    ∃ P : MarkedLocalMotion b mark g v θ, K ⊆ P.source ∧ P.FollowsEverywhere := by
  obtain ⟨W,hW,hWK,a,ha,Φ,hΦ,hRep⟩ :=
    compact_glue_local_motions K hK (fun x => (F x).source) (fun x => (F x).isOpen_source) hF
      (fun x => (F x).time) (fun x => (F x).time_pos) (fun x => (F x).motion)
      (fun x => (F x).continuousOn_motion)
      (fun i j x y h => MarkedLocalMotion.agree_of_smooth hg hv (F i) (F j) (hInt i) (hInt j) x y h)
  have hCurve (x : W) : IsMIntegralCurveOn (g ∘ Φ x) v (Ioo (-a) a) := by
    obtain ⟨i,hi,hai,h⟩ := hRep x
    apply manifoldIntegralCurveOn_congr
      ((hInt i ⟨x.val,hi⟩).mono (Ioo_subset_Ioo (neg_le_neg hai) hai))
    exact fun t ht => congrArg g (h ht).symm
  let P : MarkedLocalMotion b mark g v θ :=
    { source := W
      isOpen_source := hW
      time := a
      time_pos := ha
      motion := Φ
      continuousOn_motion := hΦ
      initial := fun x => by
        obtain ⟨i,hi,_,h⟩ := hRep x
        exact (h (show (0 : ℝ) ∈ Ioo (-a) a from ⟨by linarith,ha⟩)).trans ((F i).initial ⟨x.val,hi⟩)
      base_motion := fun x t ht => by
        obtain ⟨i,hi,hai,h⟩ := hRep x
        rw [h ht]
        exact (F i).base_motion ⟨x.val,hi⟩ _ (Ioo_subset_Ioo (neg_le_neg hai) hai ht)
      mark_motion := fun x t ht => by
        obtain ⟨i,hi,hai,h⟩ := hRep x
        rw [h ht]
        exact (F i).mark_motion ⟨x.val,hi⟩ _ (Ioo_subset_Ioo (neg_le_neg hai) hai ht)
      integral_motion := fun x _ => hCurve x }
  exact ⟨P,hWK,hCurve⟩

#print axioms MarkedLocalMotion.agree_of_smooth
#print axioms MarkedLocalMotion.retrace_of_smooth
#print axioms exists_gluedSmoothMarkedLocalMotion

end
end Mumford.Cubic
