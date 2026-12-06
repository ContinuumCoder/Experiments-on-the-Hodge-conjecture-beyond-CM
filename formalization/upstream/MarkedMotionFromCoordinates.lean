import MumfordUpstream.CompactMarkedManifoldFlow
import MumfordUpstream.ChartVectorFieldPushforward

/-! Push a concrete coordinate motion into the marked subset, using
the actual chart and the intrinsic tangent field. -/

namespace Mumford.Cubic

open Function Set
open scoped Manifold

noncomputable section

variable {E F H M J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I 1 M]
  [BoundarylessManifold I M]

set_option maxHeartbeats 2500000 in
def markedLocalMotion_of_coordinateFlow
    (c : OpenPartialHomeomorph E M) (Y : Set M) (b : M → ℂ) (mark : Y → Option J)
    (v : (x : M) → TangentSpace I x) (θ : ℂ)
    (W : Set Y) (hW : IsOpen W) (V : Set E)
    (hW₁ : ∀ x : W, x.val.val ∈ c.target) (hW₂ : ∀ x : W, c.symm x.val.val ∈ V)
    (T : ℝ) (hT : 0 < T)
    (Φ : V → ℝ → E)
    (hΦ : ContinuousOn (fun p : V × ℝ => Φ p.1 p.2) (univ ×ˢ Ioo (-T) T))
    (hInit : ∀ z : V, Φ z 0 = z.val)
    (hY : ∀ (x : W) (t : ℝ), t ∈ Ioo (-T) T → c (Φ ⟨c.symm x.val.val,hW₂ x⟩ t) ∈ Y)
    (hChart : ∀ (x : W) (t : ℝ), t ∈ Ioo (-T) T → Φ ⟨c.symm x.val.val,hW₂ x⟩ t ∈ c.source)
    (hBase : ∀ (x : W) (t : ℝ) (_ : t ∈ Ioo (-T) T),
      b (c (Φ ⟨c.symm x.val.val,hW₂ x⟩ t)) = b x.val.val + t • θ)
    (hMark : ∀ (x : W) (t : ℝ) (ht : t ∈ Ioo (-T) T),
      mark ⟨c (Φ ⟨c.symm x.val.val,hW₂ x⟩ t),hY x t ht⟩ = mark x.val)
    (cV : E → E)
    (hC : ContMDiffOn 𝓘(ℝ,E) I 1 c c.source)
    (hDeriv : ∀ (x : W) (_ : mark x.val = none) (t : ℝ) (_ : t ∈ Ioo (-T) T),
      let z := ⟨c.symm x.val.val,hW₂ x⟩
      HasDerivAt (Φ z) (cV (Φ z t)) t ∧
        v (c (Φ z t)) = chartVectorFieldPushforward c cV (c (Φ z t))) :
    MarkedLocalMotion (b ∘ Subtype.val) mark Subtype.val v θ := by
  classical
  let D := Ioo (-T) T
  let ρ (x : W) : V := ⟨c.symm x.val.val,hW₂ x⟩
  have hρ : Continuous ρ := (c.continuousOn_symm.comp_continuous
    (continuous_subtype_val.comp continuous_subtype_val) hW₁).subtype_mk _
  let F (x : W) (t : ℝ) : Y :=
    if ht : t ∈ D then ⟨c (Φ (ρ x) t),hY x t ht⟩ else x.val
  have hF (x : W) (t : ℝ) (ht : t ∈ D) :
      F x t = ⟨c (Φ (ρ x) t),hY x t ht⟩ := dite_eq_left ht
  refine ⟨W,hW,T,hT,F,?_,?_,?_,?_,?_⟩
  · let Z : Set (W × ℝ) := univ ×ˢ D
    let q (p : W × ℝ) := Φ (ρ p.1) p.2
    have hq : ContinuousOn q Z := hΦ.comp
      ((hρ.comp continuous_fst).prodMk continuous_snd).continuousOn (fun _ hp => hp)
    have hp : ContinuousOn (fun p : W × ℝ => c (q p)) Z :=
      c.continuousOn.comp hq (fun p h => hChart p.1 p.2 h.2)
    rw [continuousOn_iff_continuous_domRestrict]
    have hpc := (continuousOn_iff_continuous_domRestrict.mp hp).subtype_mk
      (fun p : Z => hY p.val.1 p.val.2 p.property.2)
    apply hpc.congr
    intro p
    exact (hF p.val.1 p.val.2 p.property.2).symm
  · intro x
    rw [hF x 0 (by dsimp [D]; exact ⟨by linarith,hT⟩)]
    apply Subtype.ext
    change c (Φ (ρ x) 0) = x.val.val
    rw [hInit]
    exact c.right_inv (hW₁ x)
  · intro x t ht
    rw [hF x t ht]
    exact hBase x t ht
  · intro x t ht
    rw [hF x t ht]
    exact hMark x t ht
  · intro x hx
    have hc : IsMIntegralCurveOn (c ∘ Φ (ρ x)) v D := by
      intro t ht
      obtain ⟨hd,hv⟩ := hDeriv x hx t ht
      have he := chartVectorFieldPushforward_hasMFDerivAt c cV hC (Φ (ρ x)) t (hChart x t ht) hd
      change v (c (Φ (ρ x) t)) = _ at hv
      rw [← hv] at he
      exact he.hasMFDerivWithinAt
    apply manifoldIntegralCurveOn_congr hc
    intro t ht
    exact (congrArg Subtype.val (hF x t ht)).symm

#print axioms markedLocalMotion_of_coordinateFlow

end
end Mumford.Cubic
