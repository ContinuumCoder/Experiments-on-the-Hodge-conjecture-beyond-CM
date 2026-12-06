import MumfordUpstream.ManifoldOpenFlowRestriction
import MumfordUpstream.SmoothMarkedFlow
import MumfordUpstream.NormalCoordinateInvariance
import Mathlib.Analysis.Calculus.MeanValue

/-! Smooth horizontal trajectories in an open set give reversible
marked motions when the closed subsets are locally invariant. -/

namespace MumfordUpstream.RelativeBoundaryCoordinates

open Set Filter Function Mumford.Cubic
open scoped Manifold Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {E H M J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [T2Space M]
  [ChartedSpace H M] [IsManifold I 1 M] [BoundarylessManifold I M]

def boundaryMark (Y : J → Set M) (x : M) : Option Unit := by
  classical
  exact if ∀ i, x ∉ Y i then none else some ()

@[simp]
theorem boundaryMark_eq_none (Y : J → Set M) (x : M) :
    boundaryMark Y x = none ↔ ∀ i, x ∉ Y i := by
  classical
  by_cases h : ∀ i, x ∉ Y i <;> simp [boundaryMark,h]

theorem exists_markedHorizontalFlow_onOpen
    (Y : J → Set M) (hY : ∀ i, IsClosed (Y i)) (b : M → ℂ)
    (v : (x : M) → TangentSpace I x) (θ : ℂ) {U : Set M} (hU : IsOpen U)
    (hV : ∀ y ∈ U, ContMDiffAt I I.tangent 1 (fun z => (⟨z,v z⟩ : TangentBundle I M)) y)
    (hb : ∀ x ∈ U, MDifferentiableAt I 𝓘(ℝ,ℂ) b x ∧ mfderiv I 𝓘(ℝ,ℂ) b x (v x) = θ)
    (hM : ∀ (i : J) (γ : ℝ → M) (t : ℝ), γ t ∈ U → γ t ∈ Y i →
      IsMIntegralCurveAt γ v t → ∀ᶠ u in 𝓝 t, γ u ∈ Y i)
    (x₀ : U) :
    ∃ F : MarkedLocalMotion (b ∘ Subtype.val) (boundaryMark Y ∘ Subtype.val) Subtype.val v θ,
      x₀ ∈ F.source ∧ F.FollowsEverywhere := by
  classical
  obtain ⟨V,hV₀,hxV,T,hT,Φ,hPhi,hInit,hFlow,hStay⟩ :=
    exists_manifoldLocalFlow_in_open v (hV x₀.val x₀.property) hU x₀.property
  let S : Set U := Subtype.val ⁻¹' V
  let tI := Ioo (-T) T
  have h0 : (0 : ℝ) ∈ tI := ⟨by linarith,hT⟩
  let k (x : S) : V := ⟨x.val.val,x.property⟩
  have hk : Continuous k := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  let Ψ (x : S) (t : ℝ) : U := if ht : t ∈ tI then ⟨Φ (k x) t,hStay (k x) t ht⟩ else x.val
  have hEq (x : S) (t : ℝ) (ht : t ∈ tI) : (Ψ x t).val = Φ (k x) t := by
    simp [Ψ,ht]
  have hInt (x : S) : IsMIntegralCurveOn (Subtype.val ∘ Ψ x) v tI :=
    manifoldIntegralCurveOn_congr (hFlow (k x)) (fun t ht => (hEq x t ht).symm)
  have hTranslation (x : S) (t : ℝ) (ht : t ∈ tI) :
      b (Φ (k x) t) = b x.val.val + t • θ := by
    let γ := Φ (k x)
    have hB (u : ℝ) (hu : u ∈ tI) : HasDerivAt (b ∘ γ) θ u := by
      have hγ := (hFlow (k x) u hu).hasMFDerivAt (isOpen_Ioo.mem_nhds hu)
      obtain ⟨hd,he⟩ := hb (γ u) (hStay (k x) u hu)
      let D : ℝ →L[ℝ] ℂ := mfderiv I 𝓘(ℝ,ℂ) b (γ u) ∘L
        ((1 : ℝ →L[ℝ] ℝ).smulRight (v (γ u)))
      have h : HasFDerivAt (b ∘ γ) D u := hasMFDerivAt_iff_hasFDerivAt.mp (hd.hasMFDerivAt.comp u hγ)
      have h' : HasDerivAt (b ∘ γ) (D 1) u := h.hasDerivAt
      apply h'.congr_deriv
      change mfderiv I 𝓘(ℝ,ℂ) b (γ u) (((1 : ℝ →L[ℝ] ℝ).smulRight (v (γ u))) 1) = θ
      rw [ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.one_apply,one_smul,he]
    let p (u : ℝ) := b x.val.val + u • θ
    have hP (u : ℝ) : HasDerivAt p θ u := by
      simpa [p] using ((hasDerivAt_id u).smul_const θ).const_add (b x.val.val)
    have hEq₀ : (b ∘ γ) 0 = p 0 := by simp [γ,p,hInit,k]
    exact isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo (-T) T).isPreconnected
      (fun u hu => (hB u hu).differentiableAt.differentiableWithinAt)
      (fun u _ => (hP u).differentiableAt.differentiableWithinAt)
      (fun u hu => (hB u hu).deriv.trans (hP u).deriv.symm) h0 hEq₀ ht
  have hSame (x : S) (t : ℝ) (ht : t ∈ tI) (i : J) :
      Φ (k x) t ∈ Y i ↔ x.val.val ∈ Y i := by
    let γ := Φ (k x)
    have hγ : ContinuousOn γ tI := fun u hu => (hFlow (k x) u hu).1
    have hLoc (u : ℝ) (hu : u ∈ tI) (huY : γ u ∈ Y i) : ∀ᶠ r in 𝓝 u, γ r ∈ Y i :=
      hM i γ u (hStay (k x) u hu) huY ((isMIntegralCurveAt_iff).mpr
        ⟨tI,isOpen_Ioo.mem_nhds hu,hFlow (k x)⟩)
    have h := invariantClosedSet_mem_iff (hY i) hγ hLoc h0 ht
    change γ t ∈ Y i ↔ x.val.val ∈ Y i
    rw [← show γ 0 = x.val.val from hInit (k x)]
    exact h
  let F : MarkedLocalMotion (b ∘ Subtype.val) (boundaryMark Y ∘ Subtype.val) Subtype.val v θ :=
    { source := S
      isOpen_source := hV₀.preimage continuous_subtype_val
      time := T
      time_pos := hT
      motion := Ψ
      continuousOn_motion := by
        rw [continuousOn_iff_continuous_domRestrict]
        apply Continuous.subtype_mk
        have hA : ContinuousOn (fun z : S × ℝ => Φ (k z.1) z.2) (univ ×ˢ tI) :=
          hPhi.comp ((hk.comp continuous_fst).prodMk continuous_snd).continuousOn
            (fun z hz => ⟨mem_univ _,hz.2⟩)
        exact (continuousOn_iff_continuous_domRestrict.mp hA).congr
          (fun z => (hEq z.val.1 z.val.2 z.property.2).symm)
      initial := fun x => Subtype.ext ((hEq x 0 h0).trans (hInit (k x)))
      base_motion := fun x t ht => by
        change b (Ψ x t).val = _
        rw [hEq x t ht]
        exact hTranslation x t ht
      mark_motion := fun x t ht => by
        change boundaryMark Y (Ψ x t).val = boundaryMark Y x.val.val
        rw [hEq x t ht,boundaryMark,boundaryMark]
        exact if_congr (by
          apply forall_congr'
          intro i
          exact not_congr (hSame x t ht i)) rfl rfl
      integral_motion := fun x _ => hInt x }
  exact ⟨F,hxV,hInt⟩

#print axioms exists_markedHorizontalFlow_onOpen

end
end MumfordUpstream.RelativeBoundaryCoordinates
