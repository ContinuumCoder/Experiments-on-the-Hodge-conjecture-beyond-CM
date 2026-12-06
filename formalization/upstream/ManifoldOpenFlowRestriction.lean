import MumfordUpstream.ManifoldContinuousLocalFlow

/-! A jointly continuous local manifold flow can be restricted to
trajectories remaining inside an open set. -/

namespace MumfordUpstream.RelativeBoundaryCoordinates

open Set Filter Function Metric Mumford.Cubic
open scoped Manifold Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [BoundarylessManifold I M]

theorem exists_manifoldLocalFlow_in_open
    (v : (x : M) → TangentSpace I x) {x₀ : M}
    (hv : ContMDiffAt I I.tangent 1 (fun y => (⟨y,v y⟩ : TangentBundle I M)) x₀)
    {U : Set M} (hU : IsOpen U) (hx : x₀ ∈ U) :
    ∃ (V : Set M) (_ : IsOpen V) (_ : x₀ ∈ V) (T : ℝ) (_ : 0 < T)
      (Φ : V → ℝ → M),
      ContinuousOn (fun p : V × ℝ => Φ p.1 p.2) (univ ×ˢ Ioo (-T) T) ∧
      (∀ x : V, Φ x 0 = x.val) ∧
      (∀ x : V, IsMIntegralCurveOn (Φ x) v (Ioo (-T) T)) ∧
      ∀ (x : V) (t : ℝ), t ∈ Ioo (-T) T → Φ x t ∈ U := by
  obtain ⟨N,hN,hxN,a,ha,Ψ,hΨ,hInit,hFlow⟩ :=
    manifoldLocalFlow_continuous v hv BoundarylessManifold.isInteriorPoint
  let p : N := ⟨x₀,hxN⟩
  let q (z : N × ℝ) := Ψ z.1 z.2
  have hq₀ : q (p,0) = x₀ := hInit p
  have hq : ContinuousAt q (p,0) := hΨ.continuousAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _,by constructor <;> linarith⟩)
  have hqU : q ⁻¹' U ∈ 𝓝 (p,(0 : ℝ)) := hq.preimage_mem_nhds (hU.mem_nhds (hq₀.symm ▸ hx))
  obtain ⟨S,O,hSo,hpS,hOo,h0O,hSO⟩ := mem_nhds_prod_iff'.mp hqU
  have h0 : (0 : ℝ) ∈ O ∩ Ioo (-a) a := ⟨h0O,by constructor <;> linarith⟩
  obtain ⟨T,hT,hBall⟩ := Metric.mem_nhds_iff.mp ((hOo.inter isOpen_Ioo).mem_nhds h0)
  have hI (t : ℝ) (ht : t ∈ Ioo (-T) T) : t ∈ O ∩ Ioo (-a) a := by
    apply hBall
    rwa [mem_ball,Real.dist_eq,sub_zero,abs_lt]
  let V : Set M := Subtype.val '' S
  have hV : IsOpen V := hN.isOpenEmbedding_subtypeVal.isOpenMap S hSo
  have hxV : x₀ ∈ V := ⟨p,hpS,rfl⟩
  let k (x : V) : N := ⟨x.val,by obtain ⟨y,_,hy⟩ := x.property; exact hy ▸ y.property⟩
  have hk : Continuous k := continuous_subtype_val.subtype_mk _
  have hkS (x : V) : k x ∈ S := by
    obtain ⟨y,hy,hy'⟩ := x.property
    have h : y = k x := Subtype.ext hy'
    exact h ▸ hy
  let Φ (x : V) := Ψ (k x)
  have hIl : Ioo (-T) T ⊆ Ioo (-a) a := fun t ht => (hI t ht).2
  refine ⟨V,hV,hxV,T,hT,Φ,?_,fun x => hInit (k x),
    fun x => (hFlow (k x)).mono hIl,fun x t ht => ?_⟩
  · exact hΨ.comp ((hk.comp continuous_fst).prodMk continuous_snd).continuousOn
      (fun z hz => ⟨mem_univ _, hIl hz.2⟩)
  · exact hSO (show (k x,t) ∈ S ×ˢ O from ⟨hkS x,(hI t ht).1⟩)

#print axioms exists_manifoldLocalFlow_in_open

end
end MumfordUpstream.RelativeBoundaryCoordinates
