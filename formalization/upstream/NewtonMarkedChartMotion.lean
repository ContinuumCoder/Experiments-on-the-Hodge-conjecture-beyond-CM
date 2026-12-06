import MumfordUpstream.MarkedMotionFromCoordinates
import MumfordUpstream.NewtonMarkedFlowRestriction

/-! The marked Newton motion, conjugated into the original
hypersurface, follows the prescribed tangent field off the section. -/

namespace MumfordUpstream.CubicAmbientTopology

open Function Set Filter MvPolynomial
open Mumford.Cubic
open scoped Manifold Topology

noncomputable section

variable {ι J F H M : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [TopologicalSpace M] [ChartedSpace H M]
private abbrev E (ι : Type*) := ℂ × (ι → ℂ)

set_option maxHeartbeats 3800000 in
theorem exists_newtonMarkedChartMotion
    (P : MvPolynomial ι (Polynomial ℂ)) (c : OpenPartialHomeomorph (E ι) M)
    (Y : Set M) (b : M → ℂ) (mark : Y → Option J) (j : J)
    (v : (x : M) → TangentSpace I x) (θ : ℂ) {S : Set ℂ}
    (hS : IsOpen S) (hP : ConvenientFixedNewtonFamily S P) {s : ℂ} (hs : s ∈ S)
    {U : Set (E ι)} (hU : IsOpen U) (hU₀ : (s,0) ∈ U)
    (hUC : U ⊆ c.source) (hUS : U ⊆ Prod.fst ⁻¹' S)
    (hC : ContMDiffOn 𝓘(ℝ,E ι) I 1 c c.source) (hBase : ∀ z ∈ c.source, b (c z) = z.1)
    (hY : ∀ z ∈ c.source, c z ∈ Y ↔ parameterPolynomialEquation P z = 0)
    (hMark : ∀ (z : E ι) (_ : z ∈ U) (hy : c z ∈ Y),
      mark ⟨c z,hy⟩ = if z.2 = 0 then some j else none)
    (hV : ∀ (z : E ι), z ∈ U → c z ∈ Y → z.2 ≠ 0 →
      v (c z) = chartVectorFieldPushforward c
        (fun y => (θ,relativeNewtonHorizontalFibreVector P θ y)) (c z)) :
    ∃ (x : Y) (Q : MarkedLocalMotion (b ∘ Subtype.val) mark Subtype.val v θ),
      x.val = c (s,0) ∧ x ∈ Q.source := by
  obtain ⟨V,hVOpen,hV₀,T,hT,Φ,hΦ,hInit,hΦP⟩ :=
    exists_relativeNewton_markedFlow_restricted P hS hP hs θ hU hU₀ hUS
  have hZ : c (s,0) ∈ Y := by
    obtain ⟨_,h⟩ := hP
    exact (hY _ (hUC hU₀)).mpr (h s hs).1
  let x : Y := ⟨c (s,0),hZ⟩
  let W : Set Y := {x | x.val ∈ c.target ∧ c.symm x.val ∈ V ∩ U}
  have hW : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    have hn := (c.open_target.preimage continuous_subtype_val).mem_nhds hy.1
    have hcs : ContinuousAt (fun x : Y => c.symm x.val) y :=
      ((c.continuousOn_symm _ hy.1).continuousAt (c.open_target.mem_nhds hy.1)).comp continuous_subtype_val.continuousAt
    exact inter_mem hn (hcs.preimage_mem_nhds ((hVOpen.inter hU).mem_nhds hy.2))
  have hxW : x ∈ W := by
    change c (s,0) ∈ c.target ∧ _
    refine ⟨c.map_source (hUC hU₀),?_⟩
    change c.symm (c (s,0)) ∈ V ∩ U
    rw [c.left_inv (hUC hU₀)]
    exact ⟨hV₀,hU₀⟩
  have hW₁ (y : W) : y.val.val ∈ c.target := y.property.1
  have hW₂ (y : W) : c.symm y.val.val ∈ V := y.property.2.1
  let ρ (y : W) : V := ⟨c.symm y.val.val,hW₂ y⟩
  have hρ (y : W) : parameterPolynomialEquation P (ρ y).val = 0 :=
    (hY _ (c.map_target (hW₁ y))).mp (by rw [c.right_inv (hW₁ y)]; exact y.val.property)
  have hΦY (y : W) (t : ℝ) (ht : t ∈ Ioo (-T) T) : c (Φ (ρ y) t) ∈ Y :=
    (hY _ (hUC (hΦP _ _ ht).1)).mpr ((hΦP _ _ ht).2.2.2.1 (hρ y))
  let cV (z : E ι) := (θ,relativeNewtonHorizontalFibreVector P θ z)
  have hm (y : W) : mark y.val = if (ρ y).val.2 = 0 then some j else none := by
    have he : (⟨c (ρ y).val, by rw [c.right_inv (hW₁ y)]; exact y.val.property⟩ : Y) = y.val :=
      Subtype.ext (c.right_inv (hW₁ y))
    exact he ▸ hMark _ y.property.2.2 _
  refine ⟨x,markedLocalMotion_of_coordinateFlow c Y b mark v θ W hW V hW₁ hW₂ T hT Φ hΦ hInit
    hΦY (fun y t ht => hUC (hΦP (ρ y) t ht).1) ?_ ?_ cV hC ?_,rfl,hxW⟩
  · intro y t ht
    rw [hBase _ (hUC (hΦP (ρ y) t ht).1),(hΦP (ρ y) t ht).2.1,← hBase _ (c.map_target (hW₁ y)),
      c.right_inv (hW₁ y)]
  · intro y t ht
    rw [hMark _ (hΦP (ρ y) t ht).1,hm y]
    exact if_congr ((hΦP (ρ y) t ht).2.2.1) rfl rfl
  · intro y hy t ht
    have hy' : (ρ y).val.2 ≠ 0 := by
      intro h0
      rw [hm y,if_pos h0] at hy
      cases hy
    have hh := hΦP (ρ y) t ht
    refine ⟨(hh.2.2.2.2 hy').2,hV _ hh.1 (hΦY y t ht) ?_⟩
    exact fun hz => hy' (hh.2.2.1.mp hz)

#print axioms exists_newtonMarkedChartMotion

end
end MumfordUpstream.CubicAmbientTopology
