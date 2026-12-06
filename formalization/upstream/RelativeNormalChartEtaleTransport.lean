import MumfordUpstream.NormalCrossingUnlabelledProduct
import Mathlib.Geometry.Manifold.Diffeomorph

/-! Relative normal coordinates descend through a common analytic local isomorphism. -/

namespace MumfordUpstream.RelativeBoundaryCoordinates

open Filter Set
open scoped Manifold Topology ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

variable {E F G M N T : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace T]
  [ChartedSpace E M] [ChartedSpace F N] [ChartedSpace G T]

/-- Relative boundary coordinates on one side of a pointed étale span
give such coordinates on the other side. -/
theorem relativeNormalChart_of_localDiffeomorphismSpan
    (a : T → M) (b : T → N) (z : T)
    (ha : IsLocalDiffeomorphAt 𝓘(ℝ,G) 𝓘(ℝ,E) ∞ a z)
    (hb : IsLocalDiffeomorphAt 𝓘(ℝ,G) 𝓘(ℝ,F) ∞ b z)
    (p : M → ℂ) (q : N → ℂ) (Y : Set M) (Z : Set N)
    (hBase : ∀ᶠ t in 𝓝 z, p (a t) = q (b t))
    (hMark : ∀ᶠ t in 𝓝 z, a t ∈ Y ↔ b t ∈ Z)
    (n : ℕ) (K : Type) [NormedAddCommGroup K] [NormedSpace ℝ K]
    (c : OpenPartialHomeomorph N (ℂ × ((Fin n → ℂ) × K)))
    (hc : b z ∈ c.source)
    (hC : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,ℂ × ((Fin n → ℂ) × K)) ∞ c (b z))
    (hCi : ContMDiffAt 𝓘(ℝ,ℂ × ((Fin n → ℂ) × K)) 𝓘(ℝ,F) ∞ c.symm (c (b z)))
    (hq : ∀ᶠ y in 𝓝 (b z), q y = (c y).1)
    (hZ : ∀ᶠ y in 𝓝 (b z), y ∈ Z ↔ ∃ i, (c y).2.1 i = 0) :
    ∃ d : OpenPartialHomeomorph M (ℂ × ((Fin n → ℂ) × K)),
      a z ∈ d.source ∧
      ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℂ × ((Fin n → ℂ) × K)) ∞ d (a z) ∧
      ContMDiffAt 𝓘(ℝ,ℂ × ((Fin n → ℂ) × K)) 𝓘(ℝ,E) ∞ d.symm (d (a z)) ∧
      (∀ᶠ x in 𝓝 (a z), p x = (d x).1) ∧
      (∀ᶠ x in 𝓝 (a z), x ∈ Y ↔ ∃ i, (d x).2.1 i = 0) := by
  obtain ⟨u,hu,hua⟩ := ha
  obtain ⟨v,hv,hvb⟩ := hb
  let U := u.toOpenPartialHomeomorph
  let V := v.toOpenPartialHomeomorph
  have hU : U z = a z := (hua hu).symm
  have hV : V z = b z := (hvb hv).symm
  have hxU : a z ∈ U.target := hU ▸ U.map_source hu
  have hx' : U.symm (a z) = z := hU ▸ U.left_inv hu
  let d := (U.symm.trans V).trans c
  have hd : a z ∈ d.source := by
    change (a z ∈ U.target ∧ U.symm (a z) ∈ V.source) ∧ V (U.symm (a z)) ∈ c.source
    rw [hx',hV]
    exact ⟨⟨hxU,hv⟩,hc⟩
  have hd' : d (a z) = c (b z) := by change c (V (U.symm (a z))) = _; rw [hx',hV]
  refine ⟨d,hd,?_,?_,?_,?_⟩
  · have hUs := u.contMDiffOn_invFun.contMDiffAt (u.open_target.mem_nhds hxU)
    have hVf := v.contMDiffOn_toFun.contMDiffAt (v.open_source.mem_nhds hv)
    have hV' : ContMDiffAt 𝓘(ℝ,G) 𝓘(ℝ,F) ∞ V (U.symm (a z)) := by rw [hx']; exact hVf
    have hC' : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,ℂ × ((Fin n → ℂ) × K)) ∞ c (V (U.symm (a z))) := by
      rw [hx',hV]; exact hC
    change ContMDiffAt _ _ _ (c ∘ V ∘ U.symm) (a z)
    exact hC'.comp (a z) (hV'.comp (a z) hUs)
  · have hZV : b z ∈ V.target := hV ▸ V.map_source hv
    have hVc : V.symm (b z) = z := hV ▸ V.left_inv hv
    have hCi' : c.symm (d (a z)) = b z := by rw [hd',c.left_inv hc]
    have hUt := u.contMDiffOn_toFun.contMDiffAt (u.open_source.mem_nhds hu)
    have hVs := v.contMDiffOn_invFun.contMDiffAt (v.open_target.mem_nhds hZV)
    have hU' : ContMDiffAt 𝓘(ℝ,G) 𝓘(ℝ,E) ∞ U (V.symm (c.symm (d (a z)))) := by
      rw [hCi',hVc]; exact hUt
    have hV' : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,G) ∞ V.symm (c.symm (d (a z))) := by rw [hCi']; exact hVs
    change ContMDiffAt _ _ _ ((U ∘ V.symm) ∘ c.symm) (d (a z))
    exact (hU'.comp (c.symm (d (a z))) hV').comp _ (hd'.symm ▸ hCi)
  · have hUt : Tendsto U.symm (𝓝 (a z)) (𝓝 z) := by simpa only [hx'] using (U.continuousAt_symm hxU).tendsto
    have hVt : Tendsto V (𝓝 z) (𝓝 (b z)) := by simpa only [hV] using (V.continuousAt hv).tendsto
    filter_upwards [U.open_target.mem_nhds hxU,hUt.eventually (U.open_source.mem_nhds hu),
      hUt.eventually (V.open_source.mem_nhds hv),hUt.eventually hBase,(hVt.comp hUt).eventually hq]
      with x hx hx₀ hx₁ hB hQ
    have ha₀ : a (U.symm x) = x := (hua hx₀).trans (U.right_inv hx)
    have hb₀ : b (U.symm x) = V (U.symm x) := hvb hx₁
    exact ((congrArg p ha₀.symm).trans (hB.trans (congrArg q hb₀))).trans hQ
  · have hUt : Tendsto U.symm (𝓝 (a z)) (𝓝 z) := by simpa only [hx'] using (U.continuousAt_symm hxU).tendsto
    have hVt : Tendsto V (𝓝 z) (𝓝 (b z)) := by simpa only [hV] using (V.continuousAt hv).tendsto
    filter_upwards [U.open_target.mem_nhds hxU,hUt.eventually (U.open_source.mem_nhds hu),
      hUt.eventually (V.open_source.mem_nhds hv),hUt.eventually hMark,(hVt.comp hUt).eventually hZ]
      with x hx hx₀ hx₁ hM hB
    have ha₀ : a (U.symm x) = x := (hua hx₀).trans (U.right_inv hx)
    have hb₀ : b (U.symm x) = V (U.symm x) := hvb hx₁
    rw [ha₀,hb₀] at hM
    exact hM.trans hB

#print axioms relativeNormalChart_of_localDiffeomorphismSpan

end
end MumfordUpstream.RelativeBoundaryCoordinates
