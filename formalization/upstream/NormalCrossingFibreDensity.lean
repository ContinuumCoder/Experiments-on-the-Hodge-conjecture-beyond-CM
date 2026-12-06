import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

/-! In a relative normal-crossing chart, the regular open is dense
in each fixed fibre. -/

namespace MumfordUpstream

open Set Filter Topology

variable {M : Type*} [TopologicalSpace M] (f : M → ℂ) (B : Set M) (s : ℂ)

theorem dense_regular_of_fibreNormalCrossings
    (h : ∀ x : M, f x = s →
      ∃ (n : ℕ) (K : Type*) (_ : TopologicalSpace K)
        (c : OpenPartialHomeomorph M (ℂ × ((Fin n → ℂ) × K))),
        x ∈ c.source ∧ (∀ᶠ y in 𝓝 x, f y = (c y).1) ∧
          (∀ᶠ y in 𝓝 x, y ∈ B ↔ ∃ i, (c y).2.1 i = 0)) :
    Dense {x : {x : M // f x = s} | x.val ∉ B} := by
  intro x
  rw [mem_closure_iff_nhds]
  intro N hN
  rw [nhds_subtype_eq_comap] at hN
  obtain ⟨V,hV,hNV⟩ := Filter.mem_comap.mp hN
  obtain ⟨n,K,hK,c,hx,hPar,hB⟩ := h x.val x.property
  let := hK
  let t := (c x.val).2.1
  let k := (c x.val).2.2
  let a (u : Fin n → ℂ) : ℂ × ((Fin n → ℂ) × K) := (s,(u,k))
  have ha : a t = c x.val := Prod.ext (x.property.symm.trans hPar.self_of_nhds) rfl
  have hA : Continuous a := continuous_const.prodMk (continuous_id.prodMk continuous_const)
  let g (u : Fin n → ℂ) := c.symm (a u)
  have hg : g t = x.val := by
    change c.symm (a t) = x.val
    rw [ha]
    exact c.left_inv hx
  have hInv : ContinuousAt c.symm (a t) := ha.symm ▸ c.continuousAt_symm (c.map_source hx)
  have hG : ContinuousAt g t := hInv.comp hA.continuousAt
  have hT : ∀ᶠ u in 𝓝 t, a u ∈ c.target := by
    apply hA.continuousAt.eventually
    rw [ha]
    exact c.open_target.mem_nhds (c.map_source hx)
  have hNear' : ∀ᶠ y in 𝓝 (g t), y ∈ V ∧ f y = (c y).1 ∧ (y ∈ B ↔ ∃ i, (c y).2.1 i = 0) := by
    rw [hg]
    filter_upwards [hV,hPar,hB] with y hy hp hb
    exact ⟨hy,hp,hb⟩
  have hNear := hG.eventually hNear'
  let D : Set (Fin n → ℂ) := Set.pi univ (fun _ => ({0} : Set ℂ)ᶜ)
  have hD : Dense D := dense_pi _ (fun _ _ => dense_compl_singleton 0)
  obtain ⟨u,⟨hU,hTarget⟩,hu⟩ := mem_closure_iff_nhds.mp (hD t) _ (hNear.and hT)
  have hCG : c (g u) = a u := c.right_inv hTarget
  have hF : f (g u) = s := hU.2.1.trans (congrArg Prod.fst hCG)
  let y : {x : M // f x = s} := ⟨g u,hF⟩
  refine ⟨y,hNV hU.1,?_⟩
  intro hy
  obtain ⟨i,hi⟩ := hU.2.2.mp hy
  rw [hCG] at hi
  exact hu i (mem_univ _) hi

#print axioms dense_regular_of_fibreNormalCrossings

end MumfordUpstream
