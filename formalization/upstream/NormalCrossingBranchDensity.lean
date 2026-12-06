import Mathlib.Analysis.Complex.Basic

/-! Tangency to the smooth points of an unlabelled coordinate divisor extends to all its branches. -/

namespace MumfordUpstream.RelativeBoundaryCoordinates

open Set Filter
open scoped Topology

variable {J : Type*} [DecidableEq J]

/-- In the hyperplane `z i = 0`, the points on no other coordinate hyperplane
detect vanishing of any locally continuous function. -/
theorem coordinateBranch_vanishes_of_simplePoints {F : Type*} [TopologicalSpace F] [T1Space F]
    (i : J) (g : (J → ℂ) → F) {z : J → ℂ} (hz : z i = 0) (a : F)
    (hg : ContinuousAt g z)
    (h : ∀ᶠ w in 𝓝 z, (w i = 0 ∧ ∀ j, j ≠ i → w j ≠ 0) → g w = a) : g z = a := by
  let E := {j : J // j ≠ i} → ℂ
  let x : E := fun j => z j.val
  let L (u : E) (j : J) : ℂ := if hj : j = i then 0 else u ⟨j,hj⟩
  have hL : Continuous L := continuous_pi (fun j => by
    by_cases hj : j = i
    · have hL₀ : (fun u => L u j) = fun _ : E => (0 : ℂ) := funext (fun _ => dif_pos hj)
      rw [hL₀]
      exact continuous_const
    · simpa only [L,dif_neg hj] using continuous_apply (⟨j,hj⟩ : {j : J // j ≠ i}))
  have hLx : L x = z := by
    funext j
    by_cases hj : j = i
    · subst j
      exact (dif_pos rfl).trans hz.symm
    · simp only [L,dif_neg hj,x]
  have hdense : Dense (Set.pi Set.univ (fun _ : {j : J // j ≠ i} => ({0} : Set ℂ)ᶜ)) :=
    dense_pi _ (fun _ _ => dense_compl_singleton 0)
  have hG : ContinuousAt (g ∘ L) x := (hLx.symm ▸ hg).comp hL.continuousAt
  by_contra hNe
  have hOpen : ({a}ᶜ : Set F) ∈ 𝓝 (g (L x)) := by
    apply isClosed_singleton.isOpen_compl.mem_nhds
    simpa only [hLx,mem_compl_iff,mem_singleton_iff] using hNe
  have hN := (hL.continuousAt (x := x)).eventually (hLx.symm ▸ h)
  have hh := hN.and (hG.eventually hOpen)
  obtain ⟨w,hw,hD⟩ := mem_closure_iff_nhds.mp (hdense x) _ hh
  have hw₀ : L w i = 0 := dif_pos rfl
  have hw' (j) (hj : j ≠ i) : L w j ≠ 0 := by
    have hW := hD ⟨j,hj⟩ (mem_univ _)
    change w ⟨j,hj⟩ ∉ ({0} : Set ℂ) at hW
    rw [mem_singleton_iff] at hW
    exact fun he => hW ((dif_neg hj).symm.trans he)
  exact hw.2 (hw.1 ⟨hw₀,hw'⟩)

#print axioms coordinateBranch_vanishes_of_simplePoints

end MumfordUpstream.RelativeBoundaryCoordinates
