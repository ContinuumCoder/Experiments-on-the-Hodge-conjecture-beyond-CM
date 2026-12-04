import Mumford.CyclicPeriodFunctionals
import Mumford.CyclicPeriodGenuinePathRank

/-! Six closed paths on the actual cover detect all five normalized
branch velocities and the correction by the first holomorphic line. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic Set

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

abbrev NormalizedPeriodTangents := (Fin 5 → ℂ) × ℂ

private def branchSliceInclusion : (Fin 5 → ℂ) →ₗ[ℂ] (IncidenceIndex → ℂ) :=
  LinearMap.pi fun i => match branchIndexSplit i with
    | .inl _ => 0
    | .inr j => LinearMap.proj j

def normalizedPeriodTangentInclusion : NormalizedPeriodTangents →ₗ[ℂ] BranchVelocityAndScale :=
  (branchSliceInclusion.comp (LinearMap.fst ℂ _ _)).prod (LinearMap.snd ℂ _ _)

theorem normalizedPeriodTangentInclusion_scale (c : ℂ) : normalizedPeriodTangentInclusion (0,c) = (0,c) := by
  apply Prod.ext
  · exact branchSliceInclusion.map_zero
  · rfl

theorem normalizedPeriodTangentInclusion_fixed (x : NormalizedPeriodTangents) (i : Fin 3) :
    (normalizedPeriodTangentInclusion x).1 (fixedBranchIndex i) = 0 := by
  simp [normalizedPeriodTangentInclusion,branchSliceInclusion,fixedBranchIndex]

theorem normalizedPeriodTangentInclusion_moving (x : NormalizedPeriodTangents) (i : Fin 5) :
    (normalizedPeriodTangentInclusion x).1 (movingBranchIndex i) = x.1 i := by
  simp [normalizedPeriodTangentInclusion,branchSliceInclusion,movingBranchIndex]

theorem normalizedPeriodTangentInclusion_injective : Function.Injective normalizedPeriodTangentInclusion := by
  intro x y h
  apply Prod.ext
  · funext i
    have e := congrArg (fun z : BranchVelocityAndScale => z.1 (movingBranchIndex i)) h
    simpa only [normalizedPeriodTangentInclusion_moving] using e
  · exact congrArg (fun z : BranchVelocityAndScale => z.2) h

private theorem normalizedPeriodTangents_finrank : Module.finrank ℂ NormalizedPeriodTangents = 6 := by
  rw [Module.finrank_prod,Module.finrank_pi,Module.finrank_self,Fintype.card_fin]

private theorem all_periods_zero (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (v : NormalizedPeriodTangents) (h : ∀ W : ClosedPeriodWord b p, W.2.periodLinearMap (normalizedPeriodTangentInclusion v) = 0) :
    v = 0 := by
  let u := normalizedPeriodTangentInclusion v
  have he : EqOn (analyticVelocityCoefficient b p u.1 u.2)
      (fun t => periodCoefficient b p t u) (range p)ᶜ := by
    intro t ht
    exact (periodCoefficient_off_branches b p t ht u).symm
  have hZero (x : unbranchedCover b p) (a : ℂ) (ha : CoverPeriodChain (analyticVelocityCoefficient b p u.1 u.2) x x a) :
      a = 0 := by
    obtain ⟨W,hW⟩ := exists_periodWord_of_periodChain u he ha
    exact hW.symm.trans (h ⟨x,W⟩)
  obtain ⟨hv,hc⟩ := genuine_closed_path_periods_fixed_slice_and_scale_zero b p hp u.1 u.2 hZero
    (normalizedPeriodTangentInclusion_fixed v)
  apply normalizedPeriodTangentInclusion_injective
  rw [map_zero]
  exact Prod.ext hv hc

/-- Six genuine closed covering words suffice to determine the
infinitesimal normalized configuration and the scalar correction. -/
theorem exists_six_closedPeriodWords_detect_normalized_tangent (b : CoverType) (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) : ∃ S : Finset (ClosedPeriodWord b p), S.card = 6 ∧
      Function.Injective (fun v : NormalizedPeriodTangents => fun W : S => W.val.2.periodLinearMap (normalizedPeriodTangentInclusion v)) := by
  obtain ⟨S,hS,hDetect⟩ := exists_finite_closedPeriodWords_detect_all b p normalizedPeriodTangentInclusion
  let E : NormalizedPeriodTangents →ₗ[ℂ] (S → ℂ) :=
    LinearMap.pi fun W => W.val.2.periodLinearMap.comp normalizedPeriodTangentInclusion
  have hKer (v : NormalizedPeriodTangents) (hv : E v = 0) : v = 0 := by
    apply all_periods_zero b p hp v
    exact hDetect v (fun W hW => congrFun hv ⟨W,hW⟩)
  have hi : Function.Injective E := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply hKer
    rw [map_sub,hxy,sub_self]
  have hLower := LinearMap.finrank_le_finrank_of_injective hi
  rw [normalizedPeriodTangents_finrank,Module.finrank_pi,Fintype.card_coe] at hLower
  rw [normalizedPeriodTangents_finrank] at hS
  exact ⟨S,le_antisymm hS hLower,hi⟩

#print axioms exists_six_closedPeriodWords_detect_normalized_tangent

/-- Index the six words so the unperturbed holomorphic line has a
nonzero period on the first word. -/
theorem exists_indexed_closedPeriodWords_with_nonzero_first (b : CoverType) (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) : ∃ W : Fin 6 → ClosedPeriodWord b p,
      Function.Injective (fun v : NormalizedPeriodTangents => fun i => (W i).2.periodLinearMap (normalizedPeriodTangentInclusion v)) ∧
      (W 0).2.periodLinearMap (normalizedPeriodTangentInclusion (0,1)) ≠ 0 := by
  classical
  obtain ⟨S,hcard,hS⟩ := exists_six_closedPeriodWords_detect_normalized_tangent b p hp
  have hSCard : Fintype.card S = 6 := by simpa using hcard
  let e : Fin 6 ≃ S := (Fintype.equivFinOfCardEq hSCard).symm
  let E (v : NormalizedPeriodTangents) (i : Fin 6) := (e i).val.2.periodLinearMap (normalizedPeriodTangentInclusion v)
  have he : Function.Injective E := by
    intro x y h
    apply hS
    funext i
    exact (congrArg (fun j : S => j.val.2.periodLinearMap (normalizedPeriodTangentInclusion x)) (e.apply_symm_apply i)).symm.trans
      ((congrFun h (e.symm i)).trans
        (congrArg (fun j : S => j.val.2.periodLinearMap (normalizedPeriodTangentInclusion y)) (e.apply_symm_apply i)))
  have hline : ¬ ∀ i, E (0,1) i = 0 := by
    intro hz
    have h₁ : E (0,1) = E 0 := funext (fun i => (hz i).trans (by simp [E]))
    have z := congrArg (fun v : NormalizedPeriodTangents => v.2) (he h₁)
    exact one_ne_zero z
  obtain ⟨i,hi⟩ := not_forall.mp hline
  let f : Equiv.Perm (Fin 6) := Equiv.swap 0 i
  refine ⟨fun j => (e (f j)).val,?_,?_⟩
  · intro x y h
    apply he
    funext j
    have hh := congrFun h (f.symm j)
    change E x (f (f.symm j)) = E y (f (f.symm j)) at hh
    simpa only [f.apply_symm_apply] using hh
  · change E (0,1) (f 0) ≠ 0
    simpa [f] using hi

#print axioms exists_indexed_closedPeriodWords_with_nonzero_first

end

end Mumford.CyclicPeriodField
