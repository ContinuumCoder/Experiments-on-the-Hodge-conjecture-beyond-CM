import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.LocallyConstant.Basic

/-! In a finite grading, lower semicontinuity of each rank and
local constancy of the total rank give local constancy in each grade. -/

namespace MumfordUpstream

open Filter Topology
open scoped BigOperators

theorem isLocallyConstant_of_rankSum {S ι : Type*} [TopologicalSpace S] [Fintype ι]
    (rank : S → ι → ℕ)
    (hTotal : IsLocallyConstant (fun s => ∑ i, rank s i))
    (hLower : ∀ s i, ∀ᶠ t in 𝓝 s, rank s i ≤ rank t i) (i : ι) :
    IsLocallyConstant (fun s => rank s i) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr (fun s => ?_)
  have hAll : ∀ᶠ t in 𝓝 s, ∀ j, rank s j ≤ rank t j :=
    Filter.eventually_all.mpr (hLower s)
  filter_upwards [hAll,hTotal.eventually_eq s] with t h hSum
  apply le_antisymm _ (h i)
  by_contra! hStrict
  have hs : ∑ j, rank s j < ∑ j, rank t j :=
    Finset.sum_lt_sum (fun j _ => h j) ⟨i,Finset.mem_univ i,hStrict⟩
  exact hs.ne hSum.symm

#print axioms isLocallyConstant_of_rankSum

end MumfordUpstream
