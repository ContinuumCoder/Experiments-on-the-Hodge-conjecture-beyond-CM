import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Topology.Order.Basic
import Mathlib.Order.Filter.Finite

/-! Nonvanishing coordinates may be discarded from the germ of a coordinate boundary. -/

namespace MumfordUpstream.RelativeBoundaryCoordinates

open Filter Set
open scoped Topology BigOperators

variable {M ι : Type} [TopologicalSpace M]

/-- Near a specified point only those factors of a coordinate boundary
which vanish at the point contribute to the zero set. -/
theorem eventually_product_eq_zero_iff_vanishingFactor (s : Finset ι) (u : ι → M → ℂ)
    (x : M) (hu : ∀ i ∈ s, ContinuousAt (u i) x) :
    ∀ᶠ y in 𝓝 x, (∏ i ∈ s, u i y) = 0 ↔ ∃ i : {i // i ∈ s ∧ u i x = 0}, u i.val y = 0 := by
  classical
  let s' := s.filter fun i => u i x ≠ 0
  have h (i : ι) (hi : i ∈ s') : ∀ᶠ y in 𝓝 x, u i y ≠ 0 := by
    have hi' := Finset.mem_filter.mp hi
    exact (hu i hi'.1).eventually (isOpen_ne.mem_nhds hi'.2)
  have hc : ∀ᶠ y in 𝓝 x, ∀ i ∈ s', u i y ≠ 0 := (Filter.eventually_all_finset s').mpr h
  filter_upwards [hc] with y hy
  rw [Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨i,hi,hz⟩
    have hn : u i x = 0 := by
      by_contra hn
      exact hy i (Finset.mem_filter.mpr ⟨hi,hn⟩) hz
    exact ⟨⟨i,hi,hn⟩,hz⟩
  · rintro ⟨i,h⟩
    exact ⟨i.val,i.prop.1,h⟩

#print axioms eventually_product_eq_zero_iff_vanishingFactor

end MumfordUpstream.RelativeBoundaryCoordinates
