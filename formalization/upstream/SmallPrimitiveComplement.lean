import MumfordUpstream.FourfoldPrimitiveCoefficients
import Mathlib.Tactic.IntervalCases

/-! The primitive complement identity on any labelled set of at most
four even slots. -/

namespace MumfordUpstream.FourfoldPrimitiveCoefficients

open scoped BigOperators

/-- Relabelling any primitive middle block of size zero, two, or four
preserves the complement identity. -/
theorem primitiveMiddle_smallComplement {I : Type*} [Fintype I] [DecidableEq I]
    (k : ℕ) (hk : k ≤ 2) (hcard : Fintype.card I = 2 * k)
    (z : Finset I → ℂ)
    (h : ∀ t : Finset I, t.card = k + 1 → ∑ i ∈ t, z (t.erase i) = 0)
    (s : Finset I) (hs : s.card = k) : z sᶜ = (-1 : ℂ) ^ k * z s := by
  let e := Fintype.equivFinOfCardEq hcard
  let z' (t : Finset (Fin (2 * k))) := z (t.map e.symm.toEmbedding)
  let s' := s.map e.toEmbedding
  have hs' : s'.card = k := by simpa [s'] using hs
  have hm : s'.map e.symm.toEmbedding = s := by
    ext i
    simp [s']
  have hmc : s'ᶜ.map e.symm.toEmbedding = sᶜ := by
    ext i
    rw [Finset.mem_map, Finset.mem_compl]
    constructor
    · rintro ⟨j, hj, he⟩ hi
      have hji : j = e i := e.symm_apply_eq.mp he
      exact (Finset.mem_compl.mp hj) (Finset.mem_map.mpr ⟨i, hi, hji.symm⟩)
    · intro hi
      refine ⟨e i, Finset.mem_compl.mpr ?_, e.symm_apply_apply i⟩
      intro hmem
      obtain ⟨j, hj, he⟩ := Finset.mem_map.mp hmem
      exact hi (e.injective he ▸ hj)
  have h' : ∀ t : Finset (Fin (2 * k)), t.card = k + 1 → ∑ i ∈ t, z' (t.erase i) = 0 := by
    intro t ht
    have hT := h (t.map e.symm.toEmbedding) (by simpa using ht)
    rw [Finset.sum_map] at hT
    simpa only [z', Finset.map_erase] using hT
  have hZ : z' s'ᶜ = (-1 : ℂ) ^ k * z' s' := by
    interval_cases k
    · have hc : s'ᶜ.card = 0 := by simp [Finset.card_compl, hs']
      have he : s'ᶜ = s' := (Finset.card_eq_zero.mp hc).trans (Finset.card_eq_zero.mp hs').symm
      rw [he, pow_zero, one_mul]
    · simpa using primitiveMiddle_twoSlots z' h' s' hs'
    · simpa using primitiveMiddle_fourSlots z' h' s' hs'
  simpa only [z', hm, hmc] using hZ

#print axioms primitiveMiddle_smallComplement

end MumfordUpstream.FourfoldPrimitiveCoefficients
