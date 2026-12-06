import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fin.Embedding

/-! Deleting slots in the increasing parametrization of an exterior basis. -/

namespace MumfordUpstream.OrderedExteriorSlots

/-- Removing a coordinate from the increasing tuple of a finite set
again gives the increasing tuple of the erased set. -/
theorem orderEmbOfFin_erase {I : Type*} [LinearOrder I] (s : Finset I) (n : ℕ)
    (hs : s.card = n + 1) (p : Fin (n + 1))
    (he : (s.erase (s.orderEmbOfFin hs p)).card = n) :
    s.orderEmbOfFin hs ∘ p.succAbove =
      (s.erase (s.orderEmbOfFin hs p)).orderEmbOfFin he := by
  apply Finset.orderEmbOfFin_unique he
  · intro j
    apply Finset.mem_erase.mpr
    refine ⟨fun h => ?_, s.orderEmbOfFin_mem hs _⟩
    exact Fin.succAbove_ne p j ((s.orderEmbOfFin hs).injective h)
  · exact (s.orderEmbOfFin hs).strictMono.comp (Fin.strictMono_succAbove p)

/-- Consecutive coordinate labels in an increasing tuple occupy
consecutive positions. -/
theorem adjacent_of_adjacent_labels {m n : ℕ} (u : Fin n ↪o Fin m) (p q : Fin n)
    (h : (u q).val = (u p).val + 1) : q.val = p.val + 1 := by
  have hpq : p < q := u.strictMono.lt_iff_lt.mp (show u p < u q from by
    change (u p).val < (u q).val
    omega)
  change p.val < q.val at hpq
  by_contra hn
  have ht : p.val + 1 < q.val := by omega
  let r : Fin n := ⟨p.val + 1, ht.trans q.isLt⟩
  have hpr : p < r := by change p.val < p.val + 1; omega
  have hrq : r < q := ht
  have h₁ := u.strictMono hpr
  have h₂ := u.strictMono hrq
  change (u p).val < (u r).val at h₁
  change (u r).val < (u q).val at h₂
  omega

#print axioms orderEmbOfFin_erase
#print axioms adjacent_of_adjacent_labels

end MumfordUpstream.OrderedExteriorSlots
