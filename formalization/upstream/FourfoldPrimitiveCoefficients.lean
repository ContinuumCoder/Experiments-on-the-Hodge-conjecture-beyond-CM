import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.LinearCombination

/-! The Lefschetz equation on the middle exterior degree of a
Hermitian four-space. For a fixed pattern of singly occupied complex
lines, the coefficients in the even slots satisfy a complement identity. -/

namespace MumfordUpstream.FourfoldPrimitiveCoefficients

open scoped BigOperators

private theorem fourSlot_complement {ι : Type*} [DecidableEq ι] (z : Finset ι → ℂ)
    (h : ∀ t : Finset ι, t.card = 3 → ∑ i ∈ t, z (t.erase i) = 0)
    {a b c d : ι} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    z {a,b} = z {c,d} := by
  have sum₃ (x y w : ι) (hxy : x ≠ y) (hxw : x ≠ w) (hyw : y ≠ w) :
      z {y,w} + z {x,w} + z {x,y} = 0 := by
    have he := h {x,y,w} (by simp [hxy,hxw,hyw])
    have e₀ : ({x,y,w} : Finset ι).erase x = {y,w} := by ext i; simp; aesop
    have e₁ : ({x,y,w} : Finset ι).erase y = {x,w} := by ext i; simp; aesop
    have e₂ : ({x,y,w} : Finset ι).erase w = {x,y} := by ext i; simp; aesop
    rw [Finset.sum_insert (by simp [hxy,hxw]), Finset.sum_insert (by simp [hyw]), Finset.sum_singleton,
      e₀,e₁,e₂] at he
    simpa only [add_assoc] using he
  linear_combination (sum₃ a b c hab hac hbc + sum₃ a b d hab had hbd -
    sum₃ a c d hac had hcd - sum₃ b c d hbc hbd hcd) / 2

private theorem twoSlot_complement (z : Finset (Fin 2) → ℂ)
    (h : ∀ t : Finset (Fin 2), t.card = 2 → ∑ i ∈ t, z (t.erase i) = 0)
    (s : Finset (Fin 2)) (hs : s.card = 1) : z sᶜ = -z s := by
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hs
  have ht := h Finset.univ (by simp)
  have hex : ¬ a ∈ ({a} : Finset (Fin 2))ᶜ := by simp
  have hcard : (({a} : Finset (Fin 2))ᶜ).card = 1 := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton]
  obtain ⟨b,hb⟩ := Finset.card_eq_one.mp hcard
  have hab : a ≠ b := by simpa [hb] using hex
  have hu : (Finset.univ : Finset (Fin 2)) = {a,b} := by
    symm
    apply Finset.eq_univ_of_card
    simp [hab]
  rw [hu, Finset.sum_insert (by simp [hab]), Finset.sum_singleton,
    show ({a,b} : Finset (Fin 2)).erase a = {b} from by ext i; simp; aesop,
    show ({a,b} : Finset (Fin 2)).erase b = {a} from by ext i; simp; aesop] at ht
  rw [hb]
  linear_combination ht

/-- In a primitive middle block with four even slots, opposite
two-element subsets have equal coefficients. -/
theorem primitiveMiddle_fourSlots (z : Finset (Fin 4) → ℂ)
    (h : ∀ t : Finset (Fin 4), t.card = 3 → ∑ i ∈ t, z (t.erase i) = 0)
    (s : Finset (Fin 4)) (hs : s.card = 2) : z sᶜ = z s := by
  have ht : sᶜ.card = 2 := by simp [Finset.card_compl,hs]
  obtain ⟨a,b,hab,e⟩ := Finset.card_eq_two.mp hs
  obtain ⟨c,d,hcd,f⟩ := Finset.card_eq_two.mp ht
  have hc : c ∉ s := Finset.mem_compl.mp (by simp [f])
  have hd : d ∉ s := Finset.mem_compl.mp (by simp [f])
  rw [e] at hc hd
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hc hd
  rw [f,e]
  exact (fourSlot_complement z h hab (Ne.symm hc.1) (Ne.symm hd.1) (Ne.symm hc.2) (Ne.symm hd.2) hcd).symm

/-- In a primitive middle block with two even slots, opposite
one-element subsets have coefficients of opposite sign. -/
theorem primitiveMiddle_twoSlots (z : Finset (Fin 2) → ℂ)
    (h : ∀ t : Finset (Fin 2), t.card = 2 → ∑ i ∈ t, z (t.erase i) = 0)
    (s : Finset (Fin 2)) (hs : s.card = 1) : z sᶜ = -z s :=
  twoSlot_complement z h s hs

#print axioms primitiveMiddle_fourSlots
#print axioms primitiveMiddle_twoSlots

end MumfordUpstream.FourfoldPrimitiveCoefficients
