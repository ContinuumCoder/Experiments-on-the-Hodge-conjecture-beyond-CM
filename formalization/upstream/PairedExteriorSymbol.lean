import MumfordUpstream.ExteriorSymbolBasisEvaluation
import MumfordUpstream.OrderedExteriorSlots

/-! Evaluation of a paired exterior symbol in increasing basis coordinates. -/

namespace Mumford.Betti

open MumfordUpstream.OrderedExteriorSlots
open OAI.Analysis.DifferentialForms.Manifold.Basic
open OAI.Analysis.HodgeTheory.Decomposition.SymbolDifferential.Constructions

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3000
set_option maxHeartbeats 1800000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem orderEmb_pos {m n : ℕ} (s : Finset (Fin m)) (hs : s.card = n)
    (i : Fin m) (hi : i ∈ s) : ∃ p, s.orderEmbOfFin hs p = i := by
  change i ∈ (s : Set (Fin m)) at hi
  rw [← Finset.range_orderEmbOfFin s hs] at hi
  exact hi

private theorem pairErase_card {m n : ℕ} (s : Finset (Fin m))
    (hs : s.card = n+2) {i j : Fin m} (hi : i ∈ s) (hj : j ∈ s)
    (h : i ≠ j) : ((s.erase i).erase j).card = n := by
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h.symm, hj⟩),
    Finset.card_erase_of_mem hi, hs]
  omega

/-- Wedging with the exterior product of two consecutive coordinates
reads the coefficient after deleting both slots. -/
theorem pairedExteriorSymbol_eval_finset {m n : ℕ} (B : Module.Basis (Fin m) ℝ E)
    (s : Finset (Fin m)) (hs : s.card = n+2) {i j : Fin m} (h : j.val = i.val+1)
    (a : FormValue E n) :
    exteriorDifferentialSymbol (n+1) (B.coord i).toContinuousLinearMap
      (exteriorDifferentialSymbol n (B.coord j).toContinuousLinearMap a) (B ∘ s.orderEmbOfFin hs) =
      if hs' : i ∈ s ∧ j ∈ s then
        a (B ∘ ((s.erase i).erase j).orderEmbOfFin
          (pairErase_card s hs hs'.1 hs'.2 (by intro h'; subst j; omega)))
      else 0 := by
  by_cases hi : i ∈ s
  · obtain ⟨p, hp⟩ := orderEmb_pos s hs i hi
    let u := s.orderEmbOfFin hs
    have hp' : u p = i := hp
    by_cases hj : j ∈ s
    · rw [dif_pos ⟨hi, hj⟩]
      obtain ⟨r, hr⟩ := orderEmb_pos s hs j hj
      have hr' : u r = j := hr
      have hpr : r.val = p.val + 1 :=
        adjacent_of_adjacent_labels u p r (by rw [hp', hr']; exact h)
      let q : Fin (n+1) := ⟨p.val, by omega⟩
      have hq : p.succAbove q = r := by
        rw [Fin.succAbove_of_le_castSucc p q (by change p.val ≤ q.val; rfl)]
        apply Fin.ext
        exact hpr.symm
      have hcard : (s.erase i).card = n+1 := by
        rw [Finset.card_erase_of_mem hi, hs]
        omega
      have hEmb : u ∘ p.succAbove = (s.erase i).orderEmbOfFin hcard := by
        simpa only [hp] using orderEmbOfFin_erase s (n+1) hs p
          (by simpa only [hp] using hcard)
      have hdel : (s.erase i).orderEmbOfFin hcard q = j := by
        rw [← hEmb, Function.comp_apply, hq, hr']
      have hEmb₂ : (s.erase i).orderEmbOfFin hcard ∘ q.succAbove =
          ((s.erase i).erase j).orderEmbOfFin (pairErase_card s hs hi hj (by intro h'; subst j; omega)) := by
        simpa only [hdel] using orderEmbOfFin_erase (s.erase i) n hcard q
          (by simpa only [hdel] using pairErase_card s hs hi hj (by intro h'; subst j; omega))
      have hv : (B ∘ u ∘ p.succAbove ∘ q.succAbove) =
          B ∘ ((s.erase i).erase j).orderEmbOfFin
            (pairErase_card s hs hi hj (by intro h'; subst j; omega)) := by
        rw [← hEmb₂, ← hEmb]
        rfl
      have he := exteriorDoubleSymbol_eval_adjacent_basis B n u u.injective p q rfl a
      rw [hp', hq, hr', hv] at he
      exact he
    · rw [dif_neg (fun h' => hj h'.2)]
      rw [← hp', exteriorSymbol_eval_basis_present B (n+1) u u.injective p]
      rw [exteriorSymbol_eval_basis_absent B n (u ∘ p.succAbove) j (fun k h' =>
        hj (h' ▸ s.orderEmbOfFin_mem hs (p.succAbove k))), smul_zero]
  · rw [dif_neg (fun h' => hi h'.1)]
    exact exteriorSymbol_eval_basis_absent B (n+1) (s.orderEmbOfFin hs) i
      (fun k h' => hi (h' ▸ s.orderEmbOfFin_mem hs k)) _

#print axioms pairedExteriorSymbol_eval_finset

end
end Mumford.Betti
