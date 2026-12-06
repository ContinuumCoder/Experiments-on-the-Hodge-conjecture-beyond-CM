import MumfordUpstream.PairedExteriorSymbol

/-! The coefficients of one Kähler wedge in an ordered paired basis. -/

namespace Mumford.Betti

open MumfordUpstream.OrderedExteriorSlots
open OAI.Analysis.DifferentialForms.Manifold.Basic
open OAI.Analysis.HodgeTheory.Decomposition.SymbolDifferential.Constructions

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3300
set_option maxHeartbeats 2500000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- An increasing exterior coordinate, extended by zero in unrelated degrees. -/
def exteriorCoefficient {d m : ℕ} (B : Module.Basis (Fin d) ℝ E)
    (a : FormValue E m) (s : Finset (Fin d)) : ℂ :=
  if h : s.card = m then a (B ∘ s.orderEmbOfFin h) else 0

theorem exteriorCoefficient_of_card {d m : ℕ} (B : Module.Basis (Fin d) ℝ E)
    (a : FormValue E m) (s : Finset (Fin d)) (h : s.card = m) :
    exteriorCoefficient B a s = a (B ∘ s.orderEmbOfFin h) := dif_pos h

private theorem orderEmb_pos {d m : ℕ} (s : Finset (Fin d)) (hs : s.card = m)
    (i : Fin d) (hi : i ∈ s) : ∃ p, s.orderEmbOfFin hs p = i := by
  change i ∈ (s : Set (Fin d)) at hi
  rw [← Finset.range_orderEmbOfFin s hs] at hi
  exact hi

private theorem pairErase_card {d m : ℕ} (s : Finset (Fin d))
    (hs : s.card = m+2) {i j : Fin d} (hi : i ∈ s) (hj : j ∈ s)
    (h : i ≠ j) : ((s.erase i).erase j).card = m := by
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h.symm, hj⟩),
    Finset.card_erase_of_mem hi, hs]
  omega

private abbrev ξ {d : ℕ} (B : Module.Basis (Fin d) ℝ E) (i : Fin d) :=
  (B.coord i).toContinuousLinearMap

theorem descendingPairedSymbol_eval_finset {d m : ℕ} (B : Module.Basis (Fin d) ℝ E)
    (s : Finset (Fin d)) (hs : s.card = m+2) {i j : Fin d} (h : j.val+1 = i.val)
    (a : FormValue E m) :
    exteriorDifferentialSymbol (m+1) (ξ B i) (exteriorDifferentialSymbol m (ξ B j) a)
      (B ∘ s.orderEmbOfFin hs) =
      if i ∈ s ∧ j ∈ s then -exteriorCoefficient B a ((s.erase i).erase j) else 0 := by
  by_cases hi : i ∈ s
  · obtain ⟨p, hp⟩ := orderEmb_pos s hs i hi
    let u := s.orderEmbOfFin hs
    have hp' : u p = i := hp
    by_cases hj : j ∈ s
    · rw [if_pos ⟨hi,hj⟩]
      obtain ⟨r, hr⟩ := orderEmb_pos s hs j hj
      have hr' : u r = j := hr
      have hrp : p.val = r.val+1 :=
        adjacent_of_adjacent_labels u r p (by rw [hp', hr']; exact h.symm)
      let q : Fin (m+1) := ⟨r.val, by omega⟩
      have hq : p.succAbove q = r := by
        rw [Fin.succAbove_of_castSucc_lt p q (by change r.val < p.val; omega)]
        apply Fin.ext
        rfl
      have hcard : (s.erase i).card = m+1 := by
        rw [Finset.card_erase_of_mem hi, hs]
        omega
      have hEmb : u ∘ p.succAbove = (s.erase i).orderEmbOfFin hcard := by
        simpa only [hp] using orderEmbOfFin_erase s (m+1) hs p
          (by simpa only [hp] using hcard)
      have hdel : (s.erase i).orderEmbOfFin hcard q = j := by
        rw [← hEmb, Function.comp_apply, hq, hr']
      have hboth := pairErase_card s hs hi hj (by intro he; subst j; omega)
      have hEmb₂ : (s.erase i).orderEmbOfFin hcard ∘ q.succAbove =
          ((s.erase i).erase j).orderEmbOfFin hboth := by
        simpa only [hdel] using orderEmbOfFin_erase (s.erase i) m hcard q
          (by simpa only [hdel] using hboth)
      have hv : (B ∘ u ∘ p.succAbove ∘ q.succAbove) =
          B ∘ ((s.erase i).erase j).orderEmbOfFin hboth := by
        rw [← hEmb₂, ← hEmb]
        rfl
      have hin := exteriorSymbol_eval_basis_present B m (u ∘ p.succAbove)
        (u.injective.comp (Fin.succAbove_right_injective (p := p))) q a
      have hout := exteriorSymbol_eval_basis_present B (m+1) u u.injective p
        (exteriorDifferentialSymbol m (ξ B ((u ∘ p.succAbove) q)) a)
      rw [hin, smul_smul, ← pow_add] at hout
      have hsign : (-1 : ℤ) ^ (p.val + q.val) = -1 := by
        have he : p.val + q.val = 2*r.val+1 := by change p.val+r.val=2*r.val+1; omega
        rw [he, pow_succ, pow_mul]
        simp
      rw [hsign, neg_one_zsmul, hp', Function.comp_apply, hq, hr'] at hout
      change _ = -a (B ∘ u ∘ p.succAbove ∘ q.succAbove) at hout
      rw [hv] at hout
      rw [exteriorCoefficient_of_card B a _ hboth]
      exact hout
    · rw [if_neg (fun h' => hj h'.2)]
      rw [← hp', exteriorSymbol_eval_basis_present B (m+1) u u.injective p]
      rw [exteriorSymbol_eval_basis_absent B m (u ∘ p.succAbove) j
        (fun k h' => hj (h' ▸ s.orderEmbOfFin_mem hs (p.succAbove k))), smul_zero]
  · rw [if_neg (fun h' => hi h'.1)]
    exact exteriorSymbol_eval_basis_absent B (m+1) (s.orderEmbOfFin hs) i
      (fun k he => hi (he ▸ s.orderEmbOfFin_mem hs k)) _

theorem pairedWedge_even_odd_eval {d m : ℕ} (B : Module.Basis (Fin d) ℝ E)
    (s : Finset (Fin d)) (hs : s.card = m+2) {i j : Fin d} (h : j.val = i.val+1)
    (a : FormValue E m) :
    exteriorDifferentialSymbol (m+1) (ξ B i) (exteriorDifferentialSymbol m (ξ B j) a)
      (B ∘ s.orderEmbOfFin hs) =
      if i ∈ s ∧ j ∈ s then exteriorCoefficient B a ((s.erase i).erase j) else 0 := by
  rw [pairedExteriorSymbol_eval_finset B s hs h]
  by_cases h' : i ∈ s ∧ j ∈ s
  · rw [dif_pos h', if_pos h', exteriorCoefficient_of_card B a _
      (pairErase_card s hs h'.1 h'.2 (by intro he; subst j; omega))]
  · rw [dif_neg h', if_neg h']

#print axioms descendingPairedSymbol_eval_finset
#print axioms pairedWedge_even_odd_eval

end
end Mumford.Betti
