import Mumford.RankOneTorusContraction

/-! # A connected subgroup in the diagonal torus normalizer -/

namespace Mumford.RankOneNormalizer

open Matrix
open scoped MatrixGroups

noncomputable section

private abbrev SL₂ := SL(2, ℂ)
private abbrev Mat₂ := Matrix (Fin 2) (Fin 2) ℂ

private theorem diagonal_or_anti_of_no_mixed (g : SL₂)
    (hL : g.val 1 0 * g.val 1 1 = 0) (hU : g.val 0 0 * g.val 0 1 = 0) :
    (g.val 0 1 = 0 ∧ g.val 1 0 = 0) ∨ (g.val 0 0 = 0 ∧ g.val 1 1 = 0) := by
  have hd := g.det_coe
  rw [Matrix.det_fin_two] at hd
  by_cases ha : g.val 0 0 = 0
  · have hc : g.val 1 0 ≠ 0 := by
      intro hc
      simp [ha, hc] at hd
    exact Or.inr ⟨ha, (mul_eq_zero.mp hL).resolve_left hc⟩
  · have hb : g.val 0 1 = 0 := (mul_eq_zero.mp hU).resolve_left ha
    have he : g.val 1 1 ≠ 0 := by
      intro he
      simp [hb, he] at hd
    exact Or.inl ⟨hb, (mul_eq_zero.mp hL).resolve_right he⟩

/-- A preconnected set of determinant-one matrices containing the identity
cannot meet the antidiagonal part of the torus normalizer without also
containing a mixed row. -/
theorem exists_mixed_of_nonDiagonal {S : Set SL₂} (hOne : 1 ∈ S)
    (hConnected : IsPreconnected ((fun g : SL₂ => g.val) '' S))
    (hNonDiagonal : ∃ g ∈ S, g.val 0 1 ≠ 0 ∨ g.val 1 0 ≠ 0) :
    ∃ g ∈ S, g.val 1 0 * g.val 1 1 ≠ 0 ∨ g.val 0 0 * g.val 0 1 ≠ 0 := by
  classical
  by_contra hn
  push Not at hn
  let M : Set Mat₂ := (fun g : SL₂ => g.val) '' S
  let D : Set Mat₂ := {A | A 0 1 = 0 ∧ A 1 0 = 0}
  let A : Set Mat₂ := {A | A 0 0 = 0 ∧ A 1 1 = 0}
  have hD : IsClosed D := (isClosed_eq (by fun_prop : Continuous (fun x : Mat₂ => x 0 1)) continuous_const).inter
    (isClosed_eq (by fun_prop : Continuous (fun x : Mat₂ => x 1 0)) continuous_const)
  have hA : IsClosed A := (isClosed_eq (by fun_prop : Continuous (fun x : Mat₂ => x 0 0)) continuous_const).inter
    (isClosed_eq (by fun_prop : Continuous (fun x : Mat₂ => x 1 1)) continuous_const)
  have hDA : M ⊆ D ∪ A := by
    rintro _ ⟨g, hg, rfl⟩
    exact diagonal_or_anti_of_no_mixed g (hn g hg).1 (hn g hg).2
  have hMW : (M ∩ D).Nonempty := ⟨1, ⟨1, hOne, rfl⟩, by simp [D]⟩
  obtain ⟨g, hg, hgn⟩ := hNonDiagonal
  have hMA : (M ∩ A).Nonempty := by
    refine ⟨g.val, ⟨g, hg, rfl⟩, ?_⟩
    exact (hDA ⟨g, hg, rfl⟩).resolve_left (fun hx =>
      hgn.elim (fun h => h hx.1) (fun h => h hx.2))
  obtain ⟨B, ⟨w, _, rfl⟩, hd, ha⟩ := (isPreconnected_closed_iff.mp hConnected) D A hD hA hDA hMW hMA
  change w.val 0 1 = 0 ∧ w.val 1 0 = 0 at hd
  change w.val 0 0 = 0 ∧ w.val 1 1 = 0 at ha
  have hw := w.det_coe
  rw [Matrix.det_fin_two, hd.1, hd.2, ha.1, ha.2] at hw
  norm_num at hw

/-- The same connectedness argument can be applied to the active
projection of a subgroup of the three split factors. -/
theorem exists_mixed_projection_of_nonDiagonal (G : Subgroup (Fin 3 → SL₂)) (i : Fin 3)
    (hConnected : IsPreconnected ((fun g : Fin 3 → SL₂ => (g i).val) '' (G : Set (Fin 3 → SL₂))))
    (hNonDiagonal : ∃ g ∈ G, (g i).val 0 1 ≠ 0 ∨ (g i).val 1 0 ≠ 0) :
    ∃ g ∈ G, (g i).val 1 0 * (g i).val 1 1 ≠ 0 ∨ (g i).val 0 0 * (g i).val 0 1 ≠ 0 := by
  let S : Set SL₂ := (fun g : Fin 3 → SL₂ => g i) '' (G : Set (Fin 3 → SL₂))
  have hOne : (1 : SL₂) ∈ S := ⟨1, G.one_mem, rfl⟩
  have hc : IsPreconnected ((fun g : SL₂ => g.val) '' S) := by
    simpa only [S, Set.image_image, Function.comp_def] using hConnected
  have hn : ∃ g ∈ S, g.val 0 1 ≠ 0 ∨ g.val 1 0 ≠ 0 := by
    obtain ⟨g, hg, ha⟩ := hNonDiagonal
    exact ⟨g i, ⟨g, hg, rfl⟩, ha⟩
  obtain ⟨_, ⟨g, hg, rfl⟩, hm⟩ := exists_mixed_of_nonDiagonal hOne hc hn
  exact ⟨g, hg, hm⟩

#print axioms exists_mixed_projection_of_nonDiagonal

end

end Mumford.RankOneNormalizer
