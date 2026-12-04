import Mumford.CubicToricZeroPoleMasks

/-! A dominated-ray deletion preserves exactness of degree-one
cochains on the ray nerve. The proof extends a potential using the
triangles joining the deleted ray to its chosen neighbor. -/

namespace Mumford.Cubic.Toric

set_option maxHeartbeats 4000000

private theorem rayAdjacent_symm {p q : Fin 11} (h : rayAdjacent p q) : rayAdjacent q p := by
  obtain ⟨a,hp,hq⟩ := h
  exact ⟨a,hq,hp⟩

private theorem rayTriangle_last_adjacent {p r q : Fin 11} (h : rayTriangle p r q) :
    rayAdjacent r q := by
  obtain ⟨a,_,hr,hq⟩ := h
  exact ⟨a,hr,hq⟩

theorem zeroPoleCollapse_rayCocycle_exact {A : Type*} [AddCommGroup A] (s : List (Fin 11)) (n : ℕ)
    (hc : zeroPoleCollapse s n = true) (w : Fin 11 → Fin 11 → A)
    (hDiag : ∀ p ∈ s, w p p = 0)
    (hAnti : ∀ p ∈ s, ∀ q ∈ s, rayAdjacent p q → w q p = -w p q)
    (hTriangle : ∀ p ∈ s, ∀ r ∈ s, ∀ q ∈ s, rayTriangle p r q → w p r + w r q = w p q) :
    ∃ f : Fin 11 → A, ∀ p ∈ s, ∀ q ∈ s, rayAdjacent p q → w p q = f q - f p := by
  induction n generalizing s with
  | zero =>
    cases s with
    | nil => exact ⟨fun _ => 0,by simp⟩
    | cons p s => simp [zeroPoleCollapse] at hc
  | succ n ih =>
    cases hFind : s.find? (fun p => (p :: s).any (zeroPoleApex s p)) with
    | none =>
      simp only [zeroPoleCollapse,hFind] at hc
      have hs : s = [] := by simpa using hc
      subst s
      exact ⟨fun _ => 0,by simp⟩
    | some p =>
      let t := s.filter (· != p)
      have ht (q : Fin 11) : q ∈ t ↔ q ∈ s ∧ q ≠ p := by simp [t,List.mem_filter]
      have hc' : zeroPoleCollapse t n = true := by simpa only [zeroPoleCollapse,hFind,t] using hc
      have hp : p ∈ s := List.mem_of_find?_eq_some hFind
      have hApex : (p :: s).any (zeroPoleApex s p) = true :=
        List.find?_some (p := fun q => (q :: s).any (zeroPoleApex s q)) hFind
      obtain ⟨r,_,hr⟩ := List.any_eq_true.mp hApex
      obtain ⟨f,hf⟩ := ih t hc'
        (fun a ha => hDiag a ((ht a).mp ha).1)
        (fun a ha b hb hAdj => hAnti a ((ht a).mp ha).1 b ((ht b).mp hb).1 hAdj)
        (fun a ha b hb c hC hTri =>
          hTriangle a ((ht a).mp ha).1 b ((ht b).mp hb).1 c ((ht c).mp hC).1 hTri)
      let F (q : Fin 11) := if q = p then f r - w p r else f q
      have hpF (q : Fin 11) (hq : q ∈ s) (hqp : q ≠ p) (hAdj : rayAdjacent p q) :
          w p q = F q - F p := by
        by_cases hpr : p = r
        · subst r
          exact (zeroPoleApex_isolated hr q hq hqp hAdj).elim
        · obtain ⟨⟨hrS,hrAdj⟩,hDom⟩ := zeroPoleApex_dominates hpr hr
          by_cases hqr : q = r
          · subst q
            simp [F,hqp]
          · have hTri := hDom q hq hqp hqr hAdj
            have hRel := hTriangle p hp r hrS q hq hTri
            rw [hf r ((ht r).mpr ⟨hrS,Ne.symm hpr⟩) q ((ht q).mpr ⟨hq,hqp⟩)
              (rayTriangle_last_adjacent hTri)] at hRel
            simp [F,hqp]
            rw [← hRel]
            abel
      refine ⟨F,?_⟩
      intro a ha b hb hAdj
      by_cases hap : a = p
      · subst a
        by_cases hbp : b = p
        · subst b
          simp [hDiag p hp]
        · exact hpF b hb hbp hAdj
      · by_cases hbp : b = p
        · subst b
          rw [hAnti p hp a ha (rayAdjacent_symm hAdj),hpF a ha hap (rayAdjacent_symm hAdj)]
          abel
        · simpa [F,hap,hbp] using hf a ((ht a).mpr ⟨ha,hap⟩) b ((ht b).mpr ⟨hb,hbp⟩) hAdj

theorem zeroPoleRayCocycle_exact {A : Type*} [AddCommGroup A] (u : LatticeCharacter) (k : Fin 6)
    (w : Fin 11 → Fin 11 → A)
    (hDiag : ∀ p, zeroPoleBad u k p → w p p = 0)
    (hAnti : ∀ p, zeroPoleBad u k p → ∀ q, zeroPoleBad u k q → rayAdjacent p q → w q p = -w p q)
    (hTriangle : ∀ p, zeroPoleBad u k p → ∀ r, zeroPoleBad u k r → ∀ q, zeroPoleBad u k q →
      rayTriangle p r q → w p r + w r q = w p q) :
    ∃ f : Fin 11 → A, ∀ p, zeroPoleBad u k p → ∀ q, zeroPoleBad u k q →
      rayAdjacent p q → w p q = f q - f p := by
  obtain ⟨s,hc,hs⟩ := zeroPole_exists_collapsingRayList u k
  obtain ⟨f,hf⟩ := zeroPoleCollapse_rayCocycle_exact s 11 hc w
    (fun p hp => hDiag p ((hs p).mp hp))
    (fun p hp q hq hAdj => hAnti p ((hs p).mp hp) q ((hs q).mp hq) hAdj)
    (fun p hp r hr q hq hTri => hTriangle p ((hs p).mp hp) r ((hs r).mp hr) q ((hs q).mp hq) hTri)
  exact ⟨f,fun p hp q hq hAdj => hf p ((hs p).mpr hp) q ((hs q).mpr hq) hAdj⟩

#print axioms zeroPoleRayCocycle_exact

end Mumford.Cubic.Toric
