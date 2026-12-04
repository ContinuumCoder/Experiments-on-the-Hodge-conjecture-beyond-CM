import Mumford.CubicToricRayNerveExact

/-! Degree two of the sparse Čech cochains. A simplex primitive is
corrected along the blocked pairs by aligning the potentials on
individual bad rays. -/

namespace Mumford.Cubic.Toric

noncomputable section
set_option maxHeartbeats 5000000

def zeroPoleAllowsPair (u : LatticeCharacter) (k : Fin 6) (a b : Fin 29) : Prop :=
  ∀ p, zeroPoleBad u k p → ¬ (rayInChart p a ∧ rayInChart p b)

def zeroPoleAllowsTriple (u : LatticeCharacter) (k : Fin 6) (a b c : Fin 29) : Prop :=
  ∀ p, zeroPoleBad u k p → ¬ (rayInChart p a ∧ rayInChart p b ∧ rayInChart p c)

private theorem everyRayInChart (p : Fin 11) : ∃ a : Fin 29, rayInChart p a := by
  revert p
  decide

theorem zeroPole_characterCech_H2_exact {A : Type*} [AddCommGroup A]
    (u : LatticeCharacter) (k : Fin 6) (c : Fin 29 → Fin 29 → Fin 29 → A)
    (hSparse : ∀ a b d, ¬ zeroPoleAllowsTriple u k a b d → c a b d = 0)
    (hClosed : ∀ a b d e, c b d e - c a d e + c a b e - c a b d = 0) :
    ∃ b : Fin 29 → Fin 29 → A, (∀ a d, ¬ zeroPoleAllowsPair u k a d → b a d = 0) ∧
      ∀ a d e, c a d e = b d e - b a e + b a d := by
  classical
  let E (a b : Fin 29) := c 0 a b
  have hE (a b d : Fin 29) : c a b d = E b d - E a d + E a b := by
    have h := hClosed 0 a b d
    change c a b d - E b d + E a d - E a b = 0 at h
    calc
      c a b d = (c a b d - E b d + E a d - E a b) + (E b d - E a d + E a b) := by abel
      _ = _ := by rw [h,zero_add]
  let g (p : Fin 11) (a : Fin 29) := E (everyRayInChart p).choose a
  have hG (p : Fin 11) (hp : zeroPoleBad u k p) (a b : Fin 29)
      (ha : rayInChart p a) (hb : rayInChart p b) : E a b = g p b - g p a := by
    have h0 := hSparse (everyRayInChart p).choose a b (fun h =>
      h p hp ⟨(everyRayInChart p).choose_spec,ha,hb⟩)
    rw [hE] at h0
    have h0' : E a b - g p b + g p a = 0 := h0
    calc
      E a b = (E a b - g p b + g p a) + (g p b - g p a) := by abel
      _ = _ := by rw [h0',zero_add]
  let w (p q : Fin 11) : A :=
    if h : rayAdjacent p q then g p h.choose - g q h.choose else 0
  have hW (p q : Fin 11) (hp : zeroPoleBad u k p) (hq : zeroPoleBad u k q)
      (a : Fin 29) (ha : rayInChart p a) (hb : rayInChart q a) :
      w p q = g p a - g q a := by
    have h : rayAdjacent p q := ⟨a,ha,hb⟩
    dsimp only [w]
    rw [dif_pos h]
    have h1 := hG p hp h.choose a h.choose_spec.1 ha
    have h2 := hG q hq h.choose a h.choose_spec.2 hb
    calc
      g p h.choose - g q h.choose =
          (g p a - g q a) - ((g p a - g p h.choose) - (g q a - g q h.choose)) := by abel
      _ = _ := by rw [← h1,← h2,sub_self,sub_zero]
  obtain ⟨f,hF⟩ := zeroPoleRayCocycle_exact u k w
    (by
      intro p hp
      rw [hW p p hp hp (everyRayInChart p).choose (everyRayInChart p).choose_spec
        (everyRayInChart p).choose_spec,sub_self])
    (by
      intro p hp q hq hAdj
      obtain ⟨a,ha,hb⟩ := hAdj
      rw [hW p q hp hq a ha hb,hW q p hq hp a hb ha]
      abel)
    (by
      intro p hp r hr q hq hTri
      obtain ⟨a,ha,hb,hc⟩ := hTri
      rw [hW p r hp hr a ha hb,hW r q hr hq a hb hc,hW p q hp hq a ha hc]
      abel)
  let R (a : Fin 29) : Prop := ∃ p, zeroPoleBad u k p ∧ rayInChart p a
  let G (a : Fin 29) : A := if h : R a then g h.choose a + f h.choose else 0
  have hAgree (p : Fin 11) (hp : zeroPoleBad u k p) (a : Fin 29) (ha : rayInChart p a) :
      G a = g p a + f p := by
    have h : R a := ⟨p,hp,ha⟩
    dsimp only [G]
    rw [dif_pos h]
    let q := h.choose
    have hq := h.choose_spec.1
    have hqa := h.choose_spec.2
    have hEq := hF p hp q hq ⟨a,ha,hqa⟩
    rw [hW p q hp hq a ha hqa] at hEq
    change g q a + f q = _
    calc
      _ = g p a + f p + ((f q - f p) - (g p a - g q a)) := by abel
      _ = _ := by rw [hEq,sub_self,add_zero]
  refine ⟨fun a d => E a d - (G d - G a),?_,?_⟩
  · intro a d ha
    obtain ⟨p,hp,hpa,hpd⟩ : ∃ p, zeroPoleBad u k p ∧ rayInChart p a ∧ rayInChart p d := by
      by_contra! h
      exact ha (fun p hp hBoth => h p hp hBoth.1 hBoth.2)
    change E a d - (G d - G a) = 0
    rw [hG p hp a d hpa hpd,hAgree p hp a hpa,hAgree p hp d hpd]
    abel
  · intro a d e
    change c a d e = (E d e - (G e - G d)) - (E a e - (G e - G a)) +
      (E a d - (G d - G a))
    rw [hE a d e]
    abel

#print axioms zeroPole_characterCech_H2_exact

theorem zeroPole_laurentCech_H2_exact {A : Type*} [AddCommGroup A]
    (k : Fin 6) (c : Fin 29 → Fin 29 → Fin 29 → LatticeCharacter →₀ A)
    (hSparse : ∀ u a b d, ¬ zeroPoleAllowsTriple u k a b d → c a b d u = 0)
    (hClosed : ∀ a b d e, c b d e - c a d e + c a b e - c a b d = 0) :
    ∃ b : Fin 29 → Fin 29 → LatticeCharacter →₀ A,
      (∀ u a d, ¬ zeroPoleAllowsPair u k a d → b a d u = 0) ∧
      ∀ a d e, c a d e = b d e - b a e + b a d := by
  classical
  let S : Finset LatticeCharacter := Finset.univ.biUnion fun a : Fin 29 =>
    Finset.univ.biUnion fun b : Fin 29 =>
      Finset.univ.biUnion fun d : Fin 29 => (c a b d).support
  have hOutside (u : LatticeCharacter) (h : u ∉ S) (a b d : Fin 29) : c a b d u = 0 := by
    apply Finsupp.notMem_support_iff.mp
    intro hs
    exact h (Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ a,
      Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ b,Finset.mem_biUnion.mpr ⟨d,Finset.mem_univ d,hs⟩⟩⟩)
  have hCoeff (u : LatticeCharacter) := zeroPole_characterCech_H2_exact u k
    (fun a b d => c a b d u) (hSparse u) (fun a b d e => DFunLike.congr_fun (hClosed a b d e) u)
  let v (a d : Fin 29) (u : LatticeCharacter) := if u ∈ S then (hCoeff u).choose a d else 0
  let b (a d : Fin 29) : LatticeCharacter →₀ A := Finsupp.onFinset S (v a d)
    (fun u h => by_contra fun hS => h (if_neg hS))
  refine ⟨b,?_,?_⟩
  · intro u a d h
    change v a d u = 0
    by_cases hu : u ∈ S
    · exact (if_pos hu).trans ((hCoeff u).choose_spec.1 a d h)
    · exact if_neg hu
  · intro a d e
    ext u
    change c a d e u = v d e u - v a e u + v a d u
    by_cases hu : u ∈ S
    · simpa only [v,if_pos hu] using (hCoeff u).choose_spec.2 a d e
    · simp [v,hu,hOutside u hu a d e]

#print axioms zeroPole_laurentCech_H2_exact

end
end Mumford.Cubic.Toric
