import Mumford.CubicToricCechConnectivity

/-! Degree-one exactness of the character Čech complex. Sections in
each chart intersection have one coefficient if all its rays satisfy
the character inequalities, and zero coefficients otherwise. -/

namespace Mumford.Cubic.Toric

private theorem every_ray_in_chart (p : Fin 11) : ∃ a, rayInChart p a := by
  revert p
  decide

def chartAllowsCharacter (u : Fin 5 → ℤ) (k : Fin 5) (a : Fin 29) : Prop :=
  ∀ p, characterBadRay u k p → ¬ rayInChart p a

def overlapAllowsCharacter (u : Fin 5 → ℤ) (k : Fin 5) (a b : Fin 29) : Prop :=
  ∀ p, characterBadRay u k p → ¬ (rayInChart p a ∧ rayInChart p b)

def tripleAllowsCharacter (u : Fin 5 → ℤ) (k : Fin 5) (a b c : Fin 29) : Prop :=
  ∀ p, characterBadRay u k p → ¬ (rayInChart p a ∧ rayInChart p b ∧ rayInChart p c)

/-- A supported degree-one character cocycle has a supported primitive.
The equations are those of the affine chart Čech complex in a single
character and in the four-form component omitting index `k`. -/
theorem characterCech_H1_exact {A : Type*} [AddCommGroup A] (u : Fin 5 → ℤ) (k : Fin 5)
    (e : Fin 29 → Fin 29 → A)
    (he : ∀ a b, ¬ overlapAllowsCharacter u k a b → e a b = 0)
    (hClosed : ∀ a b c, tripleAllowsCharacter u k a b c → e a b + e b c = e a c) :
    ∃ f : Fin 29 → A, (∀ a, ¬ chartAllowsCharacter u k a → f a = 0) ∧
      (∀ a b, e a b = f b - f a) := by
  classical
  have hVan (a b : Fin 29) (p : Fin 11) (hp : characterBadRay u k p)
      (ha : rayInChart p a) (hb : rayInChart p b) : e a b = 0 :=
    he a b (fun H => H p hp ⟨ha,hb⟩)
  have hAdd (a b c : Fin 29) : e a b + e b c = e a c := by
    by_cases h : tripleAllowsCharacter u k a b c
    · exact hClosed a b c h
    · unfold tripleAllowsCharacter at h
      push_neg at h
      obtain ⟨p,hp,ha,hb,hc⟩ := h
      rw [hVan a b p hp ha hb,hVan b c p hp hb hc,hVan a c p hp ha hc,add_zero]
  have hPrimitive (a₀ a b : Fin 29) : e a b = e a₀ b - e a₀ a := by
    rw [← hAdd a₀ a b, add_comm (e a₀ a), add_sub_cancel_right]
  by_cases hBad : ∃ p, characterBadRay u k p
  · obtain ⟨r,hr,hReach⟩ := exists_badRay_root u k hBad
    obtain ⟨a₀,ha₀⟩ := every_ray_in_chart r
    refine ⟨e a₀,?_,hPrimitive a₀⟩
    intro a ha
    unfold chartAllowsCharacter at ha
    push_neg at ha
    obtain ⟨p,hp,hpA⟩ := ha
    have hEq (q : Fin 11) (hPath : Relation.ReflTransGen (badRayStep u k) r q) :
        ∀ c, rayInChart q c → e a₀ c = 0 := by
      induction hPath with
      | refl => exact fun c hc => hVan a₀ c r hr ha₀ hc
      | @tail q s _ hEdge hEq' =>
        intro c hc
        obtain ⟨hq,hs,b,hqb,hsb⟩ := hEdge
        rw [← hAdd a₀ b c,hEq' b hqb,hVan b c s hs hsb hc,add_zero]
    exact hEq p (hReach p hp) a hpA
  · refine ⟨e 0,?_,hPrimitive 0⟩
    intro a ha
    exact (ha (fun p hp => (hBad ⟨p,hp⟩).elim)).elim

#print axioms characterCech_H1_exact

end Mumford.Cubic.Toric
