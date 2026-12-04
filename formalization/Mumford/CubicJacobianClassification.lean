import Mumford.CubicJacobianCertificates

/-!
# Singular points on the charts listed in Lemma 2.2

The polynomial combinations certify the fourth-power and unit memberships
asserted in the table. These corollaries extract the singular points on its
normalized charts directly from those memberships.
-/

namespace Mumford.Cubic

variable {K : Type*} [Field K] [CharZero K]

theorem finiteJacobian_e_one_iff (h b f x z : K) (hx : x = 0 ∨ x = 1) :
    FiniteJacobianVanishing ![h, 1, b, f, x, z] ↔
      (x = 0 ∧ z = 0 ∧ h = 0 ∧ b = 0 ∧ f = 0) ∨
      (x = 1 ∧ z = 0 ∧ h = -5 ∧ b = 0 ∧ f = -1) := by
  constructor
  · intro hs
    have hz := finiteChart_z_eq_zero h 1 b f x z one_ne_zero hs
    subst z
    rcases hx with rfl | rfl
    · exact Or.inl ⟨rfl, rfl, chart_x0_point h b f hs⟩
    · exact Or.inr ⟨rfl, rfl, chart_x1_point h b f hs⟩
  · rintro (⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩)
    · exact jacobian_o0
    · exact jacobian_o1

theorem finiteJacobian_e_zero_nonsingular (h b f x z : K)
    (hc : b = 1 ∨ f = 1 ∨ x = 1 ∨ (b = 0 ∧ f = 0 ∧ x = 0 ∧ z ≠ 0)) :
    ¬ FiniteJacobianVanishing ![h, 0, b, f, x, z] := by
  intro hs
  have he := finiteJacobian_boundary h b f x z hs
  rcases hc with hb | hf | hx | ⟨hb, hf, hx, hz⟩
  · subst b
    exact chart_e0b_empty h f x he
  · subst f
    exact chart_e0f_empty h b x he
  · subst x
    exact chart_e0X_empty h b f he
  · subst b f x
    exact finiteBoundary_remaining_smooth h z hz hs

theorem infinityJacobian_k_zero_nonsingular (e b f x z : K)
    (hc : e = 1 ∨ b = 1 ∨ f = 1 ∨ x = 1 ∨ z = 1) :
    ¬ InfinityJacobianVanishing ![0, e, b, f, x, z] := by
  intro hs
  rcases hc with he | hb | hf | hx | hz
  · subst e
    have hz := infinityChart_z_eq_zero 0 1 b f x z one_ne_zero hs
    subst z
    exact chart_i0e1_empty b f x hs
  · subst b
    exact chart_i0b_empty e f x z hs
  · subst f
    exact chart_i0f_empty e b x z hs
  · subst x
    exact chart_i0X_empty e b f z hs
  · subst z
    exact chart_i0z_empty e b f x hs

end Mumford.Cubic
