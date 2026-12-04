import Mathlib

/-! # Faithful representations in the degree of a finite field product -/

namespace Mumford.EtaleRegularRepresentation

open Module

noncomputable section

variable {k U : Type*} [Field k] [AddCommGroup U] [Module k U] [FiniteDimensional k U]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A faithful representation of a finite product of finite field
extensions, in dimension equal to that product, is its regular module.
A cyclic vector is obtained by selecting one nonzero vector in each
primitive idempotent summand. -/
theorem exists_fieldProduct_regularModel (E : ι → Type*) [∀ i, Field (E i)]
    [∀ i, Algebra k (E i)] [∀ i, FiniteDimensional k (E i)]
    (ρ : (∀ i, E i) →ₐ[k] Module.End k U) (hρ : Function.Injective ρ)
    (hdim : Module.finrank k U = Module.finrank k (∀ i, E i)) :
    ∃ e : U ≃ₗ[k] (∀ i, E i), ∀ a x, e (ρ a x) = a * e x := by
  let c (i : ι) : ∀ j, E j := Pi.single i 1
  have hR (i : ι) : ρ (c i) ≠ 0 := by
    intro h
    have hc := hρ (h.trans (map_zero ρ).symm)
    have hz : (1 : E i) = 0 := by simpa [c] using congrFun hc i
    exact one_ne_zero hz
  have hU (i : ι) : ∃ x : U, ρ (c i) x ≠ 0 := by
    by_contra! h
    apply hR i
    exact LinearMap.ext h
  choose x hx using hU
  let y (i : ι) := ρ (c i) (x i)
  let v := ∑ i, y i
  have hproj (i : ι) : ρ (c i) v = y i := by
    rw [show v = ∑ j, y j from rfl, map_sum, Finset.sum_eq_single i]
    · have h : c i * c i = c i := by
        funext j
        by_cases h : j = i
        · subst j
          simp [c]
        · simp [c, Pi.single_eq_of_ne h]
      change ((ρ (c i)) * (ρ (c i))) (x i) = _
      rw [← map_mul, h]
    · intro j _ hji
      have h : c i * c j = 0 := by
        funext a
        by_cases ha : a = i
        · subst a
          simp [c, Pi.single_eq_of_ne (Ne.symm hji)]
        · simp [c, Pi.single_eq_of_ne ha]
      change ((ρ (c i)) * (ρ (c j))) (x j) = 0
      rw [← map_mul, h, map_zero, LinearMap.zero_apply]
    · simp
  let f : (∀ i, E i) →ₗ[k] U := (LinearMap.applyₗ' k v).comp ρ.toLinearMap
  have hker (a : ∀ i, E i) (ha : f a = 0) : a = 0 := by
    funext i
    change a i = 0
    by_contra hn
    let b : ∀ j, E j := Pi.single i (a i)⁻¹
    have hba : b * a = c i := by
      funext j
      by_cases h : j = i
      · subst j
        simp [b, c, inv_mul_cancel₀ hn]
      · simp [b, c, Pi.single_eq_of_ne h]
    change ρ a v = 0 at ha
    have h := congrArg (fun w : U => ρ b w) ha
    change (ρ b * ρ a) v = ρ b 0 at h
    rw [← map_mul, hba, hproj, map_zero] at h
    exact hx i h
  have hi : Function.Injective f := LinearMap.ker_eq_bot.mp (by
    apply le_antisymm _ bot_le
    intro a ha
    exact hker a (LinearMap.mem_ker.mp ha))
  let e := LinearEquiv.ofInjectiveOfFinrankEq f hi hdim.symm
  refine ⟨e.symm, fun a u => ?_⟩
  obtain ⟨b, rfl⟩ := e.surjective u
  apply e.injective
  rw [e.apply_symm_apply, e.symm_apply_apply]
  change (ρ a * ρ b) v = ρ (a * b) v
  rw [map_mul]

#print axioms exists_fieldProduct_regularModel

end

end Mumford.EtaleRegularRepresentation
