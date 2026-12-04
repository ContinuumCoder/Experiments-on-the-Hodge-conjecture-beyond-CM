import Mumford.ComplexFixedField
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Rational equations for invariant complex coordinate subspaces -/

namespace Mumford.ComplexLinearDescent

open Module Mumford.ComplexFixedField

noncomputable section

variable {ι : Type*} [Fintype ι]

private def coordinate (V : Submodule ℂ (ι → ℂ)) (i : ι) : Module.Dual ℂ V :=
  (LinearMap.proj i).comp V.subtype

private theorem span_coordinates (V : Submodule ℂ (ι → ℂ)) :
    Submodule.span ℂ (Set.range (coordinate V)) = ⊤ := by
  let D := Submodule.span ℂ (Set.range (coordinate V))
  have hD : D.dualCoannihilator = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    rw [Submodule.mem_bot]
    apply Subtype.ext
    funext i
    exact (Submodule.mem_dualCoannihilator x).mp hx _ (Submodule.subset_span (Set.mem_range_self i))
  have h := congrArg (fun P : Submodule ℂ V => P.dualAnnihilator) hD
  rw [Subspace.dualCoannihilator_dualAnnihilator_eq, Submodule.dualAnnihilator_bot] at h
  exact h

/-- Select ambient coordinates whose restriction is a linear equivalence
on the entire complex coordinate subspace. -/
theorem exists_coordinate_equiv (V : Submodule ℂ (ι → ℂ)) :
    ∃ (n : ℕ) (p : Fin n → ι) (e : V ≃ₗ[ℂ] (Fin n → ℂ)), ∀ x j, e x j = x.val (p j) := by
  classical
  let D := Submodule.span ℂ (Set.range (coordinate V))
  let n := Module.finrank ℂ D
  obtain ⟨b, hb, hspan, _⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range (coordinate V))
  choose p hp using hb
  let f : V →ₗ[ℂ] (Fin n → ℂ) := LinearMap.pi fun j => coordinate V (p j)
  have htotal : Submodule.span ℂ (Set.range b) = ⊤ := hspan.trans (span_coordinates V)
  have hi : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro x hx
    rw [Submodule.mem_bot]
    have he : ∀ φ : Module.Dual ℂ V, φ x = 0 := by
      let v := Module.Dual.eval ℂ V x
      have hle : Submodule.span ℂ (Set.range b) ≤ v.ker := by
        apply Submodule.span_le.mpr
        rintro _ ⟨j, rfl⟩
        have hj := congrFun (LinearMap.mem_ker.mp hx) j
        change coordinate V (p j) x = 0 at hj
        rw [hp j] at hj
        exact hj
      intro φ
      exact hle (htotal ▸ Submodule.mem_top)
    exact (Module.forall_dual_apply_eq_zero_iff ℂ x).mp he
  have hn : Module.finrank ℂ V = Module.finrank ℂ (Fin n → ℂ) := by
    have hd : D = ⊤ := span_coordinates V
    have hn' : n = Module.finrank ℂ V := by
      dsimp [n]
      rw [hd, finrank_top, Subspace.dual_finrank_eq]
    simpa [Module.finrank_pi] using hn'.symm
  let e := LinearEquiv.ofBijective f ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hn).mp hi⟩
  exact ⟨n, p, e, fun _ _ => rfl⟩

/-- A complex linear subspace stable under all coefficient automorphisms
over `ℚ` has linear defining equations over `ℚ`. The displayed equations
express each coordinate in terms of the independent coordinate positions. -/
theorem exists_rational_coordinate_equations (V : Submodule ℂ (ι → ℂ))
    (hV : ∀ (σ : ℂ ≃ₐ[ℚ] ℂ) (x : ι → ℂ), x ∈ V → (fun i => σ (x i)) ∈ V) :
    ∃ (n : ℕ) (p : Fin n → ι) (c : Fin n → ι → ℚ), ∀ x : ι → ℂ,
      x ∈ V ↔ ∀ i, x i = ∑ j, algebraMap ℚ ℂ (c j i) * x (p j) := by
  classical
  obtain ⟨n, p, e, he⟩ := exists_coordinate_equiv V
  let w (j : Fin n) : V := e.symm (Pi.single j 1)
  have hw (σ : ℂ ≃ₐ[ℚ] ℂ) (j : Fin n) : ∀ i, σ ((w j).val i) = (w j).val i := by
    let y : V := ⟨fun i => σ ((w j).val i), hV σ _ (w j).property⟩
    have hy : y = w j := by
      apply e.injective
      funext k
      have hk : (w j).val (p k) = (Pi.single j 1 : Fin n → ℂ) k := by
        rw [← he (w j) k]
        exact congrFun (e.apply_symm_apply _) k
      rw [he, he]
      change σ ((w j).val (p k)) = (w j).val (p k)
      rw [hk]
      by_cases h : k = j <;> simp [h, Pi.single_eq_of_ne]
    intro i
    exact congrArg (fun z : V => z.val i) hy
  have hq (j : Fin n) (i : ι) : ∃ q : ℚ, algebraMap ℚ ℂ q = (w j).val i :=
    (mem_ratRange_iff_fixed _).2 (fun σ => hw σ j i)
  choose c hc using hq
  refine ⟨n, p, c, fun x => ?_⟩
  let y : V := ∑ j, x (p j) • w j
  have hy (i : ι) : y.val i = ∑ j, algebraMap ℚ ℂ (c j i) * x (p j) := by
    change (V.subtype y) i = _
    simp only [y, map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [hc, mul_comm]
    rfl
  constructor
  · intro hx
    have hxy : (⟨x, hx⟩ : V) = y := by
      apply e.injective
      funext k
      rw [he (⟨x, hx⟩ : V) k]
      change x (p k) = (e (∑ j, x (p j) • w j)) k
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w,
        LinearEquiv.apply_symm_apply]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne (Ne.symm hj)]
      · simp
    intro i
    exact (congrArg (fun z : V => z.val i) hxy).trans (hy i)
  · intro hx
    have hxy : x = y.val := funext fun i => (hx i).trans (hy i).symm
    simpa only [hxy] using y.property

#print axioms exists_rational_coordinate_equations

end

end Mumford.ComplexLinearDescent
