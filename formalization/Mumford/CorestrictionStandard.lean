import Mumford.CorestrictionNorm

/-! # The standard module of a split corestriction

Once the split algebra has been identified with a full matrix algebra,
its two unital actions in the standard dimension are intertwined by a
linear equivalence. The proof uses a single column of matrix units.
-/

namespace Mumford.CorestrictionNorm

open Matrix Module

noncomputable section

variable {K ι V W : Type*} [Field K] [Fintype ι] [DecidableEq ι]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nontrivial V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Nontrivial W]

private def matrixColumn (j₀ : ι) : (ι → K) →ₗ[K] Matrix ι ι K where
  toFun x := .of (fun i j => if j = j₀ then x i else 0)
  map_add' x y := by
    ext i j
    by_cases h : j = j₀ <;> simp [h]
  map_smul' a x := by
    ext i j
    by_cases h : j = j₀ <;> simp [h]

private theorem matrixColumn_mulVec (j₀ : ι) (M : Matrix ι ι K) (x : ι → K) :
    matrixColumn j₀ (M.mulVec x) = M * matrixColumn j₀ x := by
  ext i j
  by_cases h : j = j₀ <;> simp [matrixColumn, Matrix.mul_apply, Matrix.mulVec, dotProduct, h]

private theorem matrixUnit_mul_column (j₀ i : ι) (x : ι → K) :
    Matrix.single j₀ i 1 * matrixColumn j₀ x = x i • Matrix.single j₀ j₀ 1 := by
  ext a b
  by_cases ha : a = j₀
  · subst a
    by_cases hb : b = j₀ <;> simp [matrixColumn, hb, Ne.symm]
  · simp [Matrix.mul_apply, Matrix.single, ha, Ne.symm]

/-- Every unital action of a matrix algebra on a module of the standard
dimension is equivalent to the usual action on column vectors. -/
theorem exists_standardMatrixActionEquiv (ρ : Matrix ι ι K →ₐ[K] End K V)
    (j₀ : ι) (hV : finrank K V = Fintype.card ι) :
    ∃ e : (ι → K) ≃ₗ[K] V, ∀ (M : Matrix ι ι K) (x : ι → K), e (M.mulVec x) = ρ M (e x) := by
  obtain ⟨w, hw, hfixed, _⟩ := exists_matrixUnit_line ρ.toRingHom j₀ hV
  change ρ (Matrix.single j₀ j₀ 1) w = w at hfixed
  let f : (ι → K) →ₗ[K] V :=
    { toFun := fun x => ρ (matrixColumn j₀ x) w
      map_add' := by simp
      map_smul' := by simp }
  have hzero (x : ι → K) (hx : f x = 0) : x = 0 := by
    ext i
    have hv : x i • w = 0 := calc
      x i • w = ρ (x i • Matrix.single j₀ j₀ 1) w := by
        rw [map_smul, LinearMap.smul_apply, hfixed]
      _ = ρ (Matrix.single j₀ i 1 * matrixColumn j₀ x) w := by rw [matrixUnit_mul_column]
      _ = ρ (Matrix.single j₀ i 1) (f x) := by rw [map_mul]; rfl
      _ = 0 := by rw [hx, map_zero]
    exact (smul_eq_zero.mp hv).resolve_right hw
  have hinj : Function.Injective f := LinearMap.ker_eq_bot.mp (by
    apply le_antisymm _ bot_le
    intro x hx
    exact hzero x (LinearMap.mem_ker.mp hx))
  let e := LinearEquiv.ofInjectiveOfFinrankEq f hinj
    ((Module.finrank_fintype_fun_eq_card K).trans hV.symm)
  refine ⟨e, fun M x => ?_⟩
  change f (M.mulVec x) = ρ M (f x)
  simp only [f, LinearMap.coe_mk, AddHom.coe_mk, matrixColumn_mulVec, map_mul, Module.End.mul_apply]

/-- The two standard-dimensional modules of the split corestriction
are isomorphic through a map intertwining its entire matrix algebra. -/
theorem exists_equiv_of_splitMatrixActions
    (ρ : Matrix ι ι K →ₐ[K] End K V) (σ : Matrix ι ι K →ₐ[K] End K W)
    (j₀ : ι) (hV : finrank K V = Fintype.card ι) (hW : finrank K W = Fintype.card ι) :
    ∃ e : V ≃ₗ[K] W, ∀ (M : Matrix ι ι K) (x : V), e (ρ M x) = σ M (e x) := by
  obtain ⟨e, he⟩ := exists_standardMatrixActionEquiv ρ j₀ hV
  obtain ⟨g, hg⟩ := exists_standardMatrixActionEquiv σ j₀ hW
  refine ⟨e.symm.trans g, fun M x => ?_⟩
  obtain ⟨v, rfl⟩ := e.surjective x
  simp [← he M v, hg]

end

end Mumford.CorestrictionNorm
