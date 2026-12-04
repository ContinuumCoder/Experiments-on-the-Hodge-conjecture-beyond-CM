import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic

/-!
# The first levels of a filtered point direct image

This is the algebraic calculation in ambient dimension five from the
formula for the filtered direct image of a point. The decreasing
filtration on the coefficient space is an input. Derivative monomials
are finitely supported, and the coordinate operators lower their indices.
-/

namespace Mumford.PointDirectImage

noncomputable section

abbrev MultiIndex := Fin 5 → ℕ
abbrev DerivativeModule (H : Type*) [Zero H] := MultiIndex →₀ H

def totalDegree (ν : MultiIndex) : ℕ := ∑ i, ν i

@[simp] theorem totalDegree_zero : totalDegree 0 = 0 := by simp [totalDegree]

private theorem totalDegree_pos (ν : MultiIndex) (hν : ν ≠ 0) : 0 < totalDegree ν := by
  obtain ⟨i, hi⟩ : ∃ i : Fin 5, ν i ≠ 0 := by
    by_contra! h
    exact hν (funext h)
  have hle : ν i ≤ totalDegree ν :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

variable {K H : Type*} [Field K] [AddCommGroup H] [Module K H]

/-- The coefficient of `∂^ν` at level `p` lies in `F^(5 + |ν| − p)`. -/
def level (F : ℤ → Submodule K H) (p : ℤ) : Submodule K (DerivativeModule H) where
  carrier := {x | ∀ ν, x ν ∈ F (5 + (totalDegree ν : ℤ) - p)}
  zero_mem' ν := (F _).zero_mem
  add_mem' ha hb ν := by simpa only [Finsupp.add_apply] using (F _).add_mem (ha ν) (hb ν)
  smul_mem' c _ hx ν := by simpa only [Finsupp.smul_apply] using (F _).smul_mem c (hx ν)

theorem level_mono (F : ℤ → Submodule K H) (hF : Antitone F) : Monotone (level F) := by
  intro p q hp x hx ν
  exact hF (sub_le_sub_left hp _) (hx ν)

private theorem single_mem_level (F : ℤ → Submodule K H) (p : ℤ) (ν : MultiIndex) (x : H)
    (hx : x ∈ F (5 + (totalDegree ν : ℤ) - p)) : Finsupp.single ν x ∈ level F p := by
  intro μ
  by_cases h : μ = ν
  · subst μ
    simpa only [Finsupp.single_eq_same] using hx
  · simp [h]

private theorem filtration_zero_of_ge_five (F : ℤ → Submodule K H) (hF : Antitone F)
    (h5 : F 5 = ⊥) {j : ℤ} (hj : 5 ≤ j) {x : H} (hx : x ∈ F j) : x = 0 := by
  have hz := hF hj hx
  rwa [h5, Submodule.mem_bot] at hz

/-- `F_0` of the point direct image is zero when `F^5` is zero. -/
theorem levelZero_eq_bot (F : ℤ → Submodule K H) (hF : Antitone F) (h5 : F 5 = ⊥) :
    level F 0 = ⊥ := by
  apply bot_unique
  intro x hx
  rw [Submodule.mem_bot]
  apply Finsupp.ext
  intro ν
  exact filtration_zero_of_ge_five F hF h5 (j := 5 + (totalDegree ν : ℤ) - 0) (by omega) (hx ν)

theorem levelOne_nonconstant_coefficient_eq_zero (F : ℤ → Submodule K H) (hF : Antitone F)
    (h5 : F 5 = ⊥) (x : level F 1) (ν : MultiIndex) (hν : ν ≠ 0) : (x : DerivativeModule H) ν = 0 := by
  have hdeg := totalDegree_pos ν hν
  exact filtration_zero_of_ge_five F hF h5 (j := 5 + (totalDegree ν : ℤ) - 1) (by omega) (x.property ν)

/-- Evaluation at the constant derivative identifies `F_1` with `F^4`. -/
def levelOneEquiv (F : ℤ → Submodule K H) (hF : Antitone F) (h5 : F 5 = ⊥) :
    level F 1 ≃ₗ[K] F 4 where
  toFun x := ⟨(x : DerivativeModule H) 0, by simpa using x.property 0⟩
  invFun h := ⟨Finsupp.single 0 (h : H), single_mem_level F 1 0 h (by simp [h.property])⟩
  left_inv x := by
    apply Subtype.ext
    apply Finsupp.ext
    intro ν
    by_cases hν : ν = 0
    · subst ν
      simp
    · simp [hν, levelOne_nonconstant_coefficient_eq_zero F hF h5 x ν hν]
  right_inv h := by
    apply Subtype.ext
    simp
  map_add' x y := by
    apply Subtype.ext
    rfl
  map_smul' c x := by
    apply Subtype.ext
    rfl

theorem levelOne_finrank (F : ℤ → Submodule K H) (hF : Antitone F) (h5 : F 5 = ⊥) :
    Module.finrank K (level F 1) = Module.finrank K (F 4) :=
  (levelOneEquiv F hF h5).finrank_eq

private def lowerIndex (i : Fin 5) (ν : MultiIndex) : MultiIndex := Function.update ν i (ν i - 1)

private theorem totalDegree_lowerIndex (i : Fin 5) (ν : MultiIndex) (hi : ν i ≠ 0) :
    totalDegree (lowerIndex i ν) + 1 = totalDegree ν := by
  have herase : ∑ j ∈ Finset.univ.erase i, lowerIndex i ν j = ∑ j ∈ Finset.univ.erase i, ν j := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [lowerIndex, Finset.ne_of_mem_erase hj]
  unfold totalDegree
  rw [← Finset.add_sum_erase Finset.univ (lowerIndex i ν) (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ ν (Finset.mem_univ i), herase]
  simp only [lowerIndex, Function.update_self]
  omega

/-- Multiplication by the coordinate at the point acts on derivative
monomials as `x_i ∂^ν = -ν_i ∂^(ν-e_i)`. -/
def coordinateAction (i : Fin 5) : DerivativeModule H →ₗ[K] DerivativeModule H :=
  Finsupp.lsum K fun ν => (Finsupp.lsingle (lowerIndex i ν)).comp
    ((-(ν i : K)) • (LinearMap.id : H →ₗ[K] H))

theorem coordinateAction_single (i : Fin 5) (ν : MultiIndex) (x : H) :
    coordinateAction (K := K) i (Finsupp.single ν x) =
      Finsupp.single (lowerIndex i ν) ((-(ν i : K)) • x) := by
  rw [coordinateAction, Finsupp.lsum_single]
  rfl

/-- A coordinate lowers the filtration index by one, since every nonzero
term in the action lowers total derivative degree by one. -/
theorem coordinateAction_mem_previousLevel (F : ℤ → Submodule K H) (p : ℤ) (i : Fin 5)
    (x : level F p) : coordinateAction (K := K) i (x : DerivativeModule H) ∈ level F (p - 1) := by
  rw [coordinateAction, Finsupp.lsum_apply]
  apply Submodule.sum_mem
  intro ν _
  change Finsupp.single (lowerIndex i ν) ((-(ν i : K)) • (x : DerivativeModule H) ν) ∈ level F (p - 1)
  by_cases hi : ν i = 0
  · simp [hi]
  · apply single_mem_level
    have hd := totalDegree_lowerIndex i ν hi
    have hindex : 5 + (totalDegree (lowerIndex i ν) : ℤ) - (p - 1) = 5 + (totalDegree ν : ℤ) - p := by
      omega
    rw [hindex]
    exact (F _).smul_mem _ (x.property ν)

/-- Every coordinate vanishing at the point annihilates the first level. -/
theorem coordinateAction_levelOne_eq_zero (F : ℤ → Submodule K H) (hF : Antitone F)
    (h5 : F 5 = ⊥) (i : Fin 5) (x : level F 1) :
    coordinateAction (K := K) i (x : DerivativeModule H) = 0 := by
  have h := coordinateAction_mem_previousLevel F 1 i x
  rw [sub_self, levelZero_eq_bot F hF h5, Submodule.mem_bot] at h
  exact h

end

end Mumford.PointDirectImage
