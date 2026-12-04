import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.Tactic

/-! # Extracting a supporting Newton weight from logarithmic limits -/

namespace Mumford.Cubic

open Filter Set
open scoped Topology

noncomputable section

set_option maxHeartbeats 800000

/-- The real dot product of an exponent difference with a weight. -/
def exponentDot {ι : Type*} [Fintype ι] (a x : ι → ℝ) : ℝ :=
  ∑ i, a i * x i

private def exponentLinear {ι : Type*} [Fintype ι] (a : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun := exponentDot a
  map_add' x y := by simp [exponentDot, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [exponentDot, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

private theorem sub_eventually_pos_of_divergent {f g : ℕ → ℝ} {b : ℝ}
    (hf : Tendsto f atTop atTop) (hg : Tendsto g atTop (𝓝 b)) :
    ∀ᶠ n in atTop, 0 < f n - g n := by
  have h₁ : ∀ᶠ n in atTop, b + 1 ≤ f n := (tendsto_atTop.1 hf) _
  have h₂ : ∀ᶠ n in atTop, g n < b + 1 := hg.eventually (Iio_mem_nhds (by linarith))
  filter_upwards [h₁,h₂] with n h₁n h₂n
  linarith

/-- Subtracting a convergent correction from the log-moduli makes precisely
the bounded exponent differences vanish. The other differences and every
coordinate remain eventually positive. The limiting correction retains
the actual limits of the bounded differences. -/
theorem exists_logarithmic_face_correction
    {ι J : Type*} [Fintype ι] [Fintype J]
    (difference : J → ι → ℝ) (face : Set J) (logarithms : ℕ → ι → ℝ)
    (limits : face → ℝ)
    (hcoords : ∀ i, Tendsto (fun n => logarithms n i) atTop atTop)
    (hface : ∀ j : face, Tendsto (fun n => exponentDot (difference j) (logarithms n)) atTop (𝓝 (limits j)))
    (hoff : ∀ j ∉ face, Tendsto (fun n => exponentDot (difference j) (logarithms n)) atTop atTop) :
    ∃ (correction : ℕ → ι → ℝ) (limit : ι → ℝ),
      Tendsto correction atTop (𝓝 limit) ∧
      (∀ j : face, exponentDot (difference j) limit = limits j) ∧
      (∀ n (j : face), exponentDot (difference j) (logarithms n - correction n) = 0) ∧
      ∀ᶠ n in atTop, (∀ i, 0 < logarithms n i - correction n i) ∧
        ∀ j ∉ face, 0 < exponentDot (difference j) (logarithms n - correction n) := by
  classical
  let : Fintype face := Fintype.ofFinite face
  let F : (ι → ℝ) →ₗ[ℝ] (face → ℝ) := LinearMap.pi (fun j : face => exponentLinear (difference j))
  have hF : Tendsto (fun n => F (logarithms n)) atTop (𝓝 limits) := tendsto_pi_nhds.2 hface
  have hcl : IsClosed (LinearMap.range F : Set (face → ℝ)) :=
    (LinearMap.range F).closed_of_finiteDimensional
  have hlim : limits ∈ LinearMap.range F :=
    hcl.mem_of_tendsto hF (Eventually.of_forall fun n => ⟨logarithms n, rfl⟩)
  let limitInRange : LinearMap.range F := ⟨limits, hlim⟩
  obtain ⟨lifting, hlifting⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  have hsplit : ∀ y : LinearMap.range F, F.rangeRestrict (lifting y) = y := LinearMap.congr_fun hlifting
  let v (n : ℕ) := lifting (F.rangeRestrict (logarithms n))
  let v₀ := lifting limitInRange
  have hvRange : Tendsto (fun n => F.rangeRestrict (logarithms n)) atTop (𝓝 limitInRange) :=
    tendsto_subtype_rng.mpr hF
  have hv : Tendsto v atTop (𝓝 v₀) := (lifting.continuous_of_finiteDimensional.tendsto limitInRange).comp hvRange
  refine ⟨v,v₀,hv,fun j => ?_,fun n j => ?_, ?_⟩
  · exact congrFun (congrArg Subtype.val (hsplit limitInRange)) j
  · have he : F (v n) = F (logarithms n) := congrArg Subtype.val (hsplit (F.rangeRestrict (logarithms n)))
    have hz : F (logarithms n - v n) = 0 := by rw [map_sub, he, sub_self]
    exact congrFun hz j
  have hpositive (i : ι) : ∀ᶠ n in atTop, 0 < logarithms n i - v n i :=
    sub_eventually_pos_of_divergent (hcoords i) ((tendsto_pi_nhds.mp hv) i)
  have hgreater (j : J) : ∀ᶠ n in atTop, j ∉ face →
      0 < exponentDot (difference j) (logarithms n - v n) := by
    by_cases hj : j ∈ face
    · exact Eventually.of_forall fun _ hn => (hn hj).elim
    · let f := exponentLinear (difference j)
      have ht : Tendsto (fun n => f (v n)) atTop (𝓝 (f v₀)) := (f.continuous_of_finiteDimensional.tendsto v₀).comp hv
      filter_upwards [sub_eventually_pos_of_divergent (hoff j hj) ht] with n hn _
      change 0 < f (logarithms n - v n)
      rw [map_sub]
      exact hn
  exact (eventually_all.mpr hpositive).and (eventually_all.mpr hgreater)

#print axioms exists_logarithmic_face_correction

end

end Mumford.Cubic
