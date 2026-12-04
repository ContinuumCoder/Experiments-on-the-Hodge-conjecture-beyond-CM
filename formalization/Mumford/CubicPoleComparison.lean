import Mumford.CubicGlobalJets
import Mumford.PointDirectImage

/-! # Vanishing of the global odd numerator from the point comparisons

This is the algebraic implication used after the filtered de Rham
comparison in §2.3. Each point map has the first filtered piece of the
explicit direct-image model as its target. The comparison with the
intersection complex, strictness, and annihilation for the point maps
are hypotheses of this implication.
-/

namespace Mumford.Cubic

noncomputable section

open PointDirectImage

variable {K : Type*} [Field K]

section Monodromy

variable {H : Type*} [AddCommGroup H] [Module K H]

/-- The quotient filtration after the `(-1)` Tate twist. -/
def monodromyQuotientFiltration (F : ℤ → Submodule K H) (N : Module.End K H) (p : ℤ) :
    Submodule K (H ⧸ N.range) := (F (p - 1)).map N.range.mkQ

theorem monodromyQuotientFiltration_antitone (F : ℤ → Submodule K H) (N : Module.End K H)
    (hF : Antitone F) : Antitone (monodromyQuotientFiltration F N) := by
  intro p q hpq
  exact Submodule.map_mono (hF (sub_le_sub_right hpq 1))

theorem monodromyQuotientFiltration_five {F : ℤ → Submodule K H} (N : Module.End K H)
    (h4 : F 4 = ⊥) : monodromyQuotientFiltration F N 5 = ⊥ := by
  unfold monodromyQuotientFiltration
  rw [show (5 : ℤ) - 1 = 4 by decide, h4, Submodule.map_bot]

/-- The fourth filtered piece of the cokernel retains the third filtered
piece before twisting. Strictness identifies its intersection with the
image of monodromy with the image of the vanishing fourth piece. -/
def monodromyQuotientFiltration_fourEquiv {F : ℤ → Submodule K H} (N : Module.End K H)
    (h4 : F 4 = ⊥) (hstrict : N.range ⊓ F 3 = (F 4).map N) :
    F 3 ≃ₗ[K] monodromyQuotientFiltration F N 4 := by
  let Q := N.range.mkQ
  have hlevel : monodromyQuotientFiltration F N 4 = (F 3).map Q := rfl
  let L : F 3 →ₗ[K] monodromyQuotientFiltration F N 4 :=
    (Q.comp (F 3).subtype).codRestrict _ (fun v => hlevel ▸ Submodule.mem_map_of_mem v.property)
  refine LinearEquiv.ofBijective L ⟨?_, ?_⟩
  · apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro v hv
    have hzero : Q v = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hv)
    have hin : (v : H) ∈ N.range := (Submodule.Quotient.mk_eq_zero _).mp hzero
    have h := (show (v : H) ∈ N.range ⊓ F 3 from ⟨hin, v.property⟩)
    rw [hstrict, h4, Submodule.map_bot] at h
    change v = 0
    apply Subtype.ext
    change (v : H) = 0
    simpa only [Submodule.mem_bot] using h
  · intro v
    have hv : (v : H ⧸ N.range) ∈ (F 3).map Q := by
      rw [← hlevel]
      exact v.property
    obtain ⟨x, hx, he⟩ := Submodule.mem_map.mp hv
    refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
    change Q x = (v : H ⧸ N.range)
    exact he

end Monodromy

theorem pointLevelOne_kernel_of_annihilation {H : Type*} [AddCommGroup H] [Module K H]
    (F : ℤ → Submodule K H) (hF : Antitone F) (h5 : F 5 = ⊥)
    [FiniteDimensional K (F 4)] (h4 : Module.finrank K (F 4) = 4)
    (q : originIdeal K →ₗ[K] level F 1) (hq : Function.Surjective q)
    (hz : q (coveringLinearCoordinate K) = 0)
    (hsq : ∀ a : originIdeal K, (a : JetPolynomial K) ∈ originIdeal K ^ 2 → q a = 0) :
    q.ker = jetVanishingSubmodule K := by
  let : FiniteDimensional K (level F 1) :=
    FiniteDimensional.of_injective (levelOneEquiv F hF h5).toLinearMap
      (levelOneEquiv F hF h5).injective
  exact kernel_eq_jetVanishing_of_surjective q hq
    (jetVanishingSubmodule_le_ker_of_annihilation q hz hsq) ((levelOne_finrank F hF h5).trans h4)

/-- In the point comparison, the kernel is the first-jet ideal once the
Milnor monodromy filtration and surjective numerator map have the stated
properties. The size of the cokernel's filtered piece follows from strictness. -/
theorem pointLevelOne_kernel_of_monodromy {H : Type*} [AddCommGroup H] [Module K H]
    (F : ℤ → Submodule K H) (N : Module.End K H) (hF : Antitone F) (h4 : F 4 = ⊥)
    [FiniteDimensional K (F 3)] (h3 : Module.finrank K (F 3) = 4)
    (hstrict : N.range ⊓ F 3 = (F 4).map N)
    (q : originIdeal K →ₗ[K] level (monodromyQuotientFiltration F N) 1)
    (hq : Function.Surjective q) (hz : q (coveringLinearCoordinate K) = 0)
    (hsq : ∀ a : originIdeal K, (a : JetPolynomial K) ∈ originIdeal K ^ 2 → q a = 0) :
    q.ker = jetVanishingSubmodule K := by
  let G := monodromyQuotientFiltration F N
  let e := monodromyQuotientFiltration_fourEquiv N h4 hstrict
  let : FiniteDimensional K (G 4) := FiniteDimensional.of_surjective e.toLinearMap e.surjective
  exact pointLevelOne_kernel_of_annihilation G (monodromyQuotientFiltration_antitone F N hF)
    (monodromyQuotientFiltration_five N h4) (e.finrank_eq.symm.trans h3) q hq hz hsq

/-- Under the two point comparisons, a globally regular odd numerator
which lies in their kernels vanishes identically. -/
theorem global_odd_numerator_eq_zero_of_point_maps [CharZero K] {H : Fin 2 → Type*}
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]
    (F : ∀ i, ℤ → Submodule K (H i)) (hF : ∀ i, Antitone (F i)) (h5 : ∀ i, F i 5 = ⊥)
    [∀ i, FiniteDimensional K (F i 4)] (h4 : ∀ i, Module.finrank K (F i 4) = 4)
    (q : ∀ i, originIdeal K →ₗ[K] level (F i) 1) (hq : ∀ i, Function.Surjective (q i))
    (hz : ∀ i, q i (coveringLinearCoordinate K) = 0)
    (hsq : ∀ i (a : originIdeal K), (a : JetPolynomial K) ∈ originIdeal K ^ 2 → q i a = 0)
    (A B C D E : Polynomial K) (hregular : globalDoublePoleTransition A B C D E)
    (hodd : ∀ z : K, -(A + Polynomial.C (-z) * E) = -(A + Polynomial.C z * E))
    {h₁ : K} (hne : h₁ ≠ 0)
    (m₀ : translatedGlobalNumerator A B C D 0 0 0 0 ∈ originIdeal K)
    (m₁ : translatedGlobalNumerator A B C D h₁ 1 0 (-1) ∈ originIdeal K)
    (h₀ : q 0 ⟨_, m₀⟩ = 0) (h₁jet : q 1 ⟨_, m₁⟩ = 0) (x b f z : K) :
    A + Polynomial.C x * B + Polynomial.C b * C + Polynomial.C f * D + Polynomial.C z * E = 0 := by
  have ker (i : Fin 2) : (q i).ker = jetVanishingSubmodule K :=
    pointLevelOne_kernel_of_annihilation (F i) (hF i) (h5 i) (h4 i) (q i) (hq i) (hz i) (hsq i)
  have hm₀ : (⟨_, m₀⟩ : originIdeal K) ∈ jetVanishingSubmodule K := ker 0 ▸ LinearMap.mem_ker.mpr h₀
  have hm₁ : (⟨_, m₁⟩ : originIdeal K) ∈ jetVanishingSubmodule K := ker 1 ▸ LinearMap.mem_ker.mpr h₁jet
  exact regularOddPoleNumerator_eq_zero A B C D E hregular hodd hne hm₀ hm₁ x b f z

end

end Mumford.Cubic
