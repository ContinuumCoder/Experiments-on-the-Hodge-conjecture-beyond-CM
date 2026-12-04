import Mumford.CubicJetComparison

/-!
# Finite-dimensional steps in the local point filtration

The calculation of the spectrum multiplicities is used here for the
unipotent part. The two comparison statements use, respectively,
strictness of the filtration and the surjection from local numerators
to the four-dimensional point term as explicit hypotheses.
-/

namespace Mumford.Cubic

noncomputable section

/-- Spectral numbers with eigenvalue one, in the range contributing at level `p`. -/
def unipotentSpectrumAtLevel (p : ℕ) : List ℕ :=
  sumSpectrum.filter fun n => n % 4 = 0 ∧ n ≤ 4 * (5 - p)

theorem unipotentSpectrumAtLevel_four : unipotentSpectrumAtLevel 4 = [] := by decide

theorem unipotentSpectrumAtLevel_three : unipotentSpectrumAtLevel 3 = [8, 8, 8, 8] := by decide

section FilteredCokernel

variable {K V W : Type*} [Field K] [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W]

def strict_cokernel_level_equiv (N : V →ₗ[K] W) (S : Submodule K V) (T : Submodule K W)
    (hstrict : T ⊓ N.range = S.map N) (hS : S = ⊥) :
    T ≃ₗ[K] T.map N.range.mkQ := by
  let q := N.range.mkQ.comp T.subtype
  have hker : q.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro y hy
    have hmem : (y : W) ∈ N.range := (Submodule.Quotient.mk_eq_zero N.range).mp hy
    have hz : (y : W) ∈ T ⊓ N.range := ⟨y.property, hmem⟩
    rw [hstrict, hS, Submodule.map_bot, Submodule.mem_bot] at hz
    exact Subtype.ext hz
  let eqRange := LinearEquiv.ofInjective q (LinearMap.ker_eq_bot.mp hker)
  have hr : q.range = T.map N.range.mkQ := by
    dsimp only [q]
    rw [LinearMap.range_comp, Submodule.range_subtype]
  exact eqRange.trans (LinearEquiv.ofEq _ _ hr)

end FilteredCokernel

section PointSurjection

open MvPolynomial

variable {K Q : Type*} [Field K] [AddCommGroup Q] [Module K Q] [FiniteDimensional K Q]

/-- The linear covering coordinate, viewed as an element of the maximal ideal. -/
def coveringLinearCoordinate (K : Type*) [Field K] : originIdeal K :=
  ⟨X (Fin.last 4), by simp [coeff_X]⟩

omit [FiniteDimensional K Q] in
theorem jetVanishingSubmodule_le_ker_of_annihilation
    (q : originIdeal K →ₗ[K] Q)
    (hz : q (coveringLinearCoordinate K) = 0)
    (hsq : ∀ f : originIdeal K, (↑f : JetPolynomial K) ∈ (originIdeal K) ^ 2 → q f = 0) :
    jetVanishingSubmodule K ≤ q.ker := by
  intro f hf
  change (↑f : JetPolynomial K) ∈
    Ideal.span {X (Fin.last 4)} ⊔ (originIdeal K) ^ 2 at hf
  obtain ⟨a, b, hb, hfun⟩ := Ideal.mem_span_singleton_sup.mp hf
  let g := (a - C (a.coeff 0)) * X (Fin.last 4) + b
  have hm : a - C (a.coeff 0) ∈ originIdeal K := by simp
  have hsq' : g ∈ (originIdeal K) ^ 2 := by
    apply Ideal.add_mem _ _ hb
    rw [pow_two]
    exact Ideal.mul_mem_mul hm (coveringLinearCoordinate K).property
  have hle : (originIdeal K) ^ 2 ≤ originIdeal K := by rw [pow_two]; exact Ideal.mul_le_right
  let g₀ : originIdeal K := ⟨g, hle hsq'⟩
  have he : a.coeff 0 • coveringLinearCoordinate K + g₀ = f := by
    apply Subtype.ext
    change (a.coeff 0 • (X (Fin.last 4) : JetPolynomial K)) + g = _
    rw [smul_eq_C_mul, ← hfun]
    dsimp only [g]
    ring
  rw [LinearMap.mem_ker, ← he, map_add, map_smul, hz, hsq g₀ hsq', smul_zero, add_zero]

/-- A four-dimensional, surjective point term kills exactly the first-jet ideal
once that ideal is known to be in the kernel. -/
theorem kernel_eq_jetVanishing_of_surjective
    (q : originIdeal K →ₗ[K] Q) (hq : Function.Surjective q)
    (hann : jetVanishingSubmodule K ≤ q.ker) (hdim : Module.finrank K Q = 4) :
    q.ker = jetVanishingSubmodule K := by
  let qbar := (jetVanishingSubmodule K).liftQ q hann
  have hqbar : Function.Surjective qbar := by
    intro y
    obtain ⟨x, hx⟩ := hq y
    exact ⟨Submodule.Quotient.mk x, hx⟩
  let : FiniteDimensional K (originIdeal K ⧸ jetVanishingSubmodule K) :=
    FiniteDimensional.of_injective (originJetQuotientEquiv K).toLinearMap
      (originJetQuotientEquiv K).injective
  have hdim' : Module.finrank K (originIdeal K ⧸ jetVanishingSubmodule K) =
      Module.finrank K Q := (originJetQuotient_finrank K).trans hdim.symm
  have hinj : Function.Injective qbar :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim').mpr hqbar
  apply le_antisymm _ hann
  intro f hf
  have hf0 : qbar (Submodule.Quotient.mk f) = 0 := hf
  exact (Submodule.Quotient.mk_eq_zero _).mp (hinj (hf0.trans (map_zero qbar).symm))

theorem pointSurjection_zero_iff_partials
    (q : originIdeal K →ₗ[K] Q) (hq : Function.Surjective q)
    (hann : jetVanishingSubmodule K ≤ q.ker) (hdim : Module.finrank K Q = 4)
    (f : originIdeal K) :
    q f = 0 ↔ ∀ i : Fin 4,
      MvPolynomial.eval (0 : Fin 5 → K) (MvPolynomial.pderiv i.castSucc (↑f : JetPolynomial K)) = 0 := by
  rw [← LinearMap.mem_ker, kernel_eq_jetVanishing_of_surjective q hq hann hdim]
  change (↑f : JetPolynomial K) ∈ jetVanishingIdeal K ↔ _
  rw [mem_jetVanishingIdeal_iff]
  exact ⟨And.right, fun h => ⟨f.property, h⟩⟩

theorem pointSurjection_zero_iff_partials_of_annihilation
    (q : originIdeal K →ₗ[K] Q) (hq : Function.Surjective q) (hdim : Module.finrank K Q = 4)
    (hz : q (coveringLinearCoordinate K) = 0)
    (hsq : ∀ f : originIdeal K, (↑f : JetPolynomial K) ∈ (originIdeal K) ^ 2 → q f = 0)
    (f : originIdeal K) :
    q f = 0 ↔ ∀ i : Fin 4,
      eval (0 : Fin 5 → K) (pderiv i.castSucc (↑f : JetPolynomial K)) = 0 :=
  pointSurjection_zero_iff_partials q hq (jetVanishingSubmodule_le_ker_of_annihilation q hz hsq) hdim f

end PointSurjection

end

end Mumford.Cubic
