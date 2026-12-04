import Mumford.CubicJacobian

/-!
# The four-dimensional first-jet quotient at the origin

The first four variables are the coordinates in the chart and the last
variable is the covering coordinate `z`. The quotient by its linear
term and the squares of the maximal ideal is identified with the four
partial derivatives at the origin.
-/

namespace Mumford.Cubic

open MvPolynomial

noncomputable section

abbrev JetPolynomial (K : Type*) [Field K] := MvPolynomial (Fin 5) K

variable (K : Type*) [Field K]

def originIdeal : Ideal (JetPolynomial K) := RingHom.ker (constantCoeff : JetPolynomial K →+* K)

def jetVanishingIdeal : Ideal (JetPolynomial K) :=
  Ideal.span {X (Fin.last 4)} ⊔ (originIdeal K) ^ 2

variable {K}

@[simp] theorem mem_originIdeal (f : JetPolynomial K) : f ∈ originIdeal K ↔ f.coeff 0 = 0 :=
  Iff.rfl

theorem originIdeal_isMaximal : (originIdeal K).IsMaximal := by
  apply RingHom.ker_isMaximal_of_surjective
  intro c
  exact ⟨C c, constantCoeff_C (Fin 5) c⟩

theorem partial_at_origin_eq_coeff (f : JetPolynomial K) (j : Fin 5) :
    eval (0 : Fin 5 → K) (pderiv j f) = f.coeff (Finsupp.single j 1) := by
  rw [eval_zero, constantCoeff_eq, coeff_pderiv]
  simp

private theorem eval_origin_eq_zero_of_mem {f : JetPolynomial K} (hf : f ∈ originIdeal K) :
    eval (0 : Fin 5 → K) f = 0 := by
  rwa [eval_zero, constantCoeff_eq, ← mem_originIdeal]

/-- Vanishing of the constant and of the four indicated partials is an ideal condition. -/
private def firstJetKernelIdeal : Ideal (JetPolynomial K) where
  carrier := {f | f ∈ originIdeal K ∧ ∀ i : Fin 4,
    eval (0 : Fin 5 → K) (pderiv i.castSucc f) = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro f g ⟨hf, hdf⟩ ⟨hg, hdg⟩
    exact ⟨(originIdeal K).add_mem hf hg, fun i => by
      simp only [map_add, hdf i, hdg i, add_zero]⟩
  smul_mem' := by
    rintro a f ⟨hf, hdf⟩
    refine ⟨(originIdeal K).mul_mem_left a hf, fun i => ?_⟩
    change eval (0 : Fin 5 → K) (pderiv i.castSucc (a * f)) = 0
    simp only [pderiv_mul, map_add, map_mul, eval_origin_eq_zero_of_mem hf, hdf i,
      mul_zero, add_zero]

private theorem jetVanishingIdeal_le_kernel :
    jetVanishingIdeal K ≤ (firstJetKernelIdeal : Ideal (JetPolynomial K)) := by
  apply sup_le
  · rw [Ideal.span_singleton_le_iff_mem]
    refine ⟨by simp [coeff_X], fun i => ?_⟩
    rw [pderiv_X_of_ne (Fin.castSucc_ne_last i).symm, map_zero]
  · rw [pow_two, Ideal.mul_le]
    intro f hf g hg
    refine ⟨(originIdeal K).mul_mem_left f hg, fun i => ?_⟩
    simp only [pderiv_mul, map_add, map_mul, eval_origin_eq_zero_of_mem hf,
      eval_origin_eq_zero_of_mem hg, zero_mul, mul_zero, add_zero]

/-- A polynomial with zero constant and zero linear coefficients belongs to `m²`. -/
theorem mem_originIdeal_sq_of_coeff_zero {f : JetPolynomial K} (h0 : f.coeff 0 = 0)
    (h1 : ∀ j : Fin 5, f.coeff (Finsupp.single j 1) = 0) :
    f ∈ (originIdeal K) ^ 2 := by
  classical
  rw [pow_two]
  nth_rw 1 [f.as_sum]
  apply Ideal.sum_mem
  intro n hn
  have hcoeff : f.coeff n ≠ 0 := mem_support_iff.mp hn
  have hn0 : n ≠ 0 := by rintro rfl; exact hcoeff h0
  obtain ⟨j, hj⟩ : ∃ j : Fin 5, n j ≠ 0 := by
    by_contra! h
    exact hn0 (Finsupp.ext fun j => by simpa using h j)
  have hdecomp := Finsupp.sub_add_single_one_cancel hj
  have hn1 : n - Finsupp.single j 1 ≠ 0 := by
    intro hz
    rw [hz, zero_add] at hdecomp
    exact hcoeff (hdecomp ▸ h1 j)
  have hm : monomial (Finsupp.single j 1) (1 : K) ∈ originIdeal K := by
    simp [mem_originIdeal, coeff_monomial]
  have hp : monomial (n - Finsupp.single j 1) (f.coeff n) ∈ originIdeal K := by
    simp [hn1]
  have hs := Ideal.mul_mem_mul hp hm
  rw [monomial_mul_monomial, mul_one, hdecomp] at hs
  exact hs

theorem mem_jetVanishingIdeal_iff (f : JetPolynomial K) :
    f ∈ jetVanishingIdeal K ↔ f ∈ originIdeal K ∧
      ∀ i : Fin 4, eval (0 : Fin 5 → K) (pderiv i.castSucc f) = 0 := by
  refine ⟨fun hf => jetVanishingIdeal_le_kernel hf, fun ⟨hf, hderiv⟩ => ?_⟩
  let zpart : JetPolynomial K :=
    monomial (Finsupp.single (Fin.last 4) 1) (f.coeff (Finsupp.single (Fin.last 4) 1))
  have hz0 : zpart.coeff 0 = 0 := by simp [zpart, coeff_monomial]
  have h0 : (f - zpart).coeff 0 = 0 := by
    rw [coeff_sub, hz0, sub_zero]
    exact (mem_originIdeal _).mp hf
  have h1 (j : Fin 5) : (f - zpart).coeff (Finsupp.single j 1) = 0 := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [zpart]
    · have hne : Finsupp.single (Fin.last 4) (1 : ℕ) ≠ Finsupp.single i.castSucc 1 :=
        fun h => Fin.castSucc_ne_last i
          ((Finsupp.single_left_injective one_ne_zero h).symm)
      have hc := hderiv i
      rw [partial_at_origin_eq_coeff] at hc
      simp only [zpart, coeff_sub, coeff_monomial, ite_eq_right hne, hc, sub_zero]
  have hsq := mem_originIdeal_sq_of_coeff_zero h0 h1
  have hz : zpart ∈ (Ideal.span {X (Fin.last 4)} : Ideal (JetPolynomial K)) := by
    change monomial _ _ ∈ _
    rw [← C_mul_X_eq_monomial]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  have hs_le : (originIdeal K) ^ 2 ≤ jetVanishingIdeal K := le_sup_right
  have hz_le : (Ideal.span {X (Fin.last 4)} : Ideal (JetPolynomial K)) ≤ jetVanishingIdeal K :=
    le_sup_left
  have hm := (jetVanishingIdeal K).add_mem (hs_le hsq) (hz_le hz)
  simpa using hm

theorem jetVanishingIdeal_le_origin : jetVanishingIdeal K ≤ originIdeal K :=
  fun f h => ((mem_jetVanishingIdeal_iff f).mp h).1

theorem jetVanishingIdeal_sup_equation_of_mem_sq
    {f : JetPolynomial K} (hf : f ∈ (originIdeal K) ^ 2) :
    jetVanishingIdeal K ⊔ Ideal.span {f} = jetVanishingIdeal K := by
  have hs : (originIdeal K) ^ 2 ≤ jetVanishingIdeal K := le_sup_right
  apply sup_eq_left.mpr
  rw [Ideal.span_singleton_le_iff_mem]
  exact hs hf

variable (K)

/-- The subspace of the maximal ideal that is quotiented out. -/
def jetVanishingSubmodule : Submodule K (originIdeal K) :=
  ((jetVanishingIdeal K).restrictScalars K).comap ((originIdeal K).subtype.restrictScalars K)

/-- The four linear coefficients, equivalently the four partial derivatives at the origin. -/
def originJet : (originIdeal K) →ₗ[K] (Fin 4 → K) where
  toFun f i := (↑f : JetPolynomial K).coeff (Finsupp.single i.castSucc 1)
  map_add' f g := by
    funext i
    exact map_add (lcoeff K (Finsupp.single i.castSucc 1)) f.val g.val
  map_smul' a f := by
    funext i
    exact coeff_smul _ _ _

theorem originJet_apply_eq_partial (f : originIdeal K) (i : Fin 4) :
    originJet K f i = eval (0 : Fin 5 → K) (pderiv i.castSucc (↑f : JetPolynomial K)) :=
  (partial_at_origin_eq_coeff _ _).symm

theorem originJet_ker : (originJet K).ker = jetVanishingSubmodule K := by
  ext f
  rw [LinearMap.mem_ker]
  change originJet K f = 0 ↔ (↑f : JetPolynomial K) ∈ jetVanishingIdeal K
  rw [mem_jetVanishingIdeal_iff]
  constructor
  · intro hf
    exact ⟨f.property, fun i => by rw [← originJet_apply_eq_partial, hf, Pi.zero_apply]⟩
  · intro h
    funext i
    rw [originJet_apply_eq_partial, h.2 i, Pi.zero_apply]

theorem originJet_surjective : Function.Surjective (originJet K) := by
  classical
  intro v
  let f : JetPolynomial K := ∑ i : Fin 4, monomial (Finsupp.single i.castSucc 1) (v i)
  have h0 : f ∈ originIdeal K := by
    simp [f, coeff_monomial]
  refine ⟨⟨f, h0⟩, ?_⟩
  funext i
  change f.coeff (Finsupp.single i.castSucc 1) = v i
  simp only [f, coeff_sum, coeff_monomial, Finsupp.single_left_inj one_ne_zero,
    Fin.castSucc_inj, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The quotient `m / ((z) + m²)` in the affine chart. -/
def originJetQuotientEquiv :
    (originIdeal K ⧸ jetVanishingSubmodule K) ≃ₗ[K] (Fin 4 → K) :=
  (Submodule.quotEquivOfEq _ _ (originJet_ker K).symm).trans
    ((originJet K).quotKerEquivOfSurjective (originJet_surjective K))

theorem originJetQuotientEquiv_mk (f : originIdeal K) (i : Fin 4) :
    originJetQuotientEquiv K (Submodule.Quotient.mk f) i =
      eval (0 : Fin 5 → K) (pderiv i.castSucc (↑f : JetPolynomial K)) := by
  simp [originJetQuotientEquiv, originJet_apply_eq_partial]

theorem originJetQuotient_finrank :
    Module.finrank K (originIdeal K ⧸ jetVanishingSubmodule K) = 4 := by
  simpa using (originJetQuotientEquiv K).finrank_eq

/-- The chart equation at `o₀` in coordinates `h,b,f,x,z`. -/
def localChartEquation0 : JetPolynomial K :=
  scaledCubicEquation (X 0) 1 (X 1) (X 2) (X 3) (X 4)

/-- The chart equation at `o₁` after translation in `h,f,x`. -/
def localChartEquation1 : JetPolynomial K :=
  scaledCubicEquation (-5 + X 0) 1 (X 1) (-1 + X 2) (1 + X 3) (X 4)

theorem localChartEquation0_mem_origin_sq :
    localChartEquation0 K ∈ (originIdeal K) ^ 2 := by
  apply mem_originIdeal_sq_of_coeff_zero
  · rw [← constantCoeff_eq]
    norm_num [localChartEquation0, scaledCubicEquation, map_ofNat]
  · intro j
    rw [← partial_at_origin_eq_coeff]
    fin_cases j <;>
      norm_num [localChartEquation0, scaledCubicEquation, pderiv_ofNat, smul_eq_mul, map_ofNat]

theorem localChartEquation1_mem_origin_sq :
    localChartEquation1 K ∈ (originIdeal K) ^ 2 := by
  apply mem_originIdeal_sq_of_coeff_zero
  · rw [← constantCoeff_eq]
    norm_num [localChartEquation1, scaledCubicEquation, map_ofNat]
  · intro j
    rw [← partial_at_origin_eq_coeff]
    fin_cases j <;>
      norm_num [localChartEquation1, scaledCubicEquation, pderiv_ofNat, smul_eq_mul, map_ofNat]

theorem jetVanishingIdeal_sup_localChartEquation0 :
    jetVanishingIdeal K ⊔ Ideal.span {localChartEquation0 K} = jetVanishingIdeal K :=
  jetVanishingIdeal_sup_equation_of_mem_sq (localChartEquation0_mem_origin_sq K)

theorem jetVanishingIdeal_sup_localChartEquation1 :
    jetVanishingIdeal K ⊔ Ideal.span {localChartEquation1 K} = jetVanishingIdeal K :=
  jetVanishingIdeal_sup_equation_of_mem_sq (localChartEquation1_mem_origin_sq K)

end

end Mumford.Cubic
