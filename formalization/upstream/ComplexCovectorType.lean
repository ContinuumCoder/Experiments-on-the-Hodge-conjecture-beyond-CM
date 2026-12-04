import Mumford.ExteriorTensor
import OAI.Analysis.DifferentialForms.Manifold.Bidegree
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Module

/-! # Pure holomorphic covectors in the native de Rham complex -/

namespace MumfordUpstream.ComplexCovectorType

open Module Mumford.ExteriorTensor
open OAI.Analysis.DifferentialForms.Manifold
open scoped TensorProduct

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]

private abbrev CE := ℂ ⊗[ℝ] E

private def extendAlternating {n : ℕ} (a : E [⋀^Fin n]→ₗ[ℝ] ℂ) : CE (E := E) [⋀^Fin n]→ₗ[ℂ] ℂ :=
  (((exteriorPower.alternatingMapLinearEquiv a).liftBaseChange ℂ).comp
    (exteriorBaseChange ℂ n (Module.finBasis ℝ E)).toLinearMap).compAlternatingMap (exteriorPower.ιMulti ℂ n)

private theorem extendAlternating_tmul_one {n : ℕ} (a : E [⋀^Fin n]→ₗ[ℝ] ℂ) (v : Fin n → E) :
    extendAlternating a (fun i => (1 : ℂ) ⊗ₜ[ℝ] v i) = a v := by
  change ((exteriorPower.alternatingMapLinearEquiv a).liftBaseChange ℂ)
    (exteriorBaseChange ℂ n (Module.finBasis ℝ E) (exteriorPower.ιMulti ℂ n (fun i => (1 : ℂ) ⊗ₜ[ℝ] v i))) = _
  rw [exteriorBaseChange_wedge, LinearMap.liftBaseChange_tmul, one_smul,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]

private def realScalarAction (z : ℂ) : E →ₗ[ℝ] E :=
  (z • (LinearMap.id : E →ₗ[ℂ] E)).restrictScalars ℝ

private theorem realScalarAction_apply (z : ℂ) (v : E) : realScalarAction z v = z • v := rfl

private def complexifiedScalar (z : ℂ) : CE (E := E) →ₗ[ℂ] CE (E := E) :=
  (realScalarAction z).baseChange ℂ

private theorem complexifiedScalar_tmul_one (z : ℂ) (v : E) :
    complexifiedScalar z ((1 : ℂ) ⊗ₜ[ℝ] v) = (1 : ℂ) ⊗ₜ[ℝ] (z • v) :=
  LinearMap.baseChange_tmul _ _ _

private theorem complexifiedScalar_apply (z : ℂ) (v : CE (E := E)) :
    complexifiedScalar z v = (z.re : ℂ) • v + (z.im : ℂ) • complexifiedScalar Complex.I v := by
  have h : (realScalarAction z : E →ₗ[ℝ] E) = z.re • LinearMap.id + z.im • realScalarAction Complex.I := by
    apply LinearMap.ext
    intro x
    change z • x = z.re • x + z.im • (Complex.I • x)
    rw [← IsScalarTower.algebraMap_smul ℂ z.re x, ← IsScalarTower.algebraMap_smul ℂ z.im (Complex.I • x),
      smul_smul, ← add_smul]
    exact congrArg (fun c : ℂ => c • x) (Complex.re_add_im z).symm
  rw [complexifiedScalar, h, LinearMap.baseChange_add, LinearMap.baseChange_smul, LinearMap.baseChange_smul,
    LinearMap.baseChange_id, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply]
  rw [← IsScalarTower.algebraMap_smul ℂ z.re v, ← IsScalarTower.algebraMap_smul ℂ z.im]
  rfl

private theorem complexifiedScalar_I_sq (v : CE (E := E)) :
    complexifiedScalar Complex.I (complexifiedScalar Complex.I v) = -v := by
  have h : (realScalarAction (E := E) Complex.I).comp (realScalarAction Complex.I) = -LinearMap.id := by
    apply LinearMap.ext
    intro x
    change Complex.I • (Complex.I • x) = -x
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  change ((realScalarAction (E := E) Complex.I).baseChange ℂ).comp
    ((realScalarAction Complex.I).baseChange ℂ) v = _
  rw [← LinearMap.baseChange_comp, h, LinearMap.baseChange_neg, LinearMap.baseChange_id,
    LinearMap.neg_apply, LinearMap.id_apply]

private def projectPlus (v : CE (E := E)) : CE (E := E) :=
  (2 : ℂ)⁻¹ • (v - Complex.I • complexifiedScalar Complex.I v)

private def projectMinus (v : CE (E := E)) : CE (E := E) :=
  (2 : ℂ)⁻¹ • (v + Complex.I • complexifiedScalar Complex.I v)

private theorem project_split (v : CE (E := E)) : projectPlus v + projectMinus v = v := by
  unfold projectPlus projectMinus
  module

private theorem I_projectPlus (v : CE (E := E)) :
    complexifiedScalar Complex.I (projectPlus v) = Complex.I • projectPlus v := by
  calc
    _ = (2 : ℂ)⁻¹ • (complexifiedScalar Complex.I v + Complex.I • v) := by
      rw [projectPlus, map_smul, map_sub, map_smul, complexifiedScalar_I_sq, smul_neg, sub_neg_eq_add]
    _ = Complex.I • projectPlus v := by
      rw [projectPlus, smul_comm Complex.I ((2 : ℂ)⁻¹), smul_sub, smul_smul, Complex.I_mul_I,
        neg_one_smul, sub_neg_eq_add, add_comm]

private theorem I_projectMinus (v : CE (E := E)) :
    complexifiedScalar Complex.I (projectMinus v) = (-Complex.I) • projectMinus v := by
  calc
    _ = (2 : ℂ)⁻¹ • (complexifiedScalar Complex.I v + (-Complex.I) • v) := by
      rw [projectMinus, map_smul, map_add, map_smul, complexifiedScalar_I_sq, smul_neg, neg_smul]
    _ = (-Complex.I) • projectMinus v := by
      have h : (-Complex.I) • (v + Complex.I • complexifiedScalar Complex.I v) =
          complexifiedScalar Complex.I v + (-Complex.I) • v := by
        rw [smul_add, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, add_comm]
      rw [projectMinus, smul_comm (-Complex.I) ((2 : ℂ)⁻¹), h]

private theorem complexifiedScalar_plus (z : ℂ) (v : CE (E := E)) :
    complexifiedScalar z (projectPlus v) = z • projectPlus v := by
  rw [complexifiedScalar_apply, I_projectPlus, smul_smul, ← add_smul, Complex.re_add_im]

private theorem complexifiedScalar_minus (z : ℂ) (v : CE (E := E)) :
    complexifiedScalar z (projectMinus v) = (star z) • projectMinus v := by
  rw [complexifiedScalar_apply, I_projectMinus, smul_smul, ← add_smul]
  congr 1
  apply Complex.ext <;> simp

private theorem exists_distinct_conjugate_power (q : ℕ) (hq : q ≠ 0) :
    ∃ z : ℂˣ, (star (z : ℂ)) ^ q ≠ (z : ℂ) ^ q := by
  let t : ℂ := (Real.pi : ℂ) / 2 * Complex.I
  let z := Complex.exp (t / q)
  have hzq : z ^ q = Complex.I := by
    rw [show z = Complex.exp (t / q) from rfl, ← Complex.exp_nat_mul,
      show (q : ℂ) * (t / q) = t by field_simp]
    exact Complex.exp_pi_div_two_mul_I
  let u := Units.mk0 z (Complex.exp_ne_zero _)
  refine ⟨u, ?_⟩
  change (star z) ^ q ≠ z ^ q
  rw [← star_pow, hzq]
  intro h
  have hi := congrArg Complex.im h
  norm_num at hi

private theorem extendAlternating_character {n : ℕ} (a : E [⋀^Fin n]→ₗ[ℝ] ℂ)
    (ha : ∀ (z : ℂˣ) (v : Fin n → E), a (fun i => (z : ℂ) • v i) = (z : ℂ) ^ n * a v)
    (z : ℂˣ) (v : Fin n → CE (E := E)) :
    extendAlternating a (fun i => complexifiedScalar (z : ℂ) (v i)) = (z : ℂ) ^ n * extendAlternating a v := by
  have h : (extendAlternating a).compLinearMap (complexifiedScalar (z : ℂ)) =
      (z : ℂ) ^ n • extendAlternating a := by
    apply ((Module.finBasis ℝ E).baseChange ℂ).ext_alternating
    intro u _
    simp only [Basis.baseChange_apply, AlternatingMap.compLinearMap_apply, complexifiedScalar_tmul_one,
      extendAlternating_tmul_one, AlternatingMap.smul_apply, smul_eq_mul]
    exact ha z _
  exact congrArg (fun f : CE (E := E) [⋀^Fin n]→ₗ[ℂ] ℂ => f v) h

private theorem extendAlternating_piecewise_zero {n : ℕ} (a : E [⋀^Fin n]→ₗ[ℝ] ℂ)
    (ha : ∀ (z : ℂˣ) (v : Fin n → E), a (fun i => (z : ℂ) • v i) = (z : ℂ) ^ n * a v)
    (v : Fin n → CE (E := E)) (s : Finset (Fin n)) (hs : s ≠ Finset.univ) :
    extendAlternating a (s.piecewise (fun i => projectPlus (v i)) (fun i => projectMinus (v i))) = 0 := by
  classical
  let q := sᶜ.card
  have hq : q ≠ 0 := by
    intro h
    have he : sᶜ = ∅ := Finset.card_eq_zero.mp h
    exact hs (by simpa using congrArg (fun t : Finset (Fin n) => tᶜ) he)
  obtain ⟨z, hz⟩ := exists_distinct_conjugate_power q hq
  let c (i : Fin n) : ℂ := if i ∈ s then (z : ℂ) else star (z : ℂ)
  let w := s.piecewise (fun i => projectPlus (v i)) (fun i => projectMinus (v i))
  have hw : (fun i => complexifiedScalar (z : ℂ) (w i)) = fun i => c i • w i := by
    funext i
    by_cases hi : i ∈ s
    · simp [w, c, hi, complexifiedScalar_plus]
    · simp [w, c, hi, complexifiedScalar_minus]
  have he := extendAlternating_character a ha z w
  rw [hw, AlternatingMap.map_smul_univ, smul_eq_mul] at he
  have hp : (∏ i, c i) = (z : ℂ) ^ s.card * (star (z : ℂ)) ^ q := by
    rw [← Finset.prod_mul_prod_compl s c]
    congr 1
    · rw [← Finset.prod_const]
      apply Finset.prod_congr rfl
      intro i hi
      simp [c, hi]
    · rw [← Finset.prod_const]
      apply Finset.prod_congr rfl
      intro i hi
      simp [c, Finset.mem_compl.mp hi]
  have hcard : s.card + q = n := by
    dsimp [q]
    rw [Finset.card_compl, Fintype.card_fin]
    have hle := Finset.card_le_univ s
    simp only [Fintype.card_fin] at hle
    omega
  have hpow : (z : ℂ) ^ n = (z : ℂ) ^ s.card * (z : ℂ) ^ q :=
    (congrArg (fun m : ℕ => (z : ℂ) ^ m) hcard.symm).trans (pow_add _ _ _)
  rw [hp, hpow, mul_assoc, mul_assoc] at he
  have hz₀ : (z : ℂ) ^ s.card ≠ 0 := pow_ne_zero _ (Units.ne_zero _)
  have hh := mul_left_cancel₀ hz₀ he
  by_contra hc
  exact hz (mul_right_cancel₀ hc hh)

private theorem extendAlternating_only_plus {n : ℕ} (a : E [⋀^Fin n]→ₗ[ℝ] ℂ)
    (ha : ∀ (z : ℂˣ) (v : Fin n → E), a (fun i => (z : ℂ) • v i) = (z : ℂ) ^ n * a v)
    (v : Fin n → CE (E := E)) :
    extendAlternating a v = extendAlternating a (fun i => projectPlus (v i)) := by
  classical
  have hv : v = (fun i => projectPlus (v i)) + (fun i => projectMinus (v i)) :=
    funext (fun i => (project_split (v i)).symm)
  calc
    _ = ∑ s : Finset (Fin n), extendAlternating a
        (s.piecewise (fun i => projectPlus (v i)) (fun i => projectMinus (v i))) :=
      (congrArg (extendAlternating a) hv).trans ((extendAlternating a).toMultilinearMap.map_add_univ _ _)
    _ = _ := by
      rw [Finset.sum_eq_single Finset.univ]
      · congr 1
        funext i
        simp
      · intro s _ hs
        exact extendAlternating_piecewise_zero a ha v s hs
      · simp

private def plusLinear : CE (E := E) →ₗ[ℂ] CE (E := E) :=
  (2 : ℂ)⁻¹ • (LinearMap.id - Complex.I • complexifiedScalar Complex.I)

private theorem plusLinear_apply (w : CE (E := E)) : plusLinear w = projectPlus w := rfl

private theorem plusLinear_commutes (z : ℂ) (w : CE (E := E)) :
    plusLinear (complexifiedScalar z w) = complexifiedScalar z (plusLinear w) := by
  have hI : plusLinear (complexifiedScalar Complex.I w) = complexifiedScalar Complex.I (plusLinear w) := by
    simp only [plusLinear, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, map_smul, map_sub]
  rw [complexifiedScalar_apply z w, map_add, map_smul, map_smul, hI, complexifiedScalar_apply z (plusLinear w)]

private def plusEmbed : E →ₗ[ℂ] CE (E := E) where
  toFun v := plusLinear ((1 : ℂ) ⊗ₜ[ℝ] v)
  map_add' v w := by rw [TensorProduct.tmul_add, map_add]
  map_smul' z v := by
    change plusLinear ((1 : ℂ) ⊗ₜ[ℝ] (z • v)) = z • plusLinear ((1 : ℂ) ⊗ₜ[ℝ] v)
    rw [← complexifiedScalar_tmul_one, plusLinear_commutes, plusLinear_apply, complexifiedScalar_plus]

/-- A pure `(n,0)` real covector is the restriction of a complex alternating covector. -/
theorem exists_complexAlternating_of_pure {n : ℕ} (a : Basic.FormValue E n)
    (ha : Bidegree.HasBidegree E n 0 a) :
    ∃ b : E [⋀^Fin n]→ₗ[ℂ] ℂ, ∀ v, b v = a v := by
  let a₀ := a.toAlternatingMap
  have hc (z : ℂˣ) (v : Fin n → E) : a₀ (fun i => (z : ℂ) • v i) = (z : ℂ) ^ n * a₀ v := by
    change a (fun i => (z : ℂ) • v i) = (z : ℂ) ^ n * a v
    have h := ha z v
    rw [Bidegree.bidegreeCharacter, pow_zero, mul_one] at h
    exact h
  refine ⟨(extendAlternating a₀).compLinearMap plusEmbed, fun v => ?_⟩
  exact (extendAlternating_only_plus a₀ hc (fun i => (1 : ℂ) ⊗ₜ[ℝ] v i)).symm.trans
    (extendAlternating_tmul_one a₀ v)

/-- Native holomorphic covectors vanish above the complex dimension. -/
theorem pure_eq_zero_of_finrank_lt [FiniteDimensional ℂ E] {n : ℕ} (h : Module.finrank ℂ E < n)
    (a : Basic.FormValue E n) (ha : Bidegree.HasBidegree E n 0 a) : a = 0 := by
  obtain ⟨b, hb⟩ := exists_complexAlternating_of_pure a ha
  apply ContinuousAlternatingMap.ext
  intro v
  change a v = 0
  rw [← hb v]
  exact b.map_linearDependent v (fun hv => by
    have hcard := hv.fintype_card_le_finrank
    simp only [Fintype.card_fin] at hcard
    exact (Nat.not_lt_of_ge hcard) h)

#print axioms exists_complexAlternating_of_pure
#print axioms pure_eq_zero_of_finrank_lt

end

end MumfordUpstream.ComplexCovectorType
