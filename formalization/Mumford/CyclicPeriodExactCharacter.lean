import Mumford.CyclicCharacterProjection
import Mumford.CyclicPeriodExactDifferential
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! For an exact primitive in the period calculation, averaging the
primitive to the inverse deck character preserves its differential. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic Module
open scoped KaehlerDifferential

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

variable (b : CoverType) (p : IncidenceIndex → ℂ)
variable [Fact (Irreducible (coverPolynomial b p))]
variable (a : ℂ) (ha : IsPrimitiveRoot a b.coverDegree)

private def rationalCharacter : RatFunc ℂ := algebraMap ℂ (RatFunc ℂ) a

include ha in
private theorem rationalCharacter_primitive : IsPrimitiveRoot (rationalCharacter a) b.coverDegree :=
  ha.map_of_injective (algebraMap ℂ (RatFunc ℂ)).injective

private def fieldDeck : CurveField b p ≃ₐ[RatFunc ℂ] CurveField b p :=
  deck b p (rationalCharacter a) (rationalCharacter_primitive b a ha).pow_eq_one

private def fieldDeckLinear : End ℂ (CurveField b p) :=
  ((fieldDeck b p a ha).restrictScalars ℂ).toLinearMap

private def differentialDeckLinear : End ℂ (CurveDifferential b p) :=
  let e := (curveDifferentialCoordinate b p).restrictScalars ℂ
  e.symm.toLinearMap.comp ((fieldDeckLinear b p a ha).comp e.toLinearMap)

private theorem fieldDeck_pow_on_y (j : ℕ) :
    ((fieldDeck b p a ha)^j) (coveringCoordinate b p) =
      algebraMap (RatFunc ℂ) (CurveField b p) ((rationalCharacter a)^j) * coveringCoordinate b p := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',AlgEquiv.mul_apply,ih,map_mul,AlgEquiv.commutes,fieldDeck,deck_coveringCoordinate]
    rw [pow_succ,map_mul,mul_assoc]

private theorem fieldDeckLinear_order : (fieldDeckLinear b p a ha)^b.coverDegree = 1 := by
  let σ := fieldDeck b p a ha
  have hσ : σ^b.coverDegree = 1 := by
    have h : (σ^b.coverDegree).toAlgHom =
        (1 : CurveField b p ≃ₐ[RatFunc ℂ] CurveField b p).toAlgHom := by
      apply AdjoinRoot.algHom_ext
      change (σ^b.coverDegree) (coveringCoordinate b p) = coveringCoordinate b p
      rw [fieldDeck_pow_on_y b p a ha, (rationalCharacter_primitive b a ha).pow_eq_one,map_one,one_mul]
    exact AlgEquiv.ext (fun g => AlgHom.congr_fun h g)
  have hPow (j : ℕ) (g : CurveField b p) : ((fieldDeckLinear b p a ha)^j) g = (σ^j) g := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',pow_succ',End.mul_apply,AlgEquiv.mul_apply,ih]
      rfl
  ext g
  simp only [hPow,hσ,End.one_apply,AlgEquiv.one_apply]

private theorem differentialDeckLinear_on_D (g : CurveField b p) :
    KaehlerDifferential.D ℂ (CurveField b p) (fieldDeckLinear b p a ha g) =
      differentialDeckLinear b p a ha (KaehlerDifferential.D ℂ (CurveField b p) g) :=
  (deckDifferential_D b p (rationalCharacter a) (rationalCharacter_primitive b a ha).pow_eq_one g).symm

private theorem differentialDeckLinear_on_first (f : RatFunc ℂ) :
    differentialDeckLinear b p a ha (normalizedDifferential b p 1 f) =
      a⁻¹ • normalizedDifferential b p 1 f := by
  let d := deckDifferential b p (rationalCharacter a) (rationalCharacter_primitive b a ha).pow_eq_one
  let F := algebraMap (RatFunc ℂ) (CurveField b p)
  have hF (f : RatFunc ℂ) : normalizedDifferential b p 1 f = F f • firstDifferential b p := by
    rw [normalizedDifferential,firstDifferential,pow_one,div_eq_mul_inv,mul_smul]
  change d (normalizedDifferential b p 1 f) = _
  rw [hF]
  dsimp only [d]
  rw [deckDifferential_smul,firstDifferential_eigen,AlgEquiv.commutes,smul_smul]
  have hA : (F (rationalCharacter a))⁻¹ = algebraMap ℂ (CurveField b p) a⁻¹ := by
    rw [rationalCharacter,← IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ) (CurveField b p),map_inv₀]
  rw [hA,mul_comm,mul_smul,IsScalarTower.algebraMap_smul (R := ℂ) (A := CurveField b p)]

private theorem reciprocalPrimitive_of_deck_character (g : CurveField b p)
    (hg : fieldDeckLinear b p a ha g = a⁻¹ • g) : ∃ f : RatFunc ℂ, g = reciprocalPrimitive b p f := by
  let n := b.coverDegree
  let q := rationalCharacter a
  let j : Fin n := ⟨n-1,Nat.sub_lt (Nat.pos_of_ne_zero b.coverDegree_ne_zero) (by decide)⟩
  have ha₀ : a ≠ 0 := ha.ne_zero b.coverDegree_ne_zero
  have hq : q ≠ 0 := fun h => ha₀ ((algebraMap ℂ (RatFunc ℂ)).injective (h.trans (map_zero _).symm))
  have hqi : q^(n-1) = q⁻¹ := by
    rw [← one_div]
    apply (eq_div_iff hq).mpr
    rw [←pow_succ,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr b.coverDegree_ne_zero)]
    exact (rationalCharacter_primitive b a ha).pow_eq_one
  have he : (fieldDeck b p a ha) g = q^(j : ℕ) • g := by
    change (fieldDeck b p a ha) g = q^(n-1) • g
    rw [hqi]
    change _ = (algebraMap ℂ (RatFunc ℂ) a)⁻¹ • g
    rw [← map_inv₀,IsScalarTower.algebraMap_smul (R := ℂ) (A := RatFunc ℂ)]
    exact hg
  obtain ⟨c,hc,_⟩ := (deck_eigenfield_iff b p q (rationalCharacter_primitive b a ha) g j).mp he
  let h := algebraMap ℂ[X] (RatFunc ℂ) (coverBranchPolynomial b p)
  refine ⟨c*h,?_⟩
  rw [reciprocalPrimitive,hc]
  apply (eq_div_iff (coveringCoordinate_ne_zero b p)).mpr
  rw [Algebra.smul_def,mul_assoc]
  change algebraMap (RatFunc ℂ) (CurveField b p) c * (coveringCoordinate b p ^ (n-1) * coveringCoordinate b p) = _
  rw [←pow_succ,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr b.coverDegree_ne_zero),coveringCoordinate_pow,map_mul]

include a ha in
/-- A velocity on the normalized configuration slice cannot be the sum
of a first holomorphic form and the exact differential of any member of
the actual Kummer function field unless the velocity vanishes. -/
theorem exact_velocity_differential_any_primitive_fixed_slice_zero (hp : Function.Injective p)
    (v : IncidenceIndex → ℂ) (c : ℂ) (g : CurveField b p)
    (hEq : normalizedDifferential b p 1 (branchVelocityCoefficient b p v) =
      normalizedDifferential b p 1 (algebraMap ℂ (RatFunc ℂ) c) +
      KaehlerDifferential.D ℂ (CurveField b p) g)
    (hFix : ∀ j : Fin 3, v (fixedBranchIndex j) = 0) : v = 0 := by
  let T := fieldDeckLinear b p a ha
  let S := differentialDeckLinear b p a ha
  let δ := (KaehlerDifferential.D ℂ (CurveField b p)).toLinearMap
  let n := b.coverDegree
  let g₀ := cyclicCharacterProjection n a T g
  have ha₀ : a ≠ 0 := ha.ne_zero b.coverDegree_ne_zero
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr b.coverDegree_ne_zero
  have hχ := cyclicCharacterProjection_eigen n a T g ha.pow_eq_one (fieldDeckLinear_order b p a ha) ha₀
  have hg : δ g = normalizedDifferential b p 1 (branchVelocityCoefficient b p v) -
      normalizedDifferential b p 1 (algebraMap ℂ (RatFunc ℂ) c) :=
    (eq_sub_iff_add_eq).mpr (by rw [add_comm]; exact hEq.symm)
  have hS : S (δ g) = a⁻¹ • δ g := by
    rw [hg,map_sub,smul_sub]
    simp only [S,differentialDeckLinear_on_first]
  have hδ : δ g₀ = δ g := by
    exact (map_cyclicCharacterProjection n a T S δ (differentialDeckLinear_on_D b p a ha) g).trans
      (cyclicCharacterProjection_keeps_eigen n a S (δ g) hn ha₀ hS)
  obtain ⟨f,hf⟩ := reciprocalPrimitive_of_deck_character b p a ha g₀ hχ
  apply exact_velocity_differential_fixed_slice_zero b p hp v c f _ hFix
  change _ = _ + δ (reciprocalPrimitive b p f)
  rw [←hf,hδ]
  exact hEq

#print axioms exact_velocity_differential_any_primitive_fixed_slice_zero

omit a ha in
/-- The arbitrary-primitive criterion uses the canonical complex root of
unity of the prescribed covering degree. -/
theorem exact_velocity_differential_fixed_slice_rank (hp : Function.Injective p)
    (v : IncidenceIndex → ℂ) (c : ℂ) (g : CurveField b p)
    (hEq : normalizedDifferential b p 1 (branchVelocityCoefficient b p v) =
      normalizedDifferential b p 1 (algebraMap ℂ (RatFunc ℂ) c) +
      KaehlerDifferential.D ℂ (CurveField b p) g)
    (hFix : ∀ j : Fin 3, v (fixedBranchIndex j) = 0) : v = 0 :=
  exact_velocity_differential_any_primitive_fixed_slice_zero b p _
    (Complex.isPrimitiveRoot_exp b.coverDegree b.coverDegree_ne_zero) hp v c g hEq hFix

#print axioms exact_velocity_differential_fixed_slice_rank

end

end Mumford.CyclicPeriodField
