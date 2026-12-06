import Mumford.CyclicPeriodField
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

/-! The number fields of the primitive characters of the cyclic covers. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open Module Polynomial Mumford.CyclicPeriodField

noncomputable section

/-- The primitive cyclotomic factor for the fourth and sixth roots. -/
def primitiveDeckFactor : CoverType → ℚ[X]
  | .gaussian => X ^ 2 + 1
  | .eisenstein => X ^ 2 - X + 1

theorem primitiveDeckFactor_eq_cyclotomic (b : CoverType) :
    primitiveDeckFactor b = cyclotomic b.coverDegree ℚ := by
  cases b
  · change X ^ 2 + 1 = cyclotomic 4 ℚ
    rw [show (4 : ℕ) = 2 ^ (1 + 1) by norm_num, cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
    simp [Finset.sum_range_succ, add_comm]
  · exact (cyclotomic_six ℚ).symm

instance (b : CoverType) : Fact (Irreducible (primitiveDeckFactor b)) := by
  rw [primitiveDeckFactor_eq_cyclotomic]
  exact ⟨cyclotomic.irreducible_rat (by cases b <;> decide)⟩

/-- `ℚ(i)` for the degree-four cover and `ℚ(ζ₆)` for the degree-six cover,
presented by their primitive cyclotomic polynomials. -/
abbrev PrimitiveDeckField (b : CoverType) := AdjoinRoot (primitiveDeckFactor b)

theorem primitiveDeckFactor_eval₂ {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]
    (b : CoverType) (z : K) (hz : IsPrimitiveRoot z b.coverDegree) :
    (primitiveDeckFactor b).eval₂ (algebraMap ℚ K) z = 0 := by
  let : NeZero (b.coverDegree : K) := ⟨Nat.cast_ne_zero.mpr b.coverDegree_ne_zero⟩
  rw [← Polynomial.eval_map, primitiveDeckFactor_eq_cyclotomic, map_cyclotomic]
  exact (isRoot_cyclotomic_iff.mpr hz)

/-- Comparison with any realization of the primitive root, including either
of the complex embeddings used by the period comparison. -/
def primitiveDeckFieldEmbedding {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]
    (b : CoverType) (z : K) (hz : IsPrimitiveRoot z b.coverDegree) : PrimitiveDeckField b →ₐ[ℚ] K :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId ℚ K) z (primitiveDeckFactor_eval₂ b z hz)

@[simp] theorem primitiveDeckFieldEmbedding_root {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]
    (b : CoverType) (z : K) (hz : IsPrimitiveRoot z b.coverDegree) :
    primitiveDeckFieldEmbedding b z hz (AdjoinRoot.root (primitiveDeckFactor b)) = z :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

/-- The complex embedding used to orient the positive holomorphic line in
the conductor-seven Gaussian comparison. -/
def gaussianNegativeComplexEmbedding : PrimitiveDeckField .gaussian →ₐ[ℚ] ℂ :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId ℚ ℂ) (-Complex.I) (by
    change (X ^ 2 + 1 : ℚ[X]).eval₂ (algebraMap ℚ ℂ) (-Complex.I) = 0
    simp [Complex.I_sq])

@[simp] theorem gaussianNegativeComplexEmbedding_root :
    gaussianNegativeComplexEmbedding (AdjoinRoot.root (primitiveDeckFactor .gaussian)) = -Complex.I :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem gaussianNegativeComplexEmbedding_tower :
    letI : Algebra (PrimitiveDeckField .gaussian) ℂ := gaussianNegativeComplexEmbedding.toRingHom.toAlgebra
    IsScalarTower ℚ (PrimitiveDeckField .gaussian) ℂ := by
  letI : Algebra (PrimitiveDeckField .gaussian) ℂ := gaussianNegativeComplexEmbedding.toRingHom.toAlgebra
  exact IsScalarTower.of_algebraMap_eq fun x => (gaussianNegativeComplexEmbedding.commutes x).symm

theorem primitiveDeckField_finrank (b : CoverType) : finrank ℚ (PrimitiveDeckField b) = 2 := by
  rw [show finrank ℚ (PrimitiveDeckField b) = (primitiveDeckFactor b).natDegree from
    finrank_quotient_span_eq_natDegree]
  rw [primitiveDeckFactor_eq_cyclotomic, natDegree_cyclotomic]
  cases b <;> decide

/-- The root comparison is an isomorphism when the chosen ambient field is
quadratic, so the field action can be used with that same field model. -/
def primitiveDeckFieldEquiv {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]
    (b : CoverType) (z : K) (hz : IsPrimitiveRoot z b.coverDegree) (hK : finrank ℚ K = 2) :
    PrimitiveDeckField b ≃ₐ[ℚ] K := by
  let F := primitiveDeckFieldEmbedding b z hz
  let : FiniteDimensional ℚ K := Module.finite_of_finrank_pos (by omega)
  let : FiniteDimensional ℚ (PrimitiveDeckField b) := Module.finite_of_finrank_pos (by rw [primitiveDeckField_finrank]; decide)
  refine AlgEquiv.ofBijective F ⟨F.injective, ?_⟩
  change Function.Surjective F.toLinearMap
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show finrank ℚ (PrimitiveDeckField b) = finrank ℚ K by rw [hK, primitiveDeckField_finrank])).mp F.injective

@[simp] theorem primitiveDeckFieldEquiv_root {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]
    (b : CoverType) (z : K) (hz : IsPrimitiveRoot z b.coverDegree) (hK : finrank ℚ K = 2) :
    primitiveDeckFieldEquiv b z hz hK (AdjoinRoot.root (primitiveDeckFactor b)) = z := by
  change primitiveDeckFieldEmbedding b z hz (AdjoinRoot.root (primitiveDeckFactor b)) = z
  simp

#print axioms primitiveDeckFactor_eq_cyclotomic
#print axioms gaussianNegativeComplexEmbedding_root
#print axioms primitiveDeckFieldEquiv_root

end

end MumfordUpstream.CyclicPeriodCompactCurve
