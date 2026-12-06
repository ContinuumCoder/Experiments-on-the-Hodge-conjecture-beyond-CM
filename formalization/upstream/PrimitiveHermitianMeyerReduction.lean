import MumfordUpstream.CyclicPeriodPrimitiveUnitaryField
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-! Restriction of a native Hermitian form to a rational quadratic form.
The form inherits both signs by density at the chosen complex embedding. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open Algebra Matrix Module Mumford.Cubic Mumford.CyclicPeriodField
open scoped Matrix

noncomputable section

variable (b : CoverType) {ι : Type*} [Fintype ι] [DecidableEq ι]

private abbrev K := PrimitiveDeckField b

private theorem star_rat_smul (c : ℚ) (x : ι → K b) : star (c • x) = c • star x := by
  funext i
  simp only [Pi.star_apply,Pi.smul_apply,Algebra.smul_def,Pi.mul_apply,Pi.algebraMap_apply]
  rw [star_mul]
  have hc : star (algebraMap ℚ (K b) c) = algebraMap ℚ (K b) c := (primitiveDeckConjugation b).commutes c
  exact (congrArg (star (x i) * ·) hc).trans (mul_comm _ _)

private def primitiveHermitianTraceBilinear (A : Matrix ι ι (K b)) :
    LinearMap.BilinForm ℚ (ι → K b) where
  toFun x :=
    { toFun := fun y => Algebra.trace ℚ (K b) (star x ⬝ᵥ (A *ᵥ y))
      map_add' := fun y z => by rw [Matrix.mulVec_add,dotProduct_add,map_add]
      map_smul' := fun c y => by
        change Algebra.trace ℚ (K b) (star x ⬝ᵥ (A *ᵥ (c • y))) =
          c • Algebra.trace ℚ (K b) (star x ⬝ᵥ (A *ᵥ y))
        rw [Matrix.mulVec_smul,dotProduct_smul,map_smul] }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    change Algebra.trace ℚ (K b) (star (x+y) ⬝ᵥ (A *ᵥ z)) = _
    rw [star_add,add_dotProduct,map_add]
    rfl
  map_smul' c x := by
    apply LinearMap.ext
    intro z
    change Algebra.trace ℚ (K b) (star (c • x) ⬝ᵥ (A *ᵥ z)) = _
    rw [star_rat_smul b,smul_dotProduct,map_smul]
    rfl

/-- The quadratic form obtained by taking the rational trace of the
Hermitian square. -/
def primitiveHermitianTraceQuadratic (A : Matrix ι ι (K b)) : QuadraticForm ℚ (ι → K b) :=
  (primitiveHermitianTraceBilinear b A).toQuadraticMap

private theorem deck_trace (a : K b) :
    algebraMap ℚ (K b) (Algebra.trace ℚ (K b) a) = star a + a := by
  classical
  let g := primitiveDeckConjugation b
  have hg : g ≠ 1 := primitiveDeckConjugation_ne_one b
  have hc : Fintype.card (K b ≃ₐ[ℚ] K b) = 2 := by
    rw [Fintype.card_eq_nat_card,IsGalois.card_aut_eq_finrank ℚ (K b),primitiveDeckField_finrank]
  have hu : (Finset.univ : Finset (K b ≃ₐ[ℚ] K b)) = {g,1} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ,hc,Finset.card_insert_of_notMem,Finset.card_singleton]
    simpa using hg
  rw [trace_eq_sum_automorphisms,hu,Finset.sum_insert (by simpa using hg),Finset.sum_singleton]
  rfl

theorem primitiveHermitianTraceQuadratic_isotropic_iff (A : Matrix ι ι (K b))
    (hA : A.IsHermitian) (x : ι → K b) :
    primitiveHermitianTraceQuadratic b A x = 0 ↔ star x ⬝ᵥ (A *ᵥ x) = 0 := by
  change Algebra.trace ℚ (K b) (star x ⬝ᵥ (A *ᵥ x)) = 0 ↔ _
  rw [← (algebraMap ℚ (K b)).injective.eq_iff,map_zero,deck_trace,
    hA.star_dotProduct_mulVec_comm]
  constructor
  · intro h
    linear_combination h / 2
  · intro h
    rw [h,add_zero]

omit [DecidableEq ι] in
theorem primitiveHermitianTraceQuadratic_finrank :
    Module.finrank ℚ (ι → K b) = 2 * Fintype.card ι := by
  simp [Module.finrank_pi_fintype,primitiveDeckField_finrank,mul_comm]

private theorem hermitian_square_embedding
    (z : ℂ) (hz : IsPrimitiveRoot z b.coverDegree) (A : Matrix ι ι (K b)) (x : ι → K b) :
    let σ := primitiveDeckFieldEmbedding b z hz
    let u := fun i => σ (x i)
    σ (star x ⬝ᵥ (A *ᵥ x)) = star u ⬝ᵥ (σ.toRingHom.mapMatrix A *ᵥ u) := by
  intro σ u
  simp only [dotProduct,Matrix.mulVec,map_sum,map_mul,Pi.star_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [primitiveDeckFieldEmbedding_star b z hz]
  rfl

private theorem primitiveHermitianTraceQuadratic_embedding
    (z : ℂ) (hz : IsPrimitiveRoot z b.coverDegree) (A : Matrix ι ι (K b)) (x : ι → K b) :
    let σ := primitiveDeckFieldEmbedding b z hz
    let u := fun i => σ (x i)
    (primitiveHermitianTraceQuadratic b A x : ℝ) =
      2 * (star u ⬝ᵥ (σ.toRingHom.mapMatrix A *ᵥ u)).re := by
  intro σ u
  let q := star x ⬝ᵥ (A *ᵥ x)
  have h := congrArg σ (deck_trace b q)
  change σ (algebraMap ℚ (K b) (Algebra.trace ℚ (K b) q)) = σ (star q + q) at h
  rw [σ.commutes,map_add,primitiveDeckFieldEmbedding_star b z hz] at h
  have hRe := congrArg Complex.re h
  change ((algebraMap ℚ ℂ (Algebra.trace ℚ (K b) q)).re) = (star (σ q) + σ q).re at hRe
  rw [Complex.add_re,show (star (σ q)).re = (σ q).re from Complex.conj_re _] at hRe
  rw [← hermitian_square_embedding b z hz A x]
  change ((Algebra.trace ℚ (K b) q : ℚ) : ℝ) = 2 * (σ q).re
  have hcast : ((algebraMap ℚ ℂ (Algebra.trace ℚ (K b) q)).re) =
      ((Algebra.trace ℚ (K b) q : ℚ) : ℝ) := by simp
  rw [hcast] at hRe
  linarith

/-- Positivity and negativity over the archimedean extension furnish
both signs of the actual, restricted rational quadratic form. -/
theorem primitiveHermitianTraceQuadratic_has_both_signs
    (z : ℂ) (hz : IsPrimitiveRoot z b.coverDegree) (A : Matrix ι ι (K b)) :
    let σ := primitiveDeckFieldEmbedding b z hz
    let Q := fun x : ι → ℂ => (star x ⬝ᵥ (σ.toRingHom.mapMatrix A *ᵥ x)).re
    (∃ x, 0 < Q x) → (∃ y, Q y < 0) →
    ∃ x y : ι → K b, 0 < primitiveHermitianTraceQuadratic b A x ∧ primitiveHermitianTraceQuadratic b A y < 0 := by
  intro σ Q hp hn
  have hQ : Continuous Q := by
    unfold Q
    simp only [dotProduct,Matrix.mulVec,Pi.star_apply]
    fun_prop
  have hDense : DenseRange (Pi.map (fun _ : ι => σ)) :=
    DenseRange.piMap fun _ => primitiveDeckFieldEmbedding_dense b z hz
  obtain ⟨x,hx⟩ := hDense.exists_mem_open (isOpen_lt continuous_const hQ) hp
  obtain ⟨y,hy⟩ := hDense.exists_mem_open (isOpen_lt hQ continuous_const) hn
  have hpx := primitiveHermitianTraceQuadratic_embedding b z hz A x
  have hny := primitiveHermitianTraceQuadratic_embedding b z hz A y
  change ((primitiveHermitianTraceQuadratic b A x : ℚ) : ℝ) = 2 * Q (Pi.map (fun _ : ι => σ) x) at hpx
  change ((primitiveHermitianTraceQuadratic b A y : ℚ) : ℝ) = 2 * Q (Pi.map (fun _ : ι => σ) y) at hny
  have hx' : 0 < Q (Pi.map (fun _ : ι => σ) x) := hx
  have hy' : Q (Pi.map (fun _ : ι => σ) y) < 0 := hy
  exact ⟨x,y,by exact_mod_cast (show 0 < ((primitiveHermitianTraceQuadratic b A x : ℚ) : ℝ) by linarith),
    by exact_mod_cast (show ((primitiveHermitianTraceQuadratic b A y : ℚ) : ℝ) < 0 by linarith)⟩

/-- Meyer's theorem on rational quadratic forms produces an isotropic
vector of the original Hermitian form after restriction of scalars. -/
theorem primitiveHermitian_isotropic_of_meyer
    (z : ℂ) (hz : IsPrimitiveRoot z b.coverDegree) (A : Matrix ι ι (K b))
    (hA : A.IsHermitian) (hDim : 3 ≤ Fintype.card ι)
    (meyer : ∀ Q : QuadraticForm ℚ (ι → K b), 5 ≤ Module.finrank ℚ (ι → K b) →
      (∃ x, 0 < Q x) → (∃ y, Q y < 0) → ∃ v, v ≠ 0 ∧ Q v = 0) :
    let σ := primitiveDeckFieldEmbedding b z hz
    let Q := fun x : ι → ℂ => (star x ⬝ᵥ (σ.toRingHom.mapMatrix A *ᵥ x)).re
    (∃ x, 0 < Q x) → (∃ y, Q y < 0) → ∃ v : ι → K b, v ≠ 0 ∧ star v ⬝ᵥ (A *ᵥ v) = 0 := by
  intro σ Q hpos hneg
  have hRank : 5 ≤ Module.finrank ℚ (ι → K b) := by
    rw [primitiveHermitianTraceQuadratic_finrank]
    omega
  obtain ⟨x,y,hx,hy⟩ := primitiveHermitianTraceQuadratic_has_both_signs b z hz A hpos hneg
  obtain ⟨v,hv,hQ⟩ := meyer (primitiveHermitianTraceQuadratic b A) hRank ⟨x,hx⟩ ⟨y,hy⟩
  exact ⟨v,hv,(primitiveHermitianTraceQuadratic_isotropic_iff b A hA v).mp hQ⟩

#print axioms primitiveHermitianTraceQuadratic_isotropic_iff
#print axioms primitiveHermitianTraceQuadratic_has_both_signs
#print axioms primitiveHermitian_isotropic_of_meyer

end

end MumfordUpstream.CyclicPeriodCompactCurve
