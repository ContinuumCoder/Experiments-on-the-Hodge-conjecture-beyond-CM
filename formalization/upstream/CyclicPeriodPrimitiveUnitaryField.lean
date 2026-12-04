import MumfordUpstream.CyclicPeriodPrimitiveIntervalGram
import Mumford.PeriodDensity

/-! The actual primitive deck field, with its quadratic conjugation,
meets the coefficient hypotheses of the rational unitary density theorem. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open Matrix Mumford.Cubic Mumford.CyclicPeriodField
open scoped Matrix

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable (b : CoverType)

theorem primitiveDeckConjugation_involutive : Function.Involutive (primitiveDeckConjugation b) := by
  let g := primitiveDeckConjugation b
  have h : g.toAlgHom.comp g.toAlgHom = AlgHom.id ℚ (PrimitiveDeckField b) := by
    apply AdjoinRoot.algHom_ext
    change primitiveDeckConjugation b (primitiveDeckConjugation b (primitiveDeckRoot b)) = primitiveDeckRoot b
    simp only [primitiveDeckConjugation_root, map_inv₀, inv_inv]
  exact DFunLike.congr_fun h

instance primitiveDeckStarRing : StarRing (PrimitiveDeckField b) where
  star := primitiveDeckConjugation b
  star_involutive := primitiveDeckConjugation_involutive b
  star_mul x y := (map_mul (primitiveDeckConjugation b) x y).trans (mul_comm _ _)
  star_add := map_add (primitiveDeckConjugation b)

theorem primitiveDeckFieldEmbedding_star (z : ℂ) (hz : IsPrimitiveRoot z b.coverDegree) (x : PrimitiveDeckField b) :
    primitiveDeckFieldEmbedding b z hz (star x) = star (primitiveDeckFieldEmbedding b z hz x) :=
  primitiveDeckEmbedding_conjugation b hz x

/-- Both actual embeddings of the primitive coefficient field are dense. -/
theorem primitiveDeckFieldEmbedding_dense (z : ℂ) (hz : IsPrimitiveRoot z b.coverDegree) :
    DenseRange (primitiveDeckFieldEmbedding b z hz) := by
  let σ := primitiveDeckFieldEmbedding b z hz
  have hzim : z.im ≠ 0 := by
    intro hz0
    have hzStar : star z = z := by
      apply Complex.ext
      · rfl
      · change -(z.im) = z.im
        rw [hz0, neg_zero]
    have hInv : z⁻¹ = z := (Complex.inv_eq_conj (hz.norm'_eq_one b.coverDegree_ne_zero)).trans hzStar
    have hPow : z ^ 2 = 1 := calc
      z ^ 2 = z⁻¹ * z := (pow_two z).trans (congrArg (· * z) hInv.symm)
      _ = 1 := inv_mul_cancel₀ (hz.ne_zero b.coverDegree_ne_zero)
    exact hz.pow_ne_one_of_pos_of_lt (by decide) (by cases b <;> decide) hPow
  let L := σ.fieldRange
  let a : L := ⟨σ (primitiveDeckRoot b), ⟨primitiveDeckRoot b,rfl⟩⟩
  have ha : (a : ℂ).im ≠ 0 := by
    change (primitiveDeckFieldEmbedding b z hz (primitiveDeckRoot b)).im ≠ 0
    rwa [primitiveDeckFieldEmbedding_root]
  apply (Mumford.PeriodDensity.dense_embedding_of_nonreal L a ha).mono
  intro t ht
  obtain ⟨y,rfl⟩ := ht
  exact y.property

variable (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1)

theorem compactPrimitiveHermitianGram_star
    (e : Module.Basis (Fin 6) (PrimitiveDeckField b) (compactPeriodRationalPrimitiveProjector b p hp ζ hζ).range) :
    star (compactPrimitiveHermitianGram b p hp ζ hζ e) = compactPrimitiveHermitianGram b p hp ζ hζ e := by
  apply Matrix.ext
  intro i j
  exact compactPrimitiveHermitian_conjugate_swap b p hp ζ hζ (e j) (e i)

private abbrev P := compactPeriodRationalPrimitiveProjector b p hp ζ hζ
private abbrev H := compactPrimitiveHermitian b p hp ζ hζ

private def compactPrimitiveHermitianLinearLeft (y : (P b p hp ζ hζ).range) :
    (P b p hp ζ hζ).range →ₗ[PrimitiveDeckField b] PrimitiveDeckField b where
  toFun x := H b p hp ζ hζ x y
  map_add' x x' := by
    simp only [H, compactPrimitiveHermitian, map_add, LinearMap.add_apply]
    ring
  map_smul' a x := by
    change H b p hp ζ hζ (a • x) y = a * H b p hp ζ hζ x y
    rw [compactPrimitiveDeck_smul]
    exact compactPrimitiveHermitian_field_left b p hp ζ hζ a x y

theorem compactPrimitiveHermitianGram_det_ne_zero
    (e : Module.Basis (Fin 6) (PrimitiveDeckField b) (P b p hp ζ hζ).range) :
    (compactPrimitiveHermitianGram b p hp ζ hζ e).det ≠ 0 := by
  let M := compactPrimitiveHermitianGram b p hp ζ hζ e
  let L := compactPrimitiveHermitianLinearLeft b p hp ζ hζ
  have hk (w : Fin 6 → PrimitiveDeckField b) (hw : M *ᵥ w = 0) : w = 0 := by
    let x := e.equivFun.symm w
    have hForm (i : Fin 6) : H b p hp ζ hζ x (e i) = M.mulVec w i := by
      change L (e i) (e.equivFun.symm w) = _
      rw [e.equivFun_symm_apply, map_sum]
      simp only [map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, M, compactPrimitiveHermitianGram, Matrix.of_apply]
      change ∑ j, w j * H b p hp ζ hζ (e j) (e i) = ∑ j, H b p hp ζ hζ (e j) (e i) * w j
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hLin : L x = 0 := by
      apply e.ext
      intro i
      change H b p hp ζ hζ (e i) x = 0
      have h := compactPrimitiveHermitian_conjugate_swap b p hp ζ hζ (e i) x
      change primitiveDeckConjugation b (H b p hp ζ hζ x (e i)) = H b p hp ζ hζ (e i) x at h
      rw [← h, hForm, hw]
      exact map_zero _
    have hx : x = 0 := compactPrimitiveHermitian_right_nondegenerate b p hp ζ hζ x fun y => by
      change L x y = 0
      rw [hLin, LinearMap.zero_apply]
    have h := congrArg e.equivFun hx
    simpa only [x, e.equivFun.apply_symm_apply, map_zero] using h
  have hInj : Function.Injective M.mulVec := by
    intro u v h
    exact sub_eq_zero.mp (hk (u - v) (by rw [Matrix.mulVec_sub, h, sub_self]))
  exact ((Matrix.isUnit_iff_isUnit_det M).mp (Matrix.mulVec_injective_iff_isUnit.mp hInj)).ne_zero

theorem compactPrimitiveHermitianGram_inverse_star
    (e : Module.Basis (Fin 6) (PrimitiveDeckField b) (P b p hp ζ hζ).range) :
    star (compactPrimitiveHermitianGram b p hp ζ hζ e)⁻¹ = (compactPrimitiveHermitianGram b p hp ζ hζ e)⁻¹ := by
  rw [show star (compactPrimitiveHermitianGram b p hp ζ hζ e)⁻¹ =
    (star (compactPrimitiveHermitianGram b p hp ζ hζ e))⁻¹ from Matrix.conjTranspose_nonsing_inv _,
      compactPrimitiveHermitianGram_star]

#print axioms primitiveDeckFieldEmbedding_dense
#print axioms compactPrimitiveHermitianGram_star
#print axioms compactPrimitiveHermitianGram_det_ne_zero

end

end MumfordUpstream.CyclicPeriodCompactCurve
