import Mumford.CyclicPeriodReciprocalEquation
import Mathlib.FieldTheory.RatFunc.IntermediateField

/-! The reciprocal variable presents the same Kummer function field. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic
open scoped RatFunc

noncomputable section

set_option maxHeartbeats 800000

private abbrev K := RatFunc ℂ

private theorem invX_transcendental : Transcendental ℂ ((RatFunc.X : K)⁻¹) := by
  intro h
  exact RatFunc.transcendental_X (IsAlgebraic.inv_iff.mp h)

private theorem invX_adjoin : IntermediateField.adjoin ℂ {((RatFunc.X : K)⁻¹)} = ⊤ := by
  apply eq_top_iff.mpr
  rw [← RatFunc.adjoin_X]
  apply IntermediateField.adjoin_le_iff.mpr
  intro x hx
  obtain rfl := Set.mem_singleton_iff.mp hx
  have h := IntermediateField.subset_adjoin ℂ {((RatFunc.X : K)⁻¹)}
    (Set.mem_singleton ((RatFunc.X : K)⁻¹))
  simpa only [SetLike.mem_coe, inv_inv] using (IntermediateField.adjoin ℂ {((RatFunc.X : K)⁻¹)}).inv_mem h

/-- The automorphism of the base rational function field taking X to 1/X. -/
def reciprocalRatFunc : K ≃ₐ[ℂ] K :=
  (RatFunc.algEquivOfTranscendental (RatFunc.X : K)⁻¹ invX_transcendental).trans
    ((IntermediateField.equivOfEq invX_adjoin).trans IntermediateField.topEquiv)

theorem reciprocalRatFunc_X : reciprocalRatFunc RatFunc.X = (RatFunc.X : K)⁻¹ :=
  RatFunc.algEquivOfTranscendental_X (RatFunc.X : K)⁻¹ invX_transcendental

theorem reciprocalRatFunc_polynomial (q : ℂ[X]) :
    reciprocalRatFunc (algebraMap ℂ[X] K q) = aeval ((RatFunc.X : K)⁻¹) q := by
  change (↑(RatFunc.algEquivOfTranscendental (RatFunc.X : K)⁻¹ invX_transcendental
    (algebraMap ℂ[X] K q)) : K) = _
  rw [RatFunc.algEquivOfTranscendental_algebraMap]
  exact IntermediateField.AdjoinSimple.coe_aeval_gen_apply ℂ ((RatFunc.X : K)⁻¹) q

variable (b : CoverType) (p : IncidenceIndex → ℂ)

def reciprocalKummerPolynomial : K[X] :=
  X ^ b.coverDegree - C (aeval ((RatFunc.X : K)⁻¹) (coverReciprocalPolynomial b p))

abbrev ReciprocalCurveField := AdjoinRoot (reciprocalKummerPolynomial b p)

private def m : K := (RatFunc.X : K)^2

private theorem m_ne_zero : m ≠ 0 := pow_ne_zero 2 RatFunc.X_ne_zero

private theorem reciprocalRoot_pow :
    AdjoinRoot.root (reciprocalKummerPolynomial b p)^b.coverDegree =
      algebraMap K (ReciprocalCurveField b p)
        (aeval ((RatFunc.X : K)⁻¹) (coverReciprocalPolynomial b p)) := by
  have h : AdjoinRoot.mk (reciprocalKummerPolynomial b p) (reciprocalKummerPolynomial b p) = 0 :=
    AdjoinRoot.mk_self
  rw [reciprocalKummerPolynomial, map_sub, map_pow, AdjoinRoot.mk_C] at h
  exact sub_eq_zero.mp h

private theorem scaledReciprocalRoot_pow :
    ((algebraMap K (ReciprocalCurveField b p)) m *
      AdjoinRoot.root (reciprocalKummerPolynomial b p)) ^ b.coverDegree =
        algebraMap K (ReciprocalCurveField b p)
          (algebraMap ℂ[X] K (coverBranchPolynomial b p)) := by
  rw [mul_pow, reciprocalRoot_pow, ← map_pow, ← map_mul, coverReciprocalPolynomial_aeval_inv_X]
  congr 1
  have hm : (RatFunc.X : K)^(2 * b.coverDegree) ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  rw [m, ← pow_mul, mul_comm, div_mul_cancel₀ _ hm]

variable [Fact (Irreducible (coverPolynomial b p))]

private theorem reciprocalCoveringCoordinate_scaled :
    reciprocalCoveringCoordinate b p =
      algebraMap K (CurveField b p) m⁻¹ * coveringCoordinate b p := by
  rw [reciprocalCoveringCoordinate, div_eq_mul_inv, mul_comm, m, map_inv₀, map_pow]

private def fromReciprocal : ReciprocalCurveField b p →ₐ[K] CurveField b p :=
  AdjoinRoot.liftAlgHom (reciprocalKummerPolynomial b p) (Algebra.ofId K (CurveField b p))
    (reciprocalCoveringCoordinate b p) (by
      change aeval (reciprocalCoveringCoordinate b p) (reciprocalKummerPolynomial b p) = 0
      rw [reciprocalKummerPolynomial, map_sub, map_pow, aeval_X, aeval_C,
        reciprocalCoveringCoordinate_pow, sub_self])

private def toReciprocal : CurveField b p →ₐ[K] ReciprocalCurveField b p :=
  AdjoinRoot.liftAlgHom (coverPolynomial b p) (Algebra.ofId K (ReciprocalCurveField b p))
    (algebraMap K (ReciprocalCurveField b p) m * AdjoinRoot.root (reciprocalKummerPolynomial b p))
    (by
      change aeval (algebraMap K (ReciprocalCurveField b p) m *
        AdjoinRoot.root (reciprocalKummerPolynomial b p)) (coverPolynomial b p) = 0
      rw [coverPolynomial, map_sub, map_pow, aeval_X, aeval_C, scaledReciprocalRoot_pow, sub_self])

private theorem fromReciprocal_root :
    fromReciprocal b p (AdjoinRoot.root (reciprocalKummerPolynomial b p)) = reciprocalCoveringCoordinate b p :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

private theorem toReciprocal_root :
    toReciprocal b p (coveringCoordinate b p) =
      algebraMap K (ReciprocalCurveField b p) m * AdjoinRoot.root (reciprocalKummerPolynomial b p) :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

/-- The root of the reciprocal polynomial is the actual coordinate y/X². -/
def reciprocalCurveFieldEquiv : ReciprocalCurveField b p ≃ₐ[K] CurveField b p :=
  AlgEquiv.ofAlgHom (fromReciprocal b p) (toReciprocal b p) (by
    apply AdjoinRoot.algHom_ext
    change fromReciprocal b p (toReciprocal b p (coveringCoordinate b p)) = coveringCoordinate b p
    rw [toReciprocal_root, map_mul, AlgHom.commutes, fromReciprocal_root,
      reciprocalCoveringCoordinate_scaled, ← mul_assoc, ← map_mul, mul_inv_cancel₀ m_ne_zero,
      map_one, one_mul]) (by
    apply AdjoinRoot.algHom_ext
    change toReciprocal b p (fromReciprocal b p (AdjoinRoot.root (reciprocalKummerPolynomial b p))) =
      AdjoinRoot.root (reciprocalKummerPolynomial b p)
    rw [fromReciprocal_root, reciprocalCoveringCoordinate_scaled, map_mul, AlgHom.commutes,
      toReciprocal_root, ← mul_assoc, ← map_mul, inv_mul_cancel₀ m_ne_zero, map_one, one_mul])

theorem reciprocalCurveFieldEquiv_root :
    reciprocalCurveFieldEquiv b p (AdjoinRoot.root (reciprocalKummerPolynomial b p)) =
      reciprocalCoveringCoordinate b p := fromReciprocal_root b p

#print axioms reciprocalRatFunc_X
#print axioms reciprocalCurveFieldEquiv_root

end

end Mumford.CyclicPeriodField
