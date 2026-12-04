import Mumford.CyclicPeriodField

/-! The deck automorphism of the actual Kummer function field. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {K : Type*} [Field K]
variable (b : CoverType) (p : IncidenceIndex → K)

private def deckHom (zeta : RatFunc K) (hzeta : zeta ^ b.coverDegree = 1) :
    CurveField b p →ₐ[RatFunc K] CurveField b p :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId (RatFunc K) (CurveField b p))
    (algebraMap (RatFunc K) (CurveField b p) zeta * coveringCoordinate b p) (by
      change eval₂ (algebraMap (RatFunc K) (CurveField b p)) _
        (X ^ b.coverDegree - C (algebraMap K[X] (RatFunc K) (coverBranchPolynomial b p))) = 0
      rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, mul_pow, ← map_pow,
        hzeta, map_one, one_mul, coveringCoordinate_pow, sub_self])

private theorem deckHom_coveringCoordinate (zeta : RatFunc K) (hzeta : zeta ^ b.coverDegree = 1) :
    deckHom b p zeta hzeta (coveringCoordinate b p) =
      algebraMap (RatFunc K) (CurveField b p) zeta * coveringCoordinate b p :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

private theorem inverse_root (zeta : RatFunc K) (hzeta : zeta ^ b.coverDegree = 1) :
    zeta⁻¹ ^ b.coverDegree = 1 := by rw [inv_pow,hzeta,inv_one]

private theorem root_ne_zero (zeta : RatFunc K) (hzeta : zeta ^ b.coverDegree = 1) :
    zeta ≠ 0 := by
  intro h
  rw [h,zero_pow (CoverType.coverDegree_ne_zero b)] at hzeta
  exact zero_ne_one hzeta

private theorem deckHom_comp_inverse (zeta : RatFunc K) (hzeta : zeta ^ b.coverDegree = 1) :
    (deckHom b p zeta hzeta).comp (deckHom b p zeta⁻¹ (inverse_root b zeta hzeta)) =
      AlgHom.id (RatFunc K) (CurveField b p) := by
  apply AdjoinRoot.algHom_ext
  change deckHom b p zeta hzeta (deckHom b p zeta⁻¹ (inverse_root b zeta hzeta)
    (coveringCoordinate b p)) = coveringCoordinate b p
  rw [deckHom_coveringCoordinate,map_mul,AlgHom.commutes,deckHom_coveringCoordinate,
    ← mul_assoc, ← map_mul,inv_mul_cancel₀ (root_ne_zero b zeta hzeta),map_one,one_mul]

/-- The automorphism of the curve function field lifting (ymapstozeta y). -/
def deck (zeta : RatFunc K) (hzeta : zeta ^ b.coverDegree = 1) :
    CurveField b p ≃ₐ[RatFunc K] CurveField b p :=
  AlgEquiv.ofAlgHom (deckHom b p zeta hzeta) (deckHom b p zeta⁻¹ (inverse_root b zeta hzeta))
    (deckHom_comp_inverse b p zeta hzeta) (by
      simpa only [inv_inv] using deckHom_comp_inverse b p zeta⁻¹ (inverse_root b zeta hzeta))

@[simp] theorem deck_coveringCoordinate (zeta : RatFunc K) (hzeta : zeta ^ b.coverDegree = 1) :
    deck b p zeta hzeta (coveringCoordinate b p) =
      algebraMap (RatFunc K) (CurveField b p) zeta * coveringCoordinate b p :=
  deckHom_coveringCoordinate b p zeta hzeta

#print axioms deck
#print axioms deck_coveringCoordinate

end

end Mumford.CyclicPeriodField
