import Mumford.CyclicPeriodKaehler
import Mumford.CyclicPeriodDeck

/-! Pullback by the deck transformation on the actual meromorphic
differentials of the Gaussian and Eisenstein covers. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic
open scoped KaehlerDifferential

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

private def conjugateDerivation {K A : Type*} [Field K] [Field A] [Algebra K A]
    (d : Derivation K A A) (s : A ≃ₐ[K] A) : Derivation K A A where
  toLinearMap := s.symm.toLinearMap.comp (d.toLinearMap.comp s.toLinearMap)
  map_one_eq_zero' := by simp
  leibniz' x y := by
    change s.symm (d (s (x*y))) = x * s.symm (d (s y)) + y * s.symm (d (s x))
    rw [map_mul,d.leibniz]
    simp only [smul_eq_mul,map_add,map_mul,AlgEquiv.symm_apply_apply]

private theorem derivation_eq_of_generator {K A : Type*} [Field K] [Field A] [Algebra K A]
    (e : Ω[A⁄K] ≃ₗ[A] A) (t : A) (he : e (KaehlerDifferential.D K A t) = 1)
    (d d' : Derivation K A A) (h : d t = d' t) : d = d' := by
  have hL : d.liftKaehlerDifferential = d'.liftKaehlerDifferential := by
    apply LinearMap.ext
    intro v
    have hv : e v • KaehlerDifferential.D K A t = v := by
      apply e.injective
      rw [map_smul,he,smul_eq_mul,mul_one]
    have hV := congrArg d.liftKaehlerDifferential hv
    have hV' := congrArg d'.liftKaehlerDifferential hv
    simp only [map_smul,Derivation.liftKaehlerDifferential_comp_D] at hV hV'
    rw [← hV,← hV',h]
  ext x
  have hx := LinearMap.congr_fun hL (KaehlerDifferential.D K A x)
  simpa only [Derivation.liftKaehlerDifferential_comp_D] using hx

variable {K : Type*} [Field K] [CharZero K] (b : CoverType) (p : IncidenceIndex → K)
variable [Fact (Irreducible (coverPolynomial b p))]

variable (zeta : RatFunc K) (hzeta : zeta ^ b.coverDegree = 1)

def deckDifferential (w : CurveDifferential b p) : CurveDifferential b p :=
  (curveDifferentialCoordinate b p).symm
    (deck b p zeta hzeta (curveDifferentialCoordinate b p w))

@[simp] theorem deckDifferential_dt : deckDifferential b p zeta hzeta (dt b p) = dt b p := by
  apply (curveDifferentialCoordinate b p).injective
  simp [deckDifferential,curveDifferentialCoordinate_dt]

theorem deckDifferential_smul (r : CurveField b p) (w : CurveDifferential b p) :
    deckDifferential b p zeta hzeta (r • w) =
      (deck b p zeta hzeta r) • deckDifferential b p zeta hzeta w := by
  apply (curveDifferentialCoordinate b p).injective
  simp [deckDifferential,smul_eq_mul]

/-- The displayed map is the pullback on Kähler differentials. -/
theorem deckDifferential_D (x : CurveField b p) :
    deckDifferential b p zeta hzeta (KaehlerDifferential.D K (CurveField b p) x) =
      KaehlerDifferential.D K (CurveField b p) (deck b p zeta hzeta x) := by
  let A := CurveField b p
  let s : A ≃ₐ[K] A := (deck b p zeta hzeta).restrictScalars K
  let e := curveDifferentialCoordinate b p
  let d := e.toLinearMap.compDer (KaehlerDifferential.D K A)
  let t : A := algebraMap (RatFunc K) A (algebraMap K[X] (RatFunc K) X)
  have hst : s t = t := (deck b p zeta hzeta).commutes _
  have hdt : d t = 1 := curveDifferentialCoordinate_dt b p
  have hD : conjugateDerivation d s t = d t := by
    change s.symm (d (s t)) = d t
    rw [hst,hdt,map_one]
  have h := derivation_eq_of_generator e t (curveDifferentialCoordinate_dt b p) _ _ hD
  have hx := Derivation.congr_fun h x
  change s.symm (d (s x)) = d x at hx
  have hEq : s (d x) = d (s x) := by rw [← hx,s.apply_symm_apply]
  apply e.injective
  change e (e.symm (s (d x))) = d (s x)
  rw [e.apply_symm_apply,hEq]

/-- The form (dt/y) has the inverse deck character. -/
theorem firstDifferential_eigen :
    deckDifferential b p zeta hzeta (firstDifferential b p) =
      (algebraMap (RatFunc K) (CurveField b p) zeta)⁻¹ • firstDifferential b p := by
  rw [firstDifferential,deckDifferential_smul,deckDifferential_dt,
    map_inv₀,deck_coveringCoordinate,mul_inv_rev,smul_smul]
  rw [mul_comm]

/-- The five displayed opposite-character forms carry the deck
character (zeta). -/
theorem oppositeDifferential_eigen (j : Fin 5) :
    deckDifferential b p zeta hzeta (oppositeDifferential b p j) =
      (algebraMap (RatFunc K) (CurveField b p) zeta) • oppositeDifferential b p j := by
  let A := CurveField b p
  let a : A := algebraMap (RatFunc K) A zeta
  let g : A := algebraMap K[X] A (oppositeNumerator b p j)
  have hPow : a ^ b.coverDegree = 1 := by
    change (algebraMap (RatFunc K) A zeta) ^ b.coverDegree = 1
    rw [← map_pow,hzeta,map_one]
  have ha : a ≠ 0 := by
    intro h
    rw [h,zero_pow b.coverDegree_ne_zero] at hPow
    exact zero_ne_one hPow
  have hA : a ^ (b.coverDegree - 1) = a⁻¹ := by
    rw [← one_div]
    apply (eq_div_iff ha).mpr
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr b.coverDegree_ne_zero), hPow]
  have hg : deck b p zeta hzeta g = g := by
    change deck b p zeta hzeta (algebraMap K[X] A (oppositeNumerator b p j)) = _
    rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) A, AlgEquiv.commutes]
    rfl
  rw [oppositeDifferential,deckDifferential_smul,deckDifferential_dt,map_div₀,map_pow,deck_coveringCoordinate,mul_pow]
  change (deck b p zeta hzeta g /
    (a ^ (b.coverDegree - 1) * coveringCoordinate b p ^ (b.coverDegree - 1))) • dt b p =
    a • (g / coveringCoordinate b p ^ (b.coverDegree - 1)) • dt b p
  rw [hg,hA,smul_smul]
  congr 1
  rw [div_mul_eq_div_div,div_inv_eq_mul]
  ring

#print axioms deckDifferential_D
#print axioms firstDifferential_eigen
#print axioms oppositeDifferential_eigen

end

end Mumford.CyclicPeriodField
