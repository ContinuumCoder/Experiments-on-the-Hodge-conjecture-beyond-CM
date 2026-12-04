import Mumford.CyclicPeriodField
import Mumford.PeriodDifferential
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial

/-! Actual rational differentials on the Gaussian and Eisenstein period
curves, and their products as quadratic differentials. -/

namespace Mumford.CyclicPeriodField

open Polynomial TensorProduct Mumford.Cubic
open scoped KaehlerDifferential

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

private def baseChangeDifferentialCoordinate
    (R S T : Type*) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [Algebra.FormallyEtale S T] (e : Ω[S⁄R] ≃ₗ[S] S) : Ω[T⁄R] ≃ₗ[T] T :=
  (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R S T).symm.trans
    ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl T T) e).trans
      (TensorProduct.AlgebraTensorModule.rid (R := S) (A := T) (M := T)))

private theorem baseChangeDifferentialCoordinate_D
    (R S T : Type*) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [Algebra.FormallyEtale S T] (e : Ω[S⁄R] ≃ₗ[S] S) (s : S) :
    baseChangeDifferentialCoordinate R S T e (KaehlerDifferential.D R T (algebraMap S T s)) =
      algebraMap S T (e (KaehlerDifferential.D R S s)) := by
  simp [baseChangeDifferentialCoordinate,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    Algebra.smul_def]

variable (K : Type*) [Field K] [CharZero K]

private instance ratFunc_formallyEtale : Algebra.FormallyEtale K[X] (RatFunc K) :=
  Algebra.FormallyEtale.of_isLocalization (Rₘ := RatFunc K) (nonZeroDivisors K[X])

/-- The differential coordinate on the base sends (dt) to one. -/
def ratFuncDifferentialCoordinate : Ω[RatFunc K⁄K] ≃ₗ[RatFunc K] RatFunc K :=
  baseChangeDifferentialCoordinate K K[X] (RatFunc K) (KaehlerDifferential.polynomialEquiv K)

omit [CharZero K] in
theorem ratFuncDifferentialCoordinate_dt :
    ratFuncDifferentialCoordinate K (KaehlerDifferential.D K (RatFunc K) (algebraMap K[X] (RatFunc K) X)) = 1 := by
  rw [ratFuncDifferentialCoordinate,baseChangeDifferentialCoordinate_D,
    KaehlerDifferential.polynomialEquiv_D,derivative_X,map_one]

variable {K} (b : CoverType) (p : IncidenceIndex → K)
variable [Fact (Irreducible (coverPolynomial b p))]

private instance curveField_formallyEtale : Algebra.FormallyEtale (RatFunc K) (CurveField b p) := by
  let basis := AdjoinRoot.powerBasisAux' (monic_X_pow_sub_C
    (algebraMap K[X] (RatFunc K) (coverBranchPolynomial b p)) b.coverDegree_ne_zero)
  let : FiniteDimensional (RatFunc K) (CurveField b p) := Module.Finite.of_basis basis
  exact Algebra.FormallyEtale.of_isSeparable _ _

abbrev CurveDifferential := Ω[CurveField b p⁄K]

/-- The coordinate on the one-dimensional space of actual meromorphic
differentials on the cover induced by the map to the base line. -/
def curveDifferentialCoordinate : CurveDifferential b p ≃ₗ[CurveField b p] CurveField b p :=
  baseChangeDifferentialCoordinate K (RatFunc K) (CurveField b p) (ratFuncDifferentialCoordinate K)

def dt : CurveDifferential b p :=
  KaehlerDifferential.D K (CurveField b p) (algebraMap (RatFunc K) (CurveField b p)
    (algebraMap K[X] (RatFunc K) X))

theorem curveDifferentialCoordinate_D_algebraMap (f : RatFunc K) :
    curveDifferentialCoordinate b p (KaehlerDifferential.D K (CurveField b p)
      (algebraMap (RatFunc K) (CurveField b p) f)) =
      algebraMap (RatFunc K) (CurveField b p)
        (ratFuncDifferentialCoordinate K (KaehlerDifferential.D K (RatFunc K) f)) :=
  baseChangeDifferentialCoordinate_D K (RatFunc K) (CurveField b p) (ratFuncDifferentialCoordinate K) f

theorem curveDifferentialCoordinate_dt : curveDifferentialCoordinate b p (dt b p) = 1 := by
  rw [curveDifferentialCoordinate,dt,baseChangeDifferentialCoordinate_D,
    ratFuncDifferentialCoordinate_dt,map_one]

theorem dt_ne_zero : dt b p ≠ 0 := by
  intro h
  let e := curveDifferentialCoordinate b p
  have he : e (dt b p) = 1 := curveDifferentialCoordinate_dt b p
  apply (zero_ne_one : (0 : CurveField b p) ≠ 1)
  calc
    (0 : CurveField b p) = e 0 := (e.map_zero).symm
    _ = e (dt b p) := congrArg (fun v : CurveDifferential b p => e v) h.symm
    _ = 1 := he

omit [CharZero K] in
theorem coveringCoordinate_ne_zero : coveringCoordinate b p ≠ 0 := by
  intro hz
  have hMonicP : (firstBranchPolynomial p).Monic :=
    monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have hMonicQ : (lastBranchPolynomial p).Monic :=
    monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have hf : coverBranchPolynomial b p ≠ 0 := ((hMonicP.pow _).mul hMonicQ).ne_zero
  have he := coveringCoordinate_pow b p
  rw [hz,zero_pow b.coverDegree_ne_zero] at he
  have h₀ : algebraMap K[X] (RatFunc K) (coverBranchPolynomial b p) = 0 :=
    (algebraMap (RatFunc K) (CurveField b p)).injective (he.symm.trans (map_zero _).symm)
  exact hf ((RatFunc.algebraMap_injective K) (h₀.trans (map_zero _).symm))

def firstDifferential : CurveDifferential b p := (coveringCoordinate b p)⁻¹ • dt b p

def oppositeNumerator (j : Fin 5) : K[X] :=
  X ^ (j : ℕ) * (firstBranchPolynomial p) ^ (b.firstExponent - 1)

def oppositeDifferential (j : Fin 5) : CurveDifferential b p :=
  (algebraMap K[X] (CurveField b p) (oppositeNumerator b p j) /
    coveringCoordinate b p ^ (b.coverDegree - 1)) • dt b p

def quadraticDifferential (j : Fin 5) : CurveDifferential b p ⊗[CurveField b p] CurveDifferential b p :=
  (algebraMap K[X] (CurveField b p) (X ^ (j : ℕ)) /
    algebraMap K[X] (CurveField b p) (firstBranchPolynomial p * lastBranchPolynomial p)) •
      (dt b p ⊗ₜ[CurveField b p] dt b p)

omit [CharZero K] in
/-- The product in the actual tensor square is the corresponding
simple-pole quadratic differential of the manuscript. -/
theorem product_first_oppositeDifferential (j : Fin 5) :
    firstDifferential b p ⊗ₜ[CurveField b p] oppositeDifferential b p j = quadraticDifferential b p j := by
  have h := coveringCoordinate_pow b p
  rw [← IsScalarTower.algebraMap_apply K[X] (RatFunc K) (CurveField b p)] at h
  have hCoeff : (coveringCoordinate b p)⁻¹ *
      (algebraMap K[X] (CurveField b p) (oppositeNumerator b p j) /
        coveringCoordinate b p ^ (b.coverDegree - 1)) =
      algebraMap K[X] (CurveField b p) (X ^ (j : ℕ)) /
        algebraMap K[X] (CurveField b p) (firstBranchPolynomial p * lastBranchPolynomial p) := by
    cases b
    · simp only [coverBranchPolynomial,CoverType.firstExponent,CoverType.coverDegree,pow_one] at h
      simpa [oppositeNumerator,CoverType.firstExponent,CoverType.coverDegree] using
        PeriodDifferential.gaussian_product (firstBranchPolynomial p) (lastBranchPolynomial p) _ h j
    · simp only [coverBranchPolynomial,CoverType.firstExponent,CoverType.coverDegree] at h
      simpa [oppositeNumerator,CoverType.firstExponent,CoverType.coverDegree] using
        PeriodDifferential.eisenstein_product (firstBranchPolynomial p) (lastBranchPolynomial p) _
          (coveringCoordinate_ne_zero _ p) h j
  rw [firstDifferential,oppositeDifferential,quadraticDifferential,
    TensorProduct.smul_tmul_smul,hCoeff]

def quadraticDifferentialCoordinate :
    (CurveDifferential b p ⊗[CurveField b p] CurveDifferential b p) ≃ₗ[CurveField b p] CurveField b p :=
  (TensorProduct.congr (curveDifferentialCoordinate b p) (curveDifferentialCoordinate b p)).trans
    (TensorProduct.rid (CurveField b p) (CurveField b p))

@[simp] theorem quadraticDifferentialCoordinate_dt_tensor_dt :
    quadraticDifferentialCoordinate b p (dt b p ⊗ₜ[CurveField b p] dt b p) = 1 := by
  simp [quadraticDifferentialCoordinate,curveDifferentialCoordinate_dt]

private def pullbackBaseQuadraticDifferential :
    RatFunc K →ₗ[K] (CurveDifferential b p ⊗[CurveField b p] CurveDifferential b p) :=
  ((quadraticDifferentialCoordinate b p).symm.restrictScalars K).toLinearMap.comp
    (IsScalarTower.toAlgHom K (RatFunc K) (CurveField b p)).toLinearMap

private theorem pullbackBaseQuadraticDifferential_injective :
    Function.Injective (pullbackBaseQuadraticDifferential b p) :=
  (quadraticDifferentialCoordinate b p).symm.injective.comp
    (algebraMap (RatFunc K) (CurveField b p)).injective

private theorem pullbackBaseQuadraticDifferential_fraction (j : Fin 5) :
    pullbackBaseQuadraticDifferential b p
      (algebraMap K[X] (RatFunc K) (X ^ (j : ℕ)) /
        algebraMap K[X] (RatFunc K) (firstBranchPolynomial p * lastBranchPolynomial p)) =
      quadraticDifferential b p j := by
  apply (quadraticDifferentialCoordinate b p).injective
  change quadraticDifferentialCoordinate b p ((quadraticDifferentialCoordinate b p).symm _) = _
  rw [LinearEquiv.apply_symm_apply,quadraticDifferential,map_smul,quadraticDifferentialCoordinate_dt_tensor_dt,smul_eq_mul,mul_one]
  change algebraMap (RatFunc K) (CurveField b p)
    (algebraMap K[X] (RatFunc K) (X ^ (j : ℕ)) /
      algebraMap K[X] (RatFunc K) (firstBranchPolynomial p * lastBranchPolynomial p)) = _
  simp only [map_div₀, ← IsScalarTower.algebraMap_apply]

/-- The five products are linearly independent on the actual curve
function field when taken as quadratic differentials over the ground field. -/
theorem linearIndependent_product_differentials :
    LinearIndependent K (fun j : Fin 5 =>
      firstDifferential b p ⊗ₜ[CurveField b p] oppositeDifferential b p j) := by
  let d := firstBranchPolynomial p * lastBranchPolynomial p
  have hd : d ≠ 0 := by
    apply mul_ne_zero
    · exact (monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _) : (firstBranchPolynomial p).Monic).ne_zero
    · exact (monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _) : (lastBranchPolynomial p).Monic).ne_zero
  let B := PeriodDifferential.quadraticCoefficientBasis d hd
  let f := (pullbackBaseQuadraticDifferential b p).comp ((PeriodDifferential.quadraticCoefficients d).subtype)
  have hf : Function.Injective f := (pullbackBaseQuadraticDifferential_injective b p).comp Subtype.val_injective
  have hB : LinearIndependent K (f ∘ B) := B.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr hf)
  convert hB using 1
  funext j
  rw [product_first_oppositeDifferential]
  change quadraticDifferential b p j = pullbackBaseQuadraticDifferential b p
    (((PeriodDifferential.quadraticCoefficientBasis d hd) j : PeriodDifferential.quadraticCoefficients d) : RatFunc K)
  rw [PeriodDifferential.quadraticCoefficientBasis_apply]
  exact (pullbackBaseQuadraticDifferential_fraction b p j).symm

#print axioms curveDifferentialCoordinate_dt
#print axioms product_first_oppositeDifferential
#print axioms linearIndependent_product_differentials

end

end Mumford.CyclicPeriodField
