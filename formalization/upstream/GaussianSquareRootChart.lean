import MumfordUpstream.GaussianFamilyNormalForm
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! The actual marked chart after adjoining a square root of the
invertible Gaussian parameter. -/

namespace MumfordUpstream.GaussianWeierstrassScheme

open AlgebraicGeometry CategoryTheory Polynomial
open Mumford.Cubic
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints

noncomputable section

set_option maxHeartbeats 320000

private abbrev R (p : IncidenceIndex → ℂ) := WeierstrassOpenRing p
private abbrev parameter (p : IncidenceIndex → ℂ) := weierstrassParameterUnit p

def gaussianSqrtPolynomial (p : IncidenceIndex → ℂ) : (R p)[X] :=
  X ^ 2 - C (parameter p : R p)

abbrev GaussianSqrtRing (p : IncidenceIndex → ℂ) := AdjoinRoot (gaussianSqrtPolynomial p)

theorem gaussianSqrtPolynomial_monic (p : IncidenceIndex → ℂ) :
    (gaussianSqrtPolynomial p).Monic :=
  monic_X_pow_sub_C _ two_ne_zero

instance (p : IncidenceIndex → ℂ) : Module.Finite (R p) (GaussianSqrtRing p) :=
  (gaussianSqrtPolynomial_monic p).finite_adjoinRoot

private def quadraticUnitEtalePair {A : Type*} [CommRing A] [Algebra ℂ A]
    (c : Aˣ) : StandardEtalePair A where
  f := X ^ 2 - C (c : A)
  monic_f := monic_X_pow_sub_C _ two_ne_zero
  g := 1
  cond := by
    let d := algebraMap ℂ A (2⁻¹ : ℂ)
    have hd : 2 * d = 1 := by
      calc
        _ = algebraMap ℂ A ((2 : ℂ) * 2⁻¹) := by simp only [map_mul, map_ofNat, d]
        _ = 1 := by norm_num
    let u : A := (↑c⁻¹ : A)
    have hu : (c : A) * u = 1 := c.mul_inv
    refine ⟨C (d * u) * X, -C u, 0, ?_⟩
    simp only [derivative_sub, derivative_X_pow, derivative_C,
      sub_zero, Nat.cast_ofNat, pow_zero, map_ofNat]
    have hd' : (2 : A[X]) * C d = 1 := by rw [← map_ofNat C, ← map_mul, hd, map_one]
    have hu' : C (c : A) * C u = 1 := by rw [← map_mul, hu, map_one]
    calc
      _ = C (c : A) * C u + (((2 : A[X]) * C d) - 1) * C u * X ^ 2 := by
        simp only [map_mul]
        ring
      _ = _ := by rw [hd', hu']; ring

/-- Adjoining a square root of a unit in a complex algebra is étale. -/
theorem quadraticUnitAdjoinRoot_etale {A : Type*} [CommRing A] [Algebra ℂ A] (c : Aˣ) :
    Algebra.Etale A (AdjoinRoot ((X : A[X]) ^ 2 - C (c : A))) := by
  let P := quadraticUnitEtalePair c
  let G := AdjoinRoot.mk P.f P.g
  have hG : IsUnit G := by change IsUnit (AdjoinRoot.mk P.f 1); rw [map_one]; exact isUnit_one
  let : IsLocalization.Away G (AdjoinRoot P.f) :=
    IsLocalization.away_of_isUnit_of_bijective _ hG Function.bijective_id
  let e : Localization.Away G ≃ₐ[AdjoinRoot P.f] AdjoinRoot P.f :=
    IsLocalization.algEquiv (Submonoid.powers G) _ _
  exact Algebra.Etale.of_equiv (P.equivAwayAdjoinRoot.trans (e.restrictScalars A))

/-- Adjoining the parameter's square root is étale on the native chart. -/
theorem gaussianSqrtRing_etale (p : IncidenceIndex → ℂ) :
    Algebra.Etale (R p) (GaussianSqrtRing p) := quadraticUnitAdjoinRoot_etale (parameter p)

private abbrev β (p : IncidenceIndex → ℂ) := algebraMap (R p) (GaussianSqrtRing p)
private abbrev ρ (p : IncidenceIndex → ℂ) := AdjoinRoot.root (gaussianSqrtPolynomial p)

theorem gaussianSqrt_root_sq (p : IncidenceIndex → ℂ) : ρ p ^ 2 = β p (parameter p : R p) := by
  have h : AdjoinRoot.mk (gaussianSqrtPolynomial p) (X ^ 2 - C (parameter p : R p)) = 0 :=
    AdjoinRoot.mk_self
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h
  exact h

def gaussianSqrtRootUnit (p : IncidenceIndex → ℂ) : (GaussianSqrtRing p)ˣ := by
  let u := parameter p
  have h : ρ p * (ρ p * β p (↑u⁻¹ : R p)) = 1 := by
    rw [← mul_assoc, ← pow_two, gaussianSqrt_root_sq, ← map_mul, u.mul_inv, map_one]
  exact ⟨ρ p, ρ p * β p (↑u⁻¹ : R p), h, (mul_comm _ _).trans h⟩

theorem gaussianSqrtRootUnit_val (p : IncidenceIndex → ℂ) :
    (gaussianSqrtRootUnit p : GaussianSqrtRing p) = ρ p := rfl

/-- The actual algebraic cover in which the normalized ordinate is
divided by the specified invertible square root. -/
def gaussianSqrtChartMap (p : IncidenceIndex → ℂ) :
    affineSchemeOver ℂ (GaussianSqrtRing p) ⟶ affineSchemeOver ℂ (R p) :=
  affineAlgHomOverSpecEquiv ℂ _ _ (Algebra.algHom (R p) (R p) (GaussianSqrtRing p) |>.restrictScalars ℂ)

theorem gaussianSqrtChartMap_finite (p : IncidenceIndex → ℂ) :
    IsFinite (gaussianSqrtChartMap p).left := by
  change IsFinite (Spec.map (CommRingCat.ofHom (β p)))
  exact (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)

theorem gaussianSqrtChartMap_etale (p : IncidenceIndex → ℂ) :
    Etale (gaussianSqrtChartMap p).left := by
  change Etale (Spec.map (CommRingCat.ofHom (β p)))
  exact (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    (RingHom.etale_algebraMap.mpr (gaussianSqrtRing_etale p))

def gaussianSquareParameterOrdinate (p : IncidenceIndex → ℂ) : GaussianSqrtRing p :=
  β p (gaussianNormalizedOrdinate p) * (↑(gaussianSqrtRootUnit p)⁻¹ : GaussianSqrtRing p)

/-- The original Weierstrass chart has the untwisted fixed-parameter
equation after adjoining (sqrt c), and retains the parameter (c^2). -/
theorem gaussianSquareParameterOrdinate_sq (p : IncidenceIndex → ℂ) :
    gaussianSquareParameterOrdinate p ^ 2 =
      gaussianUntwistedRadicand (β p (parameter p : R p)) (β p (openBase p (MvPolynomial.X 3)))
        (β p (openBase p (firstIncidenceProduct p))) (β p (openBase p (secondIncidenceProduct p))) := by
  let a := gaussianSqrtRootUnit p
  let F := β p
  let c := (parameter p : R p)
  let s := openBase p (MvPolynomial.X 3)
  let P := openBase p (firstIncidenceProduct p)
  let Q := openBase p (secondIncidenceProduct p)
  let D := gaussianUntwistedRadicand (F c) (F s) (F P) (F Q)
  have h := congrArg F (gaussianNormalizedOrdinate_sq p)
  have hD : F (gaussianNormalizedOrdinate p) ^ 2 = F c * D := by
    change F (gaussianNormalizedOrdinate p ^ 2) = F (c * gaussianUntwistedRadicand c s P Q) at h
    simpa only [map_mul, map_pow, map_sub, map_one, map_add, gaussianUntwistedRadicand, D] using h
  have hR : F c = (a : GaussianSqrtRing p) ^ 2 := by
    rw [gaussianSqrtRootUnit_val]
    exact (gaussianSqrt_root_sq p).symm
  change (F (gaussianNormalizedOrdinate p) * (↑a⁻¹ : GaussianSqrtRing p)) ^ 2 = D
  rw [mul_pow, hD, hR]
  calc
    _ = ((a : GaussianSqrtRing p) * (↑a⁻¹ : GaussianSqrtRing p)) ^ 2 * D := by ring
    _ = _ := by rw [a.mul_inv, one_pow, one_mul]

/-- The covering sign fixes the base-change root and acts on the
untwisted ordinate by negation. -/
def gaussianSqrtOddAlgHom (p : IncidenceIndex → ℂ) : GaussianSqrtRing p →ₐ[ℂ] GaussianSqrtRing p :=
  AdjoinRoot.mapAlgHom (gaussianWeierstrassOddAlgHom p) (gaussianSqrtPolynomial p) (gaussianSqrtPolynomial p)
    (by
      simp only [gaussianSqrtPolynomial, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
      change X ^ 2 - C (weierstrassParameterUnit p : R p) ∣
        X ^ 2 - C (gaussianWeierstrassOddAlgHom p (weierstrassParameterUnit p : R p))
      rw [gaussianWeierstrassOdd_parameterUnit])

theorem gaussianSqrtOdd_root (p : IncidenceIndex → ℂ) :
    gaussianSqrtOddAlgHom p (ρ p) = ρ p := by
  simp [gaussianSqrtOddAlgHom]

theorem gaussianSqrtOdd_base (p : IncidenceIndex → ℂ) (x : R p) :
    gaussianSqrtOddAlgHom p (β p x) = β p (gaussianWeierstrassOddAlgHom p x) := by
  simp [gaussianSqrtOddAlgHom, AdjoinRoot.algebraMap_eq]

theorem gaussianSquareParameterOrdinate_odd (p : IncidenceIndex → ℂ) :
    gaussianSqrtOddAlgHom p (gaussianSquareParameterOrdinate p) = -(gaussianSquareParameterOrdinate p) := by
  let a := gaussianSqrtRootUnit p
  let f := gaussianSqrtOddAlgHom p
  have h : Units.map f.toMonoidHom a = a := by
    apply Units.ext
    change f (a : GaussianSqrtRing p) = _
    rw [gaussianSqrtRootUnit_val]
    exact gaussianSqrtOdd_root p
  have h' : f (↑a⁻¹ : GaussianSqrtRing p) = ↑a⁻¹ :=
    congrArg (fun u : (GaussianSqrtRing p)ˣ => (↑u⁻¹ : GaussianSqrtRing p)) h
  change f (β p (gaussianNormalizedOrdinate p) * (↑a⁻¹ : GaussianSqrtRing p)) =
    -(β p (gaussianNormalizedOrdinate p) * (↑a⁻¹ : GaussianSqrtRing p))
  rw [map_mul, h', gaussianSqrtOdd_base, gaussianNormalizedOrdinate_odd, map_neg, neg_mul]

#print axioms gaussianSqrtRing_etale
#print axioms gaussianSqrtChartMap_finite
#print axioms gaussianSqrtChartMap_etale
#print axioms gaussianSquareParameterOrdinate_sq
#print axioms gaussianSquareParameterOrdinate_odd

end

end MumfordUpstream.GaussianWeierstrassScheme
