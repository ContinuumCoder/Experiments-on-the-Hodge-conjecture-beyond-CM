import Mumford.CyclicIntegralCharacterComponents
import Mumford.CyclicGaussianIntegralCoefficients

/-! The finite chart of the Gaussian curve, including every branch point. -/

namespace Mumford.CyclicGaussianAffineNormalization

open Polynomial Module Mumford.Cubic Mumford.CyclicPeriodField
open Mumford.CyclicIntegralCharacterComponents Mumford.CyclicGaussianIntegralCoefficients

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable (p : IncidenceIndex → ℂ)

private abbrev R := ℂ[X]
private abbrev K := RatFunc ℂ
private abbrev E := CurveField .gaussian p

def gaussianAffinePolynomial : R[X] := X ^ 4 - C (coverBranchPolynomial .gaussian p)

private theorem gaussianAffinePolynomial_monic : (gaussianAffinePolynomial p).Monic :=
  monic_X_pow_sub_C _ (by decide)

private theorem gaussianAffinePolynomial_map : (gaussianAffinePolynomial p).map (algebraMap R K) =
    coverPolynomial .gaussian p := by
  simp [gaussianAffinePolynomial, coverPolynomial, CoverType.coverDegree]

abbrev GaussianAffineRing := AdjoinRoot (gaussianAffinePolynomial p)

/-- The root map into the actual extension of the rational function field. -/
def affineToField : GaussianAffineRing p →ₐ[R] E p :=
  AdjoinRoot.mapAlgHom (Algebra.ofId R K) (gaussianAffinePolynomial p) (coverPolynomial .gaussian p)
    (dvd_of_eq (gaussianAffinePolynomial_map p).symm)

private theorem affineToField_mk (q : R[X]) :
    affineToField p (AdjoinRoot.mk (gaussianAffinePolynomial p) q) =
      AdjoinRoot.mk (coverPolynomial .gaussian p) (q.map (algebraMap R K)) := by
  have h : (affineToField p).toRingHom.comp (AdjoinRoot.mk (gaussianAffinePolynomial p)) =
      (AdjoinRoot.mk (coverPolynomial .gaussian p)).comp (mapRingHom (algebraMap R K)) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [affineToField, AdjoinRoot.mk_C]
    · change affineToField p (AdjoinRoot.root (gaussianAffinePolynomial p)) =
        AdjoinRoot.mk (coverPolynomial .gaussian p) (X.map (algebraMap R K))
      rw [map_X, AdjoinRoot.mk_X]
      exact AdjoinRoot.map_root _ _ _ (dvd_of_eq (gaussianAffinePolynomial_map p).symm)
  exact RingHom.congr_fun h q

theorem affineToField_injective : Function.Injective (affineToField p) := by
  apply (injective_iff_map_eq_zero (affineToField p)).mpr
  intro x hx
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [affineToField_mk, AdjoinRoot.mk_eq_zero] at hx
  rw [AdjoinRoot.mk_eq_zero, ← modByMonic_eq_zero_iff_dvd (gaussianAffinePolynomial_monic p)]
  apply Polynomial.map_injective (algebraMap R K) (IsFractionRing.injective R K)
  rw [Polynomial.map_zero, map_modByMonic _ (gaussianAffinePolynomial_monic p), gaussianAffinePolynomial_map]
  exact (modByMonic_eq_zero_iff_dvd (monic_X_pow_sub_C _ (by decide))).mpr hx

private theorem integral_mem_affineRange (hp : Function.Injective p) {x : E p}
    (hx : IsIntegral R x) : ∃ y, affineToField p y = x := by
  let : Fact (Irreducible (coverPolynomial .gaussian p)) :=
    ⟨coverPolynomial_irreducible .gaussian p hp⟩
  let B := characterBasis .gaussian p
  have hpowers (i : Fin 4) :
      IsIntegral R ((B.repr x i : K) ^ 4 * (algebraMap R K (coverBranchPolynomial .gaussian p)) ^ (i : ℕ)) := by
    have hi := character_component_integral .gaussian p i x hx
    let F := algebraMap K (E p)
    let Y := coveringCoordinate .gaussian p
    let c : K := B.repr x i
    let q := algebraMap R K (coverBranchPolynomial .gaussian p)
    have hY₄ : Y^4 = F q := coveringCoordinate_pow .gaussian p
    have hY : (Y^(i : ℕ))^4 = (F q)^(i : ℕ) := by
      rw [← pow_mul, Nat.mul_comm (i : ℕ) 4, pow_mul, hY₄]
    have hpow : (c • Y^(i : ℕ))^4 = F (c^4 * q^(i : ℕ)) := by
      rw [Algebra.smul_def, mul_pow, hY]
      change (F c)^4 * (F q)^(i : ℕ) = F (c^4 * q^(i : ℕ))
      rw [map_mul F, map_pow F, map_pow F]
    have ha := hi.pow 4
    change IsIntegral R (((B.repr x i : K) • coveringCoordinate .gaussian p ^ (i : ℕ))^4) at ha
    rw [hpow] at ha
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom R K (E p))
      (algebraMap K (E p)).injective).mp ha
  choose a ha using fun i : Fin 4 => gaussian_polynomial_of_integral_power p hp i (B.repr x i) (hpowers i)
  let y : GaussianAffineRing p :=
    ∑ i : Fin 4, algebraMap R (GaussianAffineRing p) (a i) *
      AdjoinRoot.root (gaussianAffinePolynomial p) ^ (i : ℕ)
  have hy :
      affineToField p (AdjoinRoot.root (gaussianAffinePolynomial p)) = coveringCoordinate .gaussian p :=
    AdjoinRoot.map_root _ _ _ (dvd_of_eq (gaussianAffinePolynomial_map p).symm)
  refine ⟨y, ?_⟩
  calc
    affineToField p y = ∑ i : Fin 4, (B.repr x i : K) • B i := by
      dsimp only [y]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul, AlgHom.commutes, map_pow, hy]
      change algebraMap R (E p) (a i) * coveringCoordinate .gaussian p ^ (i : ℕ) = (B.repr x i : K) • B i
      rw [IsScalarTower.algebraMap_apply R K (E p), ha i, characterBasis_apply, Algebra.smul_def]
    _ = x := B.sum_repr x

/-- The Gaussian coordinate ring is exactly the integral closure of
the full affine parameter line, including all eight branch points. -/
def gaussianAffineIntegralClosureEquiv (hp : Function.Injective p) :
    GaussianAffineRing p ≃ₐ[R] integralClosure R (E p) := by
  haveI := AdjoinRoot.isIntegral_of_monic (gaussianAffinePolynomial_monic p)
  let f := AlgHom.codRestrict (affineToField p) (integralClosure R (E p)) fun y => by
    rw [mem_integralClosure_iff]
    exact (Algebra.IsIntegral.isIntegral y).map (affineToField p)
  refine AlgEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    exact affineToField_injective p (congrArg Subtype.val h)
  · intro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := integral_mem_affineRange p hp hx
    exact ⟨y, Subtype.ext hy⟩

#print axioms gaussianAffineIntegralClosureEquiv

end

end Mumford.CyclicGaussianAffineNormalization
