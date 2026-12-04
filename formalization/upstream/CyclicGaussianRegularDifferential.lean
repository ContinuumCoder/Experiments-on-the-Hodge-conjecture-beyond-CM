import MumfordUpstream.CyclicGaussianSmoothProjective
import MumfordUpstream.CyclicPeriodUnbranchedDifferential
import Mumford.CyclicPeriodKaehler
import Mathlib.FieldTheory.Separable

/-! The first Gaussian eigenform has a regular representative on the actual finite chart. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open Algebra Polynomial Mumford.Cubic Mumford.CyclicPeriodField
open Mumford.CyclicGaussianAffineNormalization
open scoped KaehlerDifferential

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

private abbrev R := ℂ[X]

variable (p : IncidenceIndex → ℂ)

private abbrev A := GaussianAffineRing p
private abbrev E := CurveField .gaussian p
private abbrev Q := coverBranchPolynomial .gaussian p

def gaussianAffineParameter : A p := algebraMap R (A p) X

def gaussianAffineCoveringCoordinate : A p := AdjoinRoot.root (gaussianAffinePolynomial p)

private theorem gaussianAffineCoveringCoordinate_pow :
    gaussianAffineCoveringCoordinate p ^ 4 = algebraMap R (A p) (Q p) := by
  have h : AdjoinRoot.mk (gaussianAffinePolynomial p) (gaussianAffinePolynomial p) = 0 :=
    AdjoinRoot.mk_self
  rw [gaussianAffinePolynomial, map_sub, map_pow, AdjoinRoot.mk_C] at h
  exact sub_eq_zero.mp h

private theorem coverPolynomial_coprimeDerivative (hp : Function.Injective p) :
    IsCoprime (Q p) (Q p).derivative := by
  apply (separable_def (Q p)).mp
  have hQ : Q p = ∏ i : IncidenceIndex, (X - C (p i)) := by
    simp [Q, coverBranchPolynomial, CoverType.firstExponent, firstBranchPolynomial,
      lastBranchPolynomial, Fintype.prod_sum_type, IncidenceIndex]
  rw [hQ]
  exact separable_prod (pairwise_coprime_X_sub_C hp) (fun _ => separable_X_sub_C)

private theorem D_basePolynomial (q : R) :
    KaehlerDifferential.D ℂ (A p) (algebraMap R (A p) q) =
      (algebraMap R (A p) q.derivative) •
        KaehlerDifferential.D ℂ (A p) (gaussianAffineParameter p) := by
  have hq : KaehlerDifferential.D ℂ R q = q.derivative • KaehlerDifferential.D ℂ R X := by
    apply (KaehlerDifferential.polynomialEquiv ℂ).injective
    simp [KaehlerDifferential.polynomialEquiv_D, derivative_X]
  have h := congrArg (KaehlerDifferential.map ℂ ℂ R (A p)) hq
  simpa only [KaehlerDifferential.map_D, map_smul, gaussianAffineParameter,
    IsScalarTower.algebraMap_smul] using h

private theorem D_coverEquation :
    (4 * gaussianAffineCoveringCoordinate p ^ 3 : A p) •
      KaehlerDifferential.D ℂ (A p) (gaussianAffineCoveringCoordinate p) =
        (algebraMap R (A p) (Q p).derivative) •
          KaehlerDifferential.D ℂ (A p) (gaussianAffineParameter p) := by
  have h := congrArg (KaehlerDifferential.D ℂ (A p)) (gaussianAffineCoveringCoordinate_pow p)
  rw [Derivation.leibniz_pow, D_basePolynomial p] at h
  simpa only [Nat.reduceSub, ← Nat.cast_smul_eq_nsmul (A p), smul_smul, Nat.cast_ofNat] using h

/-- Bézout's identity for the squarefree branch polynomial clears all
finite ramification denominators in the actual affine Kähler module. -/
theorem exists_gaussianFiniteFirstEigenform (hp : Function.Injective p) :
    ∃ ω : Ω[A p⁄ℂ], gaussianAffineCoveringCoordinate p • ω =
      KaehlerDifferential.D ℂ (A p) (gaussianAffineParameter p) := by
  obtain ⟨a, c, hac⟩ := coverPolynomial_coprimeDerivative p hp
  let y := gaussianAffineCoveringCoordinate p
  let dy := KaehlerDifferential.D ℂ (A p) y
  let dt := KaehlerDifferential.D ℂ (A p) (gaussianAffineParameter p)
  let i := algebraMap R (A p)
  let ω := (i a * y^3) • dt + (i c * (4*y^2)) • dy
  refine ⟨ω, ?_⟩
  change y • ω = dt
  have hya : y * (i a * y^3) = i a * i (Q p) := by
    rw [← gaussianAffineCoveringCoordinate_pow p]
    change y * (i a * y^3) = i a * y^4
    ring
  have hyc : y * (i c * (4*y^2)) = i c * (4*y^3) := by ring
  dsimp only [ω]
  rw [smul_add, smul_smul, smul_smul, hya, hyc, ← smul_smul (i c), D_coverEquation p,
    smul_smul, ← add_smul, ← map_mul i, ← map_mul i, ← map_add i, hac, map_one, one_smul]

def gaussianFiniteFirstEigenform (hp : Function.Injective p) : Ω[A p⁄ℂ] :=
  Classical.choose (exists_gaussianFiniteFirstEigenform p hp)

theorem gaussianFiniteFirstEigenform_mul_root (hp : Function.Injective p) :
    gaussianAffineCoveringCoordinate p • gaussianFiniteFirstEigenform p hp =
      KaehlerDifferential.D ℂ (A p) (gaussianAffineParameter p) :=
  Classical.choose_spec (exists_gaussianFiniteFirstEigenform p hp)

/-- Division of the parameter differential by the cube of the covering
coordinate is regular on the finite Gaussian chart. -/
theorem exists_gaussianFiniteCubeDenominatorForm (hp : Function.Injective p) :
    ∃ ω : Ω[A p⁄ℂ], gaussianAffineCoveringCoordinate p ^ 3 • ω =
      KaehlerDifferential.D ℂ (A p) (gaussianAffineParameter p) := by
  obtain ⟨a, c, hac⟩ := coverPolynomial_coprimeDerivative p hp
  let y := gaussianAffineCoveringCoordinate p
  let dy := KaehlerDifferential.D ℂ (A p) y
  let dt := KaehlerDifferential.D ℂ (A p) (gaussianAffineParameter p)
  let i := algebraMap R (A p)
  let ω := (i a * y) • dt + (i c * 4) • dy
  refine ⟨ω, ?_⟩
  change y^3 • ω = dt
  have hya : y^3 * (i a * y) = i a * i (Q p) := by
    rw [← gaussianAffineCoveringCoordinate_pow p]
    change y^3 * (i a * y) = i a * y^4
    ring
  have hyc : y^3 * (i c * 4) = i c * (4*y^3) := by ring
  dsimp only [ω]
  rw [smul_add, smul_smul, smul_smul, hya, hyc, ← smul_smul (i c), D_coverEquation p,
    smul_smul, ← add_smul, ← map_mul i, ← map_mul i, ← map_add i, hac, map_one, one_smul]

def gaussianFiniteCubeDenominatorForm (hp : Function.Injective p) : Ω[A p⁄ℂ] :=
  Classical.choose (exists_gaussianFiniteCubeDenominatorForm p hp)

theorem gaussianFiniteCubeDenominatorForm_mul_rootCube (hp : Function.Injective p) :
    gaussianAffineCoveringCoordinate p ^ 3 • gaussianFiniteCubeDenominatorForm p hp =
      KaehlerDifferential.D ℂ (A p) (gaussianAffineParameter p) :=
  Classical.choose_spec (exists_gaussianFiniteCubeDenominatorForm p hp)

/-- The five opposite Gaussian forms on the actual finite chart. -/
def gaussianFiniteOppositeForm (hp : Function.Injective p) (j : Fin 5) : Ω[A p⁄ℂ] :=
  gaussianAffineParameter p ^ (j : ℕ) • gaussianFiniteCubeDenominatorForm p hp

def kaehlerChartPullback {S T : Type} [CommRing S] [CommRing T]
    [Algebra ℂ S] [Algebra ℂ T] (f : S →ₐ[ℂ] T) (x : Ω[S⁄ℂ]) : Ω[T⁄ℂ] := by
  letI : Algebra S T := f.toRingHom.toAlgebra
  letI : IsScalarTower ℂ S T := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  exact KaehlerDifferential.map ℂ ℂ S T x

theorem kaehlerChartPullback_smul {S T : Type} [CommRing S] [CommRing T]
    [Algebra ℂ S] [Algebra ℂ T] (f : S →ₐ[ℂ] T) (a : S) (x : Ω[S⁄ℂ]) :
    kaehlerChartPullback f (a • x) = f a • kaehlerChartPullback f x := by
  let : Algebra S T := f.toRingHom.toAlgebra
  let : IsScalarTower ℂ S T := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  change KaehlerDifferential.map ℂ ℂ S T (a • x) = _
  rw [map_smul]
  rfl

theorem kaehlerChartPullback_D {S T : Type} [CommRing S] [CommRing T]
    [Algebra ℂ S] [Algebra ℂ T] (f : S →ₐ[ℂ] T) (a : S) :
    kaehlerChartPullback f (KaehlerDifferential.D ℂ S a) =
      KaehlerDifferential.D ℂ T (f a) := by
  let : Algebra S T := f.toRingHom.toAlgebra
  let : IsScalarTower ℂ S T := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  exact KaehlerDifferential.map_D ℂ ℂ S T a

private theorem gaussianAffinePolynomial_unbranchedMap :
    (gaussianAffinePolynomial p).map (algebraMap R (UnbranchedBaseRing .gaussian p)) =
      unbranchedEquation .gaussian p := by
  have h : (unbranchedRadicand .gaussian p : UnbranchedBaseRing .gaussian p) =
      algebraMap R (UnbranchedBaseRing .gaussian p) (Q p) :=
    (IsLocalization.Away.algebraMap_isUnit (S := UnbranchedBaseRing .gaussian p) (Q p)).unit_spec
  change (gaussianAffinePolynomial p).map _ = X ^ 4 - C (unbranchedRadicand .gaussian p :
    UnbranchedBaseRing .gaussian p)
  simp [gaussianAffinePolynomial, h, Q]

/-- The affine restriction map sends both actual Kummer coordinates to their localizations. -/
def gaussianAffineToUnbranched : A p →ₐ[R] UnbranchedCoverRing .gaussian p :=
  AdjoinRoot.mapAlgHom (Algebra.ofId R (UnbranchedBaseRing .gaussian p))
    (gaussianAffinePolynomial p) (unbranchedEquation .gaussian p)
    (dvd_of_eq (gaussianAffinePolynomial_unbranchedMap p).symm)

private theorem gaussianAffineToUnbranched_root :
    gaussianAffineToUnbranched p (gaussianAffineCoveringCoordinate p) =
      unbranchedCoveringCoordinate .gaussian p :=
  AdjoinRoot.map_root _ _ _ (dvd_of_eq (gaussianAffinePolynomial_unbranchedMap p).symm)

private theorem gaussianAffineToUnbranched_parameter :
    gaussianAffineToUnbranched p (gaussianAffineParameter p) = unbranchedParameterCoordinate .gaussian p := by
  rw [gaussianAffineParameter, AlgHom.commutes, unbranchedParameterCoordinate]
  exact IsScalarTower.algebraMap_apply R (UnbranchedBaseRing .gaussian p) (UnbranchedCoverRing .gaussian p) X

/-- On the actual localized chart the regular Gaussian form is the original dt/y. -/
theorem gaussianFiniteFirstEigenform_restrict_unbranched (hp : Function.Injective p) :
    kaehlerChartPullback ((gaussianAffineToUnbranched p).restrictScalars ℂ) (gaussianFiniteFirstEigenform p hp) =
      unbranchedFirstEigenform .gaussian p := by
  let ϕ := (gaussianAffineToUnbranched p).restrictScalars ℂ
  let v := unbranchedCoveringUnit .gaussian p
  have hu : IsUnit (unbranchedCoveringCoordinate .gaussian p) := by
    rw [← unbranchedCoveringUnit_val]
    exact v.isUnit
  apply hu.smul_left_cancel.mp
  have h := congrArg (kaehlerChartPullback ϕ) (gaussianFiniteFirstEigenform_mul_root p hp)
  rw [kaehlerChartPullback_smul, kaehlerChartPullback_D] at h
  change gaussianAffineToUnbranched p (gaussianAffineCoveringCoordinate p) •
    kaehlerChartPullback ϕ (gaussianFiniteFirstEigenform p hp) =
    KaehlerDifferential.D ℂ _ (gaussianAffineToUnbranched p (gaussianAffineParameter p)) at h
  rw [gaussianAffineToUnbranched_root, gaussianAffineToUnbranched_parameter] at h
  change _ • kaehlerChartPullback ϕ _ = _
  rw [h, unbranchedFirstEigenform, ← unbranchedCoveringUnit_val, smul_smul,
    Units.mul_inv, one_smul]

#print axioms gaussianFiniteCubeDenominatorForm_mul_rootCube
#print axioms gaussianFiniteFirstEigenform_mul_root
#print axioms gaussianFiniteFirstEigenform_restrict_unbranched

end

end MumfordUpstream.CyclicPeriodCompactCurve
