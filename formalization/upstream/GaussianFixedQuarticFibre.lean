import MumfordUpstream.GaussianFixedNormalizedIntegral
import Mumford.GaussianFixedQuarticChart
import Mumford.LocalizedQuadraticSpecialization
import MumfordUpstream.GaussianWeierstrassParameterDominance

/-! The second parameter of the normalized Gaussian fibre has the
quartic double-solid ring on the actual marked chart. -/

namespace MumfordUpstream.GaussianWeierstrassScheme

open AlgebraicGeometry CategoryTheory Limits
open Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.DoubleSolid Mumford.QuadraticCover
open Mumford.PolynomialParameter MvPolynomial
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000

private abbrev B := MvPolynomial (Fin 4) ℂ
private abbrev A := MvPolynomial (Fin 3) ℂ
private abbrev R := GaussianFixedNormalizedRing
private abbrev a := gaussianFixedNormalizedRadicand
private abbrev d := gaussianFixedNormalizedDenominator
private abbrev e := gaussianEllipticParameterSeparation
private abbrev ev (s : ℂ) : A[X] →ₐ[ℂ] A := (Polynomial.aeval (C s : A)).restrictScalars ℂ

def gaussianFixedEllipticCoordinate (p : IncidenceIndex → ℂ) (c : ℂ) : R p c :=
  algebraMap B (R p c) (X 3)

def gaussianFixedQuarticDenominator (p : IncidenceIndex → ℂ) (s : ℂ) : A :=
  ev s (e (d p))

theorem gaussianFixedQuarticDenominator_ne_zero (p : IncidenceIndex → ℂ) (s : ℂ) (h₀ : s ≠ 0) (h₁ : s ≠ 1) :
    gaussianFixedQuarticDenominator p s ≠ 0 := by
  have hC (t : ℂ) : t ≠ 0 → (C t : A) ≠ 0 := fun ht h =>
    ht (C_injective (Fin 3) ℂ (h.trans (map_zero C).symm))
  have hP (b : Fin 4 → IncidenceIndex) : monicIncidenceProduct p b ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => monicIncidencePolynomial_ne_zero (p (b i)))
  have hX : (C s : A) - 1 ≠ 0 := by
    rw [← MvPolynomial.C_1, ← map_sub]
    exact hC _ (sub_ne_zero.mpr h₁)
  unfold gaussianFixedQuarticDenominator
  rw [gaussianFixedNormalizedDenominator_separation]
  have hEval (v : A) : ev s (Polynomial.C v) = v := by
    change (Polynomial.aeval (C s : A)) (Polynomial.C v) = v
    simp
  have hX' : ev s Polynomial.X = C s := Polynomial.aeval_X _
  simp only [map_mul,map_sub,map_one,hEval,hX']
  change monicIncidenceProduct p Sum.inl * monicIncidenceProduct p Sum.inr * (C s * (C s - 1)) ≠ 0
  exact mul_ne_zero (mul_ne_zero (hP _) (hP _)) (mul_ne_zero (hC s h₀) hX)

def gaussianFixedEllipticParameter (p : IncidenceIndex → ℂ) (c : ℂ) :
    affineSchemeOver ℂ (R p c) ⟶ compactPeriodParameterLine :=
  affineAlgHomOverSpecEquiv ℂ _ _ (Polynomial.aeval (gaussianFixedEllipticCoordinate p c)) ≫ finiteParameterChartOver

theorem gaussianFixedEllipticParameter_isDominant (p : IncidenceIndex → ℂ) (c : ℂ) (hc : c ≠ 0) :
    IsDominant (gaussianFixedEllipticParameter p c).left := by
  let η := (Polynomial.aeval (X (3 : Fin 4) : B) : ℂ[X] →ₐ[ℂ] B)
  let θ : B →ₐ[ℂ] ℂ[X] := MvPolynomial.aeval (fun i : Fin 4 => if i = 3 then (Polynomial.X : ℂ[X]) else 0)
  have hθη : θ.comp η = AlgHom.id ℂ ℂ[X] := by
    apply Polynomial.algHom_ext
    simp [θ,η]
  have hη : Function.Injective η := by
    intro a b hab
    have ha := DFunLike.congr_fun hθη a
    have hb := DFunLike.congr_fun hθη b
    exact ha.symm.trans ((congrArg θ hab).trans hb)
  let κ : ℂ[X] →ₐ[ℂ] R p c := Polynomial.aeval (gaussianFixedEllipticCoordinate p c)
  have hk : κ = (Algebra.algHom ℂ B (R p c)).comp η := by
    apply Polynomial.algHom_ext
    simp [κ,η,gaussianFixedEllipticCoordinate] <;> rfl
  have hkInj : Function.Injective κ := hk.symm ▸ (gaussianFixedNormalizedBase_injective p c hc).comp hη
  let : IsDominant (Spec.map (CommRingCat.ofHom κ.toRingHom)) := by
    constructor
    change DenseRange (PrimeSpectrum.comap κ.toRingHom)
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
    intro q hq
    have hzero : κ q = 0 := hq
    have hq₀ : q = 0 := hkInj (hzero.trans (map_zero κ).symm)
    exact hq₀.symm ▸ (nilradical ℂ[X]).zero_mem
  let : IsDominant finiteParameterChartOver.left := finiteParameterChart_isDominant
  unfold gaussianFixedEllipticParameter
  rw [Over.comp_left,affineAlgHomOverSpecEquiv_left]
  exact inferInstanceAs (IsDominant (Spec.map (CommRingCat.ofHom κ.toRingHom) ≫ finiteParameterChartOver.left))

/-- On the indicated Gaussian open, taking the fibre of the elliptic
coordinate is exactly the affine chart of the homogeneous quartic
double solid after the invertible monic coordinate change. -/
def gaussianFixedQuarticFibreEquiv (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (c s : ℂ) :
    FibreRing (gaussianFixedEllipticCoordinate p c) s ≃ₐ[ℂ] LocalizedRootAlgebra
      (C (c*s*(s-1)) * quarticOnMonicChart (cubicIncidenceLinearEquiv p hp)
        (branchQuarticPencil p (c^2*s) (s-1))) (gaussianFixedQuarticDenominator p s) := by
  let E := localizedRootCongr e (a p c) (d p)
  let R' := LocalizedRootAlgebra (e (a p c)) (e (d p))
  have hCoord : E (gaussianFixedEllipticCoordinate p c) = algebraMap A[X] R' Polynomial.X := by
    rw [gaussianFixedEllipticCoordinate, localizedRootCongr_base, gaussianEllipticParameterSeparation_apply]
  refine (fibreRingCongr E _ _ hCoord s).trans ((localizedQuadraticSpecialization (e (a p c)) (e (d p)) s).trans ?_)
  have hr : ev s (e (a p c)) = C (c*s*(s-1)) * quarticOnMonicChart (cubicIncidenceLinearEquiv p hp)
      (branchQuarticPencil p (c^2*s) (s-1)) := by
    rw [gaussianFixedNormalizedRadicand_separation]
    exact fixedGaussianQuarticRadicand p hp c s
  change LocalizedRootAlgebra (ev s (e (a p c))) (gaussianFixedQuarticDenominator p s) ≃ₐ[ℂ] _
  rw [hr]

#print axioms gaussianFixedQuarticFibreEquiv
#print axioms gaussianFixedEllipticParameter_isDominant

end
end MumfordUpstream.GaussianWeierstrassScheme
