import MumfordUpstream.GaussianEllipticAffineDifferential
import MumfordUpstream.GaussianEllipticReciprocalAffine
import MumfordUpstream.CyclicGaussianNativeOverlap
import OAI.NumberTheory.PiExponent.Geometry.CurveModelGenericPoint

/-! The invariant differential on both actual charts of the Gaussian elliptic curve. -/

namespace MumfordUpstream.GaussianAuxiliaryCurves

open Algebra Polynomial
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.PiExponent.CurveZeroPole OAI.PiExponent.CurveNormalizationModel
open scoped KaehlerDifferential

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

private abbrev A := AffineRing .E₀
private abbrev B := AuxiliaryReciprocalRing .E₀
private abbrev F := CurveField .E₀
private abbrev x := parameter .E₀
private abbrev y := GaussianAuxiliaryCurves.root .E₀
private abbrev a := (affineEmbedding .E₀).restrictScalars ℂ
private abbrev D := KaehlerDifferential.D ℂ F
private abbrev inverse_transcendental :=
  transcendental_inverse x (parameter_transcendental .E₀)

instance ellipticReciprocal_complexAlgebra : Algebra ℂ B :=
  (parameterChartConstantMap x⁻¹ inverse_transcendental).toAlgebra

def ellipticReciprocalToField : B →ₐ[ℂ] F where
  toRingHom := algebraMap B F
  commutes' c := RingHom.congr_fun
    (parameterChartConstantMap_toField x⁻¹ inverse_transcendental) c

/-- The reciprocal chart equivalence fixes the complex constants. -/
def ellipticReciprocalChartEquiv : A ≃ₐ[ℂ] B :=
  AlgEquiv.ofRingEquiv (f := ellipticReciprocalAffineEquiv) (fun c => by
    apply Subtype.ext
    change ellipticReciprocalFieldEquiv (a (algebraMap ℂ A c)) =
      ellipticReciprocalToField (algebraMap ℂ B c)
    rw [AlgHom.commutes,AlgEquiv.commutes,AlgHom.commutes])

private theorem ellipticReciprocalToField_chart :
    ellipticReciprocalToField.comp ellipticReciprocalChartEquiv.toAlgHom =
      ellipticReciprocalFieldEquiv.toAlgHom.comp a :=
  AlgHom.ext fun _ => rfl

private theorem ellipticAffineY_toField : a ellipticAffineY = y := by
  rw [show ellipticAffineY = AdjoinRoot.mk (affinePolynomial .E₀) Polynomial.X from
      AdjoinRoot.mk_X.symm]
  change affineEmbedding .E₀ (AdjoinRoot.mk (affinePolynomial .E₀) Polynomial.X) = _
  rw [affineEmbedding_mk, map_X, AdjoinRoot.mk_X]

private theorem parameter_ne_zero : x ≠ 0 := by
  intro h
  change parameter .E₀ = 0 at h
  apply parameter_transcendental .E₀
  rw [h]
  exact isAlgebraic_zero

private theorem root_ne_zero : y ≠ 0 := by
  intro h
  have hEq := ellipticEquation
  change y^2 = x^3+x at hEq
  rw [h,zero_pow (by decide : (2 : ℕ) ≠ 0)] at hEq
  have hPoly : aeval x ((Polynomial.X : ℂ[X])^3+Polynomial.X) = 0 := by
    simpa only [aeval_X,map_add,map_pow] using hEq.symm
  have hn : (Polynomial.X : ℂ[X])^3+Polynomial.X ≠ 0 := by
    intro h
    have h' := congrArg (fun q : ℂ[X] => q.coeff 3) h
    norm_num [coeff_add,coeff_X_pow,coeff_X] at h'
  exact parameter_transcendental .E₀ ⟨_,hn,hPoly⟩

/-- The finite chart form is the original meromorphic (dx/(2y)). -/
theorem ellipticAffineDifferential_toField :
    kaehlerChartPullback a ellipticAffineDifferential = ((2 : F)*y)⁻¹ • D x := by
  have h := congrArg (kaehlerChartPullback a) ellipticAffineDifferential_mul_y
  rw [kaehlerChartPullback_smul,kaehlerChartPullback_D,ellipticAffineX_toField,
    map_mul,map_ofNat,ellipticAffineY_toField] at h
  have h₂ : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap ℂ F) 2,ne_eq,map_eq_zero]
    norm_num
  calc
    kaehlerChartPullback a ellipticAffineDifferential =
        ((2 : F)*y)⁻¹ • ((2*y) • kaehlerChartPullback a ellipticAffineDifferential) :=
          (inv_smul_smul₀ (mul_ne_zero h₂ root_ne_zero) _).symm
    _ = _ := congrArg (((2 : F)*y)⁻¹ • ·) h

/-- The sign change from (x) to (1/x) determines the regular form at infinity. -/
def ellipticReciprocalDifferential : Ω[B⁄ℂ] :=
  -(kaehlerChartPullback ellipticReciprocalChartEquiv.toAlgHom ellipticAffineDifferential)

private theorem chartPullback_neg {S T : Type} [CommRing S] [CommRing T]
    [Algebra ℂ S] [Algebra ℂ T] (f : S →ₐ[ℂ] T) (z : Ω[S⁄ℂ]) :
    kaehlerChartPullback f (-z) = -kaehlerChartPullback f z := by
  let : Algebra S T := f.toRingHom.toAlgebra
  let : IsScalarTower ℂ S T := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  change KaehlerDifferential.map ℂ ℂ S T (-z) = -KaehlerDifferential.map ℂ ℂ S T z
  exact map_neg _ _

theorem ellipticReciprocalDifferential_toField :
    kaehlerChartPullback ellipticReciprocalToField ellipticReciprocalDifferential =
      kaehlerChartPullback a ellipticAffineDifferential := by
  rw [ellipticReciprocalDifferential,chartPullback_neg,
    ← kaehlerChartPullback_comp,ellipticReciprocalToField_chart,kaehlerChartPullback_comp,
    ellipticAffineDifferential_toField,kaehlerChartPullback_smul,kaehlerChartPullback_D,
    map_inv₀,map_mul,map_ofNat]
  rw [← neg_one_smul F]
  change (-1 : F) • ((2 : F) * ellipticReciprocalFieldEquiv y)⁻¹ •
    D (ellipticReciprocalFieldEquiv x) = ((2 : F)*y)⁻¹ • D x
  rw [ellipticReciprocalFieldEquiv_root,
    ellipticReciprocalFieldEquiv_parameter,Derivation.leibniz_inv,smul_smul,smul_smul]
  congr 1
  change -1 * ((2 : F) * (y / x^2))⁻¹ * -(x⁻¹)^2 = ((2 : F)*y)⁻¹
  field_simp [parameter_ne_zero,root_ne_zero]

#print axioms ellipticAffineDifferential_toField
#print axioms ellipticReciprocalDifferential_toField

end

end MumfordUpstream.GaussianAuxiliaryCurves
