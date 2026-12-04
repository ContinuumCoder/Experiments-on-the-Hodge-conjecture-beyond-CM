import Mumford.CubicNativeCrossingComplex

/-! The numerator differential is independent of the equation and
commutes with affine localization on the native exterior powers. -/

namespace Mumford.Cubic

open KaehlerDifferential Module
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization

noncomputable section
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false

variable {A B ι κ : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
  [Algebra A B] [IsScalarTower ℂ A B] [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ]

theorem nativeLogDifferential_restrict (b : Basis ι A Ω[A⁄ℂ]) (b' : Basis κ B Ω[B⁄ℂ])
    (q : ℕ) (t : A) (ht : IsRegular t) (ht' : IsRegular (algebraMap A B t))
    (w : logNumeratorLattice (K := ℂ) q t) :
    nativeLogDifferential b' q (algebraMap A B t) ht' (logNumeratorRestriction (B := B) q t w) =
      logNumeratorRestriction (B := B) (q+1) t (nativeLogDifferential b q t ht w) := by
  let v := logNumeratorRestriction (B := B) q t w
  have hQ : logNumeratorQuotient b' q (algebraMap A B t) ht' v =
      coefficientExteriorMap ℂ A B (q+1) (logNumeratorQuotient b q t ht w) := by
    apply exterior_smul_injective b' (q+1) ht'
    change (algebraMap A B t) • logNumeratorQuotient b' q (algebraMap A B t) ht' v =
      (algebraMap A B t) • coefficientExteriorMap ℂ A B (q+1) (logNumeratorQuotient b q t ht w)
    rw [logNumeratorQuotient_spec,algebraMap_smul B, ← map_smul,logNumeratorQuotient_spec]
    exact (LinearMap.congr_fun (coefficientExteriorMap_logNumeratorMap (K := ℂ) (B := B) q t) w.val).symm
  apply Subtype.ext
  change nativeExteriorDerivative B q (coefficientExteriorMap ℂ A B q w.val) -
    logNumeratorQuotient b' q (algebraMap A B t) ht' v =
    coefficientExteriorMap ℂ A B (q+1) (nativeExteriorDerivative A q w.val - logNumeratorQuotient b q t ht w)
  rw [hQ,nativeExteriorDerivative_natural_coefficient,map_sub]

def changeNumeratorEquation (q : ℕ) (t : A) (u : Aˣ) :
    logNumeratorLattice (K := ℂ) q t →ₗ[A] logNumeratorLattice (K := ℂ) q ((u : A)*t) :=
  ((LinearMap.lsmul A (⋀[A]^q Ω[A⁄ℂ]) (u : A)).comp (logNumeratorLattice (K := ℂ) q t).subtype).codRestrict
    (logNumeratorLattice (K := ℂ) q ((u : A)*t)) fun w =>
      (logNumeratorLattice_changeEquation q t u w.val).mpr w.property

theorem nativeLogDifferential_changeEquation (b : Basis ι A Ω[A⁄ℂ])
    (q : ℕ) (t : A) (u : Aˣ) (ht : IsRegular t) (ht' : IsRegular ((u : A)*t))
    (w : logNumeratorLattice (K := ℂ) q t) :
    nativeLogDifferential b q ((u : A)*t) ht' (changeNumeratorEquation q t u w) =
      changeNumeratorEquation (q+1) t u (nativeLogDifferential b q t ht w) := by
  let c := (u : A)
  let v := changeNumeratorEquation q t u w
  let η := logNumeratorQuotient b q t ht w
  have hQ : logNumeratorQuotient b q (c*t) ht' v = c • η + logNumeratorMap q c w.val := by
    apply exterior_smul_injective b (q+1) ht'
    change (c*t) • logNumeratorQuotient b q (c*t) ht' v =
      (c*t) • (c • η + logNumeratorMap q c w.val)
    rw [logNumeratorQuotient_spec]
    change logNumeratorMap q (c*t) (c • w.val) = _
    rw [map_smul,logNumeratorMap_mul,smul_add,smul_add,smul_smul,smul_smul,smul_smul]
    have h : logNumeratorMap q t w.val = t • η := (logNumeratorQuotient_spec b q t ht w).symm
    rw [h,smul_smul,mul_assoc,mul_comm c t]
    have hCT : c * (t * c) = t * c * c := by ring
    rw [hCT]
  apply Subtype.ext
  change nativeExteriorDerivative A q (c • w.val) - logNumeratorQuotient b q (c*t) ht' v =
    c • (nativeExteriorDerivative A q w.val - η)
  rw [hQ,nativeExteriorDerivative_smul,smul_sub]
  abel

#print axioms nativeLogDifferential_restrict
#print axioms nativeLogDifferential_changeEquation

end
end Mumford.Cubic
