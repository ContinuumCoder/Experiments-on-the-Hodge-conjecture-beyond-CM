import Mumford.CyclicPeriodReciprocalNormalization

/-! The actual reciprocal affine chart contains the unramified fibre at the origin. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic

noncomputable section

variable (b : CoverType) (p : IncidenceIndex → ℂ)

private theorem reciprocalOriginValue_isUnit :
    IsUnit ((Polynomial.evalRingHom (0 : ℂ)) (coverReciprocalPolynomial b p)) := by
  change IsUnit ((coverReciprocalPolynomial b p).eval 0)
  rw [coverReciprocalPolynomial_eval_zero]
  exact isUnit_one

/-- The reciprocal origin lies in the localized base since its branch value is one. -/
def reciprocalOriginBase : ReciprocalBaseRing b p →+* ℂ :=
  IsLocalization.Away.lift (coverReciprocalPolynomial b p) (reciprocalOriginValue_isUnit b p)

theorem reciprocalOriginBase_onPolynomial :
    (reciprocalOriginBase b p).comp (algebraMap ℂ[X] (ReciprocalBaseRing b p)) =
      Polynomial.evalRingHom (0 : ℂ) :=
  IsLocalization.Away.lift_comp (coverReciprocalPolynomial b p) (reciprocalOriginValue_isUnit b p)

private theorem reciprocalOriginEquation (z : ℂ) (hz : z ^ b.coverDegree = 1) :
    eval₂ (reciprocalOriginBase b p) z (reciprocalOpenEquation b p) = 0 := by
  unfold reciprocalOpenEquation
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, hz]
  have h := RingHom.congr_fun (reciprocalOriginBase_onPolynomial b p) (coverReciprocalPolynomial b p)
  change reciprocalOriginBase b p
    (algebraMap ℂ[X] (ReciprocalBaseRing b p) (coverReciprocalPolynomial b p)) =
      (coverReciprocalPolynomial b p).eval 0 at h
  rw [h, coverReciprocalPolynomial_eval_zero, sub_self]

/-- A cover root over the reciprocal origin is any root of unity of the cover degree. -/
def reciprocalOriginPoint (z : ℂ) (hz : z ^ b.coverDegree = 1) :
    ReciprocalOpenRing b p →+* ℂ :=
  AdjoinRoot.lift (reciprocalOriginBase b p) z (reciprocalOriginEquation b p z hz)

theorem reciprocalOriginPoint_root (z : ℂ) (hz : z ^ b.coverDegree = 1) :
    reciprocalOriginPoint b p z hz (AdjoinRoot.root (reciprocalOpenEquation b p)) = z :=
  AdjoinRoot.lift_root (reciprocalOriginEquation b p z hz)

theorem reciprocalOriginPoint_onPolynomial (z : ℂ) (hz : z ^ b.coverDegree = 1) :
    (reciprocalOriginPoint b p z hz).comp
      ((algebraMap (ReciprocalBaseRing b p) (ReciprocalOpenRing b p)).comp
        (algebraMap ℂ[X] (ReciprocalBaseRing b p))) = Polynomial.evalRingHom (0 : ℂ) := by
  rw [← RingHom.comp_assoc, ← reciprocalOriginBase_onPolynomial b p]
  congr 1
  ext r
  change reciprocalOriginPoint b p z hz ((AdjoinRoot.of (reciprocalOpenEquation b p)) r) = _
  exact AdjoinRoot.lift_of (reciprocalOriginEquation b p z hz)

#print axioms reciprocalOriginPoint_root
#print axioms reciprocalOriginPoint_onPolynomial

end

end Mumford.CyclicPeriodField
