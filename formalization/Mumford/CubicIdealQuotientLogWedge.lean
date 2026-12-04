import Mumford.CubicIntrinsicAffineLog
import Mumford.CubicNewtonLogObstruction

/-! The conormal wedge with values in the explicit quotient by the
ideal. Its affine restriction is compatible with every ring map that
carries the source ideal into the target ideal. -/

namespace Mumford.Cubic

open KaehlerDifferential
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization
open scoped Pointwise

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000

variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]

abbrev idealFormSubmodule (K : Type*) {A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (I : Ideal A) (q : ℕ) : Submodule A (⋀[A]^q Ω[A⁄K]) :=
  I • ⊤

abbrev idealFormQuotient (K : Type*) {A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (I : Ideal A) (q : ℕ) := (⋀[A]^q Ω[A⁄K]) ⧸ idealFormSubmodule K I q

theorem quotientIdealForm_smul (I : Ideal A) (q : ℕ) (a : I) (v : ⋀[A]^q Ω[A⁄K]) :
    (idealFormSubmodule K I q).mkQ (a.val • v) = 0 := by
  change Submodule.Quotient.mk (a.val • v) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  exact Submodule.smul_mem_smul a.property Submodule.mem_top

/-- Minus wedge with the derivative of an ideal section, reduced
modulo the ideal in the degree-one-higher ambient forms. -/
def idealQuotientLogWedge (I : Ideal A) (q : ℕ) :
    I →ₗ[A] (⋀[A]^q Ω[A⁄K]) →ₗ[A] idealFormQuotient K I (q+1) where
  toFun a := -((idealFormSubmodule K I (q+1)).mkQ.comp (logNumeratorMap q a.val))
  map_add' a b := by
    apply LinearMap.ext
    intro w
    change -(idealFormSubmodule K I (q+1)).mkQ (logNumeratorMap q (a.val + b.val) w) =
      -(idealFormSubmodule K I (q+1)).mkQ (logNumeratorMap q a.val w) +
        -(idealFormSubmodule K I (q+1)).mkQ (logNumeratorMap q b.val w)
    have h : logNumeratorMap q (a.val + b.val) w =
        logNumeratorMap q a.val w + logNumeratorMap q b.val w := by
      apply Subtype.ext
      change ExteriorAlgebra.ι A (D K A (a.val + b.val)) * w.val =
        ExteriorAlgebra.ι A (D K A a.val) * w.val + ExteriorAlgebra.ι A (D K A b.val) * w.val
      rw [map_add, map_add, add_mul]
    rw [h, map_add, neg_add]
  map_smul' r a := by
    apply LinearMap.ext
    intro w
    change -(idealFormSubmodule K I (q+1)).mkQ (logNumeratorMap q (r * a.val) w) =
      r • (-(idealFormSubmodule K I (q+1)).mkQ (logNumeratorMap q a.val w))
    rw [logNumeratorMap_mul, map_add, map_smul (idealFormSubmodule K I (q+1)).mkQ,
      quotientIdealForm_smul I (q+1) a, add_zero, smul_neg]

theorem idealFormSubmodule_principal (q : ℕ) (t : A) :
    idealFormSubmodule K (Ideal.span {t}) q = t • (⊤ : Submodule A (⋀[A]^q Ω[A⁄K])) :=
  Submodule.ideal_span_singleton_smul t ⊤

theorem idealQuotientLogWedge_principal {R : Type} [CommRing R] [Algebra ℂ R]
    (q : ℕ) (t : R) (v : ⋀[R]^q Ω[R⁄ℂ]) :
    (Submodule.quotEquivOfEq _ _ (idealFormSubmodule_principal (K := ℂ) (q+1) t))
      (idealQuotientLogWedge (Ideal.span {t}) q (principalLogGenerator t) v) =
      simplePoleDerivativeObstruction q t v := by
  change (Submodule.quotEquivOfEq _ _ (idealFormSubmodule_principal (K := ℂ) (q+1) t))
      (-(idealFormSubmodule ℂ (Ideal.span {t}) (q+1)).mkQ (logNumeratorMap q t v)) =
    -(Submodule.mkQ _) (logNumeratorMap q t v)
  rw [map_neg]
  rfl

theorem idealQuotientLogWedge_of_principal {R : Type} [CommRing R] [Algebra ℂ R]
    (I : Ideal R) (q : ℕ) (t : R) (hI : I = Ideal.span {t}) (a : I) (ha : a.val = t)
    (w : ⋀[R]^q Ω[R⁄ℂ]) :
    (Submodule.quotEquivOfEq _ _ ((congrArg (fun J : Ideal R => idealFormSubmodule ℂ J (q+1)) hI).trans
      (idealFormSubmodule_principal (K := ℂ) (q+1) t))) (idealQuotientLogWedge I q a w) =
      simplePoleDerivativeObstruction q t w := by
  subst I
  have e : a = principalLogGenerator t := Subtype.ext ha
  subst a
  exact idealQuotientLogWedge_principal q t w

section Restriction

variable {B : Type*} [CommRing B] [Algebra K B] [Algebra A B] [IsScalarTower K A B]

def idealFormQuotientRestriction (I : Ideal A) (J : Ideal B)
    (hIJ : I ≤ J.comap (algebraMap A B)) (q : ℕ) :
    idealFormQuotient K I q →ₗ[A] idealFormQuotient K J q :=
  (idealFormSubmodule K I q).liftQ
    (((idealFormSubmodule K J q).mkQ.restrictScalars A).comp (coefficientExteriorMap K A B q))
      (by
        intro w hw
        change (Submodule.Quotient.mk (p := idealFormSubmodule K J q)
          (coefficientExteriorMap K A B q w)) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        refine Submodule.smul_induction_on hw (fun r hr v _ => ?_) (fun x y hx hy => ?_)
        · rw [map_smul, ← algebraMap_smul B]
          exact Submodule.smul_mem_smul (hIJ hr) Submodule.mem_top
        · rw [map_add]
          exact Submodule.add_mem _ hx hy)

@[simp]
theorem idealFormQuotientRestriction_mk (I : Ideal A) (J : Ideal B)
    (hIJ : I ≤ J.comap (algebraMap A B)) (q : ℕ) (w : ⋀[A]^q Ω[A⁄K]) :
    idealFormQuotientRestriction I J hIJ q ((idealFormSubmodule K I q).mkQ w) =
      (idealFormSubmodule K J q).mkQ (coefficientExteriorMap K A B q w) := rfl

theorem idealQuotientLogWedge_restrict (I : Ideal A) (J : Ideal B)
    (hIJ : I ≤ J.comap (algebraMap A B)) (q : ℕ) (a : I) (w : ⋀[A]^q Ω[A⁄K]) :
    idealFormQuotientRestriction I J hIJ (q+1) (idealQuotientLogWedge I q a w) =
      idealQuotientLogWedge J q ⟨algebraMap A B a.val,hIJ a.property⟩
        (coefficientExteriorMap K A B q w) := by
  change idealFormQuotientRestriction I J hIJ (q+1)
      (-(idealFormSubmodule K I (q+1)).mkQ (logNumeratorMap q a.val w)) =
    -(idealFormSubmodule K J (q+1)).mkQ
      (logNumeratorMap q (algebraMap A B a.val) (coefficientExteriorMap K A B q w))
  rw [map_neg, idealFormQuotientRestriction_mk]
  exact congrArg (fun v => -(idealFormSubmodule K J (q+1)).mkQ v)
    (LinearMap.congr_fun (coefficientExteriorMap_logNumeratorMap (K := K) (B := B) q a.val) w)

end Restriction

#print axioms idealQuotientLogWedge_principal
#print axioms idealQuotientLogWedge_of_principal
#print axioms idealQuotientLogWedge_restrict

end
end Mumford.Cubic
