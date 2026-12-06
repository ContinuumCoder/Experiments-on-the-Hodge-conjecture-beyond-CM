import Mumford.CubicLogDifferentialRestriction

/-! Increasing the permitted logarithmic divisor does not change
the exterior derivative of a form already in the smaller module. -/

namespace Mumford.Cubic

open KaehlerDifferential Module
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {A B ι : Type} [CommRing A] [Algebra ℂ A] [Fintype ι] [LinearOrder ι]

private theorem logNumeratorMap_mul_scaled (q : ℕ) (g t : A)
    (w : ⋀[A]^q Ω[A⁄ℂ]) (η : ⋀[A]^(q+1) Ω[A⁄ℂ]) (hη : logNumeratorMap q t w = t • η) :
    logNumeratorMap q (g*t) (g • w) = (g*t) • (g • η + logNumeratorMap q g w) := by
  rw [map_smul,logNumeratorMap_mul,hη,smul_add,smul_add,smul_smul,smul_smul,smul_smul,smul_smul]
  have hgt : g * g * t = g * t * g := by ring
  rw [hgt]

def includeLogNumerator (q : ℕ) (g t : A) :
    logNumeratorLattice (K := ℂ) q t →ₗ[A] logNumeratorLattice (K := ℂ) q (g*t) :=
  ((LinearMap.lsmul A (⋀[A]^q Ω[A⁄ℂ]) g).comp (logNumeratorLattice (K := ℂ) q t).subtype).codRestrict
    (logNumeratorLattice (K := ℂ) q (g*t)) fun w => by
      obtain ⟨η,hη⟩ := (mem_logNumeratorLattice q t w.val).mp w.property
      apply (mem_logNumeratorLattice q (g*t) _).mpr
      refine ⟨g • η + logNumeratorMap q g w.val, ?_⟩
      have hQ : logNumeratorMap q t w.val = t • η := Subtype.ext hη
      exact congrArg Subtype.val (logNumeratorMap_mul_scaled q g t w.val η hQ)

theorem nativeLogDifferential_includeNumerator (b : Basis ι A Ω[A⁄ℂ])
    (q : ℕ) (g t : A) (ht : IsRegular t) (hgt : IsRegular (g*t))
    (w : logNumeratorLattice (K := ℂ) q t) :
    nativeLogDifferential b q (g*t) hgt (includeLogNumerator q g t w) =
      includeLogNumerator (q+1) g t (nativeLogDifferential b q t ht w) := by
  let v := includeLogNumerator q g t w
  let η := logNumeratorQuotient b q t ht w
  have hQ : logNumeratorQuotient b q (g*t) hgt v = g • η + logNumeratorMap q g w.val := by
    apply exterior_smul_injective b (q+1) hgt
    change (g*t) • logNumeratorQuotient b q (g*t) hgt v =
      (g*t) • (g • η + logNumeratorMap q g w.val)
    rw [logNumeratorQuotient_spec]
    change logNumeratorMap q (g*t) (g • w.val) = _
    exact logNumeratorMap_mul_scaled q g t w.val η (logNumeratorQuotient_spec b q t ht w).symm
  apply Subtype.ext
  change nativeExteriorDerivative A q (g • w.val) - logNumeratorQuotient b q (g*t) hgt v =
    g • (nativeExteriorDerivative A q w.val - η)
  rw [hQ,nativeExteriorDerivative_smul,smul_sub]
  abel

theorem includeLogNumerator_restrict [CommRing B] [Algebra ℂ B] [Algebra A B] [IsScalarTower ℂ A B]
    (q : ℕ) (g t : A) (w : logNumeratorLattice (K := ℂ) q t) :
    (logNumeratorRestriction (K := ℂ) (B := B) q (g*t) (includeLogNumerator q g t w)).val =
      (includeLogNumerator q (algebraMap A B g) (algebraMap A B t)
        (logNumeratorRestriction (K := ℂ) (B := B) q t w)).val := by
  change coefficientExteriorMap ℂ A B q (g • w.val) =
    algebraMap A B g • coefficientExteriorMap ℂ A B q w.val
  rw [map_smul,algebraMap_smul]

def regularLogNumerator (q : ℕ) (t : A) : ⋀[A]^q Ω[A⁄ℂ] →ₗ[A] logNumeratorLattice (K := ℂ) q t :=
  (LinearMap.lsmul A (⋀[A]^q Ω[A⁄ℂ]) t).codRestrict (logNumeratorLattice (K := ℂ) q t)
    (fun w => (mem_logNumeratorLattice q t _).mpr ⟨logNumeratorMap q t w, by
      exact congrArg Subtype.val (map_smul (logNumeratorMap q t) t w)⟩)

/-- Multiplication by a Cartier equation converts an ordinary form to
its logarithmic numerator and commutes with the native differential. -/
theorem nativeLogDifferential_regularNumerator (b : Basis ι A Ω[A⁄ℂ]) (q : ℕ) (t : A)
    (ht : IsRegular t) (w : ⋀[A]^q Ω[A⁄ℂ]) :
    nativeLogDifferential b q t ht (regularLogNumerator q t w) =
      regularLogNumerator (q+1) t (nativeExteriorDerivative A q w) := by
  have hQ : logNumeratorQuotient b q t ht (regularLogNumerator q t w) = logNumeratorMap q t w := by
    apply exterior_smul_injective b (q+1) ht
    change t • logNumeratorQuotient b q t ht (regularLogNumerator q t w) = t • logNumeratorMap q t w
    rw [logNumeratorQuotient_spec]
    change logNumeratorMap q t (t • w) = _
    rw [map_smul]
  apply Subtype.ext
  change nativeExteriorDerivative A q (t • w) - logNumeratorQuotient b q t ht (regularLogNumerator q t w) =
    t • nativeExteriorDerivative A q w
  rw [hQ, nativeExteriorDerivative_smul]
  abel

#print axioms nativeLogDifferential_includeNumerator
#print axioms includeLogNumerator_restrict
#print axioms nativeLogDifferential_regularNumerator

end
end Mumford.Cubic
