import MumfordUpstream.CubicRelativeNewtonCenter
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.RingHom.Flat

/-! The relative toric blowup is the genuine flat base change of the complex model. -/

namespace Mumford.Cubic.Toric

open AlgebraicGeometry CategoryTheory MvPolynomial
open OAI.AlgebraicGeometry.Resolution.Blowups

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

universe u

theorem mvPolynomial_coefficientMap_flat {σ A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : f.Flat) : (MvPolynomial.map (σ := σ) f).Flat := by
  let : Algebra A B := f.toAlgebra
  let : Algebra (MvPolynomial σ A) (MvPolynomial σ B) := MvPolynomial.algebraMvPolynomial
  let : Algebra.IsPushout A B (MvPolynomial σ A) (MvPolynomial σ B) := inferInstance
  exact RingHom.Flat.isStableUnderBaseChange A B (MvPolynomial σ A) (MvPolynomial σ B) hf

variable (R : Type) [CommRing R] [Algebra ℂ R]

/-- The toric blowup of the actual relative monomial ideal is obtained by
base-changing the already constructed affine complex toric blowup. -/
theorem relativeAmpleBlowup_cartesian :
    let φ := (MvPolynomial.map (σ := Fin 5) (algebraMap ℂ R))
    let I := ampleMonomialIdeal
    IsPullback (ReesMap.Construction.affineBlowupMap I φ)
      (ReesGrading.Construction.affineBlowupToSpec (I.map φ)) (ReesGrading.Construction.affineBlowupToSpec I)
      (Spec.map (CommRingCat.ofHom φ)) := by
  let φ := (MvPolynomial.map (σ := Fin 5) (algebraMap ℂ R))
  let : Module.Free ℂ R := Module.Free.of_divisionRing ℂ R
  let : Module.Flat ℂ R := Module.Flat.of_free
  have h : φ.Flat := mvPolynomial_coefficientMap_flat _ (RingHom.flat_algebraMap_iff.mpr inferInstance)
  let := φ.toAlgebra
  let : Module.Flat (RelativeNewtonCoordinates ℂ) (RelativeNewtonCoordinates R) :=
    RingHom.flat_algebraMap_iff.mp h
  exact Blowup.FlatBaseChange.Construction.affineBlowup_flat_isPullback ampleMonomialIdeal

theorem relativeAmpleIdeal_is_baseChange :
    ampleMonomialIdeal.map (MvPolynomial.map (algebraMap ℂ R)) = relativeAmpleMonomialIdeal R := by
  change (relativeAmpleMonomialIdeal ℂ).map _ = _
  exact relativeAmpleMonomialIdeal_map ℂ (algebraMap ℂ R)

#print axioms relativeAmpleBlowup_cartesian
#print axioms relativeAmpleIdeal_is_baseChange

end
end Mumford.Cubic.Toric
