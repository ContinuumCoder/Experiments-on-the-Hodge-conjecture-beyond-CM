import MumfordUpstream.FiniteJetCenterPowers
import MumfordUpstream.FreeMonomialQuotients
import MumfordUpstream.CubicRelativeCorrectedAmbient

/-! The quotient by every Rees power of a corrected center is free over the parameter ring. -/

namespace Mumford.Cubic.Toric

open MvPolynomial Mumford.CubicPlaneConfiguration
open MumfordUpstream.CubicWitnessFiniteAffineAmbient

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000
set_option maxRecDepth 12000

variable {R : Type} [CommRing R] [Nontrivial R]
private abbrev P := RelativeNewtonCoordinates R

omit [Nontrivial R] in
private theorem relativeAmpleMonomialIdeal_power_free (n : ℕ) :
    Module.Free R (P (R := R) ⧸ (relativeAmpleMonomialIdeal R)^n) := by
  let s : Set (Fin 5 →₀ ℕ) := Set.range fun g : AmpleGeneratorIndex =>
    Finsupp.equivFunOnFinite.symm fun j => (ampleGeneratorCharacter g j).toNat
  have hSet : relativeAmpleMonomialIdeal R = Ideal.span ((fun d => monomial d (1 : R)) '' s) := by
    unfold relativeAmpleMonomialIdeal
    congr 1
    ext p
    constructor
    · rintro ⟨g,rfl⟩
      exact ⟨_,⟨g,rfl⟩,rfl⟩
    · rintro ⟨_,⟨g,rfl⟩,rfl⟩
      exact ⟨g,rfl⟩
  rw [hSet]
  exact MvPolynomial.monomialIdeal_pow_quotient_free s n

private def tangentCenterQuotientAlgEquiv (I J : Ideal (P (R := R))) (φ : P (R := R) →ₐ[R] P (R := R))
    (h : ∀ x, φ x - x ∈ I^2) (n : ℕ) (hJ : I^n ≤ J) :
    (P (R := R) ⧸ J.comap φ.toRingHom) ≃ₐ[R] (P (R := R) ⧸ J) where
  __ := tangentCenterQuotientEquiv I J φ.toRingHom h n hJ
  commutes' x := by
    change tangentCenterQuotientEquiv I J φ.toRingHom h n hJ (Ideal.Quotient.mk _ (C x)) = Ideal.Quotient.mk _ (C x)
    rw [tangentCenterQuotientEquiv_mk]
    exact congrArg (Ideal.Quotient.mk J) (φ.commutes x)

/-- A quadratic correction and an affine change of frame preserve the
free coefficient modules of all monomial quotient powers. -/
theorem relativeFramedCenter_power_free (e : P (R := R) ≃ₐ[R] P (R := R))
    (D : Fin 4 → BranchPolynomial R) (hD : ∀ j, (D j).IsHomogeneous 2) (n : ℕ) :
    Module.Free R (P (R := R) ⧸ (relativeFramedCenter e D)^n) := by
  let I := relativeNewtonOriginIdeal R
  let J := relativeAmpleMonomialIdeal R
  let φ := quadraticSubstitution (relativeNewtonCorrectionVector D)
  have hφ : ∀ x, φ x - x ∈ I^2 := quadraticSubstitution_sub_mem _ (relativeNewtonCorrectionVector_quadratic D hD)
  have hIJ : I^90 ≤ J := by
    change relativeNewtonOriginIdeal R ^ 90 ≤ relativeAmpleMonomialIdeal R
    exact relativeOriginIdeal_pow_le_ampleMonomialIdeal R
  have hPow : I^(90*n) ≤ J^n := by rw [pow_mul]; exact pow_le_pow_left' hIJ n
  have h : (relativeFramedCenter e D)^n = ((J^n).comap φ.toRingHom).comap e.toRingHom := by
    change ((J.comap φ.toRingHom).comap e.toRingEquiv.toRingHom)^n = _
    rw [ideal_comap_pow_of_equiv e.toRingEquiv,tangentCenter_comap_pow I J φ.toRingHom hφ 90 hIJ]
  rw [h]
  let eqFrame := Ideal.quotientEquivAlg (((J^n).comap φ.toRingHom).comap e.toRingHom) ((J^n).comap φ.toRingHom) e
    (Ideal.map_comap_of_surjective e.toRingHom e.surjective ((J^n).comap φ.toRingHom)).symm
  let eqCorrection := tangentCenterQuotientAlgEquiv I (J^n) φ hφ (90*n) hPow
  let : Module.Free R (P (R := R) ⧸ J^n) := relativeAmpleMonomialIdeal_power_free n
  exact Module.Free.of_equiv (eqFrame.trans eqCorrection).symm.toLinearEquiv

#print axioms relativeFramedCenter_power_free

end
end Mumford.Cubic.Toric
