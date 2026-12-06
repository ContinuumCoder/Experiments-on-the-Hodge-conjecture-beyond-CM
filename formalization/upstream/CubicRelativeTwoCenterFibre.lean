import MumfordUpstream.TwoSectionCenterPowers
import MumfordUpstream.CubicRelativeCenterPowerFreeness
import MumfordUpstream.ProjectiveQuotientIdealSpecialization
import MumfordUpstream.ReesClosedFibreSpecialization

/-! The affine blowup of the two corrected sections commutes with specialization to the given fibre. -/

namespace Mumford.Cubic.Toric

open MvPolynomial Mumford.CubicPlaneConfiguration
open MumfordUpstream.CubicWitnessFiniteAffineAmbient
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.AlgebraicGeometry.Resolution.Blowups

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

variable {R S : Type} [CommRing R] [Nontrivial R] [CommRing S]
private abbrev P := RelativeNewtonCoordinates R

omit [Nontrivial R] in
private theorem coprimeFreePolynomial_power_intersection {σ : Type} (f : R →+* S)
    (J₀ J₁ : Ideal (MvPolynomial σ R)) (hCoprime : IsCoprime J₀ J₁)
    (n : ℕ) (h₀ : Module.Free R (MvPolynomial σ R ⧸ J₀^n))
    (h₁ : Module.Free R (MvPolynomial σ R ⧸ J₁^n)) :
    RingHom.ker (MvPolynomial.map f) ⊓ (J₀ ⊓ J₁)^n = RingHom.ker (MvPolynomial.map f) * (J₀ ⊓ J₁)^n := by
  let : Module.Free R (MvPolynomial σ R ⧸ J₀^n) := h₀
  let : Module.Free R (MvPolynomial σ R ⧸ J₁^n) := h₁
  let p₀ : Module.Projective R (MvPolynomial σ R ⧸ J₀^n) :=
    Module.Projective.of_free
  let p₁ : Module.Projective R (MvPolynomial σ R ⧸ J₁^n) :=
    Module.Projective.of_free
  let : Module.Projective R (MvPolynomial σ R ⧸ (J₀ ⊓ J₁)^n) :=
    @coprimeCenter_union_power_projective R (MvPolynomial σ R) _ _ _ J₀ J₁ hCoprime n p₀ p₁
  rw [coefficientMap_ker_eq_map_constants]
  exact Ideal.map_inf_eq_mul_of_projective_quotient (R := R) (A := MvPolynomial σ R) (RingHom.ker f) ((J₀ ⊓ J₁)^n)

/-- The two-center ideal has the exact coefficient intersection in every Rees degree. -/
theorem relativeTwoCenter_power_intersection (f : R →+* S)
    (e : Fin 2 → P (R := R) ≃ₐ[R] P (R := R)) (p : Fin 2 → Fin 5 → R)
    (he : ∀ j, (eval 0).comp (e j).toRingHom = eval (p j))
    (D : Fin 2 → Fin 4 → BranchPolynomial R) (hD : ∀ j i, (D j i).IsHomogeneous 2)
    (x : P (R := R)) (hOther : eval (p 1) x = 0) (hOwn : IsUnit (eval (p 0) x)) (n : ℕ) :
    let I := relativeFramedCenter (e 0) (D 0) ⊓ relativeFramedCenter (e 1) (D 1)
    RingHom.ker (MvPolynomial.map f) ⊓ I^n = RingHom.ker (MvPolynomial.map f) * I^n := by
  dsimp only
  let J₀ := relativeFramedCenter (e 0) (D 0)
  let J₁ := relativeFramedCenter (e 1) (D 1)
  have hCoprime : IsCoprime J₀ J₁ := relativeFramedCenters_coprime e p he D hD x hOther hOwn
  exact coprimeFreePolynomial_power_intersection (σ := Fin 5) f J₀ J₁ hCoprime n
    (relativeFramedCenter_power_free (e 0) (D 0) (hD 0) n) (relativeFramedCenter_power_free (e 1) (D 1) (hD 1) n)

/-- The ideal in the closed fibre is the union of the two corrected centers formed after specialization. -/
theorem relativeTwoCenter_specializes (f : R →+* S) (hf : Function.Surjective f)
    (e : Fin 2 → P (R := R) ≃ₐ[R] P (R := R))
    (e' : Fin 2 → P (R := S) ≃ₐ[S] P (R := S))
    (H : ∀ j, (MvPolynomial.map f).comp (e j).toRingHom = (e' j).toRingHom.comp (MvPolynomial.map f))
    (p : Fin 2 → Fin 5 → R) (he : ∀ j, (eval 0).comp (e j).toRingHom = eval (p j))
    (D : Fin 2 → Fin 4 → BranchPolynomial R) (hD : ∀ j i, (D j i).IsHomogeneous 2)
    (x : P (R := R)) (hOther : eval (p 1) x = 0) (hOwn : IsUnit (eval (p 0) x)) :
    (relativeFramedCenter (e 0) (D 0) ⊓ relativeFramedCenter (e 1) (D 1)).map (MvPolynomial.map f) =
    relativeFramedCenter (e' 0) (fun i => (D 0 i).map f) ⊓ relativeFramedCenter (e' 1) (fun i => (D 1 i).map f) := by
  rw [coprimeCenter_union_map _ _ _ (relativeFramedCenters_coprime e p he D hD x hOther hOwn),
    relativeFramedCenter_specializes f hf (e 0) (e' 0) (H 0) (D 0) (hD 0),
    relativeFramedCenter_specializes f hf (e 1) (e' 1) (H 1) (D 1) (hD 1)]

/-- The actual affine Rees blowup of the two relative corrected sections has a cartesian coefficient fibre. -/
theorem relativeTwoCenter_affineBlowup_fibre (f : R →+* S) (hf : Function.Surjective f)
    (e : Fin 2 → P (R := R) ≃ₐ[R] P (R := R)) (p : Fin 2 → Fin 5 → R)
    (he : ∀ j, (eval 0).comp (e j).toRingHom = eval (p j))
    (D : Fin 2 → Fin 4 → BranchPolynomial R) (hD : ∀ j i, (D j i).IsHomogeneous 2)
    (x : P (R := R)) (hOther : eval (p 1) x = 0) (hOwn : IsUnit (eval (p 0) x)) :
    let I := relativeFramedCenter (e 0) (D 0) ⊓ relativeFramedCenter (e 1) (D 1)
    let g := MvPolynomial.map f
    IsPullback (ReesMap.Construction.affineBlowupMap I g)
      (ReesGrading.Construction.affineBlowupToSpec (I.map g)) (ReesGrading.Construction.affineBlowupToSpec I)
      (Spec.map (CommRingCat.ofHom g)) :=
  affineBlowup_coefficient_specialization_isPullback _ _ (map_surjective f hf)
    (relativeTwoCenter_power_intersection f e p he D hD x hOther hOwn)

#print axioms relativeTwoCenter_power_intersection
#print axioms relativeTwoCenter_specializes
#print axioms relativeTwoCenter_affineBlowup_fibre

end
end Mumford.Cubic.Toric
