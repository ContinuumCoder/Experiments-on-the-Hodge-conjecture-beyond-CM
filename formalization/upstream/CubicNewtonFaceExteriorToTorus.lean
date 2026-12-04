import MumfordUpstream.CubicNewtonFaceScalarAlgebra
import MumfordUpstream.ExteriorEtaleInjection
import Mumford.CubicToricFaceOpen
import Mumford.CubicToricIdealLaurent
import Mumford.CubicWitnessNewtonStrictScheme

/-! Exterior forms on every actual affine Newton face inject into the
exterior forms on the common dense Laurent torus. -/

namespace Mumford.Cubic.Toric

open AlgebraicGeometry CategoryTheory Opposite MvPolynomial KaehlerDifferential
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham
open MumfordUpstream.ExteriorEtaleInjection

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private abbrev P := MvPolynomial (Fin 5) ℂ
private abbrev A (S : NewtonFace) := NewtonFaceRing S
private abbrev zeroFace : NewtonFace := ⟨∅,⟨0, Finset.empty_subset _⟩⟩

private def zeroFaceLaurentRingEquiv : A zeroFace ≃+* LaurentRing :=
  AddMonoidAlgebra.mapDomainRingEquiv ℂ {
    toFun := Subtype.val
    invFun := fun u => ⟨u, fun p hp => (Finset.notMem_empty p hp).elim⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl }

/-- The inclusion of the affine face coordinate ring in the torus,
with its canonical complex scalars. -/
def rayRingToLaurentAlgHom (S : NewtonFace) : A S →ₐ[ℂ] LaurentRing :=
  { rayRingToLaurent S with
    commutes' := fun z => by
      change AddMonoidAlgebra.mapDomain (canonicalCharacterInclusion S)
        (AddMonoidAlgebra.single 0 z) = AddMonoidAlgebra.single 0 z
      rw [AddMonoidAlgebra.mapDomain_single, map_zero] }

private theorem rayRingRestriction_scalar {S T : NewtonFace} (h : S ≤ T) (z : ℂ) :
    rayRingRestriction h (algebraMap ℂ (A T) z) = algebraMap ℂ (A S) z := by
  change AddMonoidAlgebra.mapDomain (rayCharacterRestriction h)
    (AddMonoidAlgebra.single 0 z) = AddMonoidAlgebra.single 0 z
  rw [AddMonoidAlgebra.mapDomain_single, map_zero]

private theorem maximalFacePolynomialEquiv_scalar (a : Fin 29) (z : ℂ) :
    actualNewtonChartPolynomialEquiv a (algebraMap ℂ (A (maximalFace a)) z) = C z := by
  change AddMonoidAlgebra.mapDomain (maximalExponentEquiv a)
    (AddMonoidAlgebra.mapDomain (maximalFaceCharacterEquiv a) (AddMonoidAlgebra.single 0 z)) =
    AddMonoidAlgebra.single 0 z
  rw [AddMonoidAlgebra.mapDomain_single, map_zero, AddMonoidAlgebra.mapDomain_single, map_zero]

theorem newtonFaceRing_kaehlerFree (S : NewtonFace) (a : Fin 29) (ha : S ≤ maximalFace a) :
    Module.Free (A S) Ω[A S⁄ℂ] := by
  let T := A (maximalFace a)
  let e := actualNewtonChartPolynomialEquiv a
  let : Algebra P T := e.symm.toRingHom.toAlgebra
  let : IsScalarTower ℂ P T := IsScalarTower.of_algebraMap_eq (fun z => by
    change algebraMap ℂ T z = e.symm (C z)
    rw [← maximalFacePolynomialEquiv_scalar a, RingEquiv.symm_apply_apply])
  let e₀ : P ≃ₐ[P] T := { e.symm with commutes' := fun _ => rfl }
  let : Algebra.FormallyEtale P T := Algebra.FormallyEtale.of_equiv e₀
  let : Module.Free P Ω[P⁄ℂ] := Module.Free.of_basis (mvPolynomialBasis ℂ (Fin 5))
  let : Module.Free T Ω[T⁄ℂ] := (KaehlerDifferential.isBaseChange_of_formallyEtale ℂ P T).free
  let : Algebra T (A S) := (rayRingRestriction ha).toAlgebra
  let : IsScalarTower ℂ T (A S) := IsScalarTower.of_algebraMap_eq (fun z =>
    (rayRingRestriction_scalar ha z).symm)
  let : IsLocalization.Away (rayFaceDenominator a S (maximalFace a) le_rfl) (A S) :=
    rayRingRestriction_away a ha le_rfl
  let : Algebra.FormallyEtale T (A S) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (rayFaceDenominator a S (maximalFace a) le_rfl))
  exact (KaehlerDifferential.isBaseChange_of_formallyEtale ℂ T (A S)).free

private theorem rayRingToLaurent_formallyEtale (S : NewtonFace) (a : Fin 29) (ha : S ≤ maximalFace a) :
    letI : Algebra (A S) LaurentRing := (rayRingToLaurent S).toAlgebra
    Algebra.FormallyEtale (A S) LaurentRing := by
  let h : zeroFace ≤ S := Finset.empty_subset _
  let : Algebra (A S) (A zeroFace) := (rayRingRestriction h).toAlgebra
  let : Algebra (A S) LaurentRing := (rayRingToLaurent S).toAlgebra
  let : IsLocalization.Away (rayFaceDenominator a zeroFace S ha) (A zeroFace) :=
    rayRingRestriction_away a h ha
  let : Algebra.FormallyEtale (A S) (A zeroFace) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (rayFaceDenominator a zeroFace S ha))
  let e : A zeroFace ≃ₐ[A S] LaurentRing :=
    { zeroFaceLaurentRingEquiv with
      commutes' := fun x => DFunLike.congr_fun (rayRingToLaurent_restrict h) x }
  exact Algebra.FormallyEtale.of_equiv e

/-- The algebraic differential inclusion of any Newton ray-face ring
into the common Laurent torus is injective in every exterior degree. -/
theorem rayExteriorToLaurent_injective (S : NewtonFace) (q : ℕ) :
    Function.Injective (formsMap (CommAlgCat.ofHom (rayRingToLaurentAlgHom S)) q) := by
  obtain ⟨a,ha⟩ := S.property
  let : Module.Free (A S) Ω[A S⁄ℂ] := newtonFaceRing_kaehlerFree S a ha
  let : Algebra (A S) LaurentRing := (rayRingToLaurent S).toAlgebra
  let : IsScalarTower ℂ (A S) LaurentRing := IsScalarTower.of_algebraMap_eq (fun z =>
    ((rayRingToLaurentAlgHom S).commutes z).symm)
  let : Algebra.FormallyEtale (A S) LaurentRing := rayRingToLaurent_formallyEtale S a ha
  exact exterior_etaleMap_injective (A S) LaurentRing (rayRingToLaurent_injective S) q

local instance newtonActualFaceAlgebra (S : NewtonFace) : Algebra ℂ Γ(witnessNewtonScheme, openFace S) :=
  specSectionScalarAlgebra witnessNewtonToComplex (openFace S)

/-- Actual structure-sheaf sections restricted to the common torus. -/
def newtonFaceSectionToLaurent (S : NewtonFace) :
    Γ(witnessNewtonScheme, openFace S) →ₐ[ℂ] LaurentRing :=
  (rayRingToLaurentAlgHom S).comp (faceSectionAlgEquiv S).toAlgHom

/-- The actual affine chart section differentials inject after passage
to the common Laurent torus. -/
theorem newtonFaceExteriorToLaurent_injective (S : NewtonFace) (q : ℕ) :
    Function.Injective (formsMap (CommAlgCat.ofHom (newtonFaceSectionToLaurent S)) q) := by
  let e := faceSectionAlgEquiv S
  let a := CommAlgCat.ofHom e.toAlgHom
  let b := CommAlgCat.ofHom e.symm.toAlgHom
  have ha : a ≫ b = 𝟙 (CommAlgCat.of ℂ Γ(witnessNewtonScheme, openFace S)) :=
    CommAlgCat.hom_ext (AlgHom.ext fun x => e.symm_apply_apply x)
  have hinj : Function.Injective (formsMap a q) :=
    Function.LeftInverse.injective (g := formsMap b q) (fun w => by
      rw [← formsMap_comp, ha, formsMap_id])
  intro x y h
  apply hinj
  apply rayExteriorToLaurent_injective S q
  rw [← formsMap_comp, ← formsMap_comp]
  exact h

#print axioms rayExteriorToLaurent_injective
#print axioms newtonFaceExteriorToLaurent_injective

end
end Mumford.Cubic.Toric
