import MumfordUpstream.AlgebraicAffineLogSheafificationUnit

/-! The identification of affine log sections is linear over the ambient
coordinate ring, as required for a morphism of module sheaves. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite KaehlerDifferential
open Mumford.Cubic
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000

variable (A : Type) [CommRing A] [Algebra ℂ A]

private abbrev Z := affineComplexScheme A
private abbrev X := Spec (.of A)
private abbrev Q := Γ(X A,⊤)
local instance : Algebra ℂ (Q A) := specSectionScalarAlgebra (Z A).hom ⊤

theorem affineTopLogNumeratorEquiv_smul (q : ℕ) (t : A) (a : Q A)
    (w : logNumeratorLattice (K := ℂ) q (affineTopEquation A t)) :
    affineTopLogNumeratorEquiv A q t (a • w) =
      affineTopSectionAlgEquiv A a • affineTopLogNumeratorEquiv A q t w := by
  apply Subtype.ext
  change formsMap (CommAlgCat.ofHom (affineTopSectionAlgEquiv A).toAlgHom) q (a • w.val) =
    affineTopSectionAlgEquiv A a • formsMap (CommAlgCat.ofHom (affineTopSectionAlgEquiv A).toAlgHom) q w.val
  exact formsMap_smul (CommAlgCat.ofHom (affineTopSectionAlgEquiv A).toAlgHom) q a w.val

theorem affineConormalKernelTopEquiv_smul (q : ℕ) (t : A) (ht : IsRegular t) (a : A)
    (w : logNumeratorLattice (K := ℂ) q t) :
    affineConormalKernelTopEquiv A q t ht (a • w) =
      (affineTopSectionAlgEquiv A).symm a • affineConormalKernelTopEquiv A q t ht w := by
  let e := affineTopLogNumeratorEquiv A q t
  let r : Q A := (affineTopSectionAlgEquiv A).symm a
  let L := logNumeratorLattice (K := ℂ) q (affineTopEquation A t)
  let w' : L := e.symm w
  have hr : affineTopSectionAlgEquiv A r = a := (affineTopSectionAlgEquiv A).apply_symm_apply a
  have hw : (e.symm (a • w) : L) = r • w' := by
    apply e.injective
    calc
      e (e.symm (a • w)) = a • w := e.apply_symm_apply _
      _ = affineTopSectionAlgEquiv A r • e w' := by rw [hr]; exact congrArg (a • ·) (e.apply_symm_apply w).symm
      _ = e (r • w') := (affineTopLogNumeratorEquiv_smul A q t r w').symm
  let D := affineDivisorSchemeInclusion A t
  have hreg : IsRegular (affineTopEquation A t) :=
    OAI.AlgebraicGeometry.Divisors.LineBundles.RegularRingEquiv.BundleCycles.regular_ringEquiv
      (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv.symm t ht
  let c := conormalKernelSectionEquiv (Z A) D q (op ⊤) (affineTopEquation A t)
    (affineTopConormalIdeal_principal A t) hreg
  change c (e.symm (a • w)) = r • c w'
  rw [hw]
  exact c.map_smul r w'

/-- The native affine numerator equivalence is over the whole coordinate ring. -/
def affineLogNumeratorModuleEquiv [Module.Free A Ω[A⁄ℂ]]
    (q : ℕ) (t : A) (ht : IsRegular t) :
    logNumeratorLattice (K := ℂ) q t ≃ₗ[A] moduleSpecΓFunctor.obj (affineCartierLogModule A q t ht) := by
  let G : logNumeratorLattice (K := ℂ) q t →ₗ[A] moduleSpecΓFunctor.obj (affineCartierLogModule A q t ht) := {
    toFun := fun w => affineLogNumeratorSection A q t ht w
    map_add' := fun w v => (affineLogNumeratorSectionEquiv A q t ht).map_add w v
    map_smul' := fun a w => by
      change affineLogNumeratorSection A q t ht (a • w) =
        (affineTopSectionAlgEquiv A).symm a • affineLogNumeratorSection A q t ht w
      unfold affineLogNumeratorSection
      rw [affineConormalKernelTopEquiv_smul, map_smul, map_smul]
  }
  exact LinearEquiv.ofBijective G (affineLogNumeratorSection_bijective A q t ht)

#print axioms affineLogNumeratorModuleEquiv

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
