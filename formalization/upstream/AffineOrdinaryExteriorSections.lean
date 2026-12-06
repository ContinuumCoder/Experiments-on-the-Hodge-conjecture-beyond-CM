import MumfordUpstream.AffineNativeForms
import MumfordUpstream.AlgebraicAffineCartierSections
import MumfordUpstream.CubicProjectiveAbsoluteCharts
import MumfordUpstream.CubicProjectiveExteriorSectionsIso
import MumfordUpstream.AlgebraicExteriorToPushforward

/-! The actual affine exterior module sheaf and its pullback, evaluated
in the affine coordinate ring of an adapted chart. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite KaehlerDifferential Module
open MumfordUpstream.AffineNativeForms MumfordUpstream.CubicProjectiveExteriorSectionsIso
open MumfordUpstream.CubicProjectiveAbsoluteCharts MumfordUpstream.CubicProjectiveExteriorSections
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.LocalizationNaturality
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option maxRecDepth 12000

attribute [local instance] Algebraic.Sheaves.sectionAlgebra

variable (A : Type) [CommRing A] [Algebra ℂ A]

abbrev affineExteriorModule (q : ℕ) := exteriorModuleSheaf (affineComplexScheme A) q

/-- Send a form in the coordinate ring of a chart to a section of the
native exterior module sheaf. -/
def affineOrdinaryExteriorSection (q : ℕ) (w : ⋀[A]^q Ω[A⁄ℂ]) :
    Γ(affineExteriorModule A q,⊤) :=
  nativeExteriorSection (affineComplexScheme A) q ⊤
    (formsMap (CommAlgCat.ofHom (affineTopSectionAlgEquiv A).symm.toAlgHom) q w)

theorem affineOrdinaryExteriorSection_zero (q : ℕ) : affineOrdinaryExteriorSection A q 0 = 0 := by
  unfold affineOrdinaryExteriorSection
  rw [map_zero]
  let j : (exteriorModulePresheaf (affineComplexScheme A) q).obj (op ⊤) ⟶
      (affineExteriorModule A q).val.obj (op ⊤) := ((PresheafOfModules.sheafificationAdjunction
    (𝟙 (affineComplexScheme A).left.ringCatSheaf.obj)).unit.app
      (exteriorModulePresheaf (affineComplexScheme A) q)).app (op ⊤)
  exact j.hom.map_zero

variable {ι : Type} [Fintype ι] [LinearOrder ι]

theorem affineOrdinaryExteriorSection_bijective (b : Basis ι A Ω[A⁄ℂ]) (q : ℕ) :
    Function.Bijective (affineOrdinaryExteriorSection A q) := by
  classical
  let Z := affineComplexScheme A
  let : IsAffine Z.left := inferInstanceAs (IsAffine (Spec (CommRingCat.of A)))
  let S : CommAlgCat ℂ := .of ℂ (Affine.ExteriorRestrictions.globalCoordinateAlgebra Z)
  let T : CommAlgCat ℂ := .of ℂ A
  let e : S ≃ₐ[ℂ] T := affineTopSectionAlgEquiv A
  let b' : Basis ι S Ω[S⁄ℂ] := transportKaehlerBasis e b
  exact (affineNativeExteriorSection_bijective Z b' q).comp
    (Mumford.Cubic.exteriorFormsEquivOfAlgEquiv e.symm q).bijective

theorem affineExteriorModule_fromTilde_isIso (b : Basis ι A Ω[A⁄ℂ]) (q : ℕ) :
    IsIso (affineExteriorModule A q).fromTildeΓ := by
  classical
  let Z := affineComplexScheme A
  let : IsAffine Z.left := inferInstanceAs (IsAffine (Spec (CommRingCat.of A)))
  let S : CommAlgCat ℂ := .of ℂ (Affine.ExteriorRestrictions.globalCoordinateAlgebra Z)
  let T : CommAlgCat ℂ := .of ℂ A
  let e : S ≃ₐ[ℂ] T := affineTopSectionAlgEquiv A
  let b' : Basis ι S Ω[S⁄ℂ] := transportKaehlerBasis e b
  let : (affineExteriorModule A q).IsQuasicoherent :=
    Affine.ExteriorQuasicoherent.exteriorFormsModuleSheaf_quasicoherent Z b' q
  exact Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent _

variable {B : Type} [CommRing B] [Algebra ℂ B] [Algebra A B] [IsScalarTower ℂ A B]

theorem affineExteriorModuleToPushforward_section (q : ℕ) (w : ⋀[A]^q Ω[A⁄ℂ]) :
    (exteriorModuleSheafToPushforward (affineOverMap (IsScalarTower.toAlgHom ℂ A B)) q).val.app
        (op ⊤) (affineOrdinaryExteriorSection A q w) =
      affineOrdinaryExteriorSection B q (coefficientExteriorMap ℂ A B q w) := by
  let a := IsScalarTower.toAlgHom ℂ A B
  let f := affineOverMap a
  let eA := affineTopSectionAlgEquiv A
  let eB := affineTopSectionAlgEquiv B
  let s := sectionPullback f ⊤
  let u := CommAlgCat.ofHom eA.symm.toAlgHom
  let v := CommAlgCat.ofHom eB.symm.toAlgHom
  have he : u ≫ CommAlgCat.ofHom s = CommAlgCat.ofHom a ≫ v := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    change s (eA.symm x) = eB.symm (a x)
    apply eB.injective
    rw [eB.apply_symm_apply]
    have h : eB (s (eA.symm x)) = a (eA (eA.symm x)) :=
      specGlobalAlgEquiv_pullback a (eA.symm x)
    simpa only [eA.apply_symm_apply] using h
  refine (exteriorModuleSheafToPushforward_native f q ⊤ (formsMap u q w)).trans ?_
  change nativeExteriorSection (affineComplexScheme B) q ⊤ (formsMap (CommAlgCat.ofHom s) q
    (formsMap u q w)) = nativeExteriorSection (affineComplexScheme B) q ⊤
      (formsMap v q (coefficientExteriorMap ℂ A B q w))
  rw [← formsMap_comp, he, formsMap_comp]
  exact congrArg (nativeExteriorSection (affineComplexScheme B) q ⊤ ∘ formsMap v q)
    (LinearMap.congr_fun (coefficientExteriorMap_restrict A B q) w).symm

#print axioms affineOrdinaryExteriorSection_bijective
#print axioms affineExteriorModule_fromTilde_isIso
#print axioms affineExteriorModuleToPushforward_section

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
