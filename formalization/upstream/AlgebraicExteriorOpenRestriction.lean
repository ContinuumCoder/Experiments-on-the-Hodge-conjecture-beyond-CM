import MumfordUpstream.AlgebraicExteriorModuleSheaf
import MumfordUpstream.ModuleSheafificationOpenRestriction
import Mumford.CubicLogObstructionAlgEquiv

/-! Open restriction of the actual exterior-form module presheaf
is identified by the native coordinate-ring isomorphisms. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite KaehlerDifferential
open Mumford.Cubic
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000

variable (Z : Over complexBase) {Y : Scheme.{0}} (f : Y ⟶ Z.left) [IsOpenImmersion f]

abbrev openOverComplex : Over complexBase := Over.mk (f ≫ Z.hom)

local instance exteriorOpenRestrictScalar (U : Z.left.Opens) : Algebra ℂ Γ(Z.left,U) :=
  specSectionScalarAlgebra Z.hom U

/-- The isomorphism of section rings furnished by the open immersion
preserves their scalar maps from the fixed complex base. -/
def openSectionAlgEquiv (U : Y.Opens) :
    letI := specSectionScalarAlgebra (f ≫ Z.hom) U
    Γ(Z.left, f ''ᵁ U) ≃ₐ[ℂ] Γ(Y,U) := by
  letI := specSectionScalarAlgebra (f ≫ Z.hom) U
  refine { __ := (f.appIso U).commRingCatIsoToRingEquiv, commutes' := ?_ }
  intro a
  change ((f.appIso U).hom.hom.comp (specSectionScalarMap Z.hom (f ''ᵁ U))) a =
    specSectionScalarMap (f ≫ Z.hom) U a
  rw [f.appIso_hom']
  change (((Scheme.ΓSpecIso (.of ℂ)).inv ≫ Z.hom.appLE ⊤ (f ''ᵁ U) le_top ≫
      f.appLE (f ''ᵁ U) U (f.preimage_image_eq U).ge).hom) a = _
  rw [Scheme.Hom.appLE_comp_appLE]
  rfl

def openExteriorModuleEquiv (q : ℕ) (U : Y.Opensᵒᵖ) :
    ((openPresheafModulesRestrict f).obj (exteriorModulePresheaf Z q)).obj U ≃ₗ[Γ(Y,U.unop)]
      (exteriorModulePresheaf (openOverComplex Z f) q).obj U := by
  letI := specSectionScalarAlgebra (f ≫ Z.hom) U.unop
  let e := openSectionAlgEquiv Z f U.unop
  let h := exteriorFormsEquivOfAlgEquiv e q
  refine { toEquiv := h.toEquiv, map_add' := h.map_add, map_smul' := ?_ }
  intro a w
  change exteriorForms Z q (op (f ''ᵁ U.unop)) at w
  change formsMap (CommAlgCat.ofHom e.toAlgHom) q (e.symm a • w) =
    a • formsMap (CommAlgCat.ofHom e.toAlgHom) q w
  rw [formsMap_smul]
  change e (e.symm a) • _ = _
  rw [e.apply_symm_apply]

theorem openExteriorModuleEquiv_smul_beforeRestriction (q : ℕ) (U : Y.Opensᵒᵖ)
    (a : Γ(Z.left,f ''ᵁ U.unop)) (w : exteriorForms Z q (op (f ''ᵁ U.unop))) :
    openExteriorModuleEquiv Z f q U (a • w) =
      (f.appIso U.unop).hom a • openExteriorModuleEquiv Z f q U w := by
  let := specSectionScalarAlgebra (f ≫ Z.hom) U.unop
  let e := openSectionAlgEquiv Z f U.unop
  change formsMap (CommAlgCat.ofHom e.toAlgHom) q (a • w) =
    e a • formsMap (CommAlgCat.ofHom e.toAlgHom) q w
  exact formsMap_smul (CommAlgCat.ofHom e.toAlgHom) q a w

/-- Restriction of the raw exterior-form module to an open immersion
commutes with its exterior-form presheaf before sheafification. -/
def exteriorModulePresheafOpenRestrictionIso (q : ℕ) :
    (openPresheafModulesRestrict f).obj (exteriorModulePresheaf Z q) ≅
      exteriorModulePresheaf (openOverComplex Z f) q :=
  PresheafOfModules.isoMk (fun U => (openExteriorModuleEquiv Z f q U).toModuleIso) (by
    intro U V i
    apply ConcreteCategory.hom_ext
    intro w
    change exteriorForms Z q (op (f ''ᵁ U.unop)) at w
    let := specSectionScalarAlgebra (f ≫ Z.hom) U.unop
    let := specSectionScalarAlgebra (f ≫ Z.hom) V.unop
    let eU := CommAlgCat.ofHom (openSectionAlgEquiv Z f U.unop).toAlgHom
    let eV := CommAlgCat.ofHom (openSectionAlgEquiv Z f V.unop).toAlgHom
    let rX := (sectionAlgebraFunctor Z).map (f.opensFunctor.op.map i)
    let rY := (sectionAlgebraFunctor (openOverComplex Z f)).map i
    simp only [ConcreteCategory.comp_apply]
    change formsMap eV q (formsMap rX q w) = formsMap rY q (formsMap eU q w)
    rw [← formsMap_comp, ← formsMap_comp]
    have he : rX ≫ eV = eU ≫ rY := by
      apply CommAlgCat.hom_ext
      apply AlgHom.ext
      intro a
      exact ConcreteCategory.congr_hom (f.appIso_hom_naturality i) a
    rw [he])

def exteriorModuleSheafOpenRestrictionIso (q : ℕ) :
    (Scheme.Modules.restrictFunctor f).obj (exteriorModuleSheaf Z q) ≅
      exteriorModuleSheaf (openOverComplex Z f) q :=
  (restrictModuleSheafificationIso f (exteriorModulePresheaf Z q)).symm ≪≫
    (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).mapIso (exteriorModulePresheafOpenRestrictionIso Z f q)

#print axioms openSectionAlgEquiv
#print axioms openExteriorModuleEquiv_smul_beforeRestriction
#print axioms exteriorModulePresheafOpenRestrictionIso
#print axioms exteriorModuleSheafOpenRestrictionIso

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
