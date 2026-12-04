import MumfordUpstream.CubicAlgebraicAmbient
import OAI.AlgebraicGeometry.Comparison.Betti.Exterior.OpenSheaf

/-! # Absolute algebraic forms on the glued ambient scheme -/

namespace MumfordUpstream.CubicAlgebraicFormsModel

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CubicAlgebraicAmbient CubicProjectiveBaseTransition
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

def affineStructure : affineBaseModel ⟶ ProjectiveSpace.complexBase :=
  projectiveStructure chartBase ≫ Spec.map (CommRingCat.ofHom Polynomial.C)

def puncturedStructure : puncturedBaseModel ⟶ ProjectiveSpace.complexBase :=
  projectiveStructure overlapBase ≫ Spec.map (CommRingCat.ofHom LaurentPolynomial.C)

private theorem overlapToInfinity_over : overlapToInfinity ≫ affineStructure = puncturedStructure := by
  unfold overlapToInfinity affineStructure puncturedStructure
  rw [← Category.assoc, coefficientProjectiveMap_over, Category.assoc, ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  ext a : 1
  exact Polynomial.toLaurent_C a

private theorem baseInversion_over : (coefficientProjectiveIso baseInversion).hom ≫ puncturedStructure = puncturedStructure := by
  change coefficientProjectiveMap baseInversion.toRingHom ≫ puncturedStructure = puncturedStructure
  unfold puncturedStructure
  rw [← Category.assoc, coefficientProjectiveMap_over, Category.assoc, ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  ext a : 1
  exact LaurentPolynomial.invert_C a

private theorem overlapToFinite_over : overlapToFinite ≫ affineStructure = puncturedStructure := by
  unfold overlapToFinite
  rw [Category.assoc, Category.assoc, overlapToInfinity_over, baseInversion_over]
  unfold puncturedStructure
  rw [← Category.assoc, projectiveDiagonalIso_over]

theorem overlapToChart_over (j : Bool) : overlapToChart j ≫ affineStructure = puncturedStructure := by
  cases j
  · exact overlapToFinite_over
  · exact overlapToInfinity_over

private def ambientCocone : Cocone ambientDiagram :=
  WidePushoutShape.mkCocone puncturedStructure (fun _ => affineStructure) overlapToChart_over

def cubicAmbientToComplex : cubicAmbientScheme ⟶ ProjectiveSpace.complexBase :=
  colimit.desc ambientDiagram ambientCocone

def cubicAmbientOverComplex : Over ProjectiveSpace.complexBase := Over.mk cubicAmbientToComplex
def affineModelOverComplex : Over ProjectiveSpace.complexBase := Over.mk affineStructure
def puncturedModelOverComplex : Over ProjectiveSpace.complexBase := Over.mk puncturedStructure

def affineModelEmbedding (j : Bool) : affineModelOverComplex ⟶ cubicAmbientOverComplex :=
  Over.homMk (chartImmersion j) (colimit.ι_desc ambientCocone (some j))

def puncturedModelEmbedding : puncturedModelOverComplex ⟶ cubicAmbientOverComplex :=
  Over.homMk overlapImmersion (colimit.ι_desc ambientCocone none)

instance affineModelEmbedding_open (j : Bool) : IsOpenImmersion (affineModelEmbedding j).left :=
  chartImmersion_open j

instance puncturedModelEmbedding_open : IsOpenImmersion puncturedModelEmbedding.left := overlapImmersion_open

abbrev ambientAbsoluteFourForms : cubicAmbientScheme.Modules :=
  Exterior.ModuleSheaf.exteriorFormsModuleSheaf cubicAmbientOverComplex 4

set_option backward.isDefEq.respectTransparency false in
/-- Restricting the native forms of the glued complex scheme gives
the native absolute forms of both actual affine-base projective charts. -/
def absoluteFourForms_affineModelIso (j : Bool) :
    ambientAbsoluteFourForms.restrict (chartImmersion j) ≅
      Exterior.ModuleSheaf.exteriorFormsModuleSheaf affineModelOverComplex 4 :=
  Exterior.OpenSheaf.exteriorOpenSheafIso (affineModelEmbedding j) 4

set_option backward.isDefEq.respectTransparency false in
/-- The same restriction comparison holds on the actual Laurent overlap. -/
def absoluteFourForms_puncturedModelIso : ambientAbsoluteFourForms.restrict overlapImmersion ≅
    Exterior.ModuleSheaf.exteriorFormsModuleSheaf puncturedModelOverComplex 4 :=
  Exterior.OpenSheaf.exteriorOpenSheafIso puncturedModelEmbedding 4

#print axioms cubicAmbientToComplex
#print axioms absoluteFourForms_affineModelIso
#print axioms absoluteFourForms_puncturedModelIso

end

end MumfordUpstream.CubicAlgebraicFormsModel
