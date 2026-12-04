import MumfordUpstream.CubicAmbientScrollOverlap
import MumfordUpstream.CubicAmbientIntegral
import OAI.AlgebraicGeometry.Foundations.Scheme.ClosedProjective
import OAI.AlgebraicGeometry.Resolution.Blowups.ProjectiveProportionalMaps

/-! The two scroll maps glue on the original projective bundle. -/

namespace MumfordUpstream.CubicAmbientScroll

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousIdeal Graded
open CubicAlgebraicAmbient CubicAlgebraicFormsModel CubicProjectiveBaseTransition
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Foundations.Scheme (ClosedProjective.projectiveSpaceToBase_finiteType)
open OAI.AlgebraicGeometry.Resolution.Blowups
open OAI.AlgebraicGeometry.Resolution.Blowups.ProjectiveClosedImmersion.Construction
open OAI.AlgebraicGeometry.Resolution.Blowups.ProjectiveProportionalMaps.Construction

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

abbrev scrollBaseStructure : Proj (scrollGrading chartBase) ⟶ Spec (.of chartBase) :=
  Proj.toSpecZero (scrollGrading chartBase) ≫
    Spec.map (CommRingCat.ofHom (algebraMap chartBase (scrollGrading chartBase 0)))

private theorem scrollCoeff_irrelevant :
    (scrollGrading chartBase)₊ ≤ (scrollGrading ℂ)₊.map (scrollCoeff Polynomial.C) := by
  exact PolynomialProjectiveBaseChange.Construction.polynomial_coefficient_irrelevant_le_map
    (R := ℂ) (S := chartBase) (n := 10)

def scrollBaseChange : Proj (scrollGrading chartBase) ⟶ projectiveSpace 10 :=
  Proj.map (scrollCoeff Polynomial.C) scrollCoeff_irrelevant

theorem scrollChart_over (b : Bool) : scrollChart b ≫ scrollBaseStructure = projectiveStructure chartBase := by
  change Proj.map (scrollChartHom b) _ ≫ (Proj.toSpecZero (scrollGrading chartBase) ≫
    Spec.map (CommRingCat.ofHom (algebraMap chartBase (scrollGrading chartBase 0)))) = _
  unfold projectiveStructure
  rw [← Category.assoc, Blowup.BaseOpen.Construction.projMap_toSpecZero, Category.assoc, ← Spec.map_comp]
  apply congrArg (Proj.toSpecZero (gradedCoordinates chartBase) ≫ ·)
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro t
  apply Subtype.ext
  exact scrollChartHom_C b t

theorem scrollBaseChange_over :
    scrollBaseChange ≫ projectiveSpaceToBase 10 =
      scrollBaseStructure ≫ Spec.map (CommRingCat.ofHom Polynomial.C) := by
  unfold scrollBaseChange projectiveSpaceToBase
  rw [← Category.assoc, Blowup.BaseOpen.Construction.projMap_toSpecZero]
  unfold scrollBaseStructure
  simp only [Category.assoc, ← Spec.map_comp]
  apply congrArg (Proj.toSpecZero (scrollGrading chartBase) ≫ ·)
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro t
  apply Subtype.ext
  exact MvPolynomial.map_C _ _

private abbrev scrollChartAbsolute (b : Bool) : affineBaseModel ⟶ projectiveSpace 10 :=
  scrollChart b ≫ scrollBaseChange

private theorem scrollChartAbsolute_over (b : Bool) :
    scrollChartAbsolute b ≫ projectiveSpaceToBase 10 = affineStructure := by
  rw [Category.assoc, scrollBaseChange_over, ← Category.assoc, scrollChart_over]
  rfl

private theorem scrollOverlap_map_eq :
    overlapToFinite ≫ scrollChartAbsolute false = overlapToInfinity ≫ scrollChartAbsolute true := by
  let : IsIntegral puncturedBaseModel := coordinateProj_integral overlapBase
  have hf : (overlapToFinite ≫ scrollChartAbsolute false) ≫ projectiveSpaceToBase 10 =
      puncturedStructure := by
    rw [Category.assoc, scrollChartAbsolute_over]
    exact overlapToChart_over false
  have hg : (overlapToInfinity ≫ scrollChartAbsolute true) ≫ projectiveSpaceToBase 10 =
      puncturedStructure := by
    rw [Category.assoc, scrollChartAbsolute_over]
    exact overlapToChart_over true
  let : LocallyOfFiniteType puncturedStructure := by
    have h : LocallyOfFiniteType (overlapImmersion ≫ cubicAmbientToComplex) := inferInstance
    have h' : chartImmersion false ≫ cubicAmbientToComplex = affineStructure := (affineModelEmbedding false).w
    rw [← ambientChartOverlap_comm false, Category.assoc, h', overlapToChart_over false] at h
    exact h
  simp only [overlapToFinite, overlapToInfinity, projectiveDiagonalIso, coefficientProjectiveIso,
    coefficientProjectiveMap, scrollChartAbsolute, scrollChart, projClosedMap, scrollBaseChange,
    ← Proj.map_comp] at hf hg ⊢
  let : LocallyOfFiniteType (projectiveSpaceToBase 10) :=
    (ClosedProjective.projectiveSpaceToBase_finiteType 10).1
  have hTransfer {X Y : Scheme} {f g : X ⟶ Y} (e : f = g) (hg : LocallyOfFiniteType g) :
      LocallyOfFiniteType f := e.symm ▸ hg
  let := hTransfer hf (inferInstance : LocallyOfFiniteType puncturedStructure)
  apply projMap_eq_of_homogeneous_units _ _ _ _ (projectiveSpaceToBase 10) (hf.trans hg.symm)
    (fun d => (C (LaurentPolynomial.T (-1)) : MvPolynomial (Fin 5) overlapBase)^d)
  · intro d
    have h : IsUnit (LaurentPolynomial.T (-1) : overlapBase) := cubicParameterUnit⁻¹.isUnit
    exact (h.map MvPolynomial.C).pow d
  · exact scrollOverlap_homogeneous

private def scrollCocone : Cocone ambientDiagram :=
  WidePushoutShape.mkCocone (overlapToFinite ≫ scrollChartAbsolute false) scrollChartAbsolute (by
    intro b
    cases b
    · rfl
    · exact scrollOverlap_map_eq.symm)

def ambientScrollMap : cubicAmbientScheme ⟶ projectiveSpace 10 :=
  colimit.desc ambientDiagram scrollCocone

theorem ambientScrollMap_chart (b : Bool) :
    chartImmersion b ≫ ambientScrollMap = scrollChartAbsolute b :=
  colimit.ι_desc scrollCocone (some b)

theorem ambientScrollMap_over :
    ambientScrollMap ≫ projectiveSpaceToBase 10 = cubicAmbientToComplex := by
  apply colimit.hom_ext
  intro i
  cases i with
  | none =>
    change overlapImmersion ≫ ambientScrollMap ≫ projectiveSpaceToBase 10 =
      overlapImmersion ≫ cubicAmbientToComplex
    rw [← ambientChartOverlap_comm false]
    simp only [Category.assoc]
    apply congrArg (overlapToChart false ≫ ·)
    rw [← Category.assoc, ambientScrollMap_chart, scrollChartAbsolute_over]
    exact (affineModelEmbedding false).w.symm
  | some b =>
    change chartImmersion b ≫ ambientScrollMap ≫ projectiveSpaceToBase 10 =
      chartImmersion b ≫ cubicAmbientToComplex
    rw [← Category.assoc, ambientScrollMap_chart, scrollChartAbsolute_over]
    exact (affineModelEmbedding b).w.symm

#print axioms scrollOverlap_map_eq
#print axioms ambientScrollMap_over

end
end MumfordUpstream.CubicAmbientScroll
