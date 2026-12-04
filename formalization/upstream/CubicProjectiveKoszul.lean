import Mathlib.Analysis.Complex.Basic
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundle.SectionKoszulAcyclic
import OAI.AlgebraicGeometry.Quotients.FiniteDescent.ProjectiveCoordinatesApp

/-! # The coordinate Koszul complex on projective four-space

Each coordinate section of `𝒪(1)` is a frame on its standard chart.
The associated Koszul complex is therefore exact before taking global sections. -/

namespace MumfordUpstream.CubicProjectiveKoszul

open AlgebraicGeometry CategoryTheory TopologicalSpace
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open OAI.AlgebraicGeometry.Quotients.FiniteDescent.ProjectiveCoordinatesApp.Construction
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

abbrev projectiveFourSpace := Proj (MvPolynomial.homogeneousSubmodule (Fin 5) ℂ)

abbrev chart (i : Fin 5) : projectiveFourSpace.Opens :=
  MvPolynomialClosure.MvPolynomial.coordinateOpen (R := ℂ) i

theorem chartCover : IsOpenCover chart :=
  IsOpenCover.mk (MvPolynomialClosure.MvPolynomial.iSup_coordinateOpen_eq_top (R := ℂ))

abbrev positiveBundle : Line.Bundles.LineBundle projectiveFourSpace :=
  ProjectiveCoordinates.bundle (R := ℂ) (0 : Fin 5)

abbrev coordinateSection (i : Fin 5) := ProjectiveCoordinates.sectionHom (R := ℂ) (0 : Fin 5) i

/-- The coordinate section becomes an isomorphism on its chart. -/
theorem coordinateSection_pullback_isIso (i : Fin 5) :
    IsIso ((Scheme.Modules.pullback (chart i).ι).map (coordinateSection i)) := by
  let s := coordinateSection i
  have h : Ample.LineBundles.sectionNonvanishing s = chart i :=
    ProjectiveCoordinates.sectionHom_nonvanishing (R := ℂ) 0 i
  have hs : IsIso (Ample.LineBundles.pullbackSection (Ample.LineBundles.sectionNonvanishing s).ι s) :=
    inferInstance
  rw [h] at hs
  exact (Section.Nonvanishing.isIso_pullbackSection_iff _ _).mp hs

/-- The coordinate Koszul complex of a scheme module on projective four-space. -/
def projectiveCoordinateKoszul (M : projectiveFourSpace.Modules) :=
  LineBundle.SectionKoszulComplex.lineBundleSectionKoszulComplex positiveBundle M (List.ofFn coordinateSection)

theorem projectiveCoordinateKoszul_acyclic (M : projectiveFourSpace.Modules) :
    (projectiveCoordinateKoszul M).Acyclic := by
  apply LineBundle.SectionKoszulAcyclic.lineBundleSectionKoszulComplex_acyclic _ _ _ chart chartCover.exists_mem
  intro i
  exact ⟨coordinateSection i, List.mem_ofFn.mpr ⟨i, rfl⟩, coordinateSection_pullback_isIso i⟩

#print axioms coordinateSection_pullback_isIso
#print axioms projectiveCoordinateKoszul_acyclic

end

end MumfordUpstream.CubicProjectiveKoszul
