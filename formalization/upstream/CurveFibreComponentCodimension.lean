import MumfordUpstream.CurveFibreDensity
import MumfordUpstream.ProjectiveLineFibreDimension
import OAI.AlgebraicGeometry.Divisors.LineBundles.FiberFundamentalCycle

/-! In a scalar fibre of a dominant map from an integral variety, every
irreducible component has codimension one, including for a nonreduced
fibre. -/

namespace MumfordUpstream.PrincipalCurveFibre

open AlgebraicGeometry CategoryTheory Limits Order Set TopologicalSpace
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Divisors.LineBundles.FiberFundamentalCycle.BundleCycles
open OAI.PiExponent

noncomputable section

private abbrev B : Over ProjectiveSpace.complexBase := Over.mk (ProjectiveLine.structureMap ℂ)

theorem coheight_fibreComponent_of_dominant_projectiveLine
    {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    (f : X ⟶ B.left) [IsDominant f] (s : schemeComplexPoints B)
    (C : irreducibleComponents (pullback (C := Scheme) f s.left : Scheme)) :
    coheight (pullback.fst f s.left (componentGenericPoint _ C)) = 1 := by
  let Z := pullback f s.left
  let π := pullback.fst f s.left
  let η := componentGenericPoint Z C
  let : IsSeparated B.hom := inferInstanceAs (IsSeparated (ProjectiveLine.structureMap ℂ))
  have hSec : IsClosedImmersion (s.left ≫ B.hom) := by
    rw [s.w]
    exact inferInstanceAs (IsClosedImmersion (𝟙 ProjectiveSpace.complexBase))
  let : IsClosedImmersion s.left := IsClosedImmersion.of_comp s.left B.hom
  let : IsClosedImmersion π := inferInstanceAs (IsClosedImmersion (pullback.fst f s.left))
  have hRange : range π = f ⁻¹' range s.left := Scheme.Pullback.range_fst f s.left
  have hη : f (π η) ∈ range s.left := by
    change π η ∈ f ⁻¹' range s.left
    rw [← hRange]
    exact mem_range_self η
  obtain ⟨j, c, hs⟩ := projectiveLine_point_factors_polynomialChart s
  let m := ProjectiveLine.chartMap ℂ j
  let : IsOpenImmersion m := ProjectiveLine.chartMap_isOpenImmersion ℂ j
  have hm : s.left = polynomialEvalPoint c ≫ m := hs
  obtain ⟨y, hy, hyη, hc⟩ :=
    exists_coheight_one_specializing_on_polynomial_chart f m c (π η) (hm ▸ hη)
  have hyRange : y ∈ range π := hRange.symm ▸ (hm.symm ▸ hy)
  obtain ⟨z, hz⟩ := hyRange
  have hzη : z ⤳ η :=
    π.isClosedEmbedding.isEmbedding.isInducing.specializes_iff.mp (hz.symm ▸ hyη)
  let : PartialOrder Z := specializationOrder Z
  have hMax : IsMax η := coheight_eq_zero.mp (componentGenericPoint_coheight Z C)
  have hEq : η = z := (hMax.eq_of_ge (Scheme.le_iff_specializes.mpr hzη)).symm
  change coheight (π η) = 1
  rw [hEq, hz]
  exact hc

#print axioms coheight_fibreComponent_of_dominant_projectiveLine

end

end MumfordUpstream.PrincipalCurveFibre
