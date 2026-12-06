import MumfordUpstream.CubicWitnessInteriorPoincare

/-! The complexified intrinsic middle group has genuine lifts in the
complexification of the rational compact-support image on the strict transform. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace
open CubicProjectiveTopology CompactInteriorOrthogonality
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicGeometry.ComplexMultiplication.CohomologyBaseChange.CM
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hS : Smooth (witnessStrictStructure h₀ h₁ hA hdet D hD))

private abbrev V := witnessStrictProjectiveVariety h₀ h₁ hA hdet D hD hS
private abbrev Y := TopCat.of (V h₀ h₁ hA hdet D hD hS).analyticSpace
private abbrev U := TopCat.of compactWitnessRegularOpen
private abbrev T := witnessStrictInteriorOpen h₀ h₁ hA hdet D hD
private abbrev j := witnessStrictRegularBettiInclusion h₀ h₁ hA hdet D hD
private abbrev Q := ModuleCat.of ℚ ℚ

include hS in
private theorem strictSpaceT2 : T2Space
    (schemeComplexPoints (Over.mk (witnessStrictStructure h₀ h₁ hA hdet D hD))) :=
  inferInstanceAs (T2Space (V h₀ h₁ hA hdet D hD hS).analyticSpace)

/-- Every complex intersection class lifts to the scalar extension of
the actual rational compact-support image on the smooth strict divisor. -/
theorem witnessComplexIH4_has_compactSupport_strict_lift (x : ℂ ⊗[ℚ] compactWitnessIH4) :
    letI := strictSpaceT2 h₀ h₁ hA hdet D hD hS
    ∃ y ∈ ((interiorExtension (T h₀ h₁ hA hdet D hD) 4).hom.baseChange ℂ).range,
      Functor.singularCohomologyPullback (ModuleCat.of ℂ ℂ) (j h₀ h₁ hA hdet D hD) 4
        (singularCohomologyComplexification (Y h₀ h₁ hA hdet D hD hS) 4 y) =
          compactWitnessComplexIH4ToRegularBetti x := by
  let := strictSpaceT2 h₀ h₁ hA hdet D hD hS
  let J := j h₀ h₁ hA hdet D hD
  let O := T h₀ h₁ hA hdet D hD
  let f := (interiorExtension O 4).hom
  let g := Functor.singularCohomologyPullback Q J 4
  let c := singularCohomologyComplexification U 4
  induction x using TensorProduct.inductionOn with
  | add a b ha hb =>
    obtain ⟨y,hy,hya⟩ := ha
    obtain ⟨z,hz,hzb⟩ := hb
    exact ⟨y + z,(f.baseChange ℂ).range.add_mem hy hz,by simp only [map_add,hya,hzb]⟩
  | tmul a x =>
    have hx : compactWitnessIH4ToRegularBetti x ∈ (interiorExtension O 4 ≫ g).hom.range := by
      rw [witnessStrictInteriorExtension_image_eq_IH4 h₀ h₁ hA hdet D hD]
      exact LinearMap.mem_range_self _ x
    obtain ⟨w,hw⟩ := hx
    refine ⟨f.baseChange ℂ (a ⊗ₜ[ℚ] w), ⟨a ⊗ₜ[ℚ] w,rfl⟩,?_⟩
    refine (singularCohomologyComplexification_naturality J 4 (f.baseChange ℂ (a ⊗ₜ[ℚ] w))).trans ?_
    rw [LinearMap.baseChange_tmul]
    change c (g.hom.baseChange ℂ (a ⊗ₜ[ℚ] f w)) =
      c (compactWitnessIH4ToRegularBetti.hom.baseChange ℂ (a ⊗ₜ[ℚ] x))
    rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
    exact congrArg (fun z => c (a ⊗ₜ[ℚ] z)) hw

#print axioms witnessComplexIH4_has_compactSupport_strict_lift

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
