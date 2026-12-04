import MumfordUpstream.DivisorOrientationOverlap
import OAI.AlgebraicGeometry.CycleClass.Geometric.NormalChartPurity

/-! # The equation class generates relative cohomology along a complex divisor -/

namespace MumfordUpstream.DivisorOrientationOverlap

open CategoryTheory Set TopologicalSpace Opposite
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.NormalPairRecenter
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev punctured := ({0} : Set ℂ)ᶜ

variable {Y X E : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {i : Y → X} {x : Y} (N : ImmersionNormalPair E ℂ i x) {U : Opens (TopCat.of X)}

/-- If a defining equation agrees with the normal coordinate, its pullback in the
actual relative cohomology stalk is the normal chart's comparison isomorphism. -/
theorem divisorClassGerm_eq_normalStalk (h : N.openNeighborhood ≤ U) (n : ℕ)
    (f : TopCat.of U ⟶ TopCat.of ℂ) (hf : MapsTo f (relativeOpenSubspace (range i)ᶜ U) punctured)
    (he : ((Opens.toTopCat (TopCat.of X)).map (homOfLE h)) ≫ f = N.normalCoordinate)
    (α : relativeSingularCohomology Q (TopCat.of ℂ) punctured n) :
    (relativeCohomologyPresheaf Q (TopCat.of X) (range i)ᶜ n).germ U (i x) (h N.point_mem_neighborhood)
      (@divisorEquationClass (TopCat.of X) (range i) U n f hf α) = (N.normalStalkCohomologyIso n).hom α := by
  let A := relativeCohomologyPresheaf Q (TopCat.of X) (range i)ᶜ n
  let r := (Opens.toTopCat (TopCat.of X)).map (homOfLE h)
  let g := A.germ N.openNeighborhood (i x) N.point_mem_neighborhood
  let hf' : MapsTo (r ≫ f) (relativeOpenSubspace (range i)ᶜ N.openNeighborhood) punctured := fun _ hy => hf hy
  let e := @divisorEquationClass (TopCat.of X) (range i)
  rw [← A.germ_res_apply (homOfLE h) (i x) N.point_mem_neighborhood]
  rw [divisorEquationClass_restrict]
  change g (e N.openNeighborhood n (r ≫ f) hf' α) = _
  rw [N.normalStalkCohomologyIso_hom]
  exact congrArg (fun z => g z)
    (@divisorEquationClass_congr (TopCat.of X) (range i) N.openNeighborhood n (r ≫ f)
      N.normalCoordinate he hf' N.normalCoordinate_mapsTo α)

#print axioms divisorClassGerm_eq_normalStalk

end

end MumfordUpstream.DivisorOrientationOverlap
