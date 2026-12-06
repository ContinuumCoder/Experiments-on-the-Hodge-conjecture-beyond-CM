import MumfordUpstream.NormalChartLogarithmicResidueReadout
import MumfordUpstream.HolomorphicMeridianComparison
import MumfordUpstream.HolomorphicBettiIntegrationNaturality
import OAI.Analysis.DifferentialForms.Manifold.ClassRepresentatives

/-! The cohomology class of the holomorphic logarithmic cocycle in an
actual normal chart has the prescribed ordinary relative germ. -/

namespace MumfordUpstream.ComplexNormalChartCohomology

open CategoryTheory TopologicalSpace Opposite HomologicalComplex
open MumfordUpstream.LogarithmicMeridian MumfordUpstream.HolomorphicBettiIntegration
open MumfordUpstream.CubicDivisorLocalOrientation
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.NormalPairRecenter
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.DeRham.Comparison.SimplexIntegrationCochain
open OAI.Analysis.DifferentialForms.Manifold
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

private abbrev C := ModuleCat.of ℂ ℂ
private abbrev κ : ℂ := 2 * (Real.pi : ℂ) * Complex.I
private abbrev c₀ : Representatives.cochainCocycles (DeRhamComplex.complex ℂ puncturedPlane) 1 := by
  refine ⟨normalizedHolomorphicMeridian,?_⟩
  exact (Representatives.mem_cochainCocycles_iff _ _ _).mpr normalizedHolomorphicMeridian_closed

theorem normalizedHolomorphicMeridian_class_betti :
    holomorphicCohomologyToBetti ℂ puncturedPlane 1
      (Representatives.cochainClass _ 1 c₀) = normalizedMeridianBettiClass := by
  let I := DeRhamComplex.inclusionCochainMap ℂ puncturedPlane
  let d := smoothSimplexIntegrationCochainMap ℂ puncturedPlane
  let e := GlobalSmoothComparison.manifoldSmoothCohomologyIso ℂ puncturedPlane 1
  let h := smoothClosedFormBettiClass_normalizedLogarithmicForm
  rw [← h]
  change e.inv (homologyMap (I ≫ d) 1 (Representatives.cochainClass _ 1 c₀)) =
    e.inv (homologyMap d 1 (ManifoldDeRham.manifoldDeRhamFormClass ℂ puncturedPlane 1 normalizedLogarithmicForm))
  rw [homologyMap_comp,ConcreteCategory.comp_apply,RepresentativesNaturality.cochainClass_naturality]
  apply congrArg (fun x => e.inv (homologyMap d 1 x))
  let T := ManifoldDeRham.manifoldDeRhamComplex ℂ puncturedPlane
  let c := RepresentativesNaturality.cochainCocycleMap I 1 c₀
  let a := (T.sc 1).moduleCatCyclesIso.inv c
  let j := ClassRepresentatives.manifoldDeRhamClosedFormsIso ℂ puncturedPlane 1
  have ha : j.hom a = normalizedLogarithmicForm := by
    apply Subtype.ext
    rw [ClosedPullback.manifoldDeRhamClosedFormsIso_hom_coe]
    have h := ConcreteCategory.congr_hom ((T.sc 1).moduleCatCyclesIso_inv_iCycles) c
    exact h.trans normalizedHolomorphicMeridian_inclusion
  have hc := ConcreteCategory.congr_hom
    (ClassRepresentatives.manifoldDeRhamClosedFormsIso_comp_class ℂ puncturedPlane 1) a
  change ManifoldDeRham.manifoldDeRhamFormClass ℂ puncturedPlane 1 (j.hom a) = T.homologyπ 1 a at hc
  exact (Representatives.cochainClass_eq_homologyπ T 1 c).trans
    (hc.symm.trans (congrArg (ManifoldDeRham.manifoldDeRhamFormClass ℂ puncturedPlane 1) ha))

variable {M N E F : Type} [TopologicalSpace N] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {f : M → N} {x : M} (P : ImmersionNormalPair E ℂ f x)

private abbrev W := P.relativeComplement
private abbrev v : W P → puncturedPlane := subspaceMap P.normalCoordinate P.normalCoordinate_mapsTo
variable [ChartedSpace F (W P)] [IsManifold 𝓘(ℂ,F) ∞ (W P)]
  (hv : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,ℂ) ∞ (v P))

/-- The logarithmic meridian of residue b as a literal holomorphic
cocycle on the actual punctured neighborhood. -/
def normalChartHolomorphicMeridianCocycle (b : ℂ) :
    Representatives.cochainCocycles (DeRhamComplex.complex F (W P)) 1 :=
  (κ * b) • RepresentativesNaturality.cochainCocycleMap
    (HolomorphicPullback.pullbackCochainMap (v P) hv) 1 c₀

theorem normalChartHolomorphicMeridianCocycle_betti (b : ℂ) :
    holomorphicCohomologyToBetti F (W P) 1
      (Representatives.cochainClass _ 1 (normalChartHolomorphicMeridianCocycle P hv b)) =
      normalChartComplexMeridianIso P (κ * b) := by
  rw [normalChartHolomorphicMeridianCocycle,map_smul,map_smul,holomorphicCocycleToBetti_pullback,
    normalizedHolomorphicMeridian_class_betti,normalChartComplexMeridianIso_apply]
  congr 4

theorem normalChartHolomorphicMeridianCocycle_boundary_germ (b : ℂ) :
    let L := relativeCohomologyPresheaf C (TopCat.of N) (Set.range f)ᶜ 2
    let g := L.germ P.openNeighborhood (f x) P.point_mem_neighborhood
    let a := holomorphicCohomologyToBetti F (W P) 1
      (Representatives.cochainClass _ 1 (normalChartHolomorphicMeridianCocycle P hv b))
    g (relativeCohomologyConnecting C (TopCat.of P.neighborhood) P.relativeComplement 1 a) =
      (logarithmicPositiveOrientationFactor * b) •
      g (P.normalCohomologyMap C 2
        (rationalToComplexRelativeCohomology (TopCat.of ℂ) ({0}ᶜ : Set ℂ) 2 normalLineOrientation)) := by
  intro L g a
  change g (relativeCohomologyConnecting C (TopCat.of P.neighborhood) P.relativeComplement 1
    (holomorphicCohomologyToBetti F (W P) 1
      (Representatives.cochainClass _ 1 (normalChartHolomorphicMeridianCocycle P hv b)))) = _
  rw [normalChartHolomorphicMeridianCocycle_betti]
  exact normalChartLogarithmicResidue_positiveBoundary_germ P b

#print axioms normalizedHolomorphicMeridian_class_betti
#print axioms normalChartHolomorphicMeridianCocycle_betti
#print axioms normalChartHolomorphicMeridianCocycle_boundary_germ

end
end MumfordUpstream.ComplexNormalChartCohomology
