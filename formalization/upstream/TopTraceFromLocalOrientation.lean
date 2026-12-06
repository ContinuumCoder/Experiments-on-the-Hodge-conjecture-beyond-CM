import MumfordUpstream.ConnectedCompactTopTrace
import OAI.AlgebraicTopology.Duality.Poincare.ComplexManifoldTraceDimension

/-! Transport of the complex top trace by a homeomorphism follows from
preservation of the canonical local class at one point. -/

namespace MumfordUpstream.TopTraceFromLocalOrientation

open CategoryTheory TopologicalSpace Set
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Duality.Poincare
open CompactSupportCohomology ProperCompactSupportPullback ComplexManifoldTrace
open OAI.AlgebraicGeometry.CycleClass.Geometric
open ComplexChartOrientation.Cycles ComplexCompactFundamental.Cycles
open LocalHomology.Cycles LocalHomologyPresheaf.Cycles CompactSupportCharts.Cycles
open scoped Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

private abbrev Q := ModuleCat.of ℚ ℚ

variable (d : ℕ) {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
  [T2Space M] [T2Space N] [ChartedSpace (Fin d → ℂ) M] [ChartedSpace (Fin d → ℂ) N]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 M] [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 N]

private abbrev K (y : N) : Compacts N := ⟨{y}, isCompact_singleton⟩
private abbrev L (e : M ≃ₜ N) (y : N) := properCompactPreimage e e.isProperMap (K y)
private abbrev topMap (e : M ≃ₜ N) : TopCat.of M ⟶ TopCat.of N :=
  (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) e).hom

private theorem singletonFundamental_homeomorph (e : M ≃ₜ N) (x : M)
    (hx : (localSingularHomologyIso (X := TopCat.of M) (Y := TopCat.of N) e x (2*d)).hom
      (complexCanonicalLocalClass (p := d) x) = complexCanonicalLocalClass (p := d) (e x)) :
    (homeomorphSupportHomologyIso (X := TopCat.of M) (Y := TopCat.of N) e
      (L e (e x) : Set M) (K (e x) : Set N) (fun _ => Iff.rfl) (2*d)).hom
      (complexCompactFundamentalClass d (L e (e x) : Set M) (L e (e x)).isCompact) =
      complexCompactFundamentalClass d (K (e x) : Set N) (K (e x)).isCompact := by
  apply complexCompactFundamentalClass_unique
  intro y hy
  have eEq : y = e x := hy
  subst y
  let h : x ∈ (L e (e x) : Set M) := Set.mem_singleton _
  have ht := ConcreteCategory.congr_hom
    (homeomorphSupportHomologyIso_toPoint (X := TopCat.of M) (Y := TopCat.of N)
      e (L e (e x) : Set M) (K (e x) : Set N) (fun _ => Iff.rfl) (2*d) x h)
    (complexCompactFundamentalClass d (L e (e x) : Set M) (L e (e x)).isCompact)
  simp only [ConcreteCategory.comp_apply] at ht
  rw [complexCompactFundamentalClass_atPoint d (L e (e x) : Set M) (L e (e x)).isCompact x h] at ht
  exact ht.trans hx

private theorem singletonTrace_apply (e : M ≃ₜ N) (x : M)
    (hx : (localSingularHomologyIso (X := TopCat.of M) (Y := TopCat.of N) e x (2*d)).hom
        (complexCanonicalLocalClass (p := d) x) = complexCanonicalLocalClass (p := d) (e x))
    (a : RelativeSequence.relativeSingularCohomology Q (TopCat.of N) (K (e x) : Set N)ᶜ (2*d)) :
    complexManifoldTrace d (M := M)
      (compactSupportCohomologyι Q (TopCat.of M) (L e (e x)) (2*d)
        (compactSupportProperStageCohomologyPullback Q (topMap e)
          e.isProperMap (K (e x)) (2*d) a)) =
      complexManifoldTrace d (M := N)
        (compactSupportCohomologyι Q (TopCat.of N) (K (e x)) (2*d) a) := by
  rw [complexManifoldTrace_stage_apply,complexManifoldTrace_stage_apply]
  dsimp only [compactSupportProperStageCohomologyPullback,compactSupportProperStagePullback]
  erw [RelativeUniversalCoefficient.relativeRationalHomologyEvaluation_naturality]
  congr 1
  exact singletonFundamental_homeomorph d e x hx

/-- The actual top compact-support trace is preserved whenever one local
complex orientation is preserved. -/
theorem complexManifoldTrace_homeomorph_of_localClass
    [SecondCountableTopology N] [PathConnectedSpace N] (e : M ≃ₜ N) (x : M)
    (hx : (localSingularHomologyIso (X := TopCat.of M) (Y := TopCat.of N) e x (2*d)).hom
        (complexCanonicalLocalClass (p := d) x) = complexCanonicalLocalClass (p := d) (e x)) :
    compactSupportedCohomologyProperPullback Q (topMap e) e.isProperMap (2*d) ≫
      complexManifoldTrace d (M := M) = complexManifoldTrace d (M := N) := by
  let T := complexManifoldTrace d (M := N)
  let F := compactSupportedCohomologyProperPullback Q (topMap e)
    e.isProperMap (2*d) ≫ complexManifoldTrace d (M := M)
  let c := (RelativeUniversalCoefficient.relativeRationalUniversalCoefficientEquiv (TopCat.of N)
    (K (e x) : Set N)ᶜ (2*d)).symm (EuclideanChart.complexSingletonOrientationFunctional d (e x))
  let z := compactSupportCohomologyι Q (TopCat.of N) (K (e x)) (2*d) c
  have hz : T z = 1 := by
    rw [complexManifoldTrace_stage_apply]
    change ((RelativeUniversalCoefficient.relativeRationalUniversalCoefficientEquiv (TopCat.of N)
      (K (e x) : Set N)ᶜ (2*d)) c) _ = 1
    rw [LinearEquiv.apply_symm_apply]
    exact EuclideanChart.complexSingletonOrientationFunctional_class d (e x)
  have hF : F z = T z := by
    let f := topMap e
    have h := ConcreteCategory.congr_hom
      (compactSupportCohomologyι_properPullback Q f e.isProperMap (K (e x)) (2*d)) c
    change complexManifoldTrace d (M := M)
      ((compactSupportCohomologyι Q (TopCat.of N) (K (e x)) (2*d) ≫
        compactSupportedCohomologyProperPullback Q f e.isProperMap (2*d)) c) = T z
    exact (congrArg (complexManifoldTrace d (M := M)) h).trans (singletonTrace_apply d e x hx c)
  let : IsIso T := MumfordUpstream.ConnectedCompactTopTrace.topTrace_isIso d
  change F = T
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  have hv : v = (T v : ℚ) • z := by
    apply (ConcreteCategory.bijective_of_isIso T).injective
    rw [map_smul,hz,smul_eq_mul,mul_one]
  change F v = T v
  rw [hv,map_smul,map_smul,hF]

#print axioms complexManifoldTrace_homeomorph_of_localClass

end
end MumfordUpstream.TopTraceFromLocalOrientation
