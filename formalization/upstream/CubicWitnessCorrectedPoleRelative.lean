import MumfordUpstream.CubicWitnessCorrectedPolePullback
import MumfordUpstream.CubicLocalPoleCochainGerm

/-! The normalized polynomial pole represents the relative pullback of
the integrated global witness pole in the actual chart pair. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory HomologicalComplex Metric MvPolynomial Set TopologicalSpace
open Mumford.Cubic Mumford.CubicPlaneConfiguration
open MumfordUpstream.CubicAnalyticJets
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section
set_option maxHeartbeats 4600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

private abbrev C := ModuleCat.of ℂ ℂ
private abbrev A := (affineComplement finiteEChart : Set (TopCat.of AmbientModel))
private abbrev R (V : Opens AmbientModel) := relativeOpenSubspace A V

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)

def witnessCorrectedBallToChart (j : Fin 2) (D : Fin 4 → BranchPolynomial ℂ) (ε : ℝ)
    (V : Opens AmbientModel) (hV : ∀ x : AmbientModel, sphereBoxCoordinateToNewton x ∈ ball 0 ε →
      witnessCorrectedChart h₀ h₁ hA hdet j D x ∈ V) : TopCat.of (correctedSphereBoxBall ε) ⟶ TopCat.of V :=
  TopCat.ofHom ⟨fun x => ⟨witnessCorrectedChart h₀ h₁ hA hdet j D x.val,hV x.val x.property⟩,
    ((witnessCorrectedChart_contDiff h₀ h₁ hA hdet j D).continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem witnessCorrectedBallToChart_mapsTo (j : Fin 2) (D : Fin 4 → BranchPolynomial ℂ) (ε : ℝ)
    (V : Opens AmbientModel) (hV : ∀ x : AmbientModel, sphereBoxCoordinateToNewton x ∈ ball 0 ε →
      witnessCorrectedChart h₀ h₁ hA hdet j D x ∈ V) :
    MapsTo (witnessCorrectedBallToChart h₀ h₁ hA hdet j D ε V hV)
      (correctedSphereBoxRemoved (witnessCorrectedEquation h₀ h₁ hA hdet j D) ε) (R V) := by
  intro x hx
  exact (witnessCorrectedPoleMap h₀ h₁ hA hdet j D ε V hV ⟨x.val,x.property,hx⟩).property.2

/-- The normalized corrected ball is a map of the native relative pairs,
and takes the chart's actual pole to the checked polynomial class. -/
theorem witnessCorrectedPole_relativePullback (j : Fin 2) (D : Fin 4 → BranchPolynomial ℂ) (ε : ℝ)
    (V : Opens AmbientModel) (hV : ∀ x : AmbientModel, sphereBoxCoordinateToNewton x ∈ ball 0 ε →
      witnessCorrectedChart h₀ h₁ hA hdet j D x ∈ V)
    (w : WitnessGlobalDoublePoleForms) (N : OddNumerator ℂ)
    (hN : ∀ h v, (actualDoublePoleNumeratorCharts singularSupport w).finite (h,v) =
      v 0 * N.A.eval h + v 3 * N.B.eval h + v 1 * N.C.eval h + v 2 * N.D.eval h) :
    relativeSingularCohomologyMap C (witnessCorrectedBallToChart h₀ h₁ hA hdet j D ε V hV)
      (witnessCorrectedBallToChart_mapsTo h₀ h₁ hA hdet j D ε V hV) 6
      (chartHolomorphicTopClass finiteEChart V (witnessDoublePoleChartForm finiteEChart V w)) =
    sphereBoxDoublePoleRelativeBettiClass (witnessCorrectedEquation h₀ h₁ hA hdet j D)
      (witnessCorrectedPoleNumerator h₀ h₁ hA hdet j D N) ε := by
  let F := witnessCorrectedEquation h₀ h₁ hA hdet j D
  let M := witnessCorrectedPoleNumerator h₀ h₁ hA hdet j D N
  let X := TopCat.of (correctedSphereBoxBall ε)
  let S := correctedSphereBoxRemoved F ε
  let U := sphereBoxDeletedBall F ε
  let W := V ⊓ affineComplement finiteEChart
  let k := witnessCorrectedBallToChart h₀ h₁ hA hdet j D ε V hV
  let hk := witnessCorrectedBallToChart_mapsTo h₀ h₁ hA hdet j D ε V hV
  let g := witnessCorrectedPoleMap h₀ h₁ hA hdet j D ε V hV
  let hg := witnessCorrectedPoleMap_contMDiff h₀ h₁ hA hdet j D ε V hV
  let f : TopCat.of U ⟶ TopCat.of W := TopCat.ofHom ⟨g,hg.continuous⟩
  let eU : TopCat.of ↥S ⟶ TopCat.of U := (TopCat.isoOfHomeo (correctedSphereBoxComplementHomeomorphism F ε)).inv
  let eV : TopCat.of ↥(R V) ⟶ TopCat.of W := (TopCat.isoOfHomeo (chartComplementPairHomeomorphism finiteEChart V)).inv
  let ks := OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles.subspaceMap k hk
  let p := Holomorphic.HolomorphicPullback.pullbackCochainMap g hg
  let wTop := chartTopCocycle finiteEChart V (witnessDoublePoleChartForm finiteEChart V w)
  let c := Representatives.cochainClass _ 5 wTop
  let b := holomorphicChartCohomologyToBetti W 5 c
  let δU := relativeCohomologyConnecting C X S 5
  let δV := relativeCohomologyConnecting C (TopCat.of V) (R V) 5
  have hPole : RepresentativesNaturality.cochainCocycleMap p 5 wTop = nativePoleTopCocycle F M ε := by
    apply Subtype.ext
    exact witnessCorrectedPole_pullback h₀ h₁ hA hdet j D ε V hV w N hN
  have hB : Functor.singularCohomologyPullback C f 5 b = sphereBoxDoublePoleBettiClass F M ε := by
    have hn := ConcreteCategory.congr_hom (holomorphicChartCohomologyToBetti_natural g hg 5) c
    change (homologyMap p 5 ≫ _) c = (_ ≫ Functor.singularCohomologyPullback C f 5) c at hn
    rw [ConcreteCategory.comp_apply,ConcreteCategory.comp_apply,
      RepresentativesNaturality.cochainClass_naturality,hPole,sphereBoxDoublePoleBettiClass_eq_holomorphic] at hn
    exact hn.symm
  have hPair : ks ≫ eV = eU ≫ f := by
    apply TopCat.ext
    intro x
    rfl
  have hSign : Functor.singularCohomologyPullback C eV 5 ≫ Functor.singularCohomologyPullback C ks 5 =
      Functor.singularCohomologyPullback C f 5 ≫ Functor.singularCohomologyPullback C eU 5 := by
    rw [← Functor.singularCohomologyPullback_comp,← Functor.singularCohomologyPullback_comp,hPair]
  change relativeSingularCohomologyMap C k hk 6 (δV (Functor.singularCohomologyPullback C eV 5 b)) =
    δU (Functor.singularCohomologyPullback C eU 5 (sphereBoxDoublePoleBettiClass F M ε))
  have h := ConcreteCategory.congr_hom (relativeCohomologyConnecting_naturality C k hk 5)
    (Functor.singularCohomologyPullback C eV 5 b)
  change (δV ≫ _) _ = (Functor.singularCohomologyPullback C ks 5 ≫ δU) _ at h
  rw [ConcreteCategory.comp_apply,ConcreteCategory.comp_apply] at h
  have hc := ConcreteCategory.congr_hom hSign b
  simp only [ConcreteCategory.comp_apply] at hc
  rw [h,hc,hB]

#print axioms witnessCorrectedPole_relativePullback

end
end MumfordUpstream.CubicAmbientTopology
