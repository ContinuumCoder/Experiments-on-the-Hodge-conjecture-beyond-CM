import MumfordUpstream.CubicMovingCorrectedPolePullback
import MumfordUpstream.CubicLocalPoleIntegration

/-! Actual relative Betti pullback of a moving pole to its polynomial
representative in the corrected chart. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory HomologicalComplex Metric MvPolynomial Set TopologicalSpace
open Mumford.Cubic Mumford.CubicPlaneConfiguration
open MumfordUpstream.CubicAnalyticJets MumfordUpstream.ProjectiveHypersurfaceFilteredPoles
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section
set_option maxHeartbeats 4800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

private abbrev C := ModuleCat.of ℂ ℂ
private abbrev T (q : CubicPlaneParameter) := divisorChartComplement (movingCubicDivisorAtlas q) finiteEChart
private abbrev R (q : CubicPlaneParameter) (V : Opens AmbientModel) :=
  relativeOpenSubspace (T q : Set (TopCat.of AmbientModel)) V

def movingChartComplementPairHomeomorphism (q : CubicPlaneParameter) (V : Opens AmbientModel) :
    ↥(V ⊓ T q) ≃ₜ ↥(R q V) where
  toFun x := ⟨⟨x.val,x.property.1⟩,x.property.2⟩
  invFun x := ⟨x.val.val,x.val.property,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- Every top holomorphic form on a complex five-dimensional chart is closed. -/
def movingChartTopCocycle (V : Opens AmbientModel) (η : Holomorphic.DeRhamComplex.forms AmbientModel V 5) :
    Representatives.cochainCocycles (Holomorphic.DeRhamComplex.complex AmbientModel V) 5 :=
  ⟨η,(Representatives.mem_cochainCocycles_iff _ 5 η).mpr (by
    rw [Holomorphic.DeRhamComplex.complex_d AmbientModel V 5]
    apply MumfordUpstream.HolomorphicDimensionVanishing.holomorphicForms_eq_zero_of_finrank_lt
    change Module.finrank ℂ AmbientModel < 6
    simp [AmbientModel])⟩

/-- The native relative Betti class of a holomorphic top form on an
actual moving affine complement. -/
def movingChartHolomorphicTopClass (q : CubicPlaneParameter) (V : Opens AmbientModel)
    (η : Holomorphic.DeRhamComplex.forms AmbientModel (↥(V ⊓ T q)) 5) :
    relativeSingularCohomology C (TopCat.of V) (R q V) 6 :=
  relativeCohomologyConnecting C (TopCat.of V) (R q V) 5
    (Functor.singularCohomologyPullback C (TopCat.isoOfHomeo (movingChartComplementPairHomeomorphism q V)).inv 5
      (holomorphicChartCohomologyToBetti (↥(V ⊓ T q)) 5
        (Representatives.cochainClass _ 5 (movingChartTopCocycle (V ⊓ T q) η))))

variable (q : CubicPlaneParameter)
  (h₀ : q.rows.entries 0 2 ≠ 0) (h₁ : q.rows.entries 1 2 ≠ 0) (hA : (coefficients q.rows q.2).a5Base ≠ 0)
  (hdet : sectionChartEvaluation q.rows q.2 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (j : Fin 2) (D : Fin 4 → BranchPolynomial ℂ) (ε : ℝ) (V : Opens AmbientModel)
  (hV : ∀ x : AmbientModel, sphereBoxCoordinateToNewton x ∈ ball 0 ε →
    movingCorrectedChart q.rows q.2 h₀ h₁ hA hdet j D x ∈ V)

private abbrev F := movingCorrectedEquation q h₀ h₁ hA hdet j D

def movingCorrectedBallToChart : TopCat.of (correctedSphereBoxBall ε) ⟶ TopCat.of V :=
  TopCat.ofHom ⟨fun x => ⟨movingCorrectedChart q.rows q.2 h₀ h₁ hA hdet j D x.val,hV x.val x.property⟩,
    ((movingCorrectedChart_contDiff q.rows q.2 h₀ h₁ hA hdet j D).continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem movingCorrectedBallToChart_mapsTo :
    MapsTo (movingCorrectedBallToChart q h₀ h₁ hA hdet j D ε V hV) (correctedSphereBoxRemoved (F q h₀ h₁ hA hdet j D) ε)
      (R q V) := by
  intro x hx
  exact (movingCorrectedPoleMap q h₀ h₁ hA hdet j D ε V hV ⟨x.val,x.property,hx⟩).property.2

/-- The normalized corrected ball is a map of the actual relative
pairs. The pullback of the integrated chart pole is the class used by
the certified Newton-face Betti tests. -/
theorem movingCorrectedPole_relativePullback
    (form : Holomorphic.DeRhamComplex.forms AmbientModel (↥(V ⊓ T q)) 5)
    (N : MvPolynomial (Fin 5) ℂ)
    (hN : ∀ (x : ↥(V ⊓ T q)) (v : Fin 5 → AmbientModel),
      (holomorphicChartCoefficients _ 5 form).val x v =
        (eval ((witnessAffineToAmbientModel.symm x.val) - actualFramedCenter q.rows q.2 j) N /
          (cubicAnalyticEquation (coefficients q.rows q.2) finiteEChart x.val)^2) * (normalizedPatchFrame 0).det v) :
    relativeSingularCohomologyMap C (movingCorrectedBallToChart q h₀ h₁ hA hdet j D ε V hV)
      (movingCorrectedBallToChart_mapsTo q h₀ h₁ hA hdet j D ε V hV) 6
      (movingChartHolomorphicTopClass q V form) =
    sphereBoxDoublePoleRelativeBettiClass (F q h₀ h₁ hA hdet j D)
      (movingCorrectedPoleNumerator q h₀ h₁ hA hdet j D N) ε := by
  let F := F q h₀ h₁ hA hdet j D
  let M := movingCorrectedPoleNumerator q h₀ h₁ hA hdet j D N
  let X := TopCat.of (correctedSphereBoxBall ε)
  let S := correctedSphereBoxRemoved F ε
  let U := sphereBoxDeletedBall F ε
  let W := V ⊓ T q
  let k := movingCorrectedBallToChart q h₀ h₁ hA hdet j D ε V hV
  let hk := movingCorrectedBallToChart_mapsTo q h₀ h₁ hA hdet j D ε V hV
  let g := movingCorrectedPoleMap q h₀ h₁ hA hdet j D ε V hV
  let hg := movingCorrectedPoleMap_contMDiff q h₀ h₁ hA hdet j D ε V hV
  let f : TopCat.of U ⟶ TopCat.of W := TopCat.ofHom ⟨g,hg.continuous⟩
  let eU : TopCat.of ↥S ⟶ TopCat.of U := (TopCat.isoOfHomeo (correctedSphereBoxComplementHomeomorphism F ε)).inv
  let eV : TopCat.of ↥(R q V) ⟶ TopCat.of W := (TopCat.isoOfHomeo (movingChartComplementPairHomeomorphism q V)).inv
  let ks := OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles.subspaceMap k hk
  let p := Holomorphic.HolomorphicPullback.pullbackCochainMap g hg
  let wTop := movingChartTopCocycle W form
  let c := Representatives.cochainClass _ 5 wTop
  let b := holomorphicChartCohomologyToBetti W 5 c
  let δU := relativeCohomologyConnecting C X S 5
  let δV := relativeCohomologyConnecting C (TopCat.of V) (R q V) 5
  have hPole : RepresentativesNaturality.cochainCocycleMap p 5 wTop = nativePoleTopCocycle F M ε := by
    apply Subtype.ext
    exact movingCorrectedPole_pullback q h₀ h₁ hA hdet j D ε V hV form N hN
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

#print axioms movingCorrectedPole_relativePullback

end
end MumfordUpstream.CubicAmbientTopology
