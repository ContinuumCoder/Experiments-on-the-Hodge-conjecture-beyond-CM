import MumfordUpstream.CubicSphereBoxRelativeJet
import MumfordUpstream.CubicLocalPoleIntegration

/-! A nonzero radial jet stays nonzero in the actual ordinary relative
Betti stalk of the corrected local polynomial chart. -/

namespace MumfordUpstream.CubicAnalyticJets

open CategoryTheory Filter HomologicalComplex Metric Opposite Set TopologicalSpace Topology
open Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.CubicDivisorTransition
open MumfordUpstream.CubicFacetPoleResidues
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open OAI.Analysis.DifferentialForms.Manifold
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.DeRham.Comparison
open scoped ContDiff Manifold

noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

private abbrev E := Fin 5 → ℂ
private abbrev C := ModuleCat.of ℂ ℂ
private abbrev X := TopCat.of E
private abbrev O (F : MvPolynomial NewtonVariable ℂ) (r : ℝ) := sphereBoxDeletedBall F r

private def deletedBallInclusionLe (F : MvPolynomial NewtonVariable ℂ) {a b : ℝ} (hab : a ≤ b) :
    O F a ≤ O F b := fun _ hv => ⟨ball_subset_ball hab hv.1, hv.2⟩

def nativePoleTopCocycle (F N : MvPolynomial NewtonVariable ℂ) (r : ℝ) :=
  scalarCoordinateHolomorphicCocycle (n := 5) (O F r)
    (sphereBoxPoleFunction F N) (sphereBoxPoleFunction_smooth F N r)

theorem sphereBoxDoublePoleBettiClass_eq_holomorphic (F N : MvPolynomial NewtonVariable ℂ) (r : ℝ) :
    MumfordUpstream.CubicAmbientTopology.holomorphicChartCohomologyToBetti (O F r) 5
      (Representatives.cochainClass _ 5 (nativePoleTopCocycle F N r)) =
      sphereBoxDoublePoleBettiClass F N r := by
  unfold MumfordUpstream.CubicAmbientTopology.holomorphicChartCohomologyToBetti
    sphereBoxDoublePoleBettiClass SimplexIntegrationCochain.smoothSimplexIntegrationCohomologyMap
  rw [homologyMap_comp]
  simp only [ConcreteCategory.comp_apply]
  rw [RepresentativesNaturality.cochainClass_naturality
    (Holomorphic.DeRhamComplex.inclusionCochainMap E (O F r)) 5]
  rfl

/-- Restriction really preserves the singular class of the same pole. -/
theorem sphereBoxDoublePoleBettiClass_restrict (F N : MvPolynomial NewtonVariable ℂ)
    {a b : ℝ} (hab : a ≤ b) :
    Functor.singularCohomologyPullback C
        (TopCat.ofHom ⟨Opens.inclusion (deletedBallInclusionLe F hab), by fun_prop⟩) 5
        (sphereBoxDoublePoleBettiClass F N b) = sphereBoxDoublePoleBettiClass F N a := by
  let h := deletedBallInclusionLe F hab
  let f := Opens.inclusion h
  let hf := contMDiff_inclusion (I := 𝓘(ℂ, E)) (n := ∞) h
  let p := Holomorphic.HolomorphicPullback.pullbackCochainMap f hf
  have hPole :
      RepresentativesNaturality.cochainCocycleMap p 5 (nativePoleTopCocycle F N b) =
        nativePoleTopCocycle F N a := by
    apply Subtype.ext
    change Holomorphic.HolomorphicPullback.pullback f hf 5
        (scalarCoordinateHolomorphicForm (O F b) (sphereBoxPoleFunction F N)
          (sphereBoxPoleFunction_smooth F N b)) =
      scalarCoordinateHolomorphicForm (O F a) (sphereBoxPoleFunction F N)
        (sphereBoxPoleFunction_smooth F N a)
    exact scalarCoordinateHolomorphicForm_restrict h _ _
  have hn := ConcreteCategory.congr_hom
    (MumfordUpstream.CubicAmbientTopology.holomorphicChartCohomologyToBetti_natural f hf 5)
    (Representatives.cochainClass _ 5 (nativePoleTopCocycle F N b))
  change (homologyMap p 5 ≫ _) _ = (_ ≫ Functor.singularCohomologyPullback C _ 5) _ at hn
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    RepresentativesNaturality.cochainClass_naturality, hPole,
    sphereBoxDoublePoleBettiClass_eq_holomorphic, sphereBoxDoublePoleBettiClass_eq_holomorphic] at hn
  exact hn.symm

private def ballOpen (r : ℝ) : Opens X :=
  ⟨correctedSphereBoxBall r, isOpen_ball.preimage continuous_sphereBoxCoordinateToNewton⟩

private def removedSet (F : MvPolynomial NewtonVariable ℂ) : Set X :=
  {v | MvPolynomial.eval (sphereBoxCoordinateToNewton v) F ≠ 0}

/-- The relative Betti presheaf for the actual complement in the
corrected local coordinates. -/
def correctedPoleRelativePresheaf (F : MvPolynomial NewtonVariable ℂ) :=
  relativeCohomologyPresheaf C X (removedSet F) 6

private def relBallInclusionLe {a b : ℝ} (hab : a ≤ b) : ballOpen a ≤ ballOpen b := by
  intro v hv
  change sphereBoxCoordinateToNewton v ∈ Metric.ball 0 b
  change sphereBoxCoordinateToNewton v ∈ Metric.ball 0 a at hv
  exact Metric.ball_subset_ball hab hv

private theorem sphereBoxDoublePoleRelativeBettiClass_restrict (F N : MvPolynomial NewtonVariable ℂ)
    {a b : ℝ} (hab : a ≤ b) :
    (correctedPoleRelativePresheaf F).map (homOfLE (relBallInclusionLe hab)).op
      (sphereBoxDoublePoleRelativeBettiClass F N b) = sphereBoxDoublePoleRelativeBettiClass F N a := by
  let e₁ : TopCat.of (O F a) ≅ TopCat.of ↥(correctedSphereBoxRemoved F a) :=
    TopCat.isoOfHomeo (correctedSphereBoxComplementHomeomorphism F a)
  let e₂ : TopCat.of (O F b) ≅ TopCat.of ↥(correctedSphereBoxRemoved F b) :=
    TopCat.isoOfHomeo (correctedSphereBoxComplementHomeomorphism F b)
  let f := (Opens.toTopCat X).map (homOfLE (relBallInclusionLe hab))
  have hf : MapsTo f (correctedSphereBoxRemoved F a) (correctedSphereBoxRemoved F b) :=
    fun _ hx => hx
  let g := subspaceMap f hf
  let h := TopCat.ofHom ⟨Opens.inclusion (deletedBallInclusionLe F hab), by fun_prop⟩
  have he : g ≫ e₂.inv = e₁.inv ≫ h := by
    apply TopCat.ext
    intro x
    rfl
  have hn := ConcreteCategory.congr_hom (relativeCohomologyConnecting_naturality C f hf 5)
    (Functor.singularCohomologyPullback C e₂.inv 5 (sphereBoxDoublePoleBettiClass F N b))
  change relativeSingularCohomologyMap C f hf 6
      (sphereBoxDoublePoleRelativeBettiClass F N b) = _
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hn
  refine hn.trans ?_
  let δ := relativeCohomologyConnecting C (TopCat.of (correctedSphereBoxBall a))
    (correctedSphereBoxRemoved F a) 5
  have hPull : Functor.singularCohomologyPullback C e₂.inv 5 ≫
      Functor.singularCohomologyPullback C g 5 =
      Functor.singularCohomologyPullback C h 5 ≫ Functor.singularCohomologyPullback C e₁.inv 5 := by
    rw [← Functor.singularCohomologyPullback_comp, he, Functor.singularCohomologyPullback_comp]
  have hP := ConcreteCategory.congr_hom hPull (sphereBoxDoublePoleBettiClass F N b)
  simp only [ConcreteCategory.comp_apply] at hP
  change δ (Functor.singularCohomologyPullback C g 5
    (Functor.singularCohomologyPullback C e₂.inv 5 (sphereBoxDoublePoleBettiClass F N b))) = _
  rw [hP]
  change δ (Functor.singularCohomologyPullback C e₁.inv 5
    (Functor.singularCohomologyPullback C h 5 (sphereBoxDoublePoleBettiClass F N b))) = _
  have hE := sphereBoxDoublePoleBettiClass_restrict F N hab
  change Functor.singularCohomologyPullback C h 5 (sphereBoxDoublePoleBettiClass F N b) = _ at hE
  rw [hE]
  rfl

private theorem origin_mem_ballOpen {r : ℝ} (hr : 0 < r) : (0 : E) ∈ ballOpen r := by
  change sphereBoxCoordinateToNewton 0 ∈ ball 0 r
  have hz : sphereBoxCoordinateToNewton 0 = 0 := by funext i; cases i <;> rfl
  rw [hz]
  exact mem_ball_self hr

/-- The ordinary relative germ of the actual polynomial pole. -/
def sphereBoxDoublePoleRelativeGerm (F N : MvPolynomial NewtonVariable ℂ) (r : ℝ) (hr : 0 < r) :
    (correctedPoleRelativePresheaf F).stalk (0 : E) :=
  (correctedPoleRelativePresheaf F).germ (ballOpen r) 0 (origin_mem_ballOpen hr)
    (sphereBoxDoublePoleRelativeBettiClass F N r)

private theorem exists_ballOpen_le {W : Opens X} (hW : (0 : E) ∈ W) {r : ℝ} (hr : 0 < r) :
    ∃ s : ℝ, 0 < s ∧ s ≤ r ∧ ballOpen s ≤ W := by
  let e (u : NewtonVariable → ℂ) : E := u ∘ sphereBoxNewtonCoordinate
  have he : Continuous e := continuous_pi fun i => continuous_apply _
  have hE : ∀ u : E, e (sphereBoxCoordinateToNewton u) = u := by
    intro u
    funext i
    fin_cases i <;> rfl
  have h0 : Set.preimage e (W : Set E) ∈ 𝓝 (0 : NewtonVariable → ℂ) :=
    (W.isOpen.preimage he).mem_nhds hW
  obtain ⟨s,hs,hSubset⟩ := Metric.mem_nhds_iff.mp h0
  refine ⟨min s r, lt_min hs hr, min_le_right _ _,?_⟩
  intro v hv
  have h' := hSubset (ball_subset_ball (min_le_left s r) (show sphereBoxCoordinateToNewton v ∈ _ from hv))
  change v ∈ (W : Set E)
  simpa only [mem_preimage, hE] using h'

/-- A nonzero ordinary relative class in every sufficiently small
ball has nonzero germ, using the proved restriction equality. -/
theorem sphereBoxDoublePoleRelativeGerm_ne_zero (F N : MvPolynomial NewtonVariable ℂ)
    {r : ℝ} (hr : 0 < r)
    (hTest : ∀ s : ℝ, 0 < s → s ≤ r → sphereBoxDoublePoleRelativeBettiClass F N s ≠ 0) :
    sphereBoxDoublePoleRelativeGerm F N r hr ≠ 0 := by
  let P := correctedPoleRelativePresheaf F
  let B := ballOpen r
  let x := (0 : E)
  let c := sphereBoxDoublePoleRelativeBettiClass F N r
  have hx : x ∈ B := origin_mem_ballOpen hr
  intro hZero
  have he : P.germ B x hx c = P.germ B x hx 0 := by
    rw [map_zero]
    exact hZero
  obtain ⟨W,hW,i,j,hEq⟩ := P.germ_eq x hx hx c 0 he
  rw [map_zero] at hEq
  obtain ⟨s,hs,hsr,hsW⟩ := exists_ballOpen_le hW hr
  let k : ballOpen s ⟶ W := homOfLE hsW
  have hh := congrArg (fun y => P.map k.op y) hEq
  rw [map_zero, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp] at hh
  have hcomp : k ≫ i = homOfLE (relBallInclusionLe hsr) := Subsingleton.elim _ _
  rw [hcomp, sphereBoxDoublePoleRelativeBettiClass_restrict F N hsr] at hh
  exact hTest s hs hsr hh

#print axioms sphereBoxDoublePoleRelativeGerm_ne_zero

/-- In both corrected local charts of the original witness, a nonzero
radial jet defines a nonzero actual ordinary relative Betti germ. -/
theorem witness_doublePole_radialJet_germ_ne_zero (j : Fin 2) :
    ∃ (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0)
      (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
      (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
      (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0),
      ∃ D : Fin 4 → BranchPolynomial ℂ, D 3 = 0 ∧ (∀ i, (D i).IsHomogeneous 2) ∧
        let F := MvPolynomial.X NewtonVariable.z ^ 2 + MvPolynomial.rename branchToNewton
          (branchCorrection D (actualFramedBranchEquation (witnessRows ℂ) 8 h₀ h₁ hA hdet j))
        ∀ (r : ℝ) (hr : 0 < r) (N : MvPolynomial NewtonVariable ℂ),
          N.coeff 0 = 0 → N.coeff (Finsupp.single .t 1) ≠ 0 →
            sphereBoxDoublePoleRelativeGerm F N r hr ≠ 0 := by
  obtain ⟨h₀,h₁,hA,hdet,D,h₃,hD,hRel⟩ := witness_doublePole_relative_ne_zero j
  refine ⟨h₀,h₁,hA,hdet,D,h₃,hD,fun r hr N hN hJet => ?_⟩
  exact sphereBoxDoublePoleRelativeGerm_ne_zero _ N hr (fun s hs _ => hRel s hs N hN hJet)

#print axioms witness_doublePole_radialJet_germ_ne_zero

end
end MumfordUpstream.CubicAnalyticJets
