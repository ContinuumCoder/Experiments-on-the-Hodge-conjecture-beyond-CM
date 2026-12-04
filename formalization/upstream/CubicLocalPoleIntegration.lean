import MumfordUpstream.CubicOpenPoleDifferential
import MumfordUpstream.CubicPoleIntegrationDeck

/-! Ordinary relative Betti classes of actual local poles on the cubic charts. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory TopologicalSpace Set HomologicalComplex
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.Analysis.DifferentialForms.Manifold
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.DeRham.Comparison.SimplexIntegrationCochain
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

private abbrev C := ModuleCat.of ℂ ℂ
private abbrev X := TopCat.of AmbientModel
private abbrev U (a : AmbientChartIndex) (V : Opens AmbientModel) := ↥(V ⊓ affineComplement a)
private abbrev R (a : AmbientChartIndex) (V : Opens AmbientModel) :=
  relativeOpenSubspace (affineComplement a : Set X) V

/-- Viewing the open complement in an open chart as a subset of the chart
gives the canonical identification with the removed subspace of the pair. -/
def chartComplementPairHomeomorphism (a : AmbientChartIndex) (V : Opens AmbientModel) :
    U a V ≃ₜ ↥(R a V) where
  toFun x := ⟨⟨x.val, x.property.1⟩, x.property.2⟩
  invFun x := ⟨x.val.val, x.val.property, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- Integration of holomorphic classes into the ordinary singular cohomology
of a manifold, through the actual smooth-simplex comparison. -/
def holomorphicChartCohomologyToBetti (M : Type) [TopologicalSpace M]
    [ChartedSpace AmbientModel M] [IsManifold 𝓘(ℂ, AmbientModel) ∞ M] (n : ℕ) :
    (Holomorphic.DeRhamComplex.complex AmbientModel M).homology n ⟶
      Basic.singularCohomology C (TopCat.of M) n :=
  homologyMap (Holomorphic.DeRhamComplex.inclusionCochainMap AmbientModel M ≫
    smoothSimplexIntegrationCochainMap AmbientModel M) n ≫
      (GlobalSmoothComparison.manifoldSmoothCohomologyIso AmbientModel M n).inv

/-- Naturality uses the actual pullback of smooth simplices and the actual
pullback of holomorphic forms. -/
theorem holomorphicChartCohomologyToBetti_natural {M N : Type} [TopologicalSpace M]
    [TopologicalSpace N] [ChartedSpace AmbientModel M] [ChartedSpace AmbientModel N]
    [IsManifold 𝓘(ℂ, AmbientModel) ∞ M] [IsManifold 𝓘(ℂ, AmbientModel) ∞ N]
    (f : M → N) (hf : ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ f) (n : ℕ) :
    homologyMap (Holomorphic.HolomorphicPullback.pullbackCochainMap f hf) n ≫
      holomorphicChartCohomologyToBetti M n =
    holomorphicChartCohomologyToBetti N n ≫
      Functor.singularCohomologyPullback C (TopCat.ofHom ⟨f, hf.continuous⟩) n := by
  let p := Holomorphic.HolomorphicPullback.pullbackCochainMap f hf
  let q := TopCat.ofHom ⟨f, hf.continuous⟩
  let hr := Holomorphic.contMDiff_real_of_complex hf
  let s := ManifoldSmoothFunctor.manifoldSmoothPullback AmbientModel AmbientModel C f hr
  let BM := GlobalSmoothComparison.manifoldSmoothCohomologyIso AmbientModel M n
  let BN := GlobalSmoothComparison.manifoldSmoothCohomologyIso AmbientModel N n
  let JN := Holomorphic.DeRhamComplex.inclusionCochainMap AmbientModel N
  let JM := Holomorphic.DeRhamComplex.inclusionCochainMap AmbientModel M
  let IN := smoothSimplexIntegrationCochainMap AmbientModel N
  let IM := smoothSimplexIntegrationCochainMap AmbientModel M
  have hnat : Functor.singularCohomologyPullback C q n ≫ BM.hom =
      BN.hom ≫ homologyMap s n := by
    change homologyMap (Functor.singularPullback C q) n ≫ BM.hom = _
    rw [GlobalSmoothComparison.manifoldSmoothCohomologyIso_hom,
      GlobalSmoothComparison.manifoldSmoothCohomologyIso_hom, ← homologyMap_comp, ← homologyMap_comp]
    congr 1
    exact ManifoldSmoothFunctor.manifoldSmoothCochainRestriction_naturality C f hr
  apply (cancel_mono BM.hom).mp
  change (homologyMap p n ≫ homologyMap (JM ≫ IM) n ≫ BM.inv) ≫ BM.hom =
    (homologyMap (JN ≫ IN) n ≫ BN.inv ≫ Functor.singularCohomologyPullback C q n) ≫ BM.hom
  have h : p ≫ (JM ≫ IM) = (JN ≫ IN) ≫ s := by
    rw [← Category.assoc, Holomorphic.HolomorphicPullback.pullbackCochainMap_inclusion,
      Category.assoc, smoothSimplexIntegrationCochainMap_naturality, ← Category.assoc]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, hnat, Iso.inv_hom_id_assoc]
  rw [← homologyMap_comp, ← homologyMap_comp, h]

/-- The ordinary degree-six relative class of a local holomorphic
degree-five class is the connecting image of its singular integral. -/
def chartHolomorphicCohomologyToRelativeBetti (a : AmbientChartIndex) (V : Opens AmbientModel) :
    (Holomorphic.DeRhamComplex.complex AmbientModel (U a V)).homology 5 ⟶
      (relativeCohomologyPresheaf C X (affineComplement a : Set X) 6).obj (Opposite.op V) :=
  holomorphicChartCohomologyToBetti (U a V) 5 ≫
    Functor.singularCohomologyPullback C (TopCat.isoOfHomeo (chartComplementPairHomeomorphism a V)).inv 5 ≫
    relativeCohomologyConnecting C (TopCat.of V) (R a V) 5

private abbrev K (a : AmbientChartIndex) (V : Opens AmbientModel) :=
  Holomorphic.DeRhamComplex.complex AmbientModel (U a V)

def chartTopCocycle (a : AmbientChartIndex) (V : Opens AmbientModel) (η : (K a V).X 5) :
    Representatives.cochainCocycles (K a V) 5 :=
  ⟨η, (Representatives.mem_cochainCocycles_iff (K a V) 5 η).mpr (by
    rw [Holomorphic.DeRhamComplex.complex_d]
    apply MumfordUpstream.HolomorphicDimensionVanishing.holomorphicForms_eq_zero_of_finrank_lt
    change Module.finrank ℂ AmbientModel < 6
    simp [AmbientModel])⟩

/-- The local relative class of an actual degree-five holomorphic form.
It is closed because the complement is a complex five-dimensional manifold. -/
def chartHolomorphicTopClass (a : AmbientChartIndex) (V : Opens AmbientModel)
    (η : (K a V).X 5) :
    (relativeCohomologyPresheaf C X (affineComplement a : Set X) 6).obj (Opposite.op V) :=
  chartHolomorphicCohomologyToRelativeBetti a V <|
    Representatives.cochainClass (K a V) 5 (chartTopCocycle a V η)

/-- An actual holomorphic primitive implies that the local relative Betti
class vanishes. In particular, the derivative term of a simple pole
contributes zero before any filtered Hodge comparison is applied. -/
theorem chartHolomorphicTopClass_exact (a : AmbientChartIndex) (V : Opens AmbientModel)
    (η : (K a V).X 4) :
    chartHolomorphicTopClass a V ((K a V).d 4 5 η) = 0 := by
  unfold chartHolomorphicTopClass
  rw [show Representatives.cochainClass (K a V) 5 (chartTopCocycle a V ((K a V).d 4 5 η)) = 0 by
    rw [← map_zero (Representatives.cochainClass (K a V) 5)]
    apply (Representatives.cochainClass_eq_iff_exists_succ (K a V) 4 _ _).mpr
    exact ⟨η, (sub_zero _).symm⟩, map_zero]

/-- The double pole obtained by differentiating a simple pole maps to zero
in actual relative Betti cohomology on every neighborhood in the chart. -/
theorem chartDoublePoleDifferential_relativeClass_eq_zero (a : AmbientChartIndex) (V : Opens AmbientModel)
    (η : Holomorphic.DeRhamComplex.forms AmbientModel V 4) :
    chartHolomorphicTopClass a V (affinePoleOnOpen a 5 2 V (affinePoleDifferentialNumeratorOnOpen a 4 V η)) = 0 := by
  rw [← differential_affineSimplePoleOnOpen]
  exact chartHolomorphicTopClass_exact a V (affinePoleOnOpen a 4 1 V η)

/-- The actual map of pairs from an open subset of a chart to the compact
ambient space. Its deleted subset is the pullback of the actual complement. -/
def chartPairInclusion (a : AmbientChartIndex) (V : Opens AmbientModel) :
    TopCat.of V ⟶ ambientTop :=
  TopCat.ofHom ⟨fun x => ambientChartParametrization a x.val,
    (ambientChartParametrization_isOpenEmbedding a).continuous.comp continuous_subtype_val⟩

theorem chartPairInclusion_mapsTo (a : AmbientChartIndex) (V : Opens AmbientModel) :
    MapsTo (chartPairInclusion a V) (R a V) (ambientComplement : Set ambientTop) := by
  intro x hx
  change x.val ∈ (affineComplement a : Set AmbientModel) at hx
  rw [affineComplement_preimage] at hx
  exact hx

private def chartComplementToAmbient (a : AmbientChartIndex) (V : Opens AmbientModel) :
    U a V → ↥ambientComplement :=
  fun x => ⟨ambientChartParametrization a x.val, by
    change x.val ∈ (ambientChartParametrization a) ⁻¹' (ambientComplement : Set ambientTop)
    rw [← affineComplement_preimage]
    exact x.property.2⟩

private theorem chartComplementToAmbient_holomorphic (a : AmbientChartIndex) (V : Opens AmbientModel) :
    ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ (chartComplementToAmbient a V) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact (ambientChartParametrization_contMDiff a).comp contMDiff_subtype_val

private abbrev L := Holomorphic.DeRhamComplex.complex AmbientModel (↥ambientComplement)

private def chartComplementPullback (a : AmbientChartIndex) (V : Opens AmbientModel) : L ⟶ K a V :=
  Holomorphic.HolomorphicPullback.pullbackCochainMap (chartComplementToAmbient a V)
    (chartComplementToAmbient_holomorphic a V)

/-- The local relative class formed from an ambient holomorphic class is
the ordinary restriction of the relative class in the ambient pair. -/
theorem chartHolomorphicCohomologyToRelativeBetti_naturality (a : AmbientChartIndex) (V : Opens AmbientModel) :
    homologyMap (chartComplementPullback a V) 5 ≫ chartHolomorphicCohomologyToRelativeBetti a V =
      complementGlobalHolomorphicCohomologyToBetti ≫
        relativeCohomologyConnecting C ambientTop (ambientComplement : Set ambientTop) 5 ≫
        relativeSingularCohomologyMap C (chartPairInclusion a V) (chartPairInclusion_mapsTo a V) 6 := by
  let e : TopCat.of (R a V) ⟶ TopCat.of (U a V) :=
    (TopCat.isoOfHomeo (chartComplementPairHomeomorphism a V)).inv
  let f : TopCat.of (U a V) ⟶ TopCat.of (↥ambientComplement) :=
    TopCat.ofHom ⟨chartComplementToAmbient a V, (chartComplementToAmbient_holomorphic a V).continuous⟩
  let p := Functor.singularCohomologyPullback C e 5
  let δ := relativeCohomologyConnecting C (TopCat.of V) (R a V) 5
  have hnat : homologyMap (chartComplementPullback a V) 5 ≫
      holomorphicChartCohomologyToBetti (U a V) 5 =
    complementGlobalHolomorphicCohomologyToBetti ≫ Functor.singularCohomologyPullback C f 5 :=
    holomorphicChartCohomologyToBetti_natural (chartComplementToAmbient a V)
      (chartComplementToAmbient_holomorphic a V) 5
  have hf : e ≫ f = OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles.subspaceMap
      (chartPairInclusion a V) (chartPairInclusion_mapsTo a V) := by
    apply TopCat.ext
    intro x
    rfl
  change homologyMap (chartComplementPullback a V) 5 ≫
      (holomorphicChartCohomologyToBetti (U a V) 5 ≫ p ≫ δ) = _
  rw [← Category.assoc, hnat, Category.assoc, ← Category.assoc _ p _]
  change complementGlobalHolomorphicCohomologyToBetti ≫
    ((Functor.singularCohomologyPullback C f 5 ≫ Functor.singularCohomologyPullback C e 5) ≫ δ) = _
  rw [← Functor.singularCohomologyPullback_comp, hf, relativeCohomologyConnecting_naturality]

def witnessDoublePoleChartForm (a : AmbientChartIndex) (V : Opens AmbientModel)
    (w : WitnessGlobalDoublePoleForms) : (K a V).X 5 :=
  Holomorphic.HolomorphicPullback.pullback (chartComplementToAmbient a V)
        (chartComplementToAmbient_holomorphic a V) 5
        (Holomorphic.HolomorphicPullback.pullback toWholeComplement toWholeComplement_holomorphic 5 w.val)

theorem witnessDoublePoleChartForm_eq_polePullback (a : AmbientChartIndex) (V : Opens AmbientModel)
    (hV : V ≤ chartPreimageOpen a ⊤) (w : WitnessGlobalDoublePoleForms) :
    witnessDoublePoleChartForm a V w = ambientPoleChartPullback a 5 ⊤ V hV w.val := by
  exact (Holomorphic.HolomorphicPullback.pullback_comp (chartComplementToAmbient a V)
    (chartComplementToAmbient_holomorphic a V) toWholeComplement toWholeComplement_holomorphic 5 w.val).symm

/-- On an actual cubic chart, the relative pullback of a globally integrated
pole is computed by integrating its holomorphic chart representative. -/
theorem witnessIntegratedDoublePoleClass_chartRestriction (a : AmbientChartIndex) (V : Opens AmbientModel)
    (w : WitnessGlobalDoublePoleForms) :
    relativeSingularCohomologyMap C (chartPairInclusion a V) (chartPairInclusion_mapsTo a V) 6
      (witnessIntegratedDoublePoleClass w) =
    chartHolomorphicTopClass a V (witnessDoublePoleChartForm a V w) := by
  let ξ : L.X 5 := Holomorphic.HolomorphicPullback.pullback toWholeComplement toWholeComplement_holomorphic 5 w.val
  let c : Representatives.cochainCocycles L 5 :=
    ⟨ξ, (Representatives.mem_cochainCocycles_iff L 5 ξ).mpr (by
      rw [Holomorphic.DeRhamComplex.complex_d]
      apply MumfordUpstream.HolomorphicDimensionVanishing.holomorphicForms_eq_zero_of_finrank_lt
      change Module.finrank ℂ AmbientModel < 6
      simp [AmbientModel])⟩
  have h := ConcreteCategory.congr_hom (chartHolomorphicCohomologyToRelativeBetti_naturality a V)
    (Representatives.cochainClass L 5 c)
  rw [ConcreteCategory.comp_apply, RepresentativesNaturality.cochainClass_naturality] at h
  exact h.symm

#print axioms holomorphicChartCohomologyToBetti_natural
#print axioms chartDoublePoleDifferential_relativeClass_eq_zero
#print axioms witnessIntegratedDoublePoleClass_chartRestriction

end

end MumfordUpstream.CubicAmbientTopology
