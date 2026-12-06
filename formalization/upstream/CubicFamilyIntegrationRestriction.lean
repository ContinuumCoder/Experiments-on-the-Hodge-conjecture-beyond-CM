import MumfordUpstream.CubicFamilyHolomorphicIntegration
import MumfordUpstream.CubicFamilyLocalPoles

/-! Integration restricts to the actual affine complements in the
moving cubic's ambient charts. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory TopologicalSpace Set HomologicalComplex
open OAI.AlgebraicGeometry.Comparison.Betti OAI.Analysis.DifferentialForms.Manifold
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.DeRham.Comparison.SimplexIntegrationCochain
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

private abbrev C := ModuleCat.of ℂ ℂ
private abbrev T (q : CubicPlaneParameter) := ↥(cubicFamilyComplement q)
private abbrev U (q : CubicPlaneParameter) (a : AmbientChartIndex) := ↥(cubicFamilyAffineComplement q a)
private abbrev f := cubicFamilyComplementChart
private abbrev hf := cubicFamilyComplementChart_holomorphic
private abbrev realSmooth (q : CubicPlaneParameter) (a : AmbientChartIndex) :=
  OAI.Analysis.DifferentialForms.Manifold.Holomorphic.contMDiff_real_of_complex (hf q a)
private abbrev fTop (q : CubicPlaneParameter) (a : AmbientChartIndex) : TopCat.of (U q a) ⟶ TopCat.of (T q) :=
  TopCat.ofHom ⟨f q a,(hf q a).continuous⟩

local instance chartIntegrationAmbientStrong (q : CubicPlaneParameter) : StronglyLocallyContractibleSpace (T q) :=
  ChartLocalContractible.stronglyLocallyContractibleSpace_opens_of_chartedSpace AmbientModel CompactAmbient (cubicFamilyComplement q)
local instance chartIntegrationAffineStrong (q : CubicPlaneParameter) (a : AmbientChartIndex) : StronglyLocallyContractibleSpace (U q a) :=
  ChartLocalContractible.stronglyLocallyContractibleSpace_opens_of_chartedSpace AmbientModel AmbientModel (cubicFamilyAffineComplement q a)
local instance chartIntegrationAmbientMetrizable (q : CubicPlaneParameter) : MetrizableSpace (T q) := by
  let : MetrizableSpace CompactAmbient := MumfordUpstream.CubicAmbientSeparation.compactAmbient_metrizableSpace
  change MetrizableSpace (↥(cubicFamilyComplement q))
  infer_instance

private abbrev J (Y : Type) [TopologicalSpace Y] [ChartedSpace AmbientModel Y] [IsManifold 𝓘(ℂ, AmbientModel) ∞ Y] :=
  Holomorphic.DeRhamComplex.inclusionCochainMap AmbientModel Y
private abbrev I (Y : Type) [TopologicalSpace Y] [ChartedSpace AmbientModel Y] [IsManifold 𝓘(ℂ, AmbientModel) ∞ Y] :=
  smoothSimplexIntegrationCochainMap AmbientModel Y
private abbrev B (Y : Type) [TopologicalSpace Y] [ChartedSpace AmbientModel Y] [IsManifold 𝓘(ℂ, AmbientModel) ∞ Y]
    [StronglyLocallyContractibleSpace Y] [MetrizableSpace Y] (n : ℕ) :=
  GlobalSmoothComparison.manifoldSmoothCohomologyIso AmbientModel Y n
private abbrev p (q : CubicPlaneParameter) (a : AmbientChartIndex) :=
  Holomorphic.HolomorphicPullback.pullbackCochainMap (f q a) (hf q a)
private abbrev s (q : CubicPlaneParameter) (a : AmbientChartIndex) :=
  ManifoldSmoothFunctor.manifoldSmoothPullback AmbientModel AmbientModel C (f q a) (realSmooth q a)

def cubicFamilyAffineHolomorphicCohomologyToBetti (q : CubicPlaneParameter) (a : AmbientChartIndex) (n : ℕ) :
    (Holomorphic.DeRhamComplex.complex AmbientModel (U q a)).homology n ⟶ Basic.singularCohomology C (TopCat.of (U q a)) n :=
  homologyMap (J (U q a) ≫ I (U q a)) n ≫ (B (U q a) n).inv

/-- Restriction and analytic integration commute for the actual open
chart in the moving complement. -/
theorem cubicFamilyHolomorphicCohomologyToBetti_restrictChart (q : CubicPlaneParameter) (a : AmbientChartIndex) (n : ℕ) :
    homologyMap (p q a) n ≫ cubicFamilyAffineHolomorphicCohomologyToBetti q a n =
      cubicFamilyHolomorphicCohomologyToBetti q n ≫ Functor.singularCohomologyPullback C (fTop q a) n := by
  let Y := T q
  let W := U q a
  let h := Functor.singularCohomologyPullback C (fTop q a) n
  have hs : h ≫ (B W n).hom = (B Y n).hom ≫ homologyMap (s q a) n := by
    change homologyMap (Functor.singularPullback C (fTop q a)) n ≫ (B W n).hom = (B Y n).hom ≫ homologyMap (s q a) n
    rw [GlobalSmoothComparison.manifoldSmoothCohomologyIso_hom,GlobalSmoothComparison.manifoldSmoothCohomologyIso_hom,
      ← homologyMap_comp,← homologyMap_comp]
    congr 1
    exact ManifoldSmoothFunctor.manifoldSmoothCochainRestriction_naturality C (f q a) (realSmooth q a)
  have hn : p q a ≫ (J W ≫ I W) = (J Y ≫ I Y) ≫ s q a := by
    rw [← Category.assoc,Holomorphic.HolomorphicPullback.pullbackCochainMap_inclusion,Category.assoc,
      smoothSimplexIntegrationCochainMap_naturality,← Category.assoc]
  apply (cancel_mono (B W n).hom).mp
  change (homologyMap (p q a) n ≫ homologyMap (J W ≫ I W) n ≫ (B W n).inv) ≫ (B W n).hom =
    ((homologyMap (J Y ≫ I Y) n ≫ (B Y n).inv) ≫ h) ≫ (B W n).hom
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  rw [hs,Iso.inv_hom_id_assoc,← homologyMap_comp,← homologyMap_comp,hn]

#print axioms cubicFamilyHolomorphicCohomologyToBetti_restrictChart

private abbrev chartAmbient (a : AmbientChartIndex) : TopCat.of AmbientModel ⟶ ambientTop :=
  TopCat.ofHom ⟨ambientChartParametrization a,(ambientChartParametrization_contMDiff a).continuous⟩

private theorem chart_mapsTo_complement (q : CubicPlaneParameter) (a : AmbientChartIndex) :
    MapsTo (chartAmbient a) (cubicFamilyAffineComplement q a : Set AmbientModel) (cubicFamilyComplement q : Set ambientTop) := by
  intro x hx
  change x ∈ ambientChartParametrization a ⁻¹' (cubicFamilyComplement q : Set ambientTop)
  exact (cubicFamilyAffineComplement_preimage q a) ▸ hx

/-- The relative Betti boundary of integration commutes with passage to
an affine pair. In particular this is the map used before passage to the
ordinary local germs at the two ambient singular points. -/
theorem cubicFamilyRelativeIntegrated_restrictChart (q : CubicPlaneParameter) (a : AmbientChartIndex)
    (x : (Holomorphic.DeRhamComplex.complex AmbientModel (T q)).homology 5) :
    relativeSingularCohomologyMap C (chartAmbient a) (chart_mapsTo_complement q a) 6
      (relativeCohomologyConnecting C ambientTop (cubicFamilyComplement q : Set ambientTop) 5
        (cubicFamilyHolomorphicCohomologyToBetti q 5 x)) =
      relativeCohomologyConnecting C (TopCat.of AmbientModel) (cubicFamilyAffineComplement q a : Set AmbientModel) 5
        (cubicFamilyAffineHolomorphicCohomologyToBetti q a 5 (homologyMap (p q a) 5 x)) := by
  let v := cubicFamilyHolomorphicCohomologyToBetti q 5 x
  let delta := relativeCohomologyConnecting C (TopCat.of AmbientModel) (cubicFamilyAffineComplement q a : Set AmbientModel) 5
  let h := Functor.singularCohomologyPullback C (fTop q a) 5
  have hc : (OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles.subspaceMap
      (chartAmbient a) (chart_mapsTo_complement q a)) = fTop q a := by
    apply TopCat.hom_ext
    ext y
    exact rfl
  have hrel := relativeCohomologyConnecting_naturality C (chartAmbient a) (chart_mapsTo_complement q a) 5
  rw [hc] at hrel
  have h₁ : _ = delta (h v) := ConcreteCategory.congr_hom hrel v
  have h₂ : cubicFamilyAffineHolomorphicCohomologyToBetti q a 5 (homologyMap (p q a) 5 x) = h v :=
    ConcreteCategory.congr_hom (cubicFamilyHolomorphicCohomologyToBetti_restrictChart q a 5) x
  exact h₁.trans (congrArg delta h₂.symm)

#print axioms cubicFamilyRelativeIntegrated_restrictChart

end

end MumfordUpstream.CubicAmbientTopology
