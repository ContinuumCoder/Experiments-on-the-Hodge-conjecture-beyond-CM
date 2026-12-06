import MumfordUpstream.CubicAmbientAnalyticSign
import MumfordUpstream.CubicFamilyOrientationDeck
import MumfordUpstream.CubicFamilyIntrinsicOddComplement
import MumfordUpstream.HolomorphicDimensionVanishing
import OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic.HolomorphicPullback
import OAI.AlgebraicTopology.Cohomology.Singular.GlobalSmoothComparison
import OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
import OAI.AlgebraicTopology.Cohomology.Singular.RepresentativesNaturality
import OAI.AlgebraicTopology.DeRham.Comparison.SimplexIntegrationCochain

/-! Holomorphic forms on the actual moving complements determine their
ordinary Betti classes by integration, compatibly with the covering action. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex Set
open OAI.AlgebraicGeometry.Comparison.Betti OAI.Analysis.DifferentialForms.Manifold
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.DeRham.Comparison.SimplexIntegrationCochain
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

private abbrev C := ModuleCat.of ℂ ℂ
private abbrev U (q : CubicPlaneParameter) := cubicFamilyComplement q
private abbrev T (q : CubicPlaneParameter) := ↥(U q)
private abbrev E : ambientTop ⟶ ambientTop := (TopCat.isoOfHomeo ambientSignHomeomorphism).hom
private abbrev hE (q : CubicPlaneParameter) : MapsTo E (U q : Set ambientTop) (U q : Set ambientTop) :=
  cubicFamilyAmbientDeck_mapsTo_complement q
private abbrev d (q : CubicPlaneParameter) : TopCat.of (T q) ⟶ TopCat.of (T q) :=
  OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles.subspaceMap E (hE q)

private theorem deck_holomorphic (q : CubicPlaneParameter) :
    ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ (d q : T q → T q) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact (ambientSignHomeomorphism_contMDiff ∞).comp contMDiff_subtype_val

local instance familyIntegrationStrongLocal (q : CubicPlaneParameter) : StronglyLocallyContractibleSpace (T q) :=
  ChartLocalContractible.stronglyLocallyContractibleSpace_opens_of_chartedSpace AmbientModel CompactAmbient (U q)

local instance familyIntegrationMetrizable (q : CubicPlaneParameter) : MetrizableSpace (T q) := by
  let : MetrizableSpace CompactAmbient := MumfordUpstream.CubicAmbientSeparation.compactAmbient_metrizableSpace
  change MetrizableSpace (↥(U q))
  infer_instance

private abbrev K (q : CubicPlaneParameter) := Holomorphic.DeRhamComplex.complex AmbientModel (T q)
private abbrev I (q : CubicPlaneParameter) := smoothSimplexIntegrationCochainMap AmbientModel (T q)
private abbrev J (q : CubicPlaneParameter) := Holomorphic.DeRhamComplex.inclusionCochainMap AmbientModel (T q)
private abbrev B (q : CubicPlaneParameter) (n : ℕ) := GlobalSmoothComparison.manifoldSmoothCohomologyIso AmbientModel (T q) n
private abbrev p (q : CubicPlaneParameter) := Holomorphic.HolomorphicPullback.pullbackCochainMap (d q) (deck_holomorphic q)
private abbrev hReal (q : CubicPlaneParameter) :=
  OAI.Analysis.DifferentialForms.Manifold.Holomorphic.contMDiff_real_of_complex (deck_holomorphic q)
private abbrev s (q : CubicPlaneParameter) := ManifoldSmoothFunctor.manifoldSmoothPullback AmbientModel AmbientModel C (d q) (hReal q)
private abbrev deckBetti (q : CubicPlaneParameter) (n : ℕ) := Functor.singularCohomologyPullback C (d q) n

/-- The actual integration map from the global holomorphic de Rham
complex to ordinary singular cohomology of the moving complement. -/
def cubicFamilyHolomorphicCohomologyToBetti (q : CubicPlaneParameter) (n : ℕ) :
    (K q).homology n ⟶ Basic.singularCohomology C (TopCat.of (T q)) n :=
  homologyMap (J q ≫ I q) n ≫ (B q n).inv

private theorem singularRestriction_deck (q : CubicPlaneParameter) (n : ℕ) :
    deckBetti q n ≫ (B q n).hom = (B q n).hom ≫ homologyMap (s q) n := by
  change homologyMap (Functor.singularPullback C (d q)) n ≫ (B q n).hom = (B q n).hom ≫ homologyMap (s q) n
  rw [GlobalSmoothComparison.manifoldSmoothCohomologyIso_hom,← homologyMap_comp,← homologyMap_comp]
  congr 1
  exact ManifoldSmoothFunctor.manifoldSmoothCochainRestriction_naturality C (d q) (hReal q)

/-- The covering pullback on holomorphic forms becomes the intrinsic
topological pullback after integration. -/
theorem cubicFamilyHolomorphicCohomologyToBetti_deck (q : CubicPlaneParameter) (n : ℕ) :
    homologyMap (p q) n ≫ cubicFamilyHolomorphicCohomologyToBetti q n =
      cubicFamilyHolomorphicCohomologyToBetti q n ≫ deckBetti q n := by
  apply (cancel_mono (B q n).hom).mp
  have h : p q ≫ (J q ≫ I q) = (J q ≫ I q) ≫ s q := by
    rw [← Category.assoc,Holomorphic.HolomorphicPullback.pullbackCochainMap_inclusion,Category.assoc,
      smoothSimplexIntegrationCochainMap_naturality,← Category.assoc]
  simp only [cubicFamilyHolomorphicCohomologyToBetti,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  rw [singularRestriction_deck,Iso.inv_hom_id_assoc,← homologyMap_comp,← homologyMap_comp,h]

#print axioms cubicFamilyHolomorphicCohomologyToBetti_deck

private def topFormCocycle (q : CubicPlaneParameter) (form : (K q).X 5) : Representatives.cochainCocycles (K q) 5 :=
  ⟨form,(Representatives.mem_cochainCocycles_iff (K q) 5 _).mpr (by
    rw [Holomorphic.DeRhamComplex.complex_d]
    apply MumfordUpstream.HolomorphicDimensionVanishing.holomorphicForms_eq_zero_of_finrank_lt
    change Module.finrank ℂ AmbientModel < 6
    simp [AmbientModel])⟩

def cubicFamilyIntegratedTopFormToComplement (q : CubicPlaneParameter) (form : (K q).X 5) :
    Basic.singularCohomology C (TopCat.of (T q)) 5 :=
  cubicFamilyHolomorphicCohomologyToBetti q 5 (Representatives.cochainClass (K q) 5 (topFormCocycle q form))

/-- Ordinary relative Betti class of a holomorphic top form on a
moving complement, obtained by singular integration and the boundary map. -/
def cubicFamilyIntegratedTopForm (q : CubicPlaneParameter) (form : (K q).X 5) :
    relativeSingularCohomology C ambientTop (U q : Set ambientTop) 6 :=
  relativeCohomologyConnecting C ambientTop (U q : Set ambientTop) 5
    (cubicFamilyIntegratedTopFormToComplement q form)

theorem cubicFamilyIntegratedTopForm_deck (q : CubicPlaneParameter) (form : (K q).X 5) :
    cubicFamilyIntegratedTopForm q ((p q).f 5 form) =
      relativeSingularCohomologyMap C E (hE q) 6 (cubicFamilyIntegratedTopForm q form) := by
  have h : topFormCocycle q ((p q).f 5 form) = RepresentativesNaturality.cochainCocycleMap (p q) 5 (topFormCocycle q form) :=
    Subtype.ext rfl
  unfold cubicFamilyIntegratedTopForm cubicFamilyIntegratedTopFormToComplement
  rw [h,← RepresentativesNaturality.cochainClass_naturality]
  let u := Representatives.cochainClass (K q) 5 (topFormCocycle q form)
  have e := ConcreteCategory.congr_hom (cubicFamilyHolomorphicCohomologyToBetti_deck q 5) u
  rw [ConcreteCategory.comp_apply,ConcreteCategory.comp_apply] at e
  rw [e]
  exact (ConcreteCategory.congr_hom (relativeCohomologyConnecting_naturality C E (hE q) 5)
    (cubicFamilyHolomorphicCohomologyToBetti q 5 u)).symm

#print axioms cubicFamilyIntegratedTopForm_deck

open Mumford.CubicPlaneConfiguration

/-- For an odd intersection class, representing its complement lift by
an integrated form is equivalent to representing its relative class. -/
theorem cubicFamilyIntegratedTopForm_lift_iff (q : CubicPlaneParameter)
    (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) = range (movingSectionAmbientPoint q.rows q.2))
    (x : cubicFamilyOddIH4 q) (form : (K q).X 5) :
    cubicFamilyIntegratedTopFormToComplement q form = (cubicFamilyOddIH4ToComplement q hJ x).val ↔
      cubicFamilyIntegratedTopForm q form = cubicFamilyComplexIH4ToRelative q hJ x.val := by
  let delta := relativeCohomologyConnecting C ambientTop (U q : Set ambientTop) 5
  have : Mono delta := (relativeCohomology_exact_subspace C ambientTop _ 5).mono_g
    ((compactAmbientScalarBetti_five_isZero ℂ).eq_zero_of_src _)
  have hi : Function.Injective delta.hom := (ModuleCat.mono_iff_injective delta).1 inferInstance
  change _ = _ ↔ delta.hom (cubicFamilyIntegratedTopFormToComplement q form) = _
  rw [← cubicFamilyOddIH4ToComplement_connecting q hJ x]
  exact hi.eq_iff.symm

#print axioms cubicFamilyIntegratedTopForm_lift_iff

end

end MumfordUpstream.CubicAmbientTopology
