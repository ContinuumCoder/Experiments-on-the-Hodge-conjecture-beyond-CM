import MumfordUpstream.CubicMovingAmbientPoleGerm
import MumfordUpstream.CubicMovingPoleSign
import MumfordUpstream.CubicAmbientScalarCohomology

/-! Ordinary integration on the moving complement and its relative
boundary, with the literal covering sign. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory TopologicalSpace HomologicalComplex Set
open Mumford.CubicPlaneConfiguration
open MumfordUpstream.ProjectiveHypersurfaceFilteredPoles
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

private abbrev C := ModuleCat.of ℂ ℂ
private abbrev X := ambientTop
private abbrev U (q : CubicPlaneParameter) := movingCubicComplement q
private abbrev O (q : CubicPlaneParameter) := (⊤ : Opens X) ⊓ U q
private abbrev K (q : CubicPlaneParameter) := Holomorphic.DeRhamComplex.complex AmbientModel (O q)

variable (q : CubicPlaneParameter)

theorem movingFullComplement_holomorphic :
    ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ (movingFullComplementEquiv q : U q → O q) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact contMDiff_subtype_val

private abbrev toWhole : TopCat.of ↥(U q) ⟶ TopCat.of ↥(O q) :=
  (TopCat.isoOfHomeo (movingFullComplementEquiv q)).hom

private def cocycleMap : (K q).X 5 →ₗ[ℂ] Representatives.cochainCocycles (K q) 5 where
  toFun := movingAmbientTopCocycle q
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-- Ordinary singular integral of the literal holomorphic top form
on the full moving complement. -/
def movingComplementTopIntegral : (K q).X 5 →ₗ[ℂ] Basic.singularCohomology C (TopCat.of ↥(U q)) 5 :=
  (Functor.singularCohomologyPullback C (toWhole q) 5).hom.comp
    ((holomorphicChartCohomologyToBetti (O q) 5).hom.comp ((Representatives.cochainClass (K q) 5).comp (cocycleMap q)))

theorem movingAmbientHolomorphicTopClass_eq_connecting (a : (K q).X 5) :
    movingAmbientHolomorphicTopClass q a =
      relativeCohomologyConnecting C X (U q : Set X) 5 (movingComplementTopIntegral q a) := rfl

private abbrev sign : X ⟶ X := (TopCat.isoOfHomeo ambientSignHomeomorphism).hom

theorem movingCubicSign_mapsTo : MapsTo sign (U q : Set X) (U q : Set X) := by
  intro x hx hD
  exact hx ((ambientSign_mem_cubicAnalyticLocus_iff _ x).mp hD)

/-- Covering action on degree-five ordinary Betti cohomology of the
actual moving complement. -/
def movingComplementBettiSign : Basic.singularCohomology C (TopCat.of ↥(U q)) 5 ⟶
    Basic.singularCohomology C (TopCat.of ↥(U q)) 5 :=
  Functor.singularCohomologyPullback C
    (OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles.subspaceMap sign (movingCubicSign_mapsTo q)) 5

theorem movingComplementTopIntegral_sign (a : (K q).X 5) :
    movingComplementTopIntegral q (movingGlobalComplementSign q 5 a) =
      movingComplementBettiSign q (movingComplementTopIntegral q a) := by
  let v := TopCat.ofHom ⟨movingSignOnWholeComplement q,(movingSignOnWholeComplement_holomorphic q).continuous⟩
  let w := OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles.subspaceMap sign (movingCubicSign_mapsTo q)
  let f := Holomorphic.HolomorphicPullback.pullbackCochainMap (movingSignOnWholeComplement q)
    (movingSignOnWholeComplement_holomorphic q)
  let a' := movingAmbientTopCocycle q a
  let b := Representatives.cochainClass (K q) 5 a'
  have h := ConcreteCategory.congr_hom (holomorphicChartCohomologyToBetti_natural (movingSignOnWholeComplement q)
    (movingSignOnWholeComplement_holomorphic q) 5) b
  change (homologyMap f 5 ≫ holomorphicChartCohomologyToBetti (O q) 5) b =
    (holomorphicChartCohomologyToBetti (O q) 5 ≫ Functor.singularCohomologyPullback C v 5) b at h
  rw [ConcreteCategory.comp_apply,ConcreteCategory.comp_apply,RepresentativesNaturality.cochainClass_naturality] at h
  have hf : RepresentativesNaturality.cochainCocycleMap f 5 a' =
      movingAmbientTopCocycle q (movingGlobalComplementSign q 5 a) := Subtype.ext rfl
  rw [hf] at h
  have hPair : toWhole q ≫ v = w ≫ toWhole q := by apply TopCat.ext; intro x; rfl
  have he : Functor.singularCohomologyPullback C v 5 ≫ Functor.singularCohomologyPullback C (toWhole q) 5 =
      Functor.singularCohomologyPullback C (toWhole q) 5 ≫ Functor.singularCohomologyPullback C w 5 := by
    rw [← Functor.singularCohomologyPullback_comp,← Functor.singularCohomologyPullback_comp,hPair]
  have ht := ConcreteCategory.congr_hom he (holomorphicChartCohomologyToBetti (O q) 5 b)
  rw [ConcreteCategory.comp_apply,ConcreteCategory.comp_apply] at ht
  exact (congrArg (Functor.singularCohomologyPullback C (toWhole q) 5) h).trans ht

/-- A top form and its pullback along the canonical inclusion of the
whole complement have the same ordinary class. -/
theorem movingComplementTopIntegral_eq_pullback (a : (K q).X 5)
    (η : Representatives.cochainCocycles (Holomorphic.DeRhamComplex.complex AmbientModel (U q)) 5)
    (hη : η.val = Holomorphic.HolomorphicPullback.pullback (movingFullComplementEquiv q)
      (movingFullComplement_holomorphic q) 5 a) :
    movingComplementTopIntegral q a = holomorphicChartCohomologyToBetti (U q) 5
      (Representatives.cochainClass _ 5 η) := by
  let g := (movingFullComplementEquiv q : U q → O q)
  let hg := movingFullComplement_holomorphic q
  let f := Holomorphic.HolomorphicPullback.pullbackCochainMap g hg
  let a' := movingAmbientTopCocycle q a
  have hC : RepresentativesNaturality.cochainCocycleMap f 5 a' = η := Subtype.ext hη.symm
  have h := ConcreteCategory.congr_hom (holomorphicChartCohomologyToBetti_natural g hg 5)
    (Representatives.cochainClass (K q) 5 a')
  rw [ConcreteCategory.comp_apply,ConcreteCategory.comp_apply,RepresentativesNaturality.cochainClass_naturality,hC] at h
  exact h.symm

/-- Degree-five ordinary cohomology injects into relative degree six
because the projective ambient space has no degree-five cohomology. -/
theorem movingComplement_connecting_injective :
    Function.Injective (relativeCohomologyConnecting C X (U q : Set X) 5).hom := by
  let δ := relativeCohomologyConnecting C X (U q : Set X) 5
  letI : Mono δ := (relativeCohomology_exact_subspace C X _ 5).mono_g
    ((compactAmbientScalarBetti_five_isZero ℂ).eq_zero_of_src _)
  exact (ModuleCat.mono_iff_injective δ).mp inferInstance

#print axioms movingComplementTopIntegral_sign
#print axioms movingComplementTopIntegral_eq_pullback
#print axioms movingComplement_connecting_injective

end
end MumfordUpstream.CubicAmbientTopology
