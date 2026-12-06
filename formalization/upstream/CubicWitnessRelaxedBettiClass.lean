import MumfordUpstream.CubicWitnessOriginalGlobalHolomorphic
import MumfordUpstream.CubicPoleIntegrationDeck
import MumfordUpstream.CubicAmbientScalarCohomology
import MumfordUpstream.HolomorphicBettiIntegrationNaturality

/-! The literal complement five-form yields its ordinary relative
Betti class by integration and the connecting map of the cubic pair. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory TopologicalSpace HomologicalComplex
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.Analysis.DifferentialForms.Manifold
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

private abbrev U := ambientComplement
private abbrev K := Holomorphic.DeRhamComplex.complex AmbientModel (↥U)
private abbrev C := ModuleCat.of ℂ ℂ

private def witnessHolomorphicTopCocycle (a : HolomorphicFormsOnAmbientComplementOpen ⊤ 5) :
    Representatives.cochainCocycles K 5 := by
  let w := Holomorphic.HolomorphicPullback.pullback toWholeComplement toWholeComplement_holomorphic 5 a
  refine ⟨w,(Representatives.mem_cochainCocycles_iff K 5 _).mpr ?_⟩
  rw [Holomorphic.DeRhamComplex.complex_d]
  apply MumfordUpstream.HolomorphicDimensionVanishing.holomorphicForms_eq_zero_of_finrank_lt
  change Module.finrank ℂ AmbientModel < 6
  simp [AmbientModel]

/-- Integration of any global holomorphic top-degree form on this complement. -/
def witnessHolomorphicTopRelativeClass (a : HolomorphicFormsOnAmbientComplementOpen ⊤ 5) :
    WitnessRelativeBetti6 :=
  relativeCohomologyConnecting C ambientTop (U : Set ambientTop) 5
    (complementGlobalHolomorphicCohomologyToBetti
      (Representatives.cochainClass K 5 (witnessHolomorphicTopCocycle a)))

theorem witnessGlobalDoublePoleClass_eq_holomorphicTopRelativeClass (a : WitnessGlobalDoublePoleForms) :
    witnessGlobalDoublePoleClass a = witnessHolomorphicTopRelativeClass a.val := by
  rw [witnessGlobalDoublePoleClass_eq_integration]
  rfl

#print axioms witnessHolomorphicTopRelativeClass
#print axioms witnessGlobalDoublePoleClass_eq_holomorphicTopRelativeClass

/-- The complement Betti class prior to applying the support boundary. -/
def witnessHolomorphicTopComplementClass (a : HolomorphicFormsOnAmbientComplementOpen ⊤ 5) :
    Basic.singularCohomology C (TopCat.of U) 5 :=
  complementGlobalHolomorphicCohomologyToBetti
    (Representatives.cochainClass K 5 (witnessHolomorphicTopCocycle a))

theorem ambientPoleToComplementBetti_of_globalForm (a : WitnessGlobalDoublePoleForms) :
    ambientPoleToComplementBetti (witnessPoleHypercohomologyForm.symm a) =
      witnessHolomorphicTopComplementClass a.val := by
  let δ := relativeCohomologyConnecting C ambientTop (U : Set ambientTop) 5
  let : Mono δ := (relativeCohomology_exact_subspace C ambientTop _ 5).mono_g
    ((compactAmbientScalarBetti_five_isZero ℂ).eq_zero_of_src _)
  apply (ModuleCat.mono_iff_injective δ).mp inferInstance
  change ambientPoleToRelativeBetti (witnessPoleHypercohomologyForm.symm a) =
    witnessHolomorphicTopRelativeClass a.val
  rw [← witnessGlobalDoublePoleClass_of_hypercohomology,witnessPoleHypercohomologyForm.apply_symm_apply,
    witnessGlobalDoublePoleClass_eq_holomorphicTopRelativeClass]

#print axioms ambientPoleToComplementBetti_of_globalForm

/-- Read a holomorphic form on the ambient complement from any native
analytic model, while retaining its actual singular pullback. -/
theorem witnessHolomorphicTopComplementClass_pullback {E N : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ,E) ∞ N]
    (f : ↥((⊤ : Opens CompactAmbient) ⊓ ambientComplement) → N)
    (hf : ContMDiff 𝓘(ℂ,AmbientModel) 𝓘(ℂ,E) ∞ f)
    (c : Representatives.cochainCocycles (Holomorphic.DeRhamComplex.complex E N) 5) :
    witnessHolomorphicTopComplementClass (Holomorphic.HolomorphicPullback.pullback f hf 5 c.val) =
    Functor.singularCohomologyPullback C (TopCat.ofHom ⟨f ∘ toWholeComplement,
      hf.continuous.comp toWholeComplement_holomorphic.continuous⟩) 5
      (HolomorphicBettiIntegration.holomorphicCohomologyToBetti E N 5
        (Representatives.cochainClass (Holomorphic.DeRhamComplex.complex E N) 5 c)) := by
  let g := f ∘ toWholeComplement
  let hg := hf.comp toWholeComplement_holomorphic
  let a := Holomorphic.HolomorphicPullback.pullback f hf 5 c.val
  have h : witnessHolomorphicTopCocycle a =
      RepresentativesNaturality.cochainCocycleMap (Holomorphic.HolomorphicPullback.pullbackCochainMap g hg) 5 c := by
    apply Subtype.ext
    change Holomorphic.HolomorphicPullback.pullback toWholeComplement toWholeComplement_holomorphic 5 a =
      Holomorphic.HolomorphicPullback.pullback g hg 5 c.val
    exact (Holomorphic.HolomorphicPullback.pullback_comp toWholeComplement toWholeComplement_holomorphic f hf 5 c.val).symm
  change HolomorphicBettiIntegration.holomorphicCohomologyToBetti AmbientModel (↥U) 5
      (Representatives.cochainClass K 5 (witnessHolomorphicTopCocycle a)) = _
  rw [h]
  exact HolomorphicBettiIntegration.holomorphicCocycleToBetti_pullback g hg 5 c

#print axioms witnessHolomorphicTopComplementClass_pullback

end
end MumfordUpstream.CubicAmbientTopology
