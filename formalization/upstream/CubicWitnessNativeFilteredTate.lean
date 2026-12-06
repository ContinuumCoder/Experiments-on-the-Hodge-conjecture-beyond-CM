import MumfordUpstream.CubicCompactInteriorAlgebraicLift
import MumfordUpstream.CubicCompactInteriorFiltration
import MumfordUpstream.CubicWitnessCertifiedCrossing
import MumfordUpstream.CubicWitnessIntrinsicPoleKernel
import MumfordUpstream.CubicWitnessRegularBettiTransport
import MumfordUpstream.CubicWitnessStrictEquivariantModel
import MumfordUpstream.CubicResolvedIntersectionSelection

/-! The fixed fibre reduces to a comparison between its actual projective
algebraic filtration and its constrained pole classes. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace
open CubicAlgebraicAnalyticEquations (witnessCoefficients)
open CubicAlgebraicAmbient CubicAlgebraicDivisorGlobal CubicAmbientTopology CubicIntrinsicOddComplement CubicProjectiveTopology
open Mumford.Betti Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open MumfordUpstream.HodgeFiltrationVariation MumfordUpstream.PureHodgeTransport
open MumfordUpstream.ProjectiveBettiPure
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.FiltrationExtension
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

private abbrev C := ModuleCat.of ℂ ℂ
private abbrev q := cubicWitnessPlaneParameter
private abbrev A := schemePointSpace witnessOriginalRegularOver
private abbrev R := (Opens.toTopCat compactWitnessTop).obj compactWitnessRegularOpen
private abbrev E : R ≅ A := TopCat.isoOfHomeo witnessOriginalRegularPointHomeomorph

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev V := witnessStrictProjectiveVariety h₀ h₁ hA hdet D hD
  (witnessStrictSmooth_of_normalEquations h₀ h₁ hA hdet D hD hForm)
private abbrev k := witnessOriginalRegularInStrict h₀ h₁ hA hdet D hD

/-- The remaining fixed-fibre comparison identifies the normalized
intrinsic class with a pole representative when its ordinary restriction is
carried by an algebraic truncated class on the specified strict transform. -/
def WitnessProjectiveFilteredPoleComparison : Prop :=
  ∀ (x : compactWitnessOddIH4)
    (a : algebraicTruncatedCohomology (V h₀ h₁ hA hdet D hD hForm).toOver 4 3),
    schemeBettiMap C 4 (k h₀ h₁ hA hdet D hD)
        (projectiveTruncationBettiClass (V h₀ h₁ hA hdet D hD hForm) 4 3 a) =
      Functor.singularCohomologyPullback C E.inv 4 (compactWitnessComplexIH4ToRegularBetti x.val) →
    (compactIntrinsicOddIH4ToComplement x).val ∈ ambientPoleToComplementBetti.hom.range

theorem witnessNativeOddTate_of_projectiveFilteredPoleComparison
    (hp : WitnessProjectiveFilteredPoleComparison h₀ h₁ hA hdet D hD hForm) :
    CubicNativeOddTate q := by
  obtain ⟨W,_,hw,hJ⟩ := witness_has_certified_exact_twoSection_neighborhood
  let j := (hJ ⟨q,cubicWitnessPlaneParameter_mem_certified⟩ hw).1
  let k₀ := k h₀ h₁ hA hdet D hD
  let V₀ := V h₀ h₁ hA hdet D hD hForm
  obtain ⟨e,d,hV,hU,hd,he⟩ := exists_witnessEquivariantStrictModel h₀ h₁ hA hdet D hD j hForm
  let u := e.hom ≫ k₀
  let : IsOpenImmersion u.left := hU
  let : IsIntegral (cubicFamilyAlgebraicOver (coefficients q.rows q.2)).left := by
    change IsIntegral (cubicDivisorScheme (coefficients q.rows q.2))
    have ha : coefficients q.rows q.2 = witnessCoefficients := coefficients_at_witness
    exact ha.symm ▸ witnessCompactCubic_isIntegral
  let : Nonempty (movingCubicRegularOver q j).left := movingCubicRegularOver_nonempty q j
  obtain ⟨G,hG⟩ := exists_cubicCompactPureOfProjectors q j V₀ hV u
  apply cubicNativeOddTate_of_oddF3_zero q j V₀ hV u d hd hG
  let L := cubicWitnessFamilyIHEquiv 4
  have hSign : L.toLinearMap.comp compactWitnessSignIH4.toLinearMap =
      (cubicFamilyIH4Sign q).toLinearMap.comp L.toLinearMap :=
    LinearMap.ext cubicWitnessFamilyIHEquiv_sign
  apply oddFiltration_eq_bot_of_pullback L G _ _ hSign 3
  apply compactIntrinsicOddFiltration_eq_bot_of_complement_pole_range
  intro x hx
  have hx' : complexifyEquiv L x.val ∈ pureFiltration G 3 := by
    rw [pullbackPure_filtration] at hx
    exact hx
  obtain ⟨a,ha⟩ := cubicInterior_exists_projectiveAlgebraicTruncation q j V₀ u hG 3 _ hx'
  refine hp x a ?_
  let F := schemeComplexPointsFunctor.map e.hom
  let p := Functor.singularCohomologyPullback C F 4
  let b := projectiveTruncationBettiClass V₀ 4 3 a
  have hfa : schemeBettiMap C 4 u b = p (schemeBettiMap C 4 k₀ b) := by
    change Functor.singularCohomologyPullback C (schemeComplexPointsFunctor.map (e.hom ≫ k₀)) 4 b = _
    rw [Functor.map_comp,Functor.singularCohomologyPullback_comp]
    rfl
  have hf : Functor.singularCohomologyPullback C (F ≫ E.inv) 4
        (compactWitnessComplexIH4ToRegularBetti x.val) =
      p (Functor.singularCohomologyPullback C E.inv 4 (compactWitnessComplexIH4ToRegularBetti x.val)) := by
    rw [Functor.singularCohomologyPullback_comp]
    rfl
  have he' := witnessMovingRegularRestriction j he x.val
  let : IsIso p := inferInstanceAs (IsIso ((Functor.singularCohomologyFunctor C 4).map F.op))
  apply (ConcreteCategory.bijective_of_isIso p).injective
  exact hfa.symm.trans (ha.trans (he'.trans hf))

#print axioms witnessNativeOddTate_of_projectiveFilteredPoleComparison

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
