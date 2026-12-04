import MumfordUpstream.GaussianEllipticOneFormRank
import MumfordUpstream.CyclicPeriodTwoFormsZero
import MumfordUpstream.IntegralProjectiveAlgebraicFilteredImage
import OAI.AlgebraicGeometry.Comparison.Betti.Projective.Concrete
import OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs

/-! The holomorphic cohomology of the compact Gaussian elliptic factor. -/

namespace MumfordUpstream.GaussianAuxiliaryCurves

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.FiltrationExtension
open OAI.AlgebraicGeometry.Betti.AffineDimension.Realization
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Proper.IntegralGlobalSections
open MumfordUpstream.AlgebraicFirstFiltrationRepresentatives
open MumfordUpstream.IntegralProjectiveAlgebraicFilteredImage
open OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective.IntegralProjectiveVariety
open OAI.AlgebraicGeometry.ComplexMultiplication.WeightOne.CM
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.BettiConjugation.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.OneSpanning.CM.Construction

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

private abbrev V := compactAuxiliaryVariety .E₀
private abbrev S := V.toOver
private abbrev B := (Algebraic.Sheaves.sectionAlgebraFunctor S).obj (op ⊤)

local instance : IsIntegral S.left := V.property
local instance : Smooth S.hom := V.presentation.smooth

private theorem compactEllipticGlobalConstants :
    Function.Surjective (algebraMap ℂ B) :=
  compactEllipticGlobalConstants_bijective.surjective

theorem compactEllipticDifferentialDimension :
    functionFieldDifferentialDimension S.hom = 1 := by
  let : IsProper S.hom := compactStructureMap_isProper .E₀
  rw [← TranscendenceDimension.schemeTranscendenceDimension_eq_functionFieldDifferentialDimension]
  change TranscendenceDimension.schemeTranscendenceDimension V.structureMap = 1
  exact (IntegralProjective.IntegralProjectiveVariety.complexDimension_eq_transcendenceDimension V).symm.trans
    (compactAuxiliary_complexDimension .E₀)

private theorem closedRepresentatives_finrank :
    Module.finrank ℂ (firstTruncationClosedRepresentatives S) = 1 := by
  have htop : firstTruncationClosedRepresentatives S = ⊤ := by
    apply top_unique
    intro u _
    exact smoothCurveFirstTruncation_closed S compactEllipticDifferentialDimension u
  rw [htop]
  let e := Submodule.topEquiv.trans (firstTruncationGlobalSectionEquiv S)
  exact e.finrank_eq.trans compactEllipticOneForms_finrank

/-- The actual geometric degree-one holomorphic Betti summand of the
Gaussian elliptic factor is one-dimensional. -/
theorem compactEllipticHolomorphicBetti_finrank :
    Module.finrank ℂ (V.pureBettiSubspace 1 0) = 1 := by
  let : IsProper S.hom := compactStructureMap_isProper .E₀
  let : MetrizableSpace (OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPoints S) :=
    Projective.IntegrationDerivedClass.projectivePointIntegrationMetrizable V
  let : IsIso (Algebraic.Map.algebraicDeRhamBettiMap S 1) :=
    Projective.Concrete.projectivePresentation_algebraicDeRhamBettiMap_isIso S
      (compactCurve_projectivePresentation_nonempty .E₀).some 1
  let cmp := (Smooth.ReferenceCongruence.bettiDownEquiv S 1).toLinearMap.comp
    (Algebraic.Map.algebraicDeRhamBettiMap S 1).hom
  let f := cmp.comp (firstTruncationClosedClass S)
  have hInjective : Function.Injective f :=
    ((Smooth.ReferenceCongruence.bettiDownEquiv S 1).injective.comp
      (ConcreteCategory.bijective_of_isIso (Algebraic.Map.algebraicDeRhamBettiMap S 1)).injective).comp
      (firstTruncationClosedClass_injective S compactEllipticGlobalConstants)
  have hRange : f.range = V.pureBettiSubspace 1 0 := by
    dsimp only [f]
    rw [LinearMap.range_comp, firstTruncationClosedClass_range]
    exact integralProjectiveBetti_H1_algebraicFilteredImage_eq_pure V
  rw [← hRange, ← (LinearEquiv.ofInjective f hInjective).finrank_eq]
  exact closedRepresentatives_finrank

/-- The original rational Betti group of the compact Gaussian elliptic
factor has dimension two. -/
theorem compactEllipticRationalBetti_finrank :
    Module.finrank ℚ (V.rationalCohomology 1) = 2 := by
  let P := V.pureBettiSubspace 1 0
  let Q := V.pureBettiSubspace 0 1
  let J := conjugateBettiH1 V
  let e := bettiComplexificationEquiv V 1
  have hJ (u : Complexification (V.rationalCohomology 1)) :
      J (e u) = e (coefficientConjugation _ u) :=
    (complexification_conjugation V u).symm
  have hInv : Function.Involutive J := by
    intro x
    obtain ⟨u, rfl⟩ := e.surjective x
    rw [hJ, hJ, coefficientConjugation_involutive]
  let conj : Q ≃+ P :=
    { toFun := fun x => ⟨J x.val, conjugateBettiH1_antiholomorphic V _ x.property⟩
      invFun := fun x => ⟨J x.val, conjugateBettiH1_holomorphic V _ x.property⟩
      left_inv := fun x => Subtype.ext (hInv x.val)
      right_inv := fun x => Subtype.ext (hInv x.val)
      map_add' := fun x y => Subtype.ext (map_add J x.val y.val) }
  have hQP : Module.finrank ℂ Q = Module.finrank ℂ P := by
    have h := lift_rank_eq_of_equiv_equiv (starRingEnd ℂ) conj Complex.conjAe.bijective
      (fun a x => Subtype.ext (map_smulₛₗ J a x.val))
    unfold Module.finrank
    simpa only [Cardinal.toNat_lift] using congrArg Cardinal.toNat h
  let : FiniteDimensional ℚ (V.rationalCohomology 1) := rationalCohomology_finiteDimensional V 1
  let : FiniteDimensional ℂ (V.complexCohomology 1) :=
    FiniteDimensional.of_surjective e.toLinearMap e.surjective
  have hd := Submodule.finrank_sup_add_finrank_inf_eq P Q
  rw [show P ⊔ Q = ⊤ from pureBetti_one_sup_top V,
      show P ⊓ Q = ⊥ from (pureBetti_one_disjoint V).eq_bot,
      finrank_bot, add_zero, finrank_top, hQP] at hd
  change _ = Module.finrank ℂ (V.pureBettiSubspace 1 0) + _ at hd
  rw [compactEllipticHolomorphicBetti_finrank] at hd
  calc
    _ = Module.finrank ℂ (Complexification (V.rationalCohomology 1)) :=
      (Module.finrank_baseChange (R := ℂ) (S := ℚ) (M' := V.rationalCohomology 1)).symm
    _ = Module.finrank ℂ (V.complexCohomology 1) := e.finrank_eq
    _ = 2 := hd

#print axioms compactEllipticHolomorphicBetti_finrank
#print axioms compactEllipticRationalBetti_finrank

end

end MumfordUpstream.GaussianAuxiliaryCurves
