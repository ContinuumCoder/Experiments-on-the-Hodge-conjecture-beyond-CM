import OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs
import OAI.AlgebraicGeometry.AbelianVariety.BettiNumbers

/-! A fixed nonzero rational divisor class for the normalization on the
square of a projective fourfold. -/

namespace Mumford.MumfordSquare

open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.AbelianVariety.BettiNumbers.Constructions.ExteriorCohomology
open OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open WeightOne.CM
open HodgeComparison.ProjectiveCurvatureIntegration.CM.Construction
open scoped TensorProduct

noncomputable section

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

/-- The rational Fubini–Study class is a native class of type `(1,1)` on
the projective variety. -/
theorem fubiniStudy_hodgeClass (V : IntegralProjectiveVariety) :
    V.IsRationalHodgeClass 1 (fubiniStudyClassQ V) := by
  apply (V.isRationalHodgeClass_iff 1 _).mpr
  exact ⟨fubiniStudyClosedForm V,
    (OAI.Analysis.DifferentialForms.Manifold.CovectorAction.hasManifoldBidegree_iff_tangentBidegree _).mp
      (HodgeComparison.IntrinsicProjectiveCharts.CM.Construction.varietyFubiniStudyForm_hasBidegree V),
    fubiniStudyClassQ_comparison V⟩

/-- A nonzero element in the complexified first cohomology guarantees a
nonzero holomorphic class, by the conjugate Hodge decomposition. -/
theorem exists_nonzero_holomorphic_of_complexification (V : IntegralProjectiveVariety)
    (w : Complexification (V.rationalCohomology 1)) (hw : w ≠ 0) :
    ∃ u : V.complexCohomology 1, u ∈ V.pureBettiSubspace 1 0 ∧ u ≠ 0 := by
  let H := canonicalH1 V
  have h : H.holomorphic ≠ ⊥ := by
    intro hh
    have ha : H.antiholomorphic = ⊥ := by
      apply (Submodule.eq_bot_iff _).mpr
      intro x hx
      have hc : coefficientConjugation (V.rationalCohomology 1)
          (coefficientConjugation (V.rationalCohomology 1) x) ∈ H.antiholomorphic := by
        rwa [coefficientConjugation_involutive]
      have hz := (Submodule.eq_bot_iff _).mp hh _ ((H.conjugate_mem _).mp hc)
      have hz' := congrArg (coefficientConjugation (V.rationalCohomology 1)) hz
      simpa only [coefficientConjugation_involutive, map_zero] using hz'
    have hs := H.complementary.sup_eq_top
    rw [hh, ha, sup_idem] at hs
    have hm : w ∈ (⊥ : Submodule ℂ (Complexification (V.rationalCohomology 1))) := by
      rw [hs]
      exact Submodule.mem_top
    exact hw (by simpa only [Submodule.mem_bot] using hm)
  obtain ⟨u, hu, hu₀⟩ := (Submodule.ne_bot_iff _).mp h
  let f := bettiComplexificationEquiv V 1
  refine ⟨f u, hu, fun hz => hu₀ (f.injective (hz.trans (map_zero f).symm))⟩

/-- The rational projective Kähler class of a fourfold with nonzero first
cohomology is nonzero. The proof uses the positive native top cup pairing
with a holomorphic one-form and its conjugate. -/
theorem fubiniStudyClassQ_ne_zero_of_fourfold (V : IntegralProjectiveVariety)
    (hdim : V.complexDimension = 4)
    (w : Complexification (V.rationalCohomology 1)) (hw : w ≠ 0) :
    fubiniStudyClassQ V ≠ 0 := by
  obtain ⟨u, hu, hu₀⟩ := exists_nonzero_holomorphic_of_complexification V w hw
  have hd : 3 + 1 = Module.finrank ℂ V.analyticModel := by
    rw [V.analyticModel_complex_finrank, hdim]
  intro hp
  have hp' : HodgeComparison.Powers.CM.Construction.fubiniStudyPowerQ V 3 = 0 := by
    change OAI.AlgebraicTopology.Products.CupCohomology.singularCohomologyCup
      (Betti.Scheme.schemePointSpace V.toOver) 4 2
      (HodgeComparison.Powers.CM.Construction.fubiniStudyPowerQ V 2) (fubiniStudyClassQ V) = 0
    rw [hp, map_zero]
  have ht := HodgeComparison.KahlerTopTrace.CM.Construction.fubiniStudyTopTrace_holomorphic_positive
    V 3 hd u hu hu₀
  let c := HodgeComparison.BettiConjugation.CM.Construction.conjugateBettiH1 V u
  have hz : HodgeComparison.TopCup.CM.Construction.complexH1TopCup V 3 u c = 0 := by
    unfold HodgeComparison.TopCup.CM.Construction.complexH1TopCup
    rw [LinearMap.compr₂_apply]
    let cup := OAI.AlgebraicTopology.Products.CupCohomology.singularCohomologyCup (R := ℂ)
    let X := Betti.Scheme.schemePointSpace V.toOver
    change cup X 2 6 (cup X 1 1 u c)
      (V.rationalCohomologyInclusion 6 (HodgeComparison.Powers.CM.Construction.fubiniStudyPowerQ V 3)) = 0
    rw [hp', map_zero]
    exact map_zero (cup X 2 6 (cup X 1 1 u c))
  rw [hz, map_zero, mul_zero, Complex.zero_re] at ht
  exact (lt_irrefl _ ht)

/-- The three binary factors in the actual first cohomology force
dimension four and supply the nonzero projective class used to normalize
the square. -/
theorem fourfold_and_polarization_of_split_words (A : AbelianVariety)
    (d : Module.Basis (Fin 3 → Fin 2) ℂ (Complexification (A.variety.rationalCohomology 1))) :
    A.variety.complexDimension = 4 ∧ A.variety.IsRationalHodgeClass 1 (fubiniStudyClassQ A.variety) ∧
      fubiniStudyClassQ A.variety ≠ 0 := by
  have h8 := Module.finrank_eq_card_basis d
  change Module.finrank ℂ (ℂ ⊗[ℚ] (A.variety.rationalCohomology 1)) = _ at h8
  rw [Module.finrank_baseChange, abelian_h1_finrank A, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h8
  norm_num at h8
  have hDim : A.variety.complexDimension = 4 := by omega
  exact ⟨hDim, fubiniStudy_hodgeClass A.variety,
    fubiniStudyClassQ_ne_zero_of_fourfold A.variety hDim (d 0) (d.ne_zero 0)⟩

#print axioms fubiniStudy_hodgeClass
#print axioms fubiniStudyClassQ_ne_zero_of_fourfold
#print axioms fourfold_and_polarization_of_split_words

end

end Mumford.MumfordSquare
