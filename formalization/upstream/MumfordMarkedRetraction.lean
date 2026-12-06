import MumfordUpstream.MumfordAuxiliaryRetraction
import MumfordUpstream.FourSlotNormalizedTensor

/-! # The supported auxiliary correspondence on the marked eight words -/

namespace Mumford.Betti

open Module OAI.AlgebraicGeometry OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open WeightOne.CM Mumford.AbelianProducts Mumford.ExteriorTensor Mumford.GeometricCorrespondences
open Mumford.ExteriorSquare (FactorWord)
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

/-- The supported retraction acts by the stated comparison on all eight
chosen Betti classes. These may be the projected words in the normalized
exterior-cube summand of the auxiliary abelian product. -/
theorem exists_mumford_auxiliary_retraction_on_marked_words
    {I : Type} [Fintype I] [DecidableEq I] {C : I → Variety} {X : Variety}
    [∀ i, PathConnectedSpace (C i).analyticSpace] [PathConnectedSpace X.analyticSpace]
    (Z : ∀ i, CurveCorrespondence (C i) X) (hX : X.complexDimension = 5)
    (W : Submodule ℚ (X.rationalCohomology 5)) (hW : ∀ a, sumForward Z a ∈ W)
    (hgen : Function.Surjective ((sumForward Z).codRestrict W hW))
    (H : WeightOneHodgeStructure W) (J : WeightOneHodgeStructure (CurveCohomology C))
    (Jᵢ : ∀ i, WeightOneHodgeStructure ((C i).rationalCohomology 1))
    (hcanonical : ∀ i, IsCanonicalH1 (C i) (Jᵢ i))
    (hTypes : ∀ x : Complexification (CurveCohomology C),
      x ∈ J.holomorphic ↔ ∀ i, (LinearMap.proj i).baseChange ℂ x ∈ (Jᵢ i).holomorphic)
    (PW : CM.Polarization.WeightOnePolarization H) (PU : CM.Polarization.WeightOnePolarization J)
    (hPW : PW.form = (pairingLinear X 5 5 (by simp [hX])).compl₁₂ W.subtype W.subtype)
    (hPU : PU.form = curvePairing Z)
    (hΓ : IsHodgeMap J H ((sumForward Z).codRestrict W hW))
    (A B E : AbelianVariety) (hA : A.variety.complexDimension = 4)
    (hB : B.variety.complexDimension = 6) (hE : E.variety.complexDimension = 1)
    (V : WeightOneHodgeStructure (A.variety.rationalCohomology 1)) (hV : IsCanonicalH1 A.variety V)
    (u : W →ₗ[ℚ] A.variety.rationalCohomology 1) (hu : IsHodgeMap H V u)
    (D : Fin 5 → Variety) (pr : ∀ i, X.toOver ⟶ (D i).toOver)
    (g : ∀ i, (D i).toOver ⟶ (auxiliaryFactor B E i).toOver)
    (U : Submodule ℚ ((auxiliaryProduct B E).variety.rationalCohomology 5)) (v : U →ₗ[ℚ] W)
    (hv : (pullback (auxiliaryComparison D pr B E g) 5).comp U.subtype = W.subtype.comp v)
    (b : Basis FactorWord ℂ (extendedH1 ℂ A))
    (source : FactorWord → Complexification ((auxiliaryProduct B E).variety.rationalCohomology 5))
    (lifted : FactorWord → Complexification U) (s : ℂ)
    (hlift : ∀ w, U.subtype.baseChange ℂ (lifted w) = source w)
    (hword : ∀ w, (u.comp v).baseChange ℂ (lifted w) = s • b w) :
    ∃ F : Correspondence (auxiliaryProduct B E).variety A.variety 3 1,
      F.codimension = 18 ∧ ∀ w : FactorWord, ((F.realizedDegreeFive hA).baseChange ℂ)
        (source w) = s • b w := by
  obtain ⟨F, hF, haction⟩ := exists_mumford_auxiliary_retraction Z hX W hW hgen H J Jᵢ
    hcanonical hTypes PW PU hPW hPU hΓ A B E hA hB hE V hV u hu D pr g U v hv
  have hdegree : ((F.codimension + F.codimension) + 5) + 7 = 2 * F.product.complexDimension := by
    have h := F.degreeEquation
    omega
  have htarget : 1 + 7 = 2 * A.variety.complexDimension := by omega
  have hh : F.gradedAction ℂ 5 1 7 hdegree htarget ((1 : ℂ) ⊗ₜ[ℚ] F.cycle) =
      (F.realizedDegreeFive hA).baseChange ℂ :=
    gradedCycleAction_of_rational ℂ _ _ _ _ _ _ _ _ _
  refine ⟨F, hF, fun w => ?_⟩
  rw [← hlift w, ← hh]
  exact (LinearMap.congr_fun (haction ℂ) (lifted w)).trans (hword w)

#print axioms exists_mumford_auxiliary_retraction_on_marked_words

end

end Mumford.Betti
