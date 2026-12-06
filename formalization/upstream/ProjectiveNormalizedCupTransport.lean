import MumfordUpstream.ProjectiveNormalizedTopFunctional
import MumfordUpstream.ProjectiveFubiniStudyRestriction
import MumfordUpstream.BettiProductPairing
import OAI.AlgebraicGeometry.HodgeConjecture.TopTrace

/-! Normalization by the top ample degree makes middle cup functorial under class-preserving topology. -/

namespace Mumford.Betti

open CategoryTheory
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.ProjectiveCurvatureIntegration.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.Powers.CM.Construction
open OAI.AlgebraicGeometry.HodgeConjecture.TopTrace.CM.SurfaceConstruction
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Kunneth.CupPullbackSingular.Construction.CupPullback
open OAI.AlgebraicTopology.Products.CupCohomology
open OAI.AlgebraicTopology.Products.CupCohomologyAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3300000

private abbrev Q := ModuleCat.of ℚ ℚ

private abbrev top (W : Variety) := schemePointSpace W.toOver

abbrev normalizedFourfoldMiddlePairing (W : Variety) (hW : W.complexDimension = 4) :
    LinearMap.BilinForm ℚ (W.rationalCohomology 4) :=
  (fubiniStudyTopDegreeQ W 3 hW.symm)⁻¹ • pairingLinear W 4 4 (by rw [hW])

private def normalizedTopEvaluation (W : Variety) (hW : W.complexDimension = 4) : W.rationalCohomology 8 →ₗ[ℚ] ℚ :=
  (fubiniStudyTopDegreeQ W 3 hW.symm)⁻¹ • integralOnTop W 8 (by rw [hW])

private theorem normalizedTopEvaluation_topPower (W : Variety) (hW : W.complexDimension = 4) :
    normalizedTopEvaluation W hW (fubiniStudyPowerQ W 4) = 1 := by
  let d := fubiniStudyTopDegreeQ W 3 hW.symm
  have hd := (fubiniStudyTopFunctional_eq_positive_normalized W 3 hW.symm).1
  change d⁻¹ * integralOnTop W 8 (by rw [hW]) (fubiniStudyPowerQ W 4) = 1
  have he : d = integralOnTop W 8 (by rw [hW]) (fubiniStudyPowerQ W 4) := by
    change integralOnTop W 8 (by rw [hW]) (singularCohomologyCup (top W) 8 0
      (fubiniStudyPowerQ W 4) (singularCohomologyCupUnit (R := ℚ) (top W))) = _
    rw [cohomologyCup_cupUnit]
  rw [← he]
  exact inv_mul_cancel₀ hd

private theorem singularCupUnit_pullback {S T : TopCat.{0}} (g : S ⟶ T) :
    Functor.singularCohomologyPullback Q g 0 (singularCohomologyCupUnit (R := ℚ) T) =
      singularCohomologyCupUnit (R := ℚ) S := by
  unfold singularCohomologyCupUnit cohomologyCupUnit
  rw [RepresentativesNaturality.singularCohomologyPullback_class]
  congr 1
  apply Subtype.ext
  exact OAI.AlgebraicTopology.Products.Cup.cupUnit_pullback (TopCat.toSSet.map g)

private theorem pullback_fubiniStudyTopPower {X Y : Variety} (g : top Y ⟶ top X)
    (h : Functor.singularCohomologyPullback Q g 2 (fubiniStudyClassQ X) = fubiniStudyClassQ Y) :
    Functor.singularCohomologyPullback Q g 8 (fubiniStudyPowerQ X 4) = fubiniStudyPowerQ Y 4 := by
  have h₁ : Functor.singularCohomologyPullback Q g 2 (fubiniStudyPowerQ X 1) = fubiniStudyPowerQ Y 1 := by
    change Functor.singularCohomologyPullback Q g 2
      (singularCohomologyCup (top X) 0 2 (singularCohomologyCupUnit (R := ℚ) (top X)) (fubiniStudyClassQ X)) =
      singularCohomologyCup (top Y) 0 2 (singularCohomologyCupUnit (R := ℚ) (top Y)) (fubiniStudyClassQ Y)
    exact (singularCohomologyCup_pullback g 0 2 (singularCohomologyCupUnit (R := ℚ) (top X))
      (fubiniStudyClassQ X)).trans
      (congrArg₂ (fun a b => singularCohomologyCup (top Y) 0 2 a b) (singularCupUnit_pullback g) h)
  have h₂ : Functor.singularCohomologyPullback Q g 4 (fubiniStudyPowerQ X 2) = fubiniStudyPowerQ Y 2 := by
    change Functor.singularCohomologyPullback Q g 4
      (singularCohomologyCup (top X) 2 2 (fubiniStudyPowerQ X 1) (fubiniStudyClassQ X)) =
      singularCohomologyCup (top Y) 2 2 (fubiniStudyPowerQ Y 1) (fubiniStudyClassQ Y)
    exact (singularCohomologyCup_pullback g 2 2 (fubiniStudyPowerQ X 1) (fubiniStudyClassQ X)).trans
      (congrArg₂ (fun a b => singularCohomologyCup (top Y) 2 2 a b) h₁ h)
  have h₃ : Functor.singularCohomologyPullback Q g 6 (fubiniStudyPowerQ X 3) = fubiniStudyPowerQ Y 3 := by
    change Functor.singularCohomologyPullback Q g 6
      (singularCohomologyCup (top X) 4 2 (fubiniStudyPowerQ X 2) (fubiniStudyClassQ X)) =
      singularCohomologyCup (top Y) 4 2 (fubiniStudyPowerQ Y 2) (fubiniStudyClassQ Y)
    exact (singularCohomologyCup_pullback g 4 2 (fubiniStudyPowerQ X 2) (fubiniStudyClassQ X)).trans
      (congrArg₂ (fun a b => singularCohomologyCup (top Y) 4 2 a b) h₂ h)
  change Functor.singularCohomologyPullback Q g 8
    (singularCohomologyCup (top X) 6 2 (fubiniStudyPowerQ X 3) (fubiniStudyClassQ X)) =
    singularCohomologyCup (top Y) 6 2 (fubiniStudyPowerQ Y 3) (fubiniStudyClassQ Y)
  exact (singularCohomologyCup_pullback g 6 2 (fubiniStudyPowerQ X 3) (fubiniStudyClassQ X)).trans
    (congrArg₂ (fun a b => singularCohomologyCup (top Y) 6 2 a b) h₃ h)

/-- The normalized middle pairing is preserved by any continuous pullback
that preserves the ample class. The same degree normalization absorbs the
orientation scalar in both the cup pairing and the top ample power. -/
theorem normalizedFourfoldMiddlePairing_pullback {X Y : Variety}
    (hX : X.complexDimension = 4) (hY : Y.complexDimension = 4) (g : top Y ⟶ top X)
    (h : Functor.singularCohomologyPullback Q g 2 (fubiniStudyClassQ X) = fubiniStudyClassQ Y)
    (a b : X.rationalCohomology 4) :
    normalizedFourfoldMiddlePairing Y hY (Functor.singularCohomologyPullback Q g 4 a)
      (Functor.singularCohomologyPullback Q g 4 b) = normalizedFourfoldMiddlePairing X hX a b := by
  let _ := integralProjective_analyticPathConnected X
  have hDim : Module.finrank ℚ (X.rationalCohomology 8) = 1 := by
    have h₈ := rationalTop_finrank X
    rw [hX] at h₈
    exact h₈
  have hNonzero : fubiniStudyPowerQ X 4 ≠ 0 := fubiniStudyPowerQ_top_ne_zero X 3 hX.symm
  have hTop (x : X.rationalCohomology 8) :
      normalizedTopEvaluation Y hY (Functor.singularCohomologyPullback Q g 8 x) = normalizedTopEvaluation X hX x := by
    obtain ⟨r,rfl⟩ := (finrank_eq_one_iff_of_nonzero' (fubiniStudyPowerQ X 4) hNonzero).mp hDim x
    change normalizedTopEvaluation Y hY ((Functor.singularCohomologyPullback Q g 8).hom (r • _)) = _
    rw [map_smul,map_smul,map_smul,show (Functor.singularCohomologyPullback Q g 8).hom
      (fubiniStudyPowerQ X 4) = fubiniStudyPowerQ Y 4 from pullback_fubiniStudyTopPower g h,
      normalizedTopEvaluation_topPower,normalizedTopEvaluation_topPower]
  change (fubiniStudyTopDegreeQ Y 3 hY.symm)⁻¹ • pairing Y 4 4 (by rw [hY])
    (Functor.singularCohomologyPullback Q g 4 a) (Functor.singularCohomologyPullback Q g 4 b) =
    (fubiniStudyTopDegreeQ X 3 hX.symm)⁻¹ • pairing X 4 4 (by rw [hX]) a b
  rw [pairing_eq_evaluate_cup, pairing_eq_evaluate_cup]
  exact (congrArg (normalizedTopEvaluation Y hY) (singularCohomologyCup_pullback g 4 4 a b).symm).trans
    (hTop _)

#print axioms normalizedFourfoldMiddlePairing_pullback

end
end Mumford.Betti
