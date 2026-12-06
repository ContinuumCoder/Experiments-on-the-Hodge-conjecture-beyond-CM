import MumfordUpstream.CurveProductMiddlePairing
import MumfordUpstream.CurveOrderedCupPairing
import MumfordUpstream.CurveCupHodge
import MumfordUpstream.MiddlePairingProjection
import MumfordUpstream.MultilinearPairingProjection

/-! The degree-one Künneth summand of the actual product of five curves
admits a rational self-adjoint projector for its middle cup pairing. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open CategoryTheory OAI.AlgebraicGeometry
open Mumford.Betti
open OAI.AlgebraicTopology.Kunneth.ProjectiveFinitenessLe.Construction.ProjectiveFiniteness

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

/-- Orthogonal Künneth decomposition in middle degree for the product
of five smooth projective curves, with the degree-one summand singled out. -/
def OrthogonalDegreeOneCurveProjection : Prop :=
  ∀ (C : Fin 5 → Variety) (hC : ∀ i, (C i).complexDimension = 1),
    ∃ P : Module.End ℚ ((productOfCurves C).rationalCohomology 5),
      P.comp P = P ∧
      P.range = Submodule.span ℚ (Set.range (fiveFactorCup C (curveFactorProjection C))) ∧
      ∀ a b, pairing (productOfCurves C) 5 5 (by rw [productOfCurves_complexDimension C hC]) (P a) b =
        pairing (productOfCurves C) 5 5 (by rw [productOfCurves_complexDimension C hC]) a (P b)

/-- The actual cup pairing on the product of the five H¹ factors is
nondegenerate, yielding its self-adjoint middle-degree projection. -/
theorem orthogonalDegreeOneCurveProjection : OrthogonalDegreeOneCurveProjection := by
  intro C hC
  let X := productOfCurves C
  have hDim : X.complexDimension = 5 := productOfCurves_complexDimension C hC
  have hMid : 5 + 5 = 2 * X.complexDimension := by rw [hDim]
  let B := pairingLinear X 5 5 hMid
  let L : ScalarMultilinearMap ℚ (fun i : Fin 5 => (C i).rationalCohomology 1)
      (X.rationalCohomology 5) :=
    (orderedCupMultilinear X 4).compLinearMap (fun i => pullback (curveFactorProjection C i) 1)
  let Q (i : Fin 5) := pairingLinear (C i) 1 1 (by simp [hC i])
  let : ∀ i : Fin 5, FiniteDimensional ℚ ((C i).rationalCohomology 1) :=
    fun i => integralProjective_cohomology_finite (C i) 1
  have hQ (i : Fin 5) : (Q i).Nondegenerate := (curvePairing_alternating_nondegenerate (C i) (hC i)).2
  have hRefl : B.IsRefl := by
    intro x y h
    change pairing X 5 5 hMid x y = 0 at h
    change pairing X 5 5 hMid y x = 0
    have hskew := pairing_middle_graded_comm X 5 hMid y x
    rw [h, smul_zero] at hskew
    exact hskew
  have hL (v : ∀ i : Fin 5, (C i).rationalCohomology 1) :
      L v = curveProductMiddleClass C v :=
    (orderedCupMultilinear_apply X 4 _).trans (curveProductMiddleClass_eq_orderedCup C v).symm
  obtain ⟨κ, hκ, hPair⟩ := exists_curveProductMiddlePairing_factor C hC
  have hFactor (a b : ∀ i : Fin 5, (C i).rationalCohomology 1) :
      B (L a) (L b) = κ * ∏ i, Q i (a i) (b i) := by
    rw [hL, hL]
    exact hPair a b
  let S := Submodule.span ℚ (Set.range L)
  have hND : (LinearMap.BilinForm.restrict B S).Nondegenerate :=
    nondegenerate_restrict_span_of_product_pairing L B hRefl Q hQ κ hκ hFactor
  obtain ⟨P, hP, hRange, hAdj⟩ := exists_selfAdjointProjection_of_middlePairing hDim S.subtype
    (fun a ha => hND.2 a ha)
  have hS : P.range = S := hRange.trans S.range_subtype
  have hIdem : P.comp P = P := by
    ext x
    obtain ⟨a, ha⟩ : P x ∈ S.subtype.range := hRange ▸ LinearMap.mem_range_self P x
    change P (P x) = P x
    rw [← ha]
    exact DFunLike.congr_fun hP a
  refine ⟨P, hIdem, hS.trans ?_, hAdj⟩
  have hL' : (L : (∀ i : Fin 5, (C i).rationalCohomology 1) → _) =
      fiveFactorCup C (curveFactorProjection C) := by
    funext v
    exact orderedCupMultilinear_fiveFactorCup C (curveFactorProjection C) v
  exact congrArg (fun g => Submodule.span ℚ (Set.range g)) hL'

#print axioms orthogonalDegreeOneCurveProjection

end

end MumfordUpstream.GaussianWeierstrassGraphComparison
