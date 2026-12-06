import MumfordUpstream.SurfaceCorrespondenceHodge
import OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs

/-! Scalar extension of the proper rational Gysin map is adjoint
to ordinary geometric pullback for the complex Betti pairings. -/

namespace Mumford.Betti

open CategoryTheory AlgebraicGeometry
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.CohomologyBaseChange.CM
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.CyclePushPairing.CM.Abelian
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.ProjectivePairing.CM.Abelian
open scoped TensorProduct

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 1800
set_option maxHeartbeats 4000000

def scalarExtendedPushforward {X Y : Variety} (f : X.toOver ⟶ Y.toOver)
    (p q n : ℕ) (hX : p+n = 2*X.complexDimension) (hY : q+n = 2*Y.complexDimension) :
    X.complexCohomology p →ₗ[ℂ] Y.complexCohomology q :=
  (bettiComplexificationEquiv Y q).toLinearMap.comp
    (((pushforward f p q n hX hY).baseChange ℂ).comp (bettiComplexificationEquiv X p).symm.toLinearMap)

private theorem bettiComplexification_rational (X : Variety) (n : ℕ)
    (a : X.rationalCohomology n) :
    bettiComplexificationEquiv X n ((1 : ℂ) ⊗ₜ[ℚ] a) = X.rationalCohomologyInclusion n a := by
  change singularCohomologyComplexification (schemePointSpace X.toOver) n ((1 : ℂ) ⊗ₜ[ℚ] a) = _
  rw [singularCohomologyComplexification_tmul,one_smul]
  rfl

theorem scalarExtendedPushforward_rational {X Y : Variety} (f : X.toOver ⟶ Y.toOver)
    (p q n : ℕ) (hX : p+n = 2*X.complexDimension) (hY : q+n = 2*Y.complexDimension)
    (a : X.rationalCohomology p) :
    scalarExtendedPushforward f p q n hX hY (X.rationalCohomologyInclusion p a) =
      Y.rationalCohomologyInclusion q (pushforward f p q n hX hY a) := by
  change bettiComplexificationEquiv Y q ((pushforward f p q n hX hY).baseChange ℂ
    ((bettiComplexificationEquiv X p).symm (X.rationalCohomologyInclusion p a))) = _
  rw [← bettiComplexification_rational X p a, LinearEquiv.symm_apply_apply,
    LinearMap.baseChange_tmul,bettiComplexification_rational]

theorem projectiveComplexPairing_scalarExtendedEvenPushforward {X Y : Variety}
    (f : X.toOver ⟶ Y.toOver) (hf : IsProper f.left) (p q n : ℕ)
    (hX : (p+p)+n = 2*X.complexDimension) (hY : (q+q)+n = 2*Y.complexDimension)
    (a : X.complexCohomology (p+p)) (b : Y.complexCohomology n) :
    projectiveComplexPairing Y (q+q) n hY (scalarExtendedPushforward f (p+p) (q+q) n hX hY a) b =
      projectiveComplexPairing X (p+p) n hX a (X.complexBettiPullback f n b) := by
  have hOnRational (u : X.rationalCohomology (p+p)) :
      projectiveComplexPairing Y (q+q) n hY
        (scalarExtendedPushforward f (p+p) (q+q) n hX hY (X.rationalCohomologyInclusion (p+p) u)) b =
        projectiveComplexPairing X (p+p) n hX (X.rationalCohomologyInclusion (p+p) u)
          (X.complexBettiPullback f n b) := by
    rw [scalarExtendedPushforward_rational]
    let hD : p + Y.complexDimension = q + X.complexDimension := by omega
    have hCmp := Mumford.GeometricCorrespondences.evenPushforward_eq_native f hf p q n hD hX hY
    rw [← LinearMap.congr_fun hCmp u]
    rw [projectivePairing_cohomologyPushforward f hf p q n hD (by omega) hX hY,
      projectiveComplexPairing_rational_cap]
  let e := bettiComplexificationEquiv X (p+p)
  obtain ⟨t,rfl⟩ := e.surjective a
  induction t using TensorProduct.inductionOn with
  | tmul z u =>
    have hz : e (z ⊗ₜ[ℚ] u) = z • X.rationalCohomologyInclusion (p+p) u := by
      have hS : (z : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] u) = z ⊗ₜ[ℚ] u := by simp [TensorProduct.smul_tmul']
      exact ((congrArg e hS).symm.trans (e.map_smul z ((1 : ℂ) ⊗ₜ[ℚ] u))).trans
        (congrArg (z • ·) (bettiComplexification_rational X (p+p) u))
    change projectiveComplexPairing Y (q+q) n hY
      (scalarExtendedPushforward f (p+p) (q+q) n hX hY (e (z ⊗ₜ[ℚ] u))) b =
      projectiveComplexPairing X (p+p) n hX (e (z ⊗ₜ[ℚ] u)) (X.complexBettiPullback f n b)
    rw [hz, map_smul, map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, hOnRational]
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply] at *
    rw [hx,hy]

#print axioms scalarExtendedPushforward_rational
#print axioms projectiveComplexPairing_scalarExtendedEvenPushforward

end
end Mumford.Betti
