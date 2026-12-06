import MumfordUpstream.ProjectiveGysinAdjunction

/-! The complex pairing adjunction for projective Gysin maps in every
degree, including the odd cohomology of the compact family. -/

namespace Mumford.Betti

open CategoryTheory AlgebraicGeometry
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.CohomologyBaseChange.CM
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.ComplexPairing.CM.Abelian
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.ProjectivePairing.CM.Abelian
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 1800
set_option maxHeartbeats 2200000

/-- Complex complementary-degree pairings, with a rational class in
the first argument, satisfy the same adjunction as the cap maps. -/
theorem projectiveComplexPairing_rationalPushforward {X Y : Variety}
    (f : X.toOver ⟶ Y.toOver) (p q n : ℕ)
    (hX : p + n = 2 * X.complexDimension) (hY : q + n = 2 * Y.complexDimension)
    (a : X.rationalCohomology p) (b : Y.complexCohomology n) :
    projectiveComplexPairing Y q n hY (Y.rationalCohomologyInclusion q
      (pushforward f p q n hX hY a)) b =
      projectiveComplexPairing X p n hX (X.rationalCohomologyInclusion p a)
        (X.complexBettiPullback f n b) := by
  rw [projectiveComplexPairing_rational_cap, projectiveComplexPairing_rational_cap,
    poincareDuality_pushforward]
  exact (evaluateComplexOnRationalHomology_naturality
    (pointsMap f) n b ((X.poincareDuality p n hX).hom a)).symm

/-- The complex scalar extension of every native Gysin map is adjoint
to geometric pullback on complex Betti cohomology. -/
theorem projectiveComplexPairing_scalarExtendedPushforward {X Y : Variety}
    (f : X.toOver ⟶ Y.toOver) (p q n : ℕ)
    (hX : p + n = 2 * X.complexDimension) (hY : q + n = 2 * Y.complexDimension)
    (a : X.complexCohomology p) (b : Y.complexCohomology n) :
    projectiveComplexPairing Y q n hY (scalarExtendedPushforward f p q n hX hY a) b =
      projectiveComplexPairing X p n hX a (X.complexBettiPullback f n b) := by
  let e := bettiComplexificationEquiv X p
  obtain ⟨t, rfl⟩ := e.surjective a
  induction t using TensorProduct.inductionOn with
  | tmul z u =>
    have hz : e (z ⊗ₜ[ℚ] u) = z • X.rationalCohomologyInclusion p u := by
      change singularCohomologyComplexification (schemePointSpace X.toOver) p
        (z ⊗ₜ[ℚ] u) = _
      rw [singularCohomologyComplexification_tmul]
      rfl
    change projectiveComplexPairing Y q n hY
      (scalarExtendedPushforward f p q n hX hY (e (z ⊗ₜ[ℚ] u))) b =
      projectiveComplexPairing X p n hX (e (z ⊗ₜ[ℚ] u)) (X.complexBettiPullback f n b)
    rw [hz, map_smul, map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
      scalarExtendedPushforward_rational, projectiveComplexPairing_rationalPushforward]
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply] at *
    rw [hx, hy]

#print axioms projectiveComplexPairing_rationalPushforward
#print axioms projectiveComplexPairing_scalarExtendedPushforward

end
end Mumford.Betti
