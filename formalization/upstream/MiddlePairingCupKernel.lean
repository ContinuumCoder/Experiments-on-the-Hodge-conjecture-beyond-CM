import MumfordUpstream.BettiProductPairing
import MumfordUpstream.ProjectiveAnalyticConnected
import OAI.AlgebraicTopology.Kunneth.CupPullbackSingular

/-! Vanishing of the projective middle pairing is the same as
vanishing of the ordinary top-degree cup product. -/

namespace Mumford.Betti

open CategoryTheory OAI.AlgebraicGeometry OAI.AlgebraicTopology
open Cohomology.Singular Products.CupCohomology Products.CupCohomologyAlgebra
open OAI.AlgebraicTopology.Kunneth.CupPullbackSingular.Construction.CupPullback

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

theorem middlePairing_eq_zero_iff_cup (X : Variety) (n : ℕ)
    (hn : n + n = 2 * X.complexDimension) (a b : X.rationalCohomology n) :
    pairing X n n hn a b = 0 ↔ singularCohomologyCup (TopCat.of X.analyticSpace) n n a b = 0 := by
  let _ := integralProjective_analyticPathConnected X
  let z := singularCohomologyCup (TopCat.of X.analyticSpace) n n a b
  have hInt : pairing X n n hn a b = integralOnTop X (n + n) hn z :=
    pairing_eq_evaluate_cup X n n hn a b
  change pairing X n n hn a b = 0 ↔ z = 0
  rw [hInt]
  constructor
  · intro h
    by_contra hz
    apply hz
    apply eq_of_pairing_eq X (n + n) 0 hn
    intro v
    obtain ⟨r, rfl⟩ := degreeZero_eq_smul_unit X _ z hz v
    have hu : pairing X (n + n) 0 hn z
        (singularCohomologyCupUnit (R := ℚ) (TopCat.of X.analyticSpace)) = integralOnTop X (n + n) hn z := by
      rw [pairing_eq_evaluate_cup]
      exact congrArg (integralOnTop X (n + n) hn)
        (cohomologyCup_cupUnit (TopCat.toSSet.obj (TopCat.of X.analyticSpace)) z)
    simp only [← pairingLinear_apply, map_smul, map_zero, LinearMap.zero_apply]
    rw [pairingLinear_apply, hu, h, smul_zero]
  · intro h
    rw [h,map_zero]

#print axioms middlePairing_eq_zero_iff_cup

/-- Identify the zero relation of the geometric fibre pairing with the
zero relation of topological cup product under any actual fibre
homeomorphism. -/
theorem middlePairing_pullback_eq_zero_iff_cup
    (X : Variety) {S : TopCat.{0}} (e : TopCat.of X.analyticSpace ≅ S)
    (n : ℕ) (hn : n + n = 2 * X.complexDimension)
    (a b : Basic.singularCohomology (ModuleCat.of ℚ ℚ) S n) :
    let p := Functor.singularCohomologyPullback (ModuleCat.of ℚ ℚ) e.hom n
    pairing X n n hn (p a) (p b) = 0 ↔ singularCohomologyCup S n n a b = 0 := by
  intro p
  rw [middlePairing_eq_zero_iff_cup, ← singularCohomologyCup_pullback]
  let q := Functor.singularCohomologyPullback (ModuleCat.of ℚ ℚ) e.hom (n + n)
  let _ : IsIso q := ((Functor.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) (n + n)).mapIso e.op).isIso_hom
  exact map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso q).injective

#print axioms middlePairing_pullback_eq_zero_iff_cup

end
end Mumford.Betti
