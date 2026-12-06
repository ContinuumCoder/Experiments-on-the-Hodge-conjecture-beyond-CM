import MumfordUpstream.BettiProductTrace
import MumfordUpstream.ProjectiveAnalyticConnected

/-! A nonzero top Betti class gives an isomorphism from degree zero
on each connected smooth projective component. -/

namespace Mumford.Betti

open CategoryTheory OAI.AlgebraicGeometry OAI.AlgebraicTopology
open Cohomology.Singular Products.CupCohomology Products.CupCohomologyAlgebra

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- Multiplication by a nonzero rational top-degree class of a smooth
projective variety is an isomorphism from degree zero. -/
theorem projectiveTopCup_isIso (X : Variety) (n : ℕ) (hn : n = 2 * X.complexDimension)
    (a : X.rationalCohomology n) (ha : a ≠ 0) :
    IsIso (ModuleCat.ofHom (singularCohomologyCup (TopCat.of X.analyticSpace) n 0 a)) := by
  let _ := integralProjective_analyticPathConnected X
  let T := TopCat.of X.analyticSpace
  let F := singularCohomologyCup T n 0 a
  let u := singularCohomologyCupUnit (R := ℚ) T
  have hu : F u = a := cohomologyCup_cupUnit (TopCat.toSSet.obj T) a
  apply (ConcreteCategory.isIso_iff_bijective (ModuleCat.ofHom F)).mpr
  change Function.Bijective F
  constructor
  · apply (LinearMap.ker_eq_bot).mp
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_bot]
    refine ⟨fun hx => ?_, fun hx => hx.symm ▸ map_zero F⟩
    obtain ⟨c,rfl⟩ := degreeZero_eq_smul_unit X n a ha x
    have hc : c • a = 0 :=
      (congrArg (c • ·) hu).symm.trans ((map_smul F c u).symm.trans hx)
    exact (smul_eq_zero.mp hc).elim (fun h => by rw [h,zero_smul]) (fun h => (ha h).elim)
  · intro x
    let e := (X.poincareDuality n 0 (by omega)).toLinearEquiv.trans
      (Duality.Poincare.Euclidean.rationalSingularH0Iso T).toLinearEquiv
    have hFin : Module.finrank ℚ (X.rationalCohomology n) = 1 := by
      exact e.finrank_eq.trans (Module.finrank_self ℚ)
    obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' a ha).mp hFin x
    exact ⟨c • u, (map_smul F c u).trans ((congrArg (c • ·) hu).trans hc)⟩

#print axioms projectiveTopCup_isIso

end
end Mumford.Betti
