import MumfordUpstream.BirationalPushPull
import MumfordUpstream.CurveTransposeComposition

/-! # Passing a boundary correction through its resolved image -/

namespace Mumford.Betti

open CategoryTheory AlgebraicGeometry OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Cycles.Functoriality
open Mumford.GeometricCorrespondences

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

/-- A degree-three class on a fourfold whose map factors through a
resolved threefold after a degree-one modification gives an actual
threefold Gysin class in degree five. -/
theorem pushforward_factors_through_resolved_threefold {D R W X : Variety}
    (hD : D.complexDimension = 4) (hR : R.complexDimension = 4)
    (hW : W.complexDimension = 3) (hX : X.complexDimension = 5)
    (f : D.toOver ⟶ X.toOver) (π : R.toOver ⟶ D.toOver)
    (q : R.toOver ⟶ W.toOver) (g : W.toOver ⟶ X.toOver) (hs : π ≫ f = q ≫ g)
    (hπ : IsProper π.left) (hres : UnitCap.Resolves π (Support.Construction.fullCycleSupport D))
    (x : D.rationalCohomology 3) :
    pushforward f 3 5 5 (by simp [hD]) (by simp [hX]) x =
      pushforward g 1 5 5 (by simp [hW]) (by simp [hX])
        (pushforward q 3 1 5 (by simp [hR]) (by simp [hW]) (pullback π 3 x)) := by
  calc
    _ = pushforward f 3 5 5 (by simp [hD]) (by simp [hX])
        (pushforward π 3 3 5 (by simp [hR]) (by simp [hD]) (pullback π 3 x)) :=
      congrArg (pushforward f 3 5 5 (by simp [hD]) (by simp [hX]))
        (pushforward_pullback_of_resolution π hπ hres 3 5 (by simp [hR]) (by simp [hD]) x).symm
    _ = pushforward (π ≫ f) 3 5 5 (by simp [hR]) (by simp [hX]) (pullback π 3 x) :=
      pushforward_comp_eval π f 3 3 5 5 (by simp [hR]) (by simp [hD]) (by simp [hX]) _
    _ = pushforward (q ≫ g) 3 5 5 (by simp [hR]) (by simp [hX]) (pullback π 3 x) := by rw [hs]
    _ = _ := (pushforward_comp_eval q g 3 1 5 5 (by simp [hR]) (by simp [hW]) (by simp [hX]) _).symm

/-- If the actual factorization goes through a smooth projective
variety of dimension below three, the degree-five pushforward vanishes
by testing it against all degree-five classes. -/
theorem pushforward_zero_of_factorization_through_surface {D W X : Variety}
    (hD : D.complexDimension = 4) (hW : W.complexDimension ≤ 2) (hX : X.complexDimension = 5)
    (q : D.toOver ⟶ W.toOver) (g : W.toOver ⟶ X.toOver) (x : D.rationalCohomology 3) :
    pushforward (q ≫ g) 3 5 5 (by simp [hD]) (by simp [hX]) x = 0 := by
  apply eq_of_pairing_eq X 5 5 (by simp [hX])
  intro y
  rw [pairing_pushforward,← pullback_comp_eval]
  have hzero : Subsingleton (W.rationalCohomology 5) := ModuleCat.subsingleton_of_isZero
    (W.singularCohomology_isZero_above_dimension _ (by omega))
  rw [hzero.elim (pullback g 5 y) 0,map_zero]
  change pairingLinear D 3 5 (by simp [hD]) x 0 = pairingLinear X 5 5 (by simp [hX]) 0 y
  rw [map_zero,map_zero,LinearMap.zero_apply]

#print axioms pushforward_factors_through_resolved_threefold
#print axioms pushforward_zero_of_factorization_through_surface

end

end Mumford.Betti
