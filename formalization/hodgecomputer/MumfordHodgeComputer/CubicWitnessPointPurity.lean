import MumfordHodgeComputer.CubicAffinePointPurity
import Mumford.CubicMovingPolynomialNormalForm

/-! Removal of the two specified singular points from the ambient
affine chart in the algebraic de Rham calculation. -/

namespace MumfordHodgeComputer.CubicWitnessPointPurity

open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham MvPolynomial
open Mumford.CubicPlaneConfiguration MumfordHodgeComputer.CubicAffinePointPurity

noncomputable section

private abbrev R := MvPolynomial (Fin 5) ℂ
private abbrev A := Spec (CommRingCat.of R)
private abbrev sA : A ⟶ Spec (CommRingCat.of ℂ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ R))

abbrev centre (j : Fin 2) : Fin 5 → ℂ := actualFramedCenter (witnessRows ℂ) 8 j

theorem centres_distinct :
    affineEvaluationPoint (centre 0) ≠ affineEvaluationPoint (centre 1) := by
  intro h
  have hzero : X (3 : Fin 5) ∈ (affineEvaluationPoint (centre 0)).asIdeal := by
    change eval (centre 0) (X 3) = 0
    rw [eval_X]
    rfl
  rw [h] at hzero
  change eval (centre 1) (X 3) = 0 at hzero
  rw [eval_X] at hzero
  exact one_ne_zero hzero

def regularAmbientChart : A.Opens :=
  affinePointPuncture (centre 1) ⊓ affinePointPuncture (centre 0)

set_option maxHeartbeats 1600000 in
/-- Removing the singular points induces an isomorphism on ordinary
algebraic de Rham cohomology through degree eight of the ambient chart. -/
theorem regularAmbientChart_deRhamPullback_bijective
    (hA : Nonempty (FinAffineCover A))
    (h0 : Nonempty (FinAffineCover (affinePointPuncture (centre 0)).toScheme))
    (h1 : Nonempty (FinAffineCover (affinePointPuncture (centre 1)).toScheme))
    (hU : Nonempty (FinAffineCover regularAmbientChart.toScheme))
    (n : ℤ) (hn : n < 9) :
    Function.Bijective (H_dR_pullback (f := regularAmbientChart.ι) (sY := sA) rfl hU hA n) := by
  apply H_dR_pullback_bijective_of_support_vanish
  · exact affineCubicTwoPoints_schemeSupportedDeRham_subsingleton
      (centre 0) (centre 1) centres_distinct n (hn.trans (by decide)) hA h0 h1 hU
  · exact affineCubicTwoPoints_schemeSupportedDeRham_subsingleton
      (centre 0) (centre 1) centres_distinct (n+1) (by omega) hA h0 h1 hU

#print axioms regularAmbientChart_deRhamPullback_bijective

end
end MumfordHodgeComputer.CubicWitnessPointPurity
