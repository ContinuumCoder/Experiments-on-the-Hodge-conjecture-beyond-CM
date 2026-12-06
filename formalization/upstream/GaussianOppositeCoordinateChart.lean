import OAI.AlgebraicGeometry.Resolution.Blowups.TransverseCoordinateBoundaryTransform

/-! Opposing coordinate divisors reduce in the actual polynomial Rees charts. -/

namespace MumfordUpstream.GaussianOppositeBoundaryBlowup

open MvPolynomial OAI.AlgebraicGeometry.Resolution.Blowups
open SubsetCoordinateBlowup.Construction TransverseCoordinateBoundaryTransform.Construction
open Blowup.Charts.Construction

noncomputable section
open scoped BigOperators

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u

variable {k σ : Type u} [CommRing k] [DecidableEq σ]

def squareMonomial (S : Finset σ) : MvPolynomial σ k := ∏ j ∈ S, X j ^ 2

private abbrev pair (i j : σ) : Finset σ := {i, j}
private abbrev atSecond (i j : σ) : pair i j := ⟨j, by simp⟩

/-- In the chart distinguished by the negative coordinate, the positive
monomial pulls back with one exceptional square and the negative monomial
with the same square. The negative residual loses its distinguished axis. -/
theorem oppositeCoordinateBlowupChart_factors (P N : Finset σ) (hPN : Disjoint P N)
    (i j : σ) (hi : i ∈ P) (hj : j ∈ N) :
    let C := pair i j
    let a := subsetCoordinateElement (R := k) C (atSecond i j)
    let I := subsetCoordinateIdeal (R := k) C
    let e := subsetCoordinateBlowupChartEquiv (R := k) C (atSecond i j)
    e (blowupChartConstants I a (squareMonomial (k := k) P)) = X j ^ 2 * squareMonomial P ∧
      e (blowupChartConstants I a (squareMonomial (k := k) N)) = X j ^ 2 * squareMonomial (N.erase j) := by
  let C := pair i j
  let a := atSecond i j
  let s := subsetCoordinateSubstitution (R := k) C a
  have hne : i ≠ j := fun he => (Finset.disjoint_left.mp hPN hi) (he.symm ▸ hj)
  have hP (u : σ) (hu : u ∈ P.erase i) : u ∉ C := by
    have huP := Finset.mem_of_mem_erase hu
    have huni := Finset.ne_of_mem_erase hu
    have hunj : u ≠ j := fun h => (Finset.disjoint_left.mp hPN huP) (h.symm ▸ hj)
    simp [C, pair, huni, hunj]
  have hN (u : σ) (hu : u ∈ N.erase j) : u ∉ C := by
    have huN := Finset.mem_of_mem_erase hu
    have huni : u ≠ i := fun h => (Finset.disjoint_left.mp hPN hi) (h ▸ huN)
    have hunj := Finset.ne_of_mem_erase hu
    simp [C, pair, huni, hunj]
  have hRest (S : Finset σ) (hS : ∀ u ∈ S, u ∉ C) : s (squareMonomial (k := k) S) = squareMonomial S := by
    unfold squareMonomial
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro u hu
    rw [map_pow, subsetCoordinateSubstitution_outside C a u (hS u hu)]
  have hsplit (S : Finset σ) (t : σ) (ht : t ∈ S) : squareMonomial (k := k) S = X t ^ 2 * squareMonomial (S.erase t) :=
    (Finset.mul_prod_erase S (fun u => X u ^ 2) ht).symm
  have hiC : i ∈ C := by simp [C, pair]
  have hPos : s (squareMonomial (k := k) P) = X j ^ 2 * squareMonomial P := by
    calc
      _ = s (X i) ^ 2 * s (squareMonomial (P.erase i)) := by rw [hsplit P i hi, map_mul, map_pow]
      _ = (X j * X i) ^ 2 * squareMonomial (P.erase i) := by
        rw [subsetCoordinateSubstitution_center C a i hne hiC, hRest _ hP]
      _ = _ := by rw [mul_pow, hsplit P i hi, mul_assoc]
  have hNeg : s (squareMonomial (k := k) N) = X j ^ 2 * squareMonomial (N.erase j) := by
    rw [hsplit N j hj, map_mul, map_pow,
      show s (X j) = X j from subsetCoordinateSubstitution_self C a, hRest _ hN]
  dsimp only
  rw [subsetCoordinateBlowupChartEquiv_constants, subsetCoordinateBlowupChartEquiv_constants]
  exact ⟨hPos, hNeg⟩

/-- The chart distinguished by the positive coordinate removes that axis
from the positive residual monomial. -/
theorem oppositeCoordinateBlowupChart_factors_positive (P N : Finset σ) (hPN : Disjoint P N)
    (i j : σ) (hi : i ∈ P) (hj : j ∈ N) :
    let C := pair j i
    let a := subsetCoordinateElement (R := k) C (atSecond j i)
    let I := subsetCoordinateIdeal (R := k) C
    let e := subsetCoordinateBlowupChartEquiv (R := k) C (atSecond j i)
    e (blowupChartConstants I a (squareMonomial (k := k) P)) = X i ^ 2 * squareMonomial (P.erase i) ∧
      e (blowupChartConstants I a (squareMonomial (k := k) N)) = X i ^ 2 * squareMonomial N := by
  exact (oppositeCoordinateBlowupChart_factors (k := k) N P hPN.symm j i hj hi).symm

/-- Repeating the same choice in the other chart removes the positive
axis. In each chart the number of signed residual axes decreases by one. -/
theorem oppositeCoordinateResidual_card (P N : Finset σ) (i j : σ) (hi : i ∈ P) (hj : j ∈ N) :
    (P.erase i).card + N.card + 1 = P.card + N.card ∧
      P.card + (N.erase j).card + 1 = P.card + N.card := by
  have hP := Finset.card_erase_add_one hi
  have hN := Finset.card_erase_add_one hj
  omega

#print axioms oppositeCoordinateBlowupChart_factors
#print axioms oppositeCoordinateBlowupChart_factors_positive
#print axioms oppositeCoordinateResidual_card

end

end MumfordUpstream.GaussianOppositeBoundaryBlowup
