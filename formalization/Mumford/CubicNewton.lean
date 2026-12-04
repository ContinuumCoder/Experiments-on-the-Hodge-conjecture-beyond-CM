import Mumford.CubicCharts
import Mumford.CubicModular

/-!
# The Newton-face quartics of the finite chart

These identities obtain the entries of the table in Lemma 2.2 from `Θ`.
On restriction to a single axis and `t=1`, every discarded mixed monomial
vanishes. The units used for the two coordinate changes and the normalization
are checked in each residue field.
-/

namespace Mumford.Cubic

open Polynomial

section InverseReduction

variable {R : Type*} [CommRing R]

def inverseMod19 (c : NewtonCoordinates R) : Direction R :=
  ⟨-c.p - c.q - c.r + c.t, 7 * c.p + 4 * c.q + 2 * c.r - 6 * c.t,
    7 * c.p - 2 * c.q - 3 * c.r + c.t, 3 * c.p + 5 * c.q - 7 * c.r - 6 * c.t⟩

def inverseMod13 (c : NewtonCoordinates R) : Direction R :=
  ⟨-c.p - c.q - c.r + c.t, c.q, 6 * c.p + 5 * c.q + c.t, -5 * c.p - 5 * c.q - c.t⟩

theorem inverseMod19_eq [CharP R 19] (c : NewtonCoordinates R) :
    scaleDirection 6 (inverseNumerator0 c) = inverseMod19 c := by
  have h : (19 : R) = 0 := CharP.cast_eq_zero R 19
  apply Direction.ext
  all_goals simp only [inverseMod19, inverseNumerator0, scaleDirection]
  · linear_combination (-11 * c.p - 11 * c.q - 11 * c.r + 11 * c.t) * h
  · linear_combination (17 * c.p - 16 * c.q + 22 * c.r - 6 * c.t) * h
  · linear_combination (5 * c.p - 10 * c.q + 9 * c.r - c.t) * h
  · linear_combination (9 * c.p - 11 * c.q + 7 * c.r) * h

theorem inverseMod13_eq [CharP R 13] (c : NewtonCoordinates R) :
    scaleDirection 12 (inverseNumerator1 c) = inverseMod13 c := by
  have h : (13 : R) = 0 := CharP.cast_eq_zero R 13
  apply Direction.ext
  all_goals simp only [inverseMod13, inverseNumerator1, scaleDirection]
  · linear_combination (-23 * c.p - 23 * c.q - 23 * c.r + 23 * c.t) * h
  · linear_combination (23 * c.q) * h
  · linear_combination (42 * c.p + 19 * c.q - c.t) * h
  · linear_combination (-19 * c.p - 19 * c.q + c.t) * h

theorem localForms0_inverseMod19 [CharP R 19] (c : NewtonCoordinates R) :
    localForms0 (inverseMod19 c) = c := by
  have h : (19 : R) = 0 := CharP.cast_eq_zero R 19
  have h35 : (35 : R) * 6 = 1 := by linear_combination 11 * h
  rw [← inverseMod19_eq, localForms0_inverseNumerator, h35]
  apply NewtonCoordinates.ext <;> simp [scaleForms]

theorem localForms1_inverseMod13 [CharP R 13] (c : NewtonCoordinates R) :
    localForms1 (inverseMod13 c) = c := by
  have h : (13 : R) = 0 := CharP.cast_eq_zero R 13
  have h25 : (25 : R) * 12 = 1 := by linear_combination 23 * h
  rw [← inverseMod13_eq, localForms1_inverseNumerator, h25]
  apply NewtonCoordinates.ext <;> simp [scaleForms]

end InverseReduction

noncomputable section

def reducedQuartic0 (c : NewtonCoordinates ((ZMod 19)[X])) : (ZMod 19)[X] :=
  9 * scaledQuartic0 (inverseMod19 c)

def reducedQuartic1 (c : NewtonCoordinates ((ZMod 13)[X])) : (ZMod 13)[X] :=
  2 * scaledQuartic1 (inverseMod13 c)

private theorem char19 : (19 : (ZMod 19)[X]) = 0 := CharP.cast_eq_zero _ 19
private theorem char13 : (13 : (ZMod 13)[X]) = 0 := CharP.cast_eq_zero _ 13

theorem reducedQuartic0_normalization : (150 : (ZMod 19)[X]) * 9 = 1 := by
  linear_combination 71 * char19

theorem reducedQuartic1_normalization : (150 : (ZMod 13)[X]) * 2 = 1 := by
  linear_combination 23 * char13

theorem reducedQuartic0_delta : reducedQuartic0 ⟨0, 0, 0, 1⟩ = 17 := by
  simp only [reducedQuartic0, scaledQuartic0, localForms0, inverseMod19]
  linear_combination -402713 * char19

theorem reducedQuartic0_p : reducedQuartic0 ⟨X, 0, 0, 1⟩ = 17 + phi0p := by
  simp only [reducedQuartic0, scaledQuartic0, localForms0, inverseMod19, phi0p]
  linear_combination
    (-601219 * X ^ 4 - 1383399 * X ^ 3 + 2881158 * X ^ 2 - 493828 * X - 402713) * char19

theorem reducedQuartic0_q : reducedQuartic0 ⟨0, X, 0, 1⟩ = 17 + phi0q := by
  simp only [reducedQuartic0, scaledQuartic0, localForms0, inverseMod19, phi0q]
  linear_combination
    (-351549 * X ^ 4 + 1492716 * X ^ 3 - 2339181 * X ^ 2 + 1600726 * X - 402713) * char19

theorem reducedQuartic0_r : reducedQuartic0 ⟨0, 0, X, 1⟩ = 17 + phi0r := by
  simp only [reducedQuartic0, scaledQuartic0, localForms0, inverseMod19, phi0r]
  linear_combination
    (3417423 * X ^ 4 - 7335976 * X ^ 3 + 3658865 * X ^ 2 + 662400 * X - 402713) * char19

theorem reducedQuartic1_delta : reducedQuartic1 ⟨0, 0, 0, 1⟩ = 6 := by
  simp only [reducedQuartic1, scaledQuartic1, localForms1, inverseMod13]
  linear_combination 3682 * char13

theorem reducedQuartic1_p : reducedQuartic1 ⟨X, 0, 0, 1⟩ = 6 + phi1p := by
  simp only [reducedQuartic1, scaledQuartic1, localForms1, inverseMod13, phi1p]
  linear_combination
    (-1226761 * X ^ 4 + 694122 * X ^ 3 + 455796 * X ^ 2 + 73159 * X + 3682) * char13

theorem reducedQuartic1_q : reducedQuartic1 ⟨0, X, 0, 1⟩ = 6 + phi1q := by
  simp only [reducedQuartic1, scaledQuartic1, localForms1, inverseMod13, phi1q]
  linear_combination
    (-582106 * X ^ 4 + 258552 * X ^ 3 + 263711 * X ^ 2 + 56160 * X + 3682) * char13

theorem reducedQuartic1_r : reducedQuartic1 ⟨0, 0, X, 1⟩ = 6 + phi1r := by
  simp only [reducedQuartic1, scaledQuartic1, localForms1, inverseMod13, phi1r]
  linear_combination (-13 * X ^ 4 - 259 * X ^ 3 - 1530 * X ^ 2 - 1881 * X + 3682) * char13

end

end Mumford.Cubic
