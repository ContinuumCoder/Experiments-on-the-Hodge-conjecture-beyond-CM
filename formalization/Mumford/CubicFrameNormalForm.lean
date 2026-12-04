import Mumford.CubicUniversalQuarticSubstitution
import Mumford.CubicWeightedInitial
import Mathlib.Algebra.Polynomial.Homogenize

/-! The retained quartic of an actual inverse frame agrees with the
homogenized axes in the compact Newton face analysis. -/

namespace Mumford.CubicPlaneConfiguration

open MvPolynomial Mumford.Cubic Mumford.CubicDivisorTransition
open scoped Polynomial

noncomputable section

set_option maxHeartbeats 2000000

variable {R : Type*} [CommRing R]

private def frameDirection (v : Fin 4 → Fin 5 → R) (j : Fin 5) : BranchPolynomial R :=
  ∑ i, C (v i j) * X i

/-- The actual Taylor coefficient in the four branch axes of an inverse
frame. The fifth ambient direction is fixed by the branch section. -/
def frameLineCoefficient (A : CubicCoefficients R) (p : Fin 5 → R) (v : Fin 4 → Fin 5 → R)
    (n : ℕ) : BranchPolynomial R :=
  (linePolynomial (A.map C) (C ∘ p) (frameDirection v)).coeff n

theorem frameLineCoefficient_isHomogeneous (A : CubicCoefficients R) (p : Fin 5 → R)
    (v : Fin 4 → Fin 5 → R) (n : ℕ) : (frameLineCoefficient A p v n).IsHomogeneous n := by
  apply lineCoefficient_isHomogeneous
  intro j
  exact IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_C_mul_X (v i j) i)

private theorem axisLineCoefficient_homogenize (A : CubicCoefficients R) (p u w : Fin 5 → R)
    (n : ℕ) : (axisLineCoefficient A p u w n).homogenize n = binaryLineCoefficient A p u w n := by
  apply Polynomial.homogenize_eq_of_isHomogeneous (binaryLineCoefficient_isHomogeneous A p u w n)
  let e : MvPolynomial (Fin 2) R →+* R[X] := (aeval ![Polynomial.X, 1]).toRingHom
  change e (binaryLineCoefficient A p u w n) = _
  have hC (c : R) : e (C c) = Polynomial.C c := by simp [e]
  have hA : (A.map C).map e = A.map Polynomial.C := by
    cases A
    simp [CubicCoefficients.map, LinearCoefficients.map, hC]
  have hV : e ∘ (fun j => C (u j) * X 0 + C (w j) * X 1) =
      fun j => Polynomial.C (u j) * Polynomial.X + Polynomial.C (w j) := by
    funext j
    simp [e]
  have hp : e ∘ (C ∘ p) = Polynomial.C ∘ p := by funext j; exact hC (p j)
  rw [binaryLineCoefficient, lineCoefficient_map, hA, hp, hV, axisLineCoefficient]

private def branchAxis (i : Fin 3) : Fin 2 → Fin 4 := ![i.castSucc, 3]

private theorem restrict_frame_axis (A : CubicCoefficients R) (p : Fin 5 → R)
    (v : Fin 4 → Fin 5 → R) (n : ℕ) (i : Fin 3) :
    restrictBranchCoordinates {i.castSucc, 3} (frameLineCoefficient A p v n) =
      rename (branchAxis i) (binaryLineCoefficient A p (v i.castSucc) (v 3) n) := by
  let e := (restrictBranchCoordinates {i.castSucc, 3} : BranchPolynomial R →ₐ[R] BranchPolynomial R).toRingHom
  let f := (rename (R := R) (branchAxis i)).toRingHom
  have he (c : R) : e (C c) = C c := by simp [e, restrictBranchCoordinates]
  have heA : (A.map C).map e = A.map (C : R →+* BranchPolynomial R) := by
    cases A
    simp [CubicCoefficients.map, LinearCoefficients.map, he]
  have hfA : (A.map C).map f = A.map (C : R →+* BranchPolynomial R) := by
    cases A
    simp [CubicCoefficients.map, LinearCoefficients.map, f]
  have hep : e ∘ (C ∘ p) = C ∘ p := by funext j; exact he (p j)
  have hfp : f ∘ (C ∘ p) = C ∘ p := by funext j; simp [f]
  have hev : e ∘ frameDirection v = fun j => C (v i.castSucc j) * X i.castSucc + C (v 3 j) * X 3 := by
    funext j
    fin_cases i <;>
      simp [e, frameDirection, restrictBranchCoordinates, Fin.sum_univ_four]
  have hfv : f ∘ (fun j => C (v i.castSucc j) * X 0 + C (v 3 j) * X 1) =
      fun j => C (v i.castSucc j) * X i.castSucc + C (v 3 j) * X 3 := by
    funext j
    simp [f, branchAxis]
  change e (frameLineCoefficient A p v n) = f (binaryLineCoefficient A p (v i.castSucc) (v 3) n)
  rw [frameLineCoefficient, binaryLineCoefficient, lineCoefficient_map, lineCoefficient_map,
    heA, hfA, hep, hfp, hev, hfv]

private theorem binaryLineCoefficient_zero_axis (A : CubicCoefficients R) (p w : Fin 5 → R)
    (n : ℕ) : binaryLineCoefficient A p 0 w n = C ((linePolynomial A p w).coeff n) * X 1 ^ n := by
  rw [← axisLineCoefficient_homogenize]
  have h := lineCoefficient_map Polynomial.C A p w n
  have h' : axisLineCoefficient A p 0 w n = Polynomial.C ((linePolynomial A p w).coeff n) := by
    simpa [axisLineCoefficient, Function.comp_def] using h.symm
  rw [h', Polynomial.homogenize_C]

private theorem restrict_frame_t_axis (A : CubicCoefficients R) (p : Fin 5 → R)
    (v : Fin 4 → Fin 5 → R) (n : ℕ) :
    restrictBranchCoordinates {3} (frameLineCoefficient A p v n) =
      C ((linePolynomial A p (v 3)).coeff n) * X 3 ^ n := by
  let e := (restrictBranchCoordinates {3} : BranchPolynomial R →ₐ[R] BranchPolynomial R).toRingHom
  let f := (rename (R := R) (branchAxis 0)).toRingHom
  have he (c : R) : e (C c) = C c := by simp [e, restrictBranchCoordinates]
  have heA : (A.map C).map e = A.map (C : R →+* BranchPolynomial R) := by
    cases A
    simp [CubicCoefficients.map, LinearCoefficients.map, he]
  have hfA : (A.map C).map f = A.map (C : R →+* BranchPolynomial R) := by
    cases A
    simp [CubicCoefficients.map, LinearCoefficients.map, f]
  have hep : e ∘ (C ∘ p) = C ∘ p := by funext j; exact he (p j)
  have hfp : f ∘ (C ∘ p) = C ∘ p := by funext j; simp [f]
  have hev : e ∘ frameDirection v = fun j => C (v 3 j) * X 3 := by
    funext j
    simp [e, frameDirection, restrictBranchCoordinates, Fin.sum_univ_four]
  have hfv : f ∘ (fun j => C ((0 : Fin 5 → R) j) * X 0 + C (v 3 j) * X 1) =
      fun j => C (v 3 j) * X 3 := by
    funext j
    simp [f, branchAxis]
  calc
    _ = f (binaryLineCoefficient A p 0 (v 3) n) := by
      change e (frameLineCoefficient A p v n) = f (binaryLineCoefficient A p 0 (v 3) n)
      rw [frameLineCoefficient, binaryLineCoefficient, lineCoefficient_map, lineCoefficient_map,
        heA, hfA, hep, hfp, hev, hfv]
    _ = _ := by simp [f, branchAxis, binaryLineCoefficient_zero_axis]

/-- Supplied four coordinates embedded into the Newton variables with the
completed-square variable excluded. -/
def branchToNewton : Fin 4 → NewtonVariable := ![.p, .q, .r, .t]

/-- The inverse frame column corresponding to each of the three axes. -/
def branchAxisIndex : NewtonAxis → Fin 3
  | .p => 0
  | .q => 1
  | .r => 2

private theorem branchToNewton_axis (a : NewtonAxis) :
    branchToNewton ∘ branchAxis (branchAxisIndex a) = ![a.coordinate, .t] := by
  funext j
  cases a <;> fin_cases j <;> rfl

private theorem axisQuartic_eq_rename_homogenize {K : Type*} [Field K] (a : NewtonAxis)
    (f : K[X]) (hdeg : f.natDegree ≤ 4) (h0 : f.coeff 0 = 0) :
    rename ![a.coordinate, NewtonVariable.t] (f.homogenize 4) = axisQuartic a f := by
  have hf : f = Polynomial.C (f.coeff 1) * Polynomial.X + Polynomial.C (f.coeff 2) * Polynomial.X ^ 2 +
      Polynomial.C (f.coeff 3) * Polynomial.X ^ 3 + Polynomial.C (f.coeff 4) * Polynomial.X ^ 4 := by
    simpa [Finset.sum_range_succ, h0] using f.as_sum_range_C_mul_X_pow' (n := 5) (Nat.lt_succ_of_le hdeg)
  conv_lhs => rw [hf]
  simp [axisQuartic, Polynomial.homogenize_X (by decide : (4 : ℕ) ≠ 0),
    Polynomial.homogenize_X_pow (by decide : (2 : ℕ) ≤ 4),
    Polynomial.homogenize_X_pow (by decide : (3 : ℕ) ≤ 4),
    Polynomial.homogenize_X_pow (by decide : (4 : ℕ) ≤ 4), mul_assoc]

private theorem axisQuartic_frame {K : Type*} [Field K] (A : CubicCoefficients K) (p : Fin 5 → K)
    (v : Fin 4 → Fin 5 → K) (a : NewtonAxis) :
    rename branchToNewton (restrictBranchCoordinates {(branchAxisIndex a).castSucc, 3}
        (frameLineCoefficient A p v 4)) =
      axisQuartic a (nonconstantAxisQuartic A p (v (branchAxisIndex a).castSucc) (v 3)) +
        C ((linePolynomial A p (v 3)).coeff 4) * X .t ^ 4 := by
  rw [restrict_frame_axis, rename_rename, branchToNewton_axis, ← axisLineCoefficient_homogenize]
  let u := v (branchAxisIndex a).castSucc
  let δ := (linePolynomial A p (v 3)).coeff 4
  have h : axisLineCoefficient A p u (v 3) 4 = nonconstantAxisQuartic A p u (v 3) + Polynomial.C δ := by
    simp [nonconstantAxisQuartic, δ]
  rw [h, Polynomial.homogenize_add, map_add, Polynomial.homogenize_C,
    axisQuartic_eq_rename_homogenize a _ (nonconstantAxisQuartic_natDegree_le A p u (v 3))
      (nonconstantAxisQuartic_coeff_zero A p u (v 3))]
  simp [u, δ]

private theorem sum_axes_explicit {S : Type*} [AddCommMonoid S] (f : NewtonAxis → S) :
    ∑ a, f a = f .p + f .q + f .r := by
  classical
  have h : (Finset.univ : Finset NewtonAxis) = {.p, .q, .r} := by
    ext a
    cases a <;> simp
  rw [h]
  simp [add_assoc]

/-- The exact quartic used in the Newton proof is the retained part of
the actual Taylor polynomial in any inverse frame. -/
theorem pureAxisPart_frame_eq_newton {K : Type*} [Field K] (A : CubicCoefficients K) (p : Fin 5 → K)
    (v : Fin 4 → Fin 5 → K) :
    rename branchToNewton (pureAxisPart (frameLineCoefficient A p v 4)) =
      C ((linePolynomial A p (v 3)).coeff 4) * X .t ^ 4 +
        ∑ a, axisQuartic a (nonconstantAxisQuartic A p (v (branchAxisIndex a).castSucc) (v 3)) := by
  have hp := axisQuartic_frame A p v .p
  have hq := axisQuartic_frame A p v .q
  have hr := axisQuartic_frame A p v .r
  change rename branchToNewton (restrictBranchCoordinates {0,3} (frameLineCoefficient A p v 4)) = _ at hp
  change rename branchToNewton (restrictBranchCoordinates {1,3} (frameLineCoefficient A p v 4)) = _ at hq
  change rename branchToNewton (restrictBranchCoordinates {2,3} (frameLineCoefficient A p v 4)) = _ at hr
  rw [pureAxisPart, map_sub, map_add, map_add, map_add, hp, hq, hr, restrict_frame_t_axis,
    map_mul, rename_C, map_pow, rename_X, sum_axes_explicit]
  rw [show branchToNewton 3 = .t from rfl]
  ring

#print axioms frameLineCoefficient_isHomogeneous
#print axioms pureAxisPart_frame_eq_newton

end

end Mumford.CubicPlaneConfiguration
