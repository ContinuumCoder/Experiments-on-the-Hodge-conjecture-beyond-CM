import MumfordUpstream.CubicAmbientScrollCharts
import OAI.AlgebraicGeometry.Foundations.Scheme.HomogeneousEvalMap

/-! On the Laurent overlap, the two maps given by scroll coordinates
agree up to a single homogeneous change of scale. -/

namespace MumfordUpstream.CubicAmbientScroll

open AlgebraicGeometry CategoryTheory MvPolynomial
open CubicAlgebraicAmbient CubicProjectiveBaseTransition
open OAI.AlgebraicGeometry.Foundations.Scheme.HomogeneousEvalMap

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000
set_option maxRecDepth 4096

def scrollCoeff (f : ℂ →+* chartBase) : scrollGrading ℂ →+*ᵍ scrollGrading chartBase where
  toRingHom := MvPolynomial.map f
  map_mem h := IsHomogeneous.map h f

private abbrev scrollConst := scrollCoeff (Polynomial.C : ℂ →+* chartBase)
private abbrev baseChange := coefficientGraded (algebraMap chartBase overlapBase)
private abbrev invertBase := coefficientGraded baseInversion.toRingHom

def finiteScrollOverlap : scrollGrading ℂ →+*ᵍ gradedCoordinates overlapBase :=
  (coordinateScaleGraded finiteCoordinateScales).comp
    (invertBase.comp (baseChange.comp ((scrollChartHom false).comp scrollConst)))

def infinityScrollOverlap : scrollGrading ℂ →+*ᵍ gradedCoordinates overlapBase :=
  baseChange.comp ((scrollChartHom true).comp scrollConst)

private theorem scales_exponent (j : Fin 5) :
    (finiteCoordinateScales j : overlapBase) = LaurentPolynomial.T ((scrollDegree j : ℤ) - 1) := by
  fin_cases j <;> simp [finiteCoordinateScales, scrollDegree]

private theorem map_base_power (n : ℕ) :
    algebraMap chartBase overlapBase (Polynomial.X ^ n) = LaurentPolynomial.T n :=
  Polynomial.toLaurent_X_pow n

private theorem invert_base_power (n : ℕ) :
    baseInversion.toRingHom (algebraMap chartBase overlapBase (Polynomial.X ^ n)) =
      LaurentPolynomial.T (-(n : ℤ)) := by
  rw [map_base_power]
  exact LaurentPolynomial.invert_T n

private theorem finite_X_unscaled (k : Fin 11) :
    finiteScrollOverlap (X k) =
      C (LaurentPolynomial.T (-(scrollIndexEquiv k).2.val : ℤ)) *
        (C (finiteCoordinateScales (scrollIndexEquiv k).1 : overlapBase) * X (scrollIndexEquiv k).1) := by
  change coordinateScaleGraded finiteCoordinateScales
    (invertBase (baseChange (scrollChartHom false (MvPolynomial.map Polynomial.C (X k))))) = _
  rw [MvPolynomial.map_X, scrollChartHom_X, map_mul, coefficientGraded_C, coefficientGraded_X,
    map_mul, coefficientGraded_C, coefficientGraded_X, map_mul, coordinateScaleGraded_C, coordinateScaleGraded_X]
  rw [invert_base_power]
  rfl

private theorem infinity_X (k : Fin 11) :
    infinityScrollOverlap (X k) =
      C (LaurentPolynomial.T (scrollDegree (scrollIndexEquiv k).1 - (scrollIndexEquiv k).2.val : ℕ)) *
        X (scrollIndexEquiv k).1 := by
  change baseChange (scrollChartHom true (MvPolynomial.map Polynomial.C (X k))) = _
  rw [MvPolynomial.map_X, scrollChartHom_X, map_mul, coefficientGraded_C, coefficientGraded_X, map_base_power]
  rfl

private theorem finite_X (k : Fin 11) :
    finiteScrollOverlap (X k) =
      C (σ := Fin 5) (LaurentPolynomial.T (R := ℂ) (-1)) * infinityScrollOverlap (X k) := by
  rw [finite_X_unscaled, infinity_X, scales_exponent]
  let i := scrollIndexEquiv k
  have hdeg : i.2.val ≤ scrollDegree i.1 := Nat.le_of_lt_succ i.2.isLt
  have he : -(i.2.val : ℤ) + ((scrollDegree i.1 : ℤ) - 1) =
      (-1 : ℤ) + ((scrollDegree i.1 - i.2.val : ℕ) : ℤ) := by omega
  rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
    ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
  rw [he]

private abbrev cMap : ℂ →+* MvPolynomial (Fin 5) overlapBase := MvPolynomial.C.comp LaurentPolynomial.C

private theorem finite_const (a : ℂ) : finiteScrollOverlap (MvPolynomial.C a) = cMap a := by
  change coordinateScaleGraded finiteCoordinateScales
    (invertBase (baseChange (scrollChartHom false (MvPolynomial.map Polynomial.C (C a))))) = _
  simp [cMap, baseInversion]

private theorem infinity_const (a : ℂ) : infinityScrollOverlap (MvPolynomial.C a) = cMap a := by
  change baseChange (scrollChartHom true (MvPolynomial.map Polynomial.C (C a))) = _
  simp [cMap]

set_option backward.isDefEq.respectTransparency true in
theorem scrollOverlap_homogeneous (d : ℕ) (f : MvPolynomial (Fin 11) ℂ) (hf : f.IsHomogeneous d) :
    finiteScrollOverlap f =
      (C (σ := Fin 5) (LaurentPolynomial.T (R := ℂ) (-1))) ^ d * infinityScrollOverlap f := by
  let w (k : Fin 11) : MvPolynomial (Fin 5) overlapBase := infinityScrollOverlap (X k)
  let c : MvPolynomial (Fin 5) overlapBase := C (LaurentPolynomial.T (-1))
  have hFin : finiteScrollOverlap.toRingHom =
      eval₂Hom cMap (fun k => c * w k) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [eval₂Hom_C]
      exact finite_const a
    · intro k
      rw [eval₂Hom_X']
      exact finite_X k
  have hInf : infinityScrollOverlap.toRingHom = eval₂Hom cMap w := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [eval₂Hom_C]
      exact infinity_const a
    · intro k
      rw [eval₂Hom_X']
      rfl
  change finiteScrollOverlap.toRingHom f = c ^ d * infinityScrollOverlap.toRingHom f
  rw [hFin, hInf]
  exact eval₂_mul_of_isHomogeneous hf cMap _ w

#print axioms scrollOverlap_homogeneous

end
end MumfordUpstream.CubicAmbientScroll
