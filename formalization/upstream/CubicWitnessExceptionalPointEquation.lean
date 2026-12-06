import MumfordUpstream.CubicWitnessToricBoundary
import Mumford.CubicToricReducedBoundary
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! The exceptional equation and its unit factor at a point of a Newton chart. -/

namespace MumfordUpstream.CubicAmbientTopology

open MvPolynomial Mumford.Cubic Mumford.Cubic.Toric

noncomputable section
set_option maxHeartbeats 1400000

abbrev pointBoundaryEquation (A : Type) [CommRing A] [Algebra ChartPolynomials A]
    (y : Fin 5 → ℂ) (E : Finset ↥(vanishingCoordinates y)) : A :=
  ∏ j ∈ E, algebraMap ChartPolynomials A (X j.val)

def exceptionalBoundaryThrough (a : Fin 29) (y : Fin 5 → ℂ) :
    Finset ↥(vanishingCoordinates y) :=
  Finset.univ.filter fun j => j.val ∈ chartExceptionalAxes a

def exceptionalBoundaryAway (a : Fin 29) (y : Fin 5 → ℂ) : ChartPolynomials :=
  ∏ j ∈ (chartExceptionalAxes a).filter (fun j => y j ≠ 0), X j

theorem exceptionalBoundaryAway_eval_ne_zero (a : Fin 29) (y : Fin 5 → ℂ) :
    eval y (exceptionalBoundaryAway a y) ≠ 0 := by
  classical
  rw [exceptionalBoundaryAway,map_prod,Finset.prod_ne_zero_iff]
  intro j hj
  simpa only [eval_X] using (Finset.mem_filter.mp hj).2

theorem chartExceptionalEquation_factor_through_point (a : Fin 29) (y : Fin 5 → ℂ) :
    chartExceptionalEquation a =
      exceptionalBoundaryAway a y * pointBoundaryEquation ChartPolynomials y (exceptionalBoundaryThrough a y) := by
  classical
  let V := vanishingCoordinates y
  let m : ↥V ↪ Fin 5 := ⟨Subtype.val,Subtype.val_injective⟩
  have h : (exceptionalBoundaryThrough a y).map m =
      (chartExceptionalAxes a).filter (fun j => y j = 0) := by
    ext j
    constructor
    · rintro h
      obtain ⟨k,hk,hj⟩ := Finset.mem_map.mp h
      exact Finset.mem_filter.mpr ⟨hj ▸ (Finset.mem_filter.mp hk).2,
        hj ▸ (mem_vanishingCoordinates y k.val).mp k.property⟩
    · intro hj
      obtain ⟨ha,hy⟩ := Finset.mem_filter.mp hj
      let k : ↥V := ⟨j,(mem_vanishingCoordinates y j).mpr hy⟩
      exact Finset.mem_map.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,rfl⟩
  have hProd : pointBoundaryEquation ChartPolynomials y (exceptionalBoundaryThrough a y) =
      ∏ j ∈ (chartExceptionalAxes a).filter (fun j => y j = 0), X j := by
    rw [← h,Finset.prod_map]
    apply Finset.prod_congr rfl
    intro i _
    rfl
  rw [hProd,chartExceptionalEquation,exceptionalBoundaryAway]
  rw [← Finset.prod_filter_mul_prod_filter_not (chartExceptionalAxes a) (fun j => y j ≠ 0) (fun j => X j)]
  simp only [not_not]

theorem chartExceptionalEquation_algebraMap_factor_through_point (A : Type)
    [CommRing A] [Algebra ChartPolynomials A] (a : Fin 29) (y : Fin 5 → ℂ) :
    algebraMap ChartPolynomials A (chartExceptionalEquation a) =
      algebraMap ChartPolynomials A (exceptionalBoundaryAway a y) *
        pointBoundaryEquation A y (exceptionalBoundaryThrough a y) := by
  rw [chartExceptionalEquation_factor_through_point, map_mul]
  congr 1
  change algebraMap ChartPolynomials A (∏ j ∈ exceptionalBoundaryThrough a y, X j.val) = _
  rw [map_prod]

theorem chartExceptionalEquation_atPoint_unit_multiple (a : Fin 29) (y : Fin 5 → ℂ) :
    let R := Localization.AtPrime (chartPointIdeal y)
    ∃ u : Rˣ, algebraMap ChartPolynomials R (chartExceptionalEquation a) =
      u.val * pointBoundaryEquation R y (exceptionalBoundaryThrough a y) := by
  let R := Localization.AtPrime (chartPointIdeal y)
  let t := exceptionalBoundaryAway a y
  have h : t ∈ (chartPointIdeal y).primeCompl := exceptionalBoundaryAway_eval_ne_zero a y
  have hU : IsUnit (algebraMap ChartPolynomials R t) :=
    IsLocalization.map_units R (⟨t,h⟩ : (chartPointIdeal y).primeCompl)
  refine ⟨hU.unit,?_⟩
  rw [hU.unit_spec]
  exact chartExceptionalEquation_algebraMap_factor_through_point R a y

#print axioms chartExceptionalEquation_factor_through_point
#print axioms chartExceptionalEquation_atPoint_unit_multiple

end
end MumfordUpstream.CubicAmbientTopology
