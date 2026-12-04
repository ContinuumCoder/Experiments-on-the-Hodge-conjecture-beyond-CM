import Mumford.CubicLogFrameRestriction
import Mumford.CubicLogMonomialRegularity
import Mumford.CubicToricZeroPoleFrame

/-! The polynomial regularity condition on the Newton chart agrees
with the coefficient bounds for native logarithmic four-forms. -/

namespace Mumford.Cubic.Toric

open KaehlerDifferential Module

noncomputable section
set_option maxHeartbeats 4500000

private abbrev P := MvPolynomial (Fin 5) ℂ

def chartBoundaryIndices (a : Fin 29) : Finset (Fin 5) :=
  Finset.univ.filter fun i => 5 ≤ ((chart a).point i).val

theorem newtonTorus_coordinate_isUnit (a : Fin 29) (i : Fin 5) :
    IsUnit (algebraMap P (NewtonChartTorus a) (MvPolynomial.X i)) :=
  etalePolynomialBoundary_isUnit (K := ℂ) (A := P) Finset.univ (Finset.mem_univ i)

def nativeMixedFourBasis (a : Fin 29) (E : Finset (Fin 5)) :
    Basis (Set.powersetCard (Fin 5) 4) (NewtonChartTorus a)
      (⋀[NewtonChartTorus a]^4 Ω[NewtonChartTorus a⁄ℂ]) :=
  etalePolynomialMixedWedgeBasis E (fun i _ => newtonTorus_coordinate_isUnit a i) 4

def outsideBoundaryScale (a : Fin 29) (E : Finset (Fin 5)) (j : Fin 5) :
    (NewtonChartTorus a)ˣ :=
  if j ∈ E then 1 else (torusCoordinateUnit a j)⁻¹

def omittedBoundaryOffset (E : Finset (Fin 5)) (i j : Fin 5) : ℤ :=
  if j ∉ E ∧ j ≠ i then -1 else 0

theorem torusBasis_mixed (a : Fin 29) (E : Finset (Fin 5)) :
    torusLogKaehlerBasis a =
      ((etalePolynomialKaehlerBasis (K := ℂ) (A := NewtonChartTorus a)).unitsSMul
        (etalePolynomialLogScale E (fun i _ => newtonTorus_coordinate_isUnit a i))).unitsSMul
        (outsideBoundaryScale a E) := by
  apply DFunLike.ext
  intro j
  simp only [torusLogKaehlerBasis,Basis.unitsSMul_apply,smul_smul]
  by_cases h : j ∈ E
  · simp [outsideBoundaryScale,etalePolynomialLogScale,h,newtonTorus_coordinate_isUnit,torusCoordinateUnit]
  · simp [outsideBoundaryScale,etalePolynomialLogScale,h]

private theorem outsideBoundaryScale_prod (a : Fin 29) (E : Finset (Fin 5)) (i : Fin 5) :
    (∏ j ∈ Finset.univ.erase i, (outsideBoundaryScale a E j).val) =
      torusLaurentMonomial a (omittedBoundaryOffset E i) := by
  unfold torusLaurentMonomial
  change _ = Units.coeHom _ (∏ j, torusCoordinateUnit a j ^ omittedBoundaryOffset E i j)
  rw [map_prod]
  trans ∏ j ∈ Finset.univ.erase i,
    Units.coeHom _ (torusCoordinateUnit a j ^ omittedBoundaryOffset E i j)
  · apply Finset.prod_congr rfl
    intro j hj
    have hji := (Finset.mem_erase.mp hj).1
    by_cases hE : j ∈ E
    · simp [outsideBoundaryScale,omittedBoundaryOffset,hE]
    · simp [outsideBoundaryScale,omittedBoundaryOffset,hE,hji]
  · apply Finset.prod_subset (Finset.erase_subset _ _)
    intro j _ hj
    have he : j = i := by simpa using hj
    subst j
    simp [omittedBoundaryOffset]

theorem torusFourWedge_mixed (a : Fin 29) (E : Finset (Fin 5)) (i : Fin 5) (u : Fin 5 → ℤ) :
    torusLaurentMonomial a u • (torusLogKaehlerBasis a).exteriorPower 4 (omittedFourIndex i) =
      torusLaurentMonomial a (u + omittedBoundaryOffset E i) •
        nativeMixedFourBasis a E (omittedFourIndex i) := by
  rw [torusBasis_mixed a E,unitsSMulFourWedge,outsideBoundaryScale_prod,smul_smul,
    ← torusLaurentMonomial_add]
  rfl

theorem nativeMixedFour_repr_torusMul (a : Fin 29) (E : Finset (Fin 5)) (i : Fin 5)
    (u : Fin 5 → ℤ) (v : ⋀[NewtonChartTorus a]^4 Ω[NewtonChartTorus a⁄ℂ]) :
    (nativeMixedFourBasis a E).repr (torusLaurentMonomial a u • v) (omittedFourIndex i) =
      torusLaurentMonomial a (u + omittedBoundaryOffset E i) *
        ((torusLogKaehlerBasis a).exteriorPower 4).repr v (omittedFourIndex i) := by
  let b := (torusLogKaehlerBasis a).exteriorPower 4
  let m := nativeMixedFourBasis a E
  let J := Equiv.ofBijective omittedFourIndex omittedFourIndex_bijective
  let c (s : Set.powersetCard (Fin 5) 4) := torusLaurentMonomial a (u + omittedBoundaryOffset E (J.symm s))
  have hFrame (s : Set.powersetCard (Fin 5) 4) :
      torusLaurentMonomial a u • b s = c s • m s := by
    obtain ⟨j,rfl⟩ := J.surjective s
    simpa [b,m,c,J] using torusFourWedge_mixed a E j u
  have hv : torusLaurentMonomial a u • v =
      ∑ s, (b.repr v s * c s) • m s := by
    conv_lhs => rw [← b.sum_repr v,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [smul_comm,hFrame,smul_smul]
  change m.repr (torusLaurentMonomial a u • v) (omittedFourIndex i) = _
  rw [hv]
  simp only [map_sum,Finsupp.finsetSum_apply,map_smul,Finsupp.smul_apply,Basis.repr_self,
    Finsupp.single_apply,smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp [b,c,J,mul_comm]

/-- In the actual mixed Kähler frame, a torus monomial extends across a
boundary coordinate with exponent zero only when that coordinate is
exceptional or its differential is omitted. -/
theorem torusFourWedge_regular_iff (a : Fin 29) (E : Finset (Fin 5)) (i : Fin 5) (u : Fin 5 → ℤ) :
    torusLaurentMonomial a u • (torusLogKaehlerBasis a).exteriorPower 4 (omittedFourIndex i) ∈
      Submodule.span P (Set.range (nativeMixedFourBasis a E)) ↔
        ∀ j, (if j ∉ E ∧ j ≠ i then 1 else 0 : ℤ) ≤ u j := by
  rw [torusFourWedge_mixed,mem_frameLattice_iff]
  let w := torusLaurentMonomial a (u + omittedBoundaryOffset E i)
  have hCoeff :
      (∀ s, (nativeMixedFourBasis a E).repr (w • nativeMixedFourBasis a E (omittedFourIndex i)) s ∈
        Set.range (algebraMap P (NewtonChartTorus a))) ↔ w ∈ Set.range (algebraMap P (NewtonChartTorus a)) := by
    constructor
    · intro h
      simpa using h (omittedFourIndex i)
    · intro h s
      by_cases hs : s = omittedFourIndex i
      · subst s
        simpa using h
      · simpa [Finsupp.single_apply,Ne.symm hs] using
          (⟨0, map_zero (algebraMap P (NewtonChartTorus a))⟩ :
            (0 : NewtonChartTorus a) ∈ Set.range (algebraMap P (NewtonChartTorus a)))
  change ((∀ s, (nativeMixedFourBasis a E).repr
        (w • nativeMixedFourBasis a E (omittedFourIndex i)) s ∈
          Set.range (algebraMap P (NewtonChartTorus a))) ↔ _)
  rw [hCoeff,torusLaurentMonomial_mem_polynomial_iff]
  apply forall_congr'
  intro j
  change (0 ≤ u j + omittedBoundaryOffset E i j) ↔ _
  unfold omittedBoundaryOffset
  split <;> omega

#print axioms torusFourWedge_regular_iff

end
end Mumford.Cubic.Toric
