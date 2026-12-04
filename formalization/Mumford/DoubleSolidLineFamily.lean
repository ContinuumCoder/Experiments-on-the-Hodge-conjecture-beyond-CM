import Mumford.DoubleSolidChartRationalLines

/-! The polynomial lines on a quartic double solid fit into a finite-type
parameter scheme with a universal evaluation on the affine chart. -/

namespace Mumford.DoubleSolid

open MvPolynomial Mumford.Cubic Mumford.CubicPlaneConfiguration
open scoped Polynomial

noncomputable section

set_option maxHeartbeats 2100000

abbrev QuarticLineParameter (p : Fin 4) := ChartCoordinate p ⊕ (BaseCoordinate p ⊕ Fin 2)
abbrev QuarticLineParameterPolynomial (p : Fin 4) := MvPolynomial (QuarticLineParameter p) ℂ

private def universalLineCoordinates (p : Fin 4) :
    ChartCoordinate p → (QuarticLineParameterPolynomial p)[X] :=
  quarticLineCoordinates p (X ∘ Sum.inl) (X ∘ Sum.inr ∘ Sum.inl)
    (X (.inr (.inr 0))) (X (.inr (.inr 1)))

private def substitutedEquation {p : Fin 4} (F : MvPolynomial (ChartCoordinate p) ℂ) :
    (QuarticLineParameterPolynomial p)[X] :=
  eval₂Hom (Polynomial.C.comp C) (universalLineCoordinates p) F

private def lineParameterIdeal {p : Fin 4} (F : MvPolynomial (ChartCoordinate p) ℂ) :
    Ideal (QuarticLineParameterPolynomial p) :=
  Ideal.span (Set.range (substitutedEquation F).coeff)

/-- This ring parameterizes the polynomial maps before the zero-direction
locus is removed. -/
abbrev QuarticLineParameterRing {p : Fin 4} (F : MvPolynomial (ChartCoordinate p) ℂ) :=
  QuarticLineParameterPolynomial p ⧸ lineParameterIdeal F

/-- Evaluating the universal polynomial line gives an algebraic map
from the line over its parameter ring to the actual double-solid chart. -/
def universalChartLine {p : Fin 4} (F : MvPolynomial (ChartCoordinate p) ℂ) :
    HypersurfaceAlgebra F →+* (QuarticLineParameterRing F)[X] := by
  let q := Ideal.Quotient.mk (lineParameterIdeal F)
  let E := (Polynomial.mapRingHom q).comp (eval₂Hom (Polynomial.C.comp C) (universalLineCoordinates p))
  have h : Ideal.span (Set.range fun _ : Unit => F) ≤ RingHom.ker E := by
    apply Ideal.span_le.mpr
    rintro _ ⟨_,rfl⟩
    change (substitutedEquation F).map q = 0
    ext j
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self j))
  exact Ideal.Quotient.lift _ E h

private theorem universalChartLine_X {p : Fin 4} (F : MvPolynomial (ChartCoordinate p) ℂ)
    (j : ChartCoordinate p) :
    universalChartLine F (Ideal.Quotient.mk _ (X j)) =
      (universalLineCoordinates p j).map (Ideal.Quotient.mk (lineParameterIdeal F)) := by
  change Polynomial.mapRingHom _ (eval₂Hom (Polynomial.C.comp C) (universalLineCoordinates p) (X j)) = _
  rw [eval₂Hom_X']
  rfl

private theorem universalChartLine_C {p : Fin 4} (F : MvPolynomial (ChartCoordinate p) ℂ)
    (z : ℂ) :
    universalChartLine F (Ideal.Quotient.mk _ (C z)) =
      Polynomial.C (Ideal.Quotient.mk (lineParameterIdeal F) (C z)) := by
  change Polynomial.mapRingHom _ (eval₂Hom (Polynomial.C.comp C) (universalLineCoordinates p) (C z)) = _
  rw [eval₂Hom_C, RingHom.comp_apply]
  exact Polynomial.map_C _

private theorem specializedEquation {p : Fin 4} (F : MvPolynomial (ChartCoordinate p) ℂ)
    (y : ChartCoordinate p → ℂ) (v : BaseCoordinate p → ℂ) (u w : ℂ) :
    let θ : QuarticLineParameter p → ℂ := Sum.elim y (Sum.elim v ![u,w])
    (substitutedEquation F).map (eval θ) =
      eval₂Hom Polynomial.C (quarticLineCoordinates p y v u w) F := by
  intro θ
  let φ := (Polynomial.mapRingHom (eval θ)).comp (eval₂Hom (Polynomial.C.comp C) (universalLineCoordinates p))
  let ψ := eval₂Hom Polynomial.C (quarticLineCoordinates p y v u w)
  have h : φ = ψ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [φ,ψ]
    · intro i
      cases i <;> simp [φ,ψ,universalLineCoordinates,quarticLineCoordinates,θ]
  exact DFunLike.congr_fun h F

/-- Every unramified point is the value at zero of the universal
polynomial line at a parameter with a nonzero direction. -/
theorem exists_chartLineParameter_over_unramified_point
    (s : IncidenceIndex → ℂ) (k l a : ℂ) (p : Fin 4) (e : BaseCoordinate p ≃ Fin 3)
    (y : ChartCoordinate p → ℂ) (hy : y none ≠ 0)
    (h : eval y (chartEquation p (branchQuarticPencil s k l) a) = 0) :
    let F := chartEquation p (branchQuarticPencil s k l) a
    ∃ (χ : QuarticLineParameterRing F →+* ℂ) (i : BaseCoordinate p),
      χ (Ideal.Quotient.mk _ (X (.inr (.inl i)))) ≠ 0 ∧
      (∀ c : ℂ, χ (Ideal.Quotient.mk _ (C c)) = c) ∧
      ∀ j : ChartCoordinate p,
        (universalChartLine F (Ideal.Quotient.mk _ (X j))).eval₂ χ 0 = y j := by
  intro F
  obtain ⟨v,u,w,hv,hE⟩ := exists_chartLineCoordinates_through_unramified_point s k l a p y e hy h
  let θ : QuarticLineParameter p → ℂ := Sum.elim y (Sum.elim v ![u,w])
  have hθ : (substitutedEquation F).map (eval θ) = 0 := (specializedEquation F y v u w).trans hE
  have hker : lineParameterIdeal F ≤ RingHom.ker (eval θ) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change eval θ ((substitutedEquation F).coeff j) = 0
    rw [← Polynomial.coeff_map, hθ, Polynomial.coeff_zero]
  let χ := Ideal.Quotient.lift (lineParameterIdeal F) (eval θ) hker
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  refine ⟨χ,i,?_,?_,?_⟩
  · change eval θ (X (.inr (.inl i))) ≠ 0
    simpa only [eval_X, θ, Sum.elim_inr, Sum.elim_inl, Pi.zero_apply] using hi
  · intro c
    change eval θ (C c) = c
    exact eval_C c
  · intro j
    rw [universalChartLine_X, Polynomial.eval₂_map,
      show χ.comp (Ideal.Quotient.mk (lineParameterIdeal F)) = eval θ from rfl]
    cases j <;> simp [universalLineCoordinates,quarticLineCoordinates,θ]

/-- On an integral fixed chart with a nonempty unramified locus, the
universal polynomial lines dominate the chart. This is stated as
injectivity of the map on its coordinate ring. -/
theorem universalChartLine_injective (s : IncidenceIndex → ℂ) (k l a : ℂ)
    (p : Fin 4) (e : BaseCoordinate p ≃ Fin 3) :
    let F := chartEquation p (branchQuarticPencil s k l) a
    ∀ [IsDomain (HypersurfaceAlgebra F)], Ideal.Quotient.mk _ (X none) ≠ (0 : HypersurfaceAlgebra F) →
      Function.Injective (universalChartLine F) := by
  intro F _ hw
  let I : Ideal (MvPolynomial (ChartCoordinate p) ℂ) := Ideal.span (Set.range fun _ : Unit => F)
  let q := Ideal.Quotient.mk I
  apply (injective_iff_map_eq_zero (f := universalChartLine F)).mpr
  intro b hb
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective b
  have hzero : X none * f ∈ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    intro y hy
    have hyF : eval y F = 0 := hy F (Ideal.subset_span ⟨(),rfl⟩)
    change eval y (X none * f) = 0
    rw [map_mul, eval_X]
    by_cases hy₀ : y none = 0
    · rw [hy₀,zero_mul]
    obtain ⟨χ,_,_,hC,hχ⟩ := exists_chartLineParameter_over_unramified_point s k l a p e y hy₀ hyF
    let E := (Polynomial.eval₂RingHom χ 0).comp ((universalChartLine F).comp q)
    have hE : E = eval y := by
      apply MvPolynomial.ringHom_ext
      · intro c
        change (universalChartLine F (q (C c))).eval₂ χ 0 = _
        rw [universalChartLine_C, Polynomial.eval₂_C]
        exact (hC c).trans (eval_C c).symm
      · intro j
        exact (hχ j).trans (eval_X (f := y) j).symm
    have hf : (eval y) f = 0 := by
      rw [← hE]
      change (universalChartLine F (q f)).eval₂ χ 0 = 0
      rw [show universalChartLine F (q f) = 0 from hb, Polynomial.eval₂_zero]
    rw [hf, mul_zero]
  obtain ⟨n,hn⟩ := Ideal.mem_radical_iff.mp hzero
  have hq : q (X none * f) ^ n = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hn
  have hm : q (X none * f) = 0 := isNilpotent_iff_eq_zero.mp ⟨n,hq⟩
  rw [map_mul] at hm
  exact (mul_eq_zero.mp hm).resolve_left hw

#print axioms universalChartLine
#print axioms exists_chartLineParameter_over_unramified_point
#print axioms universalChartLine_injective

end
end Mumford.DoubleSolid
