import MumfordUpstream.CubicAlgebraicDivisorCharts

/-! A point of an affine-base projective chart lies in its cubic
closed subscheme exactly when its homogeneous prime contains the cubic. -/

namespace MumfordUpstream.CubicAlgebraicDivisorCharts

open AlgebraicGeometry CategoryTheory HomogeneousIdeal MvPolynomial
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false

variable {B : Type} [CommRing B]

theorem cubicChartImmersion_mem_range (F : homogeneousSubmodule (Fin 5) B 3)
    (p : Proj (homogeneousSubmodule (Fin 5) B)) :
    p ∈ Set.range (cubicChartImmersion F) ↔ (F : MvPolynomial (Fin 5) B) ∈ p.asHomogeneousIdeal := by
  let I := cubicIdeal F
  let f := GradedQuotient.HomogeneousIdeal.quotientGradingHom I
  constructor
  · rintro ⟨q, rfl⟩
    change f (F : MvPolynomial (Fin 5) B) ∈ q.asHomogeneousIdeal
    have h : f (F : MvPolynomial (Fin 5) B) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    rw [h]
    exact Ideal.zero_mem q.asHomogeneousIdeal.toIdeal
  · intro h
    have hI : I.toIdeal ≤ p.asHomogeneousIdeal.toIdeal :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h)
    have hc : (p.asHomogeneousIdeal.map f).toIdeal.comap f.toRingHom = p.asHomogeneousIdeal.toIdeal :=
      Ideal.comap_map_mk hI
    have hp : (p.asHomogeneousIdeal.map f).toIdeal.IsPrime :=
      Ideal.isPrime_map_quotientMk_of_isPrime hI
    have hirr : ¬ HomogeneousIdeal.irrelevant (GradedQuotient.HomogeneousIdeal.quotientGrading I)
        ≤ p.asHomogeneousIdeal.map f := by
      intro hh
      apply p.not_irrelevant_le
      apply toIdeal_le_toIdeal_iff.mp
      refine MvPolynomialClosure.MvPolynomial.irrelevant_toIdeal_le_span_range_X.trans ?_
      apply Ideal.span_le.mpr
      rintro _ ⟨j, rfl⟩
      rw [← hc]
      apply hh
      exact HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.zero_lt_one
        (f.map_mem (MvPolynomial.isHomogeneous_X B j))
    let q : cubicChart F := ⟨p.asHomogeneousIdeal.map f, hp, hirr⟩
    refine ⟨q, ?_⟩
    apply ProjectiveSpectrum.ext
    exact HomogeneousIdeal.toIdeal_injective hc

#print axioms cubicChartImmersion_mem_range

end

end MumfordUpstream.CubicAlgebraicDivisorCharts
