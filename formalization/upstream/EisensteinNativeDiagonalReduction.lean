import MumfordUpstream.CyclicPeriodBranchDeckOrbit
import MumfordUpstream.CyclicPeriodIntersectionDeck

/-! Only the first two native deck translates enter the primitive
opposite-character diagonal on the compact Eisenstein curve. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Finset Module Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.EvaluationNaturality
open scoped TensorProduct

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

variable (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

private abbrev b := CoverType.eisenstein
private abbrev V := compactPeriodVariety b p hp
private abbrev X := schemePointSpace (compactPeriodOver b p hp)
private abbrev H := compactPeriodRationalH1 b p hp
private abbrev D := compactPeriodPositiveDeck b p hp

theorem compactEisensteinCurveIntersection_swap (x y : H p hp) :
    compactPeriodCurveIntersection b p hp x y = -compactPeriodCurveIntersection b p hp y x := by
  let F := compactPeriodCurveDuality b p hp
  obtain ⟨u,rfl⟩ := F.toLinearEquiv.surjective x
  obtain ⟨v,rfl⟩ := F.toLinearEquiv.surjective y
  change compactPeriodCurveIntersection b p hp ((compactPeriodCurveDuality b p hp).hom u)
      ((compactPeriodCurveDuality b p hp).hom v) =
    -compactPeriodCurveIntersection b p hp ((compactPeriodCurveDuality b p hp).hom v)
      ((compactPeriodCurveDuality b p hp).hom u)
  rw [compactPeriodCurveIntersection_dual_cup,compactPeriodCurveIntersection_dual_cup]
  have h := OAI.AlgebraicTopology.Products.CupGradedCommutativity.singularCohomologyCup_graded_comm
    (OAI.AlgebraicGeometry.Betti.Scheme.schemePointSpace (V p hp).toOver) (R := ℚ) v u
  simp only [show (1 : ℕ) * 1 = 1 from rfl, pow_one, neg_smul, one_smul,
    OAI.AlgebraicTopology.Products.CupCohomologyAlgebra.cohomologyCast, LinearMap.id_apply] at h
  have he := congrArg (compactPeriodRationalTopTrace b p hp) h
  rw [map_neg] at he
  exact he

private theorem eisensteinPositiveDeck_zero : D p hp 0 = 𝟙 (X p hp) := by
  let i : IncidenceIndex := .inl 0
  have h := compactPeriodPositiveDeck_of_local b p hp i 0
  rw [mul_zero,stabilizerDeck_zero] at h
  exact h

private theorem eisensteinPositiveDeck_six : D p hp 6 = 𝟙 (X p hp) :=
  (compactPeriodPositiveDeck_mod b p hp 6).trans (eisensteinPositiveDeck_zero p hp)

private abbrev C (x : H p hp) (n : ℕ) := compactPeriodCurveIntersection b p hp x
  (singularHomologyPushforward (R := ℚ) (D p hp n) 1 x)

private theorem eisenstein_native_diagonal_opposite (v : H p hp) (n k : ℕ) (hn : n+k=6) :
    C p hp v n = -C p hp v k := by
  let T (n : ℕ) := singularHomologyPushforward (R := ℚ) (D p hp n) 1
  have hD : D p hp n ≫ D p hp k = 𝟙 (X p hp) := by
    exact (compactPeriodPositiveDeck_add b p hp n k).symm.trans
      ((congrArg (D p hp) hn).trans (eisensteinPositiveDeck_six p hp))
  let F := TopCat.toSSet ⋙ ((SSet.chainComplexFunctor (ModuleCat ℚ)).obj (ModuleCat.of ℚ ℚ)) ⋙
    HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) 1
  have hI : T k (T n v) = v := by
    change F.map (D p hp k) (F.map (D p hp n) v) = v
    rw [← ConcreteCategory.comp_apply,← F.map_comp,hD,F.map_id,ConcreteCategory.id_apply]
  have hEq := compactPeriodCurveIntersection_deck b p hp (positivePrimitiveDeckRoot b ^ k)
    (by rw [pow_right_comm,(positivePrimitiveDeckRoot_isPrimitive b).pow_eq_one,one_pow]) v (T n v)
  change compactPeriodCurveIntersection b p hp (T k v) (T k (T n v)) = C p hp v n at hEq
  rw [hI] at hEq
  exact hEq.symm.trans (compactEisensteinCurveIntersection_swap p hp (T k v) v)

/-- The actual Eisenstein diagonal is determined by the two ordinary
intersections with the first and second positive deck translates. -/
theorem compactEisensteinProjectedDiagonal_eq_two_rational_pairings
    (K : Subfield ℂ) (z : K) (hZ : z^2-z+1=0) (v : H p hp) :
    let ζ := positivePrimitiveDeckRoot b
    let hζ := (positivePrimitiveDeckRoot_isPrimitive b).pow_eq_one
    let B := (compactPeriodCurveIntersectionForm b p hp).baseChange K
    B (compactPeriodHomologyCharacterProjection K b p hp ζ hζ z⁻¹ ((1:K) ⊗ₜ[ℚ] v))
      (compactPeriodHomologyCharacterProjection K b p hp ζ hζ z ((1:K) ⊗ₜ[ℚ] v)) =
      (2*z-1)/6 * (algebraMap ℚ K (C p hp v 1) + algebraMap ℚ K (C p hp v 2)) := by
  intro ζ hζ B
  have hz₃ : z^3 = -1 := by linear_combination (z+1)*hZ
  have hz₄ : z^4 = -z := by calc
    _ = z^3*z := by ring
    _ = _ := by rw [hz₃]; ring
  have hz₅ : z^5 = 1-z := by calc
    _ = z^3*z^2 := by ring
    _ = _ := by rw [hz₃]; linear_combination -hZ
  have hz₆ : z⁻¹^b.coverDegree = 1 := by
    change z⁻¹^6 = 1
    rw [inv_pow,show z^6 = (z^3)^2 by ring,hz₃]
    norm_num
  have h0 : C p hp v 0 = 0 := by
    have h : singularHomologyPushforward (R := ℚ) (D p hp 0) 1 v = v := by
      rw [eisensteinPositiveDeck_zero]
      let F := TopCat.toSSet ⋙ ((SSet.chainComplexFunctor (ModuleCat ℚ)).obj (ModuleCat.of ℚ ℚ)) ⋙
        HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) 1
      change F.map (𝟙 (X p hp)) v = v
      rw [F.map_id,ConcreteCategory.id_apply]
    change compactPeriodCurveIntersection b p hp v _ = _
    rw [h]
    have hs := compactEisensteinCurveIntersection_swap p hp v v
    linarith
  have h3 : C p hp v 3 = 0 := by
    have h := eisenstein_native_diagonal_opposite p hp v 3 3 rfl
    linarith
  have h4 := eisenstein_native_diagonal_opposite p hp v 4 2 rfl
  have h5 := eisenstein_native_diagonal_opposite p hp v 5 1 rfl
  have h := compactPeriodProjectedIntersection_opposite_rational b p hp ζ hζ K z⁻¹ hz₆ v v
  simp only [inv_inv] at h
  rw [h]
  change (6:K)⁻¹ • ∑ k ∈ range 6, z^k • algebraMap ℚ K (C p hp v k) = _
  norm_num [Finset.sum_range_succ,h0,h3,h4,h5,hz₃,hz₄,hz₅,Algebra.smul_def]
  linear_combination (C p hp v 2 : K)*hZ/6

#print axioms compactEisensteinProjectedDiagonal_eq_two_rational_pairings

end

end MumfordUpstream.CyclicPeriodCompactCurve
