import MumfordUpstream.CurveIntersectionBaseChange
import OAI.AlgebraicTopology.Cohomology.Singular.UniversalCoefficient

/-! Deck invariance and the opposite-character pairing in the actual
compact homology. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Module Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.EvaluationNaturality
open OAI.AlgebraicTopology.Duality.Poincare
open OAI.AlgebraicTopology.Products
open scoped TensorProduct

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
variable (ζ : ℂ) (hζ : ζ^b.coverDegree = 1)

private abbrev V := compactPeriodVariety b p hp
private abbrev X := schemePointSpace (compactPeriodOver b p hp)
private abbrev f := compactPeriodDeckPointMap b p hp ζ hζ
private abbrev D := compactPeriodRationalDeck b p hp ζ hζ

/-- The rational top homology of the algebraic compact curve is fixed
by the algebraic deck transformation. -/
theorem compactPeriodTopHomology_deck_id
    (z : (Evaluation.singularScalarChains (R := ℚ) (X b p hp)).homology 2) :
    singularHomologyPushforward (R := ℚ) (f b p hp ζ hζ) 2 z = z := by
  by_contra hn
  let T : Module.End ℚ ((Evaluation.singularScalarChains (R := ℚ) (X b p hp)).homology 2) :=
    (singularHomologyPushforward (R := ℚ) (f b p hp ζ hζ) 2).hom
  let w := T z - z
  have hw : w ≠ 0 := sub_ne_zero.mpr hn
  obtain ⟨L,hL⟩ := Module.Projective.exists_dual_ne_zero ℚ hw
  let c := (UniversalCoefficient.singularUniversalCoefficientEquiv (F := ℚ) (X b p hp) 2).symm L
  have he : Evaluation.singularEvaluation (ModuleCat.of ℚ ℚ) (X b p hp) 2 c = L :=
    (UniversalCoefficient.singularUniversalCoefficientEquiv (F := ℚ) (X b p hp) 2).apply_symm_apply L
  have ha := singularEvaluation_naturality (ModuleCat.of ℚ ℚ) (f b p hp ζ hζ) 2 c z
  rw [compactPeriodRationalH2_deck_id b p hp ζ hζ, he] at ha
  exact hL ((L.map_sub _ _).trans (sub_eq_zero.mpr ha.symm))

theorem compactPeriodCurveDuality_deck (x : (V b p hp).rationalCohomology 1) :
    singularHomologyPushforward (R := ℚ) (f b p hp ζ hζ) 1
      ((compactPeriodCurveDuality b p hp).hom (D b p hp ζ hζ x)) =
      (compactPeriodCurveDuality b p hp).hom x := by
  let d := (V b p hp).complexDimension
  let h : 1 + 1 = 2 * d := by dsimp [d]; rw [compactPeriod_complexDimension]
  let z := CompactMeaning.complexFundamentalClassInDegree d (M := (V b p hp).analyticSpace) 2 h
  let zQ := IntegralHomologyCoefficients.integralToScalarSingularHomology (R := ℚ) (X b p hp) 2 z
  change singularHomologyPushforward (R := ℚ) (f b p hp ζ hζ) 1
    (CapBoundary.singularCapHomology (X b p hp) 1 1
      (Functor.singularCohomologyPullback (ModuleCat.of ℚ ℚ) (f b p hp ζ hζ) 1 x) zQ) =
    CapBoundary.singularCapHomology (X b p hp) 1 1 x zQ
  have he := CapCompatibility.singularCapHomology_naturality (R := ℚ) (f b p hp ζ hζ) 1 1 x zQ
  exact he.trans (congrArg (CapBoundary.singularCapHomology (X b p hp) 1 1 x)
    (compactPeriodTopHomology_deck_id b p hp ζ hζ zQ))

private theorem compactPeriodRationalDeck_surjective :
    Function.Surjective (D b p hp ζ hζ) := by
  intro x
  let T := D b p hp ζ hζ
  refine ⟨(T^(b.coverDegree - 1)) x, ?_⟩
  have he : b.coverDegree - 1 + 1 = b.coverDegree :=
    Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr b.coverDegree_ne_zero)
  change T ((T^(b.coverDegree - 1)) x) = x
  rw [← End.mul_apply, ← pow_succ', he, compactPeriodRationalDeck_pow, End.one_apply]

theorem compactPeriodCurveIntersection_deck (u v : compactPeriodRationalH1 b p hp) :
    compactPeriodCurveIntersectionForm b p hp
      (singularHomologyPushforward (R := ℚ) (f b p hp ζ hζ) 1 u)
      (singularHomologyPushforward (R := ℚ) (f b p hp ζ hζ) 1 v) =
      compactPeriodCurveIntersectionForm b p hp u v := by
  let F := compactPeriodCurveDuality b p hp
  have hs : Function.Surjective (fun x => F.hom (D b p hp ζ hζ x)) :=
    (ConcreteCategory.bijective_of_isIso F.hom).2.comp (compactPeriodRationalDeck_surjective b p hp ζ hζ)
  obtain ⟨x, rfl⟩ := hs u
  obtain ⟨y, rfl⟩ := hs v
  dsimp only [F]
  simp only [compactPeriodCurveIntersectionForm_apply, compactPeriodCurveDuality_deck,
    compactPeriodCurveIntersection_dual_cup, compactPeriodRationalCup_deck]

private theorem bilinForm_baseChange_preserves_isometry {K W : Type*}
    [Field K] [Algebra ℚ K] [AddCommGroup W] [Module ℚ W]
    (B : LinearMap.BilinForm ℚ W) (T : Module.End ℚ W)
    (hT : ∀ x y, B (T x) (T y) = B x y) (u v : K ⊗[ℚ] W) :
    B.baseChange K (T.baseChange K u) (T.baseChange K v) = B.baseChange K u v := by
  induction u using TensorProduct.inductionOn with
  | add x y hx hy => simp [hx,hy]
  | tmul a x =>
    induction v using TensorProduct.inductionOn with
    | add y z hy hz => rw [map_add, map_add, hy, hz, map_add]
    | tmul c y => simp [hT]

theorem compactPeriodCurveIntersection_baseChange_deck (K : Subfield ℂ)
    (u v : compactPeriodScalarH1 K b p hp) :
    (compactPeriodCurveIntersectionForm b p hp).baseChange K
      (compactPeriodHomologyDeck K b p hp ζ hζ u) (compactPeriodHomologyDeck K b p hp ζ hζ v) =
      (compactPeriodCurveIntersectionForm b p hp).baseChange K u v :=
  bilinForm_baseChange_preserves_isometry _ _ (compactPeriodCurveIntersection_deck b p hp ζ hζ) u v

/-- In compact homology only opposite deck characters can pair. -/
theorem compactPeriodProjectedIntersection_eq_zero_of_character (K : Subfield ℂ)
    (z w : K) (hz : z^b.coverDegree = 1) (hw : w^b.coverDegree = 1)
    (hzw : z⁻¹ * w⁻¹ ≠ 1) (u v : compactPeriodScalarH1 K b p hp) :
    (compactPeriodCurveIntersectionForm b p hp).baseChange K
      (compactPeriodHomologyCharacterProjection K b p hp ζ hζ z u)
      (compactPeriodHomologyCharacterProjection K b p hp ζ hζ w v) = 0 := by
  let B := (compactPeriodCurveIntersectionForm b p hp).baseChange K
  let u' := compactPeriodHomologyCharacterProjection K b p hp ζ hζ z u
  let v' := compactPeriodHomologyCharacterProjection K b p hp ζ hζ w v
  have h := compactPeriodCurveIntersection_baseChange_deck b p hp ζ hζ K u' v'
  rw [show compactPeriodHomologyDeck K b p hp ζ hζ u' = z⁻¹ • u' from
      compactPeriodHomologyCharacterProjection_eigen K b p hp ζ hζ z hz u,
    show compactPeriodHomologyDeck K b p hp ζ hζ v' = w⁻¹ • v' from
      compactPeriodHomologyCharacterProjection_eigen K b p hp ζ hζ w hw v] at h
  change B (z⁻¹ • u') (w⁻¹ • v') = B u' v' at h
  rw [map_smul (B (z⁻¹ • u')), map_smul B, LinearMap.smul_apply,
    smul_smul, smul_eq_mul, mul_comm w⁻¹ z⁻¹] at h
  have he : (z⁻¹ * w⁻¹ - 1) * B u' v' = 0 := by rw [sub_mul, one_mul, h, sub_self]
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hzw)

/-- Only one average is needed in the intersection of two projected
cycles with opposite characters. This is an identity for the compact
Poincaré pairing on any two native cycle classes. -/
theorem compactPeriodProjectedIntersection_opposite (K : Subfield ℂ) (z : K)
    (hz : z^b.coverDegree = 1) (u v : compactPeriodScalarH1 K b p hp) :
    let B := (compactPeriodCurveIntersectionForm b p hp).baseChange K
    B (compactPeriodHomologyCharacterProjection K b p hp ζ hζ z u)
      (compactPeriodHomologyCharacterProjection K b p hp ζ hζ z⁻¹ v) =
      (b.coverDegree : K)⁻¹ • ∑ k ∈ Finset.range b.coverDegree, (z⁻¹)^k •
        B u ((compactPeriodHomologyDeck K b p hp ζ hζ ^ k) v) := by
  let B := (compactPeriodCurveIntersectionForm b p hp).baseChange K
  let T := compactPeriodHomologyDeck K b p hp ζ hζ
  let v' := compactPeriodHomologyCharacterProjection K b p hp ζ hζ z⁻¹ v
  have hz0 : z ≠ 0 := by
    intro he
    rw [he, zero_pow b.coverDegree_ne_zero] at hz
    exact zero_ne_one hz
  have hd : (b.coverDegree : K) ≠ 0 := Nat.cast_ne_zero.mpr b.coverDegree_ne_zero
  have hEigen : T v' = z • v' := by
    have hi : (z⁻¹)^b.coverDegree = 1 := by rw [inv_pow, hz, inv_one]
    simpa only [T, v', inv_inv] using
      compactPeriodHomologyCharacterProjection_eigen K b p hp ζ hζ z⁻¹ hi v
  have hStep (x : compactPeriodScalarH1 K b p hp) : B (T x) v' = z⁻¹ • B x v' := by
    have h := compactPeriodCurveIntersection_baseChange_deck b p hp ζ hζ K x v'
    change B (T x) (T v') = B x v' at h
    rw [hEigen, map_smul] at h
    rw [← h, inv_smul_smul₀ hz0]
  have hPow (k : ℕ) : B ((T^k) u) v' = (z⁻¹)^k • B u v' := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', End.mul_apply, hStep, ih, smul_smul, pow_succ']
  have hTerm (k : ℕ) : B (z^k • (T^k) u) v' = B u v' := by
    rw [map_smul B, LinearMap.smul_apply, hPow, smul_smul, ← mul_pow,
      mul_inv_cancel₀ hz0, one_pow, one_smul]
  have hLeft : B (compactPeriodHomologyCharacterProjection K b p hp ζ hζ z u) v' = B u v' := by
    rw [compactPeriodHomologyCharacterProjection_apply]
    change B ((b.coverDegree : K)⁻¹ • ∑ k ∈ Finset.range b.coverDegree, z^k • (T^k) u) v' = _
    rw [map_smul B, LinearMap.smul_apply, map_sum B, LinearMap.sum_apply]
    simp only [hTerm, Finset.sum_const, Finset.card_range,
      ← Nat.cast_smul_eq_nsmul K, inv_smul_smul₀ hd]
  change B (compactPeriodHomologyCharacterProjection K b p hp ζ hζ z u) v' = _
  rw [hLeft]
  simp only [v', compactPeriodHomologyCharacterProjection_apply, map_smul, map_sum, B, T]

/-- On two rational compact cycles, the opposite-character pairing is
an explicit sum of their ordinary rational intersections with deck
translates. Every intersection can therefore be computed locally with
rational relative chains. -/
theorem compactPeriodProjectedIntersection_opposite_rational (K : Subfield ℂ) (z : K)
    (hz : z^b.coverDegree = 1) (u v : compactPeriodRationalH1 b p hp) :
    (compactPeriodCurveIntersectionForm b p hp).baseChange K
      (compactPeriodHomologyCharacterProjection K b p hp ζ hζ z ((1 : K) ⊗ₜ[ℚ] u))
      (compactPeriodHomologyCharacterProjection K b p hp ζ hζ z⁻¹ ((1 : K) ⊗ₜ[ℚ] v)) =
    (b.coverDegree : K)⁻¹ • ∑ k ∈ Finset.range b.coverDegree, (z⁻¹)^k •
      algebraMap ℚ K (compactPeriodCurveIntersection b p hp u
        (singularHomologyPushforward (R := ℚ)
          (compactPeriodDeckPointMap b p hp (ζ^k) (by rw [pow_right_comm, hζ, one_pow])) 1 v)) := by
  rw [compactPeriodProjectedIntersection_opposite b p hp ζ hζ K z hz]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [compactPeriodHomologyDeck_pow]
  let d := compactPeriodDeckPointMap b p hp (ζ^k) (by rw [pow_right_comm, hζ, one_pow])
  let w := singularHomologyPushforward (R := ℚ) d 1 v
  change ((z⁻¹)^k • (compactPeriodCurveIntersectionForm b p hp).baseChange K
    ((1 : K) ⊗ₜ[ℚ] u) ((1 : K) ⊗ₜ[ℚ] w)) =
    (z⁻¹)^k • algebraMap ℚ K (compactPeriodCurveIntersection b p hp u w)
  simp only [LinearMap.BilinForm.baseChange_tmul, one_mul,
    compactPeriodCurveIntersectionForm_apply, Algebra.smul_def, mul_one]

#print axioms compactPeriodCurveDuality_deck
#print axioms compactPeriodCurveIntersection_baseChange_deck
#print axioms compactPeriodProjectedIntersection_eq_zero_of_character
#print axioms compactPeriodProjectedIntersection_opposite
#print axioms compactPeriodProjectedIntersection_opposite_rational

end

end MumfordUpstream.CyclicPeriodCompactCurve
