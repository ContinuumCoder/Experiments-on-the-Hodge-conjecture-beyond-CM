import MumfordUpstream.CyclicPeriodPrimitiveNormClass
import MumfordUpstream.CyclicPeriodCupNaturality
import MumfordUpstream.CyclicPeriodConnected
import MumfordUpstream.IntegralProjectiveAlgebraicFilteredImage
import OAI.AlgebraicGeometry.HodgeConjecture.TopTrace

/-! The literal rational cup pairing of the compact curve, restricted to
the primitive projector image, and the adjoint of its deck generator. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Module Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.KahlerTopTrace.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.BettiConjugation.CM.Construction
open OAI.AlgebraicGeometry.HodgeConjecture.TopTrace.CM.SurfaceConstruction
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Products.CupCohomology
open OAI.AlgebraicTopology.Products.CupCohomologyAlgebra
open OAI.AlgebraicTopology.Kunneth.CupPullbackSingular.Construction.CupPullback
open MumfordUpstream.IntegralProjectiveAlgebraicFilteredImage

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

private abbrev V := compactPeriodVariety b p hp
private abbrev X := schemePointSpace (V b p hp).toOver

private theorem compactPeriodComplexH2_finrank : finrank ℂ ((V b p hp).complexCohomology 2) = 1 := by
  let C := V b p hp
  let : PathConnectedSpace C.analyticSpace := compactPeriodPoints_pathConnectedSpace b p hp
  have h := rationalTop_finrank C
  rw [show C.complexDimension = 1 from compactPeriod_complexDimension b p hp] at h
  let : FiniteDimensional ℚ (C.rationalCohomology 2) := rationalCohomology_finiteDimensional C 2
  rw [← (bettiComplexificationEquiv C 2).finrank_eq]
  exact (Module.finrank_baseChange (R := ℂ) (S := ℚ) (M' := C.rationalCohomology 2)).trans h

variable (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1)

private abbrev f := schemeComplexPointsFunctor.map (compactPeriodDeckOver b p hp ζ hζ).hom
private abbrev P := compactPeriodRationalPrimitiveProjector b p hp ζ hζ
private abbrev D := compactPeriodPrimitiveDeck b p hp ζ hζ

/-- The native deck transformation fixes the actual top Betti group. A
nonzero holomorphic eigenclass and its conjugate supply one fixed generator. -/
theorem compactPeriodComplexH2_deck_id (v : (V b p hp).complexCohomology 2) :
    Functor.singularCohomologyPullback (ModuleCat.of ℂ ℂ) (f b p hp ζ hζ) 2 v = v := by
  let C := V b p hp
  let X := X b p hp
  let j := Chains.singularCohomologyRestrictScalarsIso (algebraMap ℚ ℂ) (ModuleCat.of ℂ ℂ) X 1
  obtain ⟨a, ha, hF, hdeck, _⟩ := exists_compactFirstInverseDeckHodgeClass b p hp
  let α : C.complexCohomology 1 := j.toLinearEquiv a
  have hα : α ≠ 0 := by
    intro h
    apply ha
    exact j.toLinearEquiv.injective (h.trans (map_zero j.toLinearEquiv).symm)
  have hH : α ∈ C.pureBettiSubspace 1 0 := by
    exact integralProjectiveBetti_H1_targetFiltration_le_pure C hF
  let G : X ⟶ X := f b p hp ζ hζ
  let F := Functor.singularCohomologyPullback (ModuleCat.of ℂ ℂ) G 1
  let J := conjugateBettiH1 C
  let t := singularCohomologyCup (R := ℂ) X 1 1 α (J α)
  have ht : t ≠ 0 := by
    have h := compactPeriodCupForm_positive b p hp α hH hα
    unfold compactPeriodCupForm at h
    rw [complexH1TopCup_at_zero C] at h
    change 0 < (Complex.I * fubiniStudyTopTrace C 0 t).re at h
    intro hz
    simp [hz] at h
  have hFα : F α = ζ⁻¹ • α := hdeck ζ hζ
  have hFJ : F (J α) = star (ζ⁻¹) • J α := by
    have h : J (F α) = F (J α) := conjugateBettiH1_of_continuous_pullback C C G α
    rw [hFα, map_smulₛₗ] at h
    exact h.symm
  have hscalar : (ζ⁻¹ : ℂ) * star (ζ⁻¹ : ℂ) = 1 := by
    have hz : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζ b.coverDegree_ne_zero
    simpa [norm_inv, hz] using Complex.mul_conj' (ζ⁻¹)
  have htFixed : Functor.singularCohomologyPullback (ModuleCat.of ℂ ℂ) (f b p hp ζ hζ) 2 t = t := by
    let U := singularCohomologyCup (R := ℂ) X 1 1
    have hCup : Functor.singularCohomologyPullback (ModuleCat.of ℂ ℂ) G 2 t = U (F α) (F (J α)) :=
      singularCohomologyCup_pullback (R := ℂ) G 1 1 α (J α)
    have hLeft : U (ζ⁻¹ • α) = ζ⁻¹ • U α := map_smul U _ _
    rw [hFα, hFJ, hLeft, LinearMap.smul_apply, map_smul, smul_smul, hscalar, one_smul] at hCup
    exact hCup
  obtain ⟨c,rfl⟩ := (finrank_eq_one_iff_of_nonzero' t ht).mp (compactPeriodComplexH2_finrank b p hp) v
  rw [map_smul, htFixed]

theorem compactPeriodRationalH2_deck_id (v : (V b p hp).rationalCohomology 2) :
    Functor.singularCohomologyPullback (ModuleCat.of ℚ ℚ) (f b p hp ζ hζ) 2 v = v := by
  let C := V b p hp
  apply C.rationalCohomologyInclusion_injective 2
  have h := ConcreteCategory.congr_hom (RationalComplex.rationalToComplexCohomology_naturality (f b p hp ζ hζ) 2) v
  change C.rationalCohomologyInclusion 2
    (Functor.singularCohomologyPullback (ModuleCat.of ℚ ℚ) (f b p hp ζ hζ) 2 v) =
    Functor.singularCohomologyPullback (ModuleCat.of ℂ ℂ) (f b p hp ζ hζ) 2 (C.rationalCohomologyInclusion 2 v) at h
  rw [h, compactPeriodComplexH2_deck_id]

def compactPeriodRationalTopTrace : (V b p hp).rationalCohomology 2 →ₗ[ℚ] ℚ :=
  (rationalTopEvaluation (V b p hp)).comp
    (cohomologyCast (TopCat.toSSet.obj (X b p hp)) (ModuleCat.of ℚ ℚ)
      (by rw [compactPeriod_complexDimension] : 2 = 2 * (V b p hp).complexDimension))

/-- Cup product followed by rational evaluation on the compact curve's
fundamental class. -/
def compactPeriodRationalCup : LinearMap.BilinForm ℚ ((V b p hp).rationalCohomology 1) :=
  (singularCohomologyCup (R := ℚ) (X b p hp) 1 1).compr₂ (compactPeriodRationalTopTrace b p hp)

/-- Poincaré evaluation of the ordinary cup product of two classes in
the very same rational primitive projector image. -/
def compactPrimitiveRationalCup : LinearMap.BilinForm ℚ (P b p hp ζ hζ).range :=
  (compactPeriodRationalCup b p hp).compl₁₂
    (P b p hp ζ hζ).range.subtype (P b p hp ζ hζ).range.subtype

theorem compactPeriodRationalCup_deck (x y : (V b p hp).rationalCohomology 1) :
    compactPeriodRationalCup b p hp (compactPeriodRationalDeck b p hp ζ hζ x)
      (compactPeriodRationalDeck b p hp ζ hζ y) = compactPeriodRationalCup b p hp x y := by
  let G : X b p hp ⟶ X b p hp := f b p hp ζ hζ
  let F := Functor.singularCohomologyPullback (ModuleCat.of ℚ ℚ) G 1
  let U := singularCohomologyCup (R := ℚ) (X b p hp) 1 1
  let t := U x y
  have hCup : Functor.singularCohomologyPullback (ModuleCat.of ℚ ℚ) G 2 t = U (F x) (F y) :=
    singularCohomologyCup_pullback (R := ℚ) G 1 1 x y
  change compactPeriodRationalTopTrace b p hp (U (F x) (F y)) = compactPeriodRationalTopTrace b p hp t
  exact congrArg (compactPeriodRationalTopTrace b p hp) (hCup.symm.trans (compactPeriodRationalH2_deck_id b p hp ζ hζ t))

theorem compactPrimitiveRationalCup_deck (x y : (P b p hp ζ hζ).range) :
    compactPrimitiveRationalCup b p hp ζ hζ (D b p hp ζ hζ x) (D b p hp ζ hζ y) =
      compactPrimitiveRationalCup b p hp ζ hζ x y :=
  compactPeriodRationalCup_deck b p hp ζ hζ x.val y.val

#print axioms compactPeriodComplexH2_deck_id
#print axioms compactPeriodRationalH2_deck_id
#print axioms compactPrimitiveRationalCup_deck

end

end MumfordUpstream.CyclicPeriodCompactCurve
