import MumfordUpstream.CubicCertifiedFixedCompactPeriodRatios
import MumfordUpstream.CyclicPeriodBettiCharacterBound
import MumfordUpstream.CyclicPeriodHomologyCharacter
import OAI.AlgebraicGeometry.ComplexPoints.Analytic.ProjectiveCharts

/-! The normalized periods in the affine chart of the projectivized
primitive Betti eigenspace. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory Set Module Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.CyclicPeriodField
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.CohomologyBaseChange.CM
open OAI.AlgebraicTopology.Cohomology.Singular
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private def affinePeriodVector (v : Fin 5 → ℂ) : Fin 6 → ℂ := Fin.cons 1 v

private theorem range_eq_top_of_open_affine_periods {M : Type*} [AddCommGroup M] [Module ℂ M]
    (f : M →ₗ[ℂ] (Fin 6 → ℂ)) (U : Set (Fin 5 → ℂ)) (hU : IsOpen U) (hne : U.Nonempty)
    (h : ∀ y ∈ U, affinePeriodVector y ∈ f.range) : f.range = ⊤ := by
  classical
  obtain ⟨y, hy⟩ := hne
  have hSucc (i : Fin 5) : Pi.single i.succ (1 : ℂ) ∈ f.range := by
    let k (t : ℂ) : Fin 5 → ℂ := y + t • Pi.single i 1
    have hk : Continuous k := continuous_const.add (continuous_id.smul continuous_const)
    have hk₀ : (0 : ℂ) ∈ k ⁻¹' U := by simpa [k] using hy
    obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp ((hU.preimage hk).mem_nhds hk₀)
    let t : ℂ := (r / 2 : ℝ)
    have ht₀ : t ≠ 0 := by
      change ((r / 2 : ℝ) : ℂ) ≠ 0
      exact Complex.ofReal_ne_zero.mpr (by positivity)
    have ht : t ∈ Metric.ball 0 r := by
      rw [Metric.mem_ball, dist_zero_right]
      change ‖((r / 2 : ℝ) : ℂ)‖ < r
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    have hs : affinePeriodVector (k t) - affinePeriodVector y = t • Pi.single i.succ (1 : ℂ) := by
      funext j
      refine Fin.cases ?_ ?_ j
      · simp [affinePeriodVector, Ne.symm (Fin.succ_ne_zero i)]
      · intro j
        by_cases hj : j = i <;> simp [affinePeriodVector, k, hj]
    have hp := f.range.sub_mem (h (k t) (hBall ht)) (h y hy)
    rw [hs] at hp
    simpa only [smul_smul, inv_mul_cancel₀ ht₀, one_smul] using f.range.smul_mem t⁻¹ hp
  have hZero : Pi.single (0 : Fin 6) (1 : ℂ) ∈ f.range := by
    have hSum : affinePeriodVector y - (∑ i : Fin 5, y i • Pi.single i.succ (1 : ℂ)) = Pi.single 0 1 := by
      funext j
      refine Fin.cases ?_ ?_ j
      · simp [affinePeriodVector, Finset.sum_apply, Ne.symm (Fin.succ_ne_zero _)]
      · intro j
        simp [affinePeriodVector, Finset.sum_apply, Pi.single_apply]
    rw [← hSum]
    exact f.range.sub_mem (h y hy) (f.range.sum_mem fun i _ => f.range.smul_mem _ (hSucc i))
  apply top_unique
  intro x _
  let b := Pi.basisFun ℂ (Fin 6)
  have hb (i : Fin 6) : b i ∈ f.range := by
    have h' : Pi.single i (1 : ℂ) ∈ f.range := Fin.cases hZero hSucc i
    simpa only [b, Pi.basisFun_apply] using h'
  rw [← b.sum_equivFun x]
  exact f.range.sum_mem (fun i _ => f.range.smul_mem _ (hb i))

private theorem affinePeriodVector_eq_normalization (v : Fin 6 → ℂ) (h₀ : v 0 ≠ 0) (y : Fin 5 → ℂ)
    (h : normalizedPeriodRatios (fun (_ : Fin 5 → ℂ) i => v i) 0 = y) :
    affinePeriodVector y = (v 0)⁻¹ • v := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp [affinePeriodVector, inv_mul_cancel₀ h₀]
  · intro j
    change y j = _
    have h' : v j.succ / v 0 = y j := congrFun h j
    rw [← h', div_eq_mul_inv]
    exact mul_comm _ _

private theorem linearEquiv_of_open_projective_ratios {M : Type*} [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M] (f : M →ₗ[ℂ] (Fin 6 → ℂ)) (hRank : finrank ℂ M ≤ 6)
    (U : Set (Fin 5 → ℂ)) (ho : IsOpen U) (hne : U.Nonempty)
    (h : ∀ y ∈ U, ∃ v : M, f v 0 ≠ 0 ∧ normalizedPeriodRatios (fun (_ : Fin 5 → ℂ) i => f v i) 0 = y) :
    ∃ e : M ≃ₗ[ℂ] (Fin 6 → ℂ), e.toLinearMap = f := by
  have hS : Function.Surjective f := LinearMap.range_eq_top.mp (range_eq_top_of_open_affine_periods f U ho hne
    (fun y hy => by
      obtain ⟨v, hv, hvy⟩ := h y hy
      exact ⟨(f v 0)⁻¹ • v, by rw [map_smul, affinePeriodVector_eq_normalization (f v) hv y hvy]⟩))
  have hN : finrank ℂ (Fin 6 → ℂ) = 6 := by simp
  have hLE : finrank ℂ M ≤ finrank ℂ (Fin 6 → ℂ) := by rw [hN]; exact hRank
  have hdim : finrank ℂ M = finrank ℂ (Fin 6 → ℂ) := le_antisymm hLE
    (LinearMap.finrank_le_finrank_of_surjective hS)
  have hI := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f) hdim).mpr hS
  exact ⟨LinearEquiv.ofBijective f ⟨hI, hS⟩, rfl⟩

/- The cohomology map below uses the original perfect rational evaluation
pairing, extended complex-linearly via the pinned comparison. -/

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

private abbrev P := schemePointSpace (compactPeriodOver b p hp)

def compactPeriodEvaluationCoordinates (v : Fin 6 → compactPeriodRationalH1 b p hp) :
    compactPeriodBettiH1 b p hp →ₗ[ℂ] (Fin 6 → ℂ) := by
  let X := compactPeriodVariety b p hp
  let : FiniteDimensional ℚ (Basic.singularCohomology (ModuleCat.of ℚ ℚ) (P b p hp) 1) :=
    rationalCohomology_finiteDimensional X 1
  let E := (bettiComplexificationEquiv X 1).symm.trans (complexifiedEvaluationEquiv (P b p hp) 1)
  exact { toFun := fun x i => E x (v i)
          map_add' := fun x y => by funext i; simp
          map_smul' := fun a x => by funext i; simp }

private theorem compactPeriodEvaluationCoordinates_apply (v : Fin 6 → compactPeriodRationalH1 b p hp)
    (α : Basic.singularCohomology (ModuleCat.of ℚ ℂ) (P b p hp) 1) (i : Fin 6) :
    compactPeriodEvaluationCoordinates b p hp v
        ((RationalComplex.complexCohomologyRestrictionIso (P b p hp) 1).hom α) i =
      Evaluation.singularEvaluation (ModuleCat.of ℚ ℂ) (P b p hp) 1 α (v i) := by
  let X := compactPeriodVariety b p hp
  let : FiniteDimensional ℚ (Basic.singularCohomology (ModuleCat.of ℚ ℚ) (P b p hp) 1) :=
    rationalCohomology_finiteDimensional X 1
  let e := bettiComplexificationEquiv X 1
  let C := RationalComplex.complexCohomologyRestrictionIso (P b p hp) 1
  let x := e.symm (C.hom α)
  have hx := evaluateComplexOnRationalHomology_complexification (P b p hp) 1 x
  change evaluateComplexOnRationalHomology (P b p hp) 1 (e x) = _ at hx
  rw [show e x = C.hom α from e.apply_symm_apply _] at hx
  have h := LinearMap.congr_fun hx (v i)
  change Evaluation.singularEvaluation (ModuleCat.of ℚ ℂ) (P b p hp) 1 (C.inv (C.hom α)) (v i) = _ at h
  have hInv : C.inv (C.hom α) = α := C.toLinearEquiv.symm_apply_apply α
  rw [hInv] at h
  exact h.symm

private theorem scalarRestriction_agrees (Y : TopCat)
    (α : Basic.singularCohomology (ModuleCat.of ℚ ℂ) Y 1) :
    (RationalComplex.complexCohomologyRestrictionIso Y 1).hom α =
      (Chains.singularCohomologyRestrictScalarsIso (algebraMap ℚ ℂ) (ModuleCat.of ℂ ℂ) Y 1).hom α := by
  let F := Coefficients.coefficientFunctor (R := ℚ) Y 1
  have h : RationalComplex.complexCoefficientsRestrictionIso.hom = 𝟙 (ModuleCat.of ℚ ℂ) := by
    ext w
    rfl
  have hF : F.map RationalComplex.complexCoefficientsRestrictionIso.hom = 𝟙 _ :=
    (congrArg F.map h).trans (F.map_id _)
  change (F.map RationalComplex.complexCoefficientsRestrictionIso.hom ≫
    (Chains.singularCohomologyRestrictScalarsIso (algebraMap ℚ ℂ) (ModuleCat.of ℂ ℂ) Y 1).hom) α = _
  rw [hF, Category.id_comp]
  rfl

/-- The analytic affine chart in homogeneous period coordinates is the
ratio normalization used by the original path integral family. -/
theorem normalizedPeriodRatios_eq_projectiveChart (v : Fin 6 → ℂ) (hv : v ≠ 0) (h₀ : v 0 ≠ 0)
    (i : Fin 5) :
    let pt := Projectivization.mk ℂ v hv
    let hpt := (OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveCoordinatesIn.Algebraic.ProjectiveCoordinates.inPatch_mk_iff
      0 v hv).mpr h₀
    OAI.AlgebraicGeometry.ComplexPoints.Analytic.ProjectiveCharts.projectiveAffineChart (0 : Fin 6)
      ⟨pt, hpt⟩ ⟨i.succ, Fin.succ_ne_zero i⟩ =
      normalizedPeriodRatios (fun (_ : Fin 5 → ℂ) j => v j) 0 i := by
  rfl

/-- On the fixed reference compact curve, evaluation on the six actual
closed paths gives homogeneous coordinates on the primitive eigenspace.
The open set of ratios continues to consist of transported holomorphic
periods from certified members of the original family. -/
theorem exists_certified_reference_primitivePeriodCoordinates (b : CoverType)
    (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1)
    (hζprim : IsPrimitiveRoot ζ b.coverDegree)
    (restriction : PeriodBranchRestriction := none) :
    ∃ (a : Fin 3 → ℂ) (lambdaValue : ℂ) (x : Fin 5 → ℂ),
      let p := (fixedBranchSlice a lambdaValue x).points
      ∃ (hp₀ : Function.Injective p) (W : Fin 6 → ClosedPeriodWord b p) (U : Set (Fin 5 → ℂ)),
        IsOpen U ∧ U.Nonempty ∧
        let H := compactPeriodDeckEigenspace b p hp₀ ζ hζ ζ⁻¹
        ∃ e : H ≃ₗ[ℂ] (Fin 6 → ℂ),
          e.toLinearMap = (compactPeriodEvaluationCoordinates b p hp₀
            (fun i => (W i).singularClass (R := ℚ) (compactPeriodPathInclusion b p hp₀))).comp H.subtype ∧
          ∀ y ∈ U, ∃ s : Fin 5 → ℂ,
            let t := fixedBranchSlice a lambdaValue (x + s)
            ∃ hp : Function.Injective t.points,
              restriction.certifies t ∧
              cubicProjectiveJacobianLocus (coefficients t.rows t.gamma) = range (movingSectionAmbientPoint t.rows t.gamma) ∧
              ∃ (g : P b p hp₀ ≃ₜ P b t.points hp) (α : compactPeriodBettiH1 b t.points hp),
                α ∈ OAI.AlgebraicGeometry.Comparison.Betti.Target.projectiveBettiHodgeFiltration
                  (compactPeriodSmoothProjectivePresentation b t.points hp) 1 1 ∧
                α ∈ compactPeriodDeckEigenspace b t.points hp ζ hζ ζ⁻¹ ∧
                (∀ x : P b p hp₀,
                  g (schemeComplexPointsFunctor.map (compactPeriodDeckOver b p hp₀ ζ hζ).hom x) =
                    schemeComplexPointsFunctor.map (compactPeriodDeckOver b t.points hp ζ hζ).hom (g x)) ∧
                ∃ u : H,
                  u.val = Functor.singularCohomologyPullback (ModuleCat.of ℂ ℂ) (TopCat.isoOfHomeo g).hom 1 α ∧
                  e u 0 ≠ 0 ∧ normalizedPeriodRatios (fun (_ : Fin 5 → ℂ) i => e u i) 0 = y := by
  obtain ⟨a,lambdaValue,x,hp₀,W,U,ho,hn,hImage⟩ :=
    exists_certified_open_ratios_in_fixed_compactBettiSpace b restriction
  let p := (fixedBranchSlice a lambdaValue x).points
  let H := compactPeriodDeckEigenspace b p hp₀ ζ hζ ζ⁻¹
  let v (i : Fin 6) := (W i).singularClass (R := ℚ) (compactPeriodPathInclusion b p hp₀)
  let f := (compactPeriodEvaluationCoordinates b p hp₀ v).comp H.subtype
  have hData (y : Fin 5 → ℂ) (hy : y ∈ U) : ∃ s : Fin 5 → ℂ,
      let t := fixedBranchSlice a lambdaValue (x + s)
      ∃ hp : Function.Injective t.points,
        restriction.certifies t ∧
        cubicProjectiveJacobianLocus (coefficients t.rows t.gamma) = range (movingSectionAmbientPoint t.rows t.gamma) ∧
        ∃ (g : P b p hp₀ ≃ₜ P b t.points hp) (α : compactPeriodBettiH1 b t.points hp),
          α ∈ OAI.AlgebraicGeometry.Comparison.Betti.Target.projectiveBettiHodgeFiltration
            (compactPeriodSmoothProjectivePresentation b t.points hp) 1 1 ∧
          α ∈ compactPeriodDeckEigenspace b t.points hp ζ hζ ζ⁻¹ ∧
            (∀ x : P b p hp₀,
              g (schemeComplexPointsFunctor.map (compactPeriodDeckOver b p hp₀ ζ hζ).hom x) =
                schemeComplexPointsFunctor.map (compactPeriodDeckOver b t.points hp ζ hζ).hom (g x)) ∧
          ∃ u : H,
            u.val = Functor.singularCohomologyPullback (ModuleCat.of ℂ ℂ) (TopCat.isoOfHomeo g).hom 1 α ∧
            f u 0 ≠ 0 ∧ normalizedPeriodRatios (fun (_ : Fin 5 → ℂ) i => f u i) 0 = y := by
    obtain ⟨s,hp,hCert,hJac,g,hg,α,hα,hFiberDeck,hDeck,hNonzero,hRatio⟩ := hImage y hy
    let t := fixedBranchSlice a lambdaValue (x + s)
    let G := (TopCat.isoOfHomeo g).hom
    let β := (Chains.singularCohomologyRestrictScalarsIso (algebraMap ℚ ℂ) (ModuleCat.of ℂ ℂ) (P b t.points hp) 1).hom α
    let γ := Functor.singularCohomologyPullback (ModuleCat.of ℂ ℂ) G 1 β
    let α₀ := Functor.singularCohomologyPullback (ModuleCat.of ℚ ℂ) G 1 α
    have hγ : γ ∈ H := sub_eq_zero.mpr (hDeck ζ hζ)
    let u : H := ⟨γ, hγ⟩
    have hnC : (Chains.singularCohomologyRestrictScalarsIso (algebraMap ℚ ℂ)
        (ModuleCat.of ℂ ℂ) (P b p hp₀) 1).hom α₀ = γ :=
      ConcreteCategory.congr_hom (Chains.singularCohomologyRestrictScalarsIso_naturality
        (algebraMap ℚ ℂ) (ModuleCat.of ℂ ℂ) G 1) α
    have hf (i : Fin 6) : f u i = Evaluation.singularEvaluation (ModuleCat.of ℚ ℂ) (P b p hp₀) 1 α₀ (v i) := by
      change compactPeriodEvaluationCoordinates b p hp₀ v γ i = _
      rw [← hnC, ← scalarRestriction_agrees]
      exact compactPeriodEvaluationCoordinates_apply b p hp₀ v α₀ i
    refine ⟨s,hp,hCert,hJac,g,β,hα,sub_eq_zero.mpr (hFiberDeck ζ hζ),hg ζ hζ,u,rfl,
      fun h => hNonzero ((hf 0).symm.trans h),?_⟩
    funext j
    change f u j.succ / f u 0 = y j
    rw [hf, hf]
    exact congrFun hRatio j
  let X := compactPeriodVariety b p hp₀
  let : FiniteDimensional ℚ (X.rationalCohomology 1) := rationalCohomology_finiteDimensional X 1
  let B := bettiComplexificationEquiv X 1
  let : FiniteDimensional ℂ (compactPeriodBettiH1 b p hp₀) :=
    FiniteDimensional.of_surjective B.toLinearMap B.surjective
  have hOn (y : Fin 5 → ℂ) (hy : y ∈ U) :
      ∃ u : H, f u 0 ≠ 0 ∧ normalizedPeriodRatios (fun (_ : Fin 5 → ℂ) i => f u i) 0 = y := by
    obtain ⟨_,_,_,_,_,_,_,_,_,u,_,h₀,hy'⟩ := hData y hy
    exact ⟨u, h₀, hy'⟩
  let : Fact (Irreducible (coverPolynomial b p)) := ⟨coverPolynomial_irreducible b p hp₀⟩
  have hRank := (compactPeriodBetti_primitive_character_rank_bounds b p hp₀ ζ hζ hζprim).1
  obtain ⟨e,he⟩ := linearEquiv_of_open_projective_ratios f hRank U ho hn hOn
  refine ⟨a,lambdaValue,x,hp₀,W,U,ho,hn,e,he,?_⟩
  intro y hy
  obtain ⟨s,hp,hCert,hJac,g,α,hα,hEigen,hg,u,hu,h₀,hy'⟩ := hData y hy
  have heu : e u = f u := LinearMap.congr_fun he u
  exact ⟨s,hp,hCert,hJac,g,α,hα,hEigen,hg,u,hu,by rw [heu]; exact h₀, by rw [heu]; exact hy'⟩

#print axioms normalizedPeriodRatios_eq_projectiveChart
#print axioms exists_certified_reference_primitivePeriodCoordinates

end

end MumfordUpstream.CubicAmbientTopology
