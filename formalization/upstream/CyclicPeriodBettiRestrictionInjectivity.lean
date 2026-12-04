import MumfordUpstream.CurvePunctureBettiInjectivity
import MumfordUpstream.CyclicPeriodFiniteComplement
import MumfordUpstream.CyclicPeriodAnalyticBettiRestriction
import MumfordUpstream.CyclicPeriodDimension
import OAI.AlgebraicGeometry.Comparison.Betti.RegularSmoothness
import OAI.AlgebraicTopology.Cohomology.Singular.Chains
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Injectivity at the ordinary compact Betti group -/

namespace MumfordUpstream.CurvePunctureBettiInjectivity

open CategoryTheory
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Duality.Poincare.RelativeUniversalCoefficient

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev C := ModuleCat.of ℂ ℂ
private abbrev QC := ModuleCat.of ℚ ℂ

private theorem complexValuedRationalClass_eq_zero_of_eval_zero (X : TopCat.{0})
    (a : Basic.singularCohomology QC X 1)
    (hz : ∀ z, Evaluation.singularEvaluation QC X 1 a z = 0) : a = 0 := by
  obtain ⟨c,rfl⟩ := Representatives.singularClass_surjective QC X 1 a
  let S := TopCat.toSSet.obj X
  let K := Evaluation.singularScalarChains (R := ℚ) X
  let D := Basic.singularCochains QC X
  let e := ChainDual.singularDegreewiseChainDualEquiv QC X
  have h (x : K.X 1) (hx : K.d 1 0 x = 0) : e 1 c.val x = 0 := by
    let z : ChainRepresentatives.chainCycles K 1 := ⟨x,
      (ChainRepresentatives.mem_chainCycles_iff_succ K 0 x).mpr hx⟩
    have v := hz (ChainRepresentatives.chainClass K 1 z)
    rw [Evaluation.singularEvaluation_class_class] at v
    exact v
  let : Module.Injective ℚ ℂ := by
    constructor
    intro A B _ _ _ _ f hf g
    obtain ⟨l,hl⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
    refine ⟨g.comp l,fun x => ?_⟩
    exact congrArg g (LinearMap.congr_fun hl x)
  obtain ⟨ψ,hψ⟩ := InjectiveDuality.functional_factors (F := ℂ) (K.d 1 0).hom (e 1 c.val) h
  let u := (e 0).symm ψ
  have hu : (D.d 0 1) u = c.val := by
    apply (e 1).injective
    have hD := ChainDual.degreewiseChainDualEquiv_d S QC 0 1 u
    change e 1 ((D.d 0 1) u) = (e 0 u).comp (K.d 1 0).hom at hD
    exact hD.trans (by rw [(e 0).apply_symm_apply ψ]; exact hψ)
  change Representatives.cochainClass D (0+1) c = 0
  rw [← (Representatives.cochainClass D (0+1)).map_zero]
  exact (Representatives.cochainClass_eq_iff_exists_succ D 0 c 0).mpr
    ⟨u,by simpa only [Submodule.coe_zero,sub_zero] using hu⟩

/-- A rational-coefficient injection for a topological restriction gives
the corresponding injection with complex coefficients. Rational linear
functionals on the coefficient field detect the literal Betti pairing. -/
theorem complexH1_pullback_injective_of_rational {Y X : TopCat.{0}} (j : Y ⟶ X)
    (hQ : Function.Injective (Functor.singularCohomologyPullback Q j 1)) :
    Function.Injective (Functor.singularCohomologyPullback C j 1) := by
  apply (LinearMap.ker_eq_bot).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro a ha
  let e (W : TopCat.{0}) := Chains.singularCohomologyRestrictScalarsIso (algebraMap ℚ ℂ) C W 1
  let u := (e X).inv a
  have ha' : (Functor.singularCohomologyPullback C j 1) a = 0 := ha
  have hcomm := ConcreteCategory.congr_hom
    (Chains.singularCohomologyRestrictScalarsIso_naturality (algebraMap ℚ ℂ) C j 1) u
  change (e Y).hom ((Functor.singularCohomologyPullback QC j 1) u) =
    (Functor.singularCohomologyPullback C j 1) ((e X).hom u) at hcomm
  have heu : (e X).hom u = a := ConcreteCategory.congr_hom (e X).inv_hom_id a
  rw [heu,ha'] at hcomm
  have huv : (Functor.singularCohomologyPullback QC j 1) u = 0 :=
    (e Y).toLinearEquiv.injective (hcomm.trans (map_zero _).symm)
  have hy (f : Module.Dual ℚ ℂ) : Coefficients.coefficientMap (ModuleCat.ofHom f) X 1 u = 0 := by
    have h := ConcreteCategory.congr_hom
      (Functor.coefficientMap_naturality (ModuleCat.ofHom f) j 1) u
    change (Coefficients.coefficientMap (ModuleCat.ofHom f) Y 1) ((Functor.singularCohomologyPullback QC j 1) u) =
      (Functor.singularCohomologyPullback Q j 1) ((Coefficients.coefficientMap (ModuleCat.ofHom f) X 1) u) at h
    rw [huv,map_zero] at h
    exact hQ (h.symm.trans (map_zero _).symm)
  have hu : u = 0 := by
    apply complexValuedRationalClass_eq_zero_of_eval_zero X u
    intro z
    apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
    intro f
    have h := EvaluationNaturality.singularEvaluation_coefficient (ModuleCat.ofHom f) X 1 u z
    rw [hy,map_zero,LinearMap.zero_apply] at h
    exact h.symm
  rw [← heu,hu,map_zero]

end

end MumfordUpstream.CurvePunctureBettiInjectivity

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Set Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular.Functor
open OAI.AlgebraicGeometry.CycleClass.Geometric
open MumfordUpstream.CurvePunctureBettiInjectivity

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

private theorem compactPeriodPathInclusion_eq_unbranchedPeriodInclusion :
    compactPeriodPathInclusion b p hp = unbranchedPeriodInclusion b p hp := by
  apply TopCat.ext
  intro z
  rw [compactPeriodPathInclusion_eq_pointMap]
  rfl

/-- The actual complex Betti restriction of the proper normalization to
its unbranched open is injective in degree one. -/
theorem compactPeriodBettiH1RestrictAnalytic_injective :
    Function.Injective (compactPeriodBettiH1RestrictAnalytic b p hp) := by
  change Function.Injective (singularCohomologyPullback (ModuleCat.of ℂ ℂ)
    (unbranchedPeriodInclusion b p hp) 1)
  rw [← compactPeriodPathInclusion_eq_unbranchedPeriodInclusion]
  apply complexH1_pullback_injective_of_rational
  let X := schemePointSpace (compactPeriodOver b p hp)
  let U := compactPeriodUnbranchedPointSet b p hp
  let : T2Space X := compactPeriodPoints_t2Space b p hp
  let : IsIntegral (compactPeriodOver b p hp).left := compactPeriodCurve_isIntegral b p hp
  let : Smooth (compactPeriodOver b p hp).hom := by
    cases b
    · exact compactGaussianStructureMap_smooth p hp
    · exact compactEisensteinStructureMap_smooth p hp
  let E := OAI.AlgebraicGeometry.Comparison.Betti.RegularSmoothness.NativeModel (compactPeriodOver b p hp)
  let : ChartedSpace E X :=
    OAI.AlgebraicGeometry.ComplexPoints.Analytic.IntrinsicSmoothSchemeManifold.nativeSmoothSchemeChartedSpace
      (compactPeriodOver b p hp)
  have hE : 1 < Module.rank ℝ E := by
    change 1 < Module.rank ℝ (Fin (OAI.AlgebraicGeometry.Betti.AffineDimension.Realization.functionFieldDifferentialDimension
      (compactPeriodStructureMap b p hp)) → ℂ)
    rw [compactPeriod_functionFieldDifferentialDimension,← Module.finrank_eq_rank,
      (LinearEquiv.funUnique (Fin 1) ℝ ℂ).finrank_eq,Complex.finrank_real_complex]
    norm_num
  have hU : Uᶜ.Finite := compactPeriodUnbranchedPointSet_complement_finite b p hp
  have h := finitePuncture_H1_restrict_injective (X := X) (E := E) hE Uᶜ hU
  rw [compl_compl] at h
  let e : unbranchedPeriodSpace b p ≅ TopCat.of U :=
    TopCat.isoOfHomeo (compactPeriodOpenCoordinateHomeomorph b p hp)
  change Function.Injective (singularCohomologyPullback (ModuleCat.of ℚ ℚ)
    (e.hom ≫ LocalHomology.Cycles.subspaceInclusion X U) 1)
  rw [singularCohomologyPullback_comp]
  let : IsIso (singularCohomologyPullback (ModuleCat.of ℚ ℚ) e.hom 1) :=
    inferInstanceAs (IsIso ((singularCohomologyFunctor (ModuleCat.of ℚ ℚ) 1).map e.hom.op))
  exact ((ConcreteCategory.bijective_of_isIso (singularCohomologyPullback (ModuleCat.of ℚ ℚ) e.hom 1)).injective).comp h

#print axioms complexH1_pullback_injective_of_rational
#print axioms compactPeriodBettiH1RestrictAnalytic_injective

end

end MumfordUpstream.CyclicPeriodCompactCurve
