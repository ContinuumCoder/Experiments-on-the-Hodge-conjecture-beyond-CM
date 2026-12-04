import MumfordUpstream.CyclicPeriodCompactCocycleEvaluation
import MumfordUpstream.CyclicPeriodProjectiveCocycleRepresentative
import MumfordUpstream.CyclicPeriodDiskHomologyReplacement

/-! A cocycle may be tested on one straight path per pair of endpoints in
a covering chart. The other paths differ from it by genuine boundaries. -/

namespace Mumford.CyclicPeriodField

open CategoryTheory Opposite Set Mumford.Cubic
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.EvaluationNaturality
open scoped Simplicial

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {b : CoverType} {p : IncidenceIndex → ℂ} {X : TopCat.{0}}
variable {R : Type} [CommRing R]

private abbrev disk (D : UnbranchedAnalyticDisk b p) := ↥(Metric.ball D.center D.radius)

private def sheetPointMap (D : UnbranchedAnalyticDisk b p) : TopCat.of (disk D) ⟶ TopCat.of (unbranchedCover b p) := by
  have h : ContinuousOn D.root (Metric.ball D.center D.radius) :=
    fun z hz => (D.root_analytic z hz).continuousAt.continuousWithinAt
  exact TopCat.ofHom ⟨fun z => D.point z.val z.property,
    (continuous_subtype_val.prodMk (continuousOn_iff_continuous_domRestrict.mp h)).subtype_mk _⟩

private def straightBasePath (D : UnbranchedAnalyticDisk b p) (x y : disk D) : TopCat.I ⟶ TopCat.of (disk D) := by
  let f (s : TopCat.I) := (1-s.down.val) • x.val + s.down.val • y.val
  have hC : Continuous (fun s : TopCat.I => s.down.val) := continuous_subtype_val.comp continuous_uliftDown
  have hf : Continuous f := ((continuous_const.sub hC).smul continuous_const).add (hC.smul continuous_const)
  have h (s : TopCat.I) : f s ∈ Metric.ball D.center D.radius :=
    (convex_ball D.center D.radius) x.property y.property
      (sub_nonneg.mpr s.down.property.2) s.down.property.1 (sub_add_cancel _ _)
  exact TopCat.ofHom ⟨fun s => ⟨f s,h s⟩,hf.subtype_mk _⟩

/-- The lifted straight segment, with the prescribed covering branch and
the usual orientation from `x` to `y`. -/
def UnbranchedAnalyticDisk.straightPath (D : UnbranchedAnalyticDisk b p) (x y : disk D) :
    TopCat.I ⟶ TopCat.of (unbranchedCover b p) :=
  straightBasePath D x y ≫ sheetPointMap D

@[simp] theorem UnbranchedAnalyticDisk.straightPath_val (D : UnbranchedAnalyticDisk b p) (x y : disk D)
    (s : TopCat.I) : (D.straightPath x y s).val =
      ((1-s.down.val) • x.val + s.down.val • y.val,
        D.root ((1-s.down.val) • x.val + s.down.val • y.val)) := rfl

private def edge (P : TopCat.I ⟶ X) : (Evaluation.singularScalarChains (R := R) X).X 1 :=
  ChainDual.simplexChain (TopCat.toSSet.obj X) (TopCat.toSSetObj₁Equiv.symm P)

private theorem edge_boundary (P : TopCat.I ⟶ X) :
    (Evaluation.singularScalarChains (R := R) X).d 1 0 (edge P) =
      ChainDual.simplexChain (TopCat.toSSet.obj X) (TopCat.toSSetObj₀Equiv.symm (P 1)) -
      ChainDual.simplexChain (TopCat.toSSet.obj X) (TopCat.toSSetObj₀Equiv.symm (P 0)) := by
  unfold edge
  rw [ChainDual.simplexChain_boundary (n := 0),Fin.sum_univ_two]
  simp [sub_eq_add_neg]

private theorem edge_sub_isBoundary_of_contractible [ContractibleSpace X]
    (P Q : TopCat.I ⟶ X) (h₀ : P 0 = Q 0) (h₁ : P 1 = Q 1) :
    ∃ z : (Evaluation.singularScalarChains (R := R) X).X 2,
      (Evaluation.singularScalarChains (R := R) X).d 2 1 z = edge P - edge Q := by
  let L := Evaluation.singularScalarChains (R := R) X
  let w : ChainRepresentatives.chainCycles L 1 := ⟨edge P-edge Q,
    (ChainRepresentatives.mem_chainCycles_iff_succ L 0 _).mpr (by
      change L.d 1 0 (edge P-edge Q) = 0
      rw [map_sub,edge_boundary,edge_boundary,h₀,h₁,sub_self])⟩
  have hZero := CubicalTriangulationComparison.isZero_continuousSingularHomology_of_contractible
    (ModuleCat.of R R) X 1 (by decide)
  have hSub := ModuleCat.isZero_iff_subsingleton.mp hZero
  have he : ChainRepresentatives.chainClass L 1 w = ChainRepresentatives.chainClass L 1 0 :=
    Subsingleton.elim _ _
  obtain ⟨z,hz⟩ := (ChainRepresentatives.chainClass_eq_iff_exists L 1 w 0).mp he
  exact ⟨z,by simpa only [Submodule.coe_zero,sub_zero] using hz⟩

private theorem edge_map_eq {Y : TopCat.{0}} (P : TopCat.I ⟶ X) (f : X ⟶ Y) :
    (singularScalarChainMap (R := R) f).f 1 (edge P) = edge (P ≫ f) := by
  change (simplicialScalarChainMap (R := R) (TopCat.toSSet.map f)).f 1
    (ChainDual.simplexChain _ (TopCat.toSSetObj₁Equiv.symm P)) = _
  rw [simplicialScalarChainMap_simplex,oneSimplex_comp]
  rfl

/-- A cocycle on any ambient target has the same value on a path in a sheet
and on the lifted straight segment between its endpoints. -/
theorem periodPathCocycleValue_eq_straightPath (D : UnbranchedAnalyticDisk b p)
    [Module R ℂ]
    (j : TopCat.of (unbranchedCover b p) ⟶ X)
    (c : Representatives.singularCocycles (ModuleCat.of R ℂ) X 1)
    (γ : TopCat.I ⟶ TopCat.of (unbranchedCover b p)) (hγ : ∀ s : TopCat.I, γ s ∈ D.sheet) :
    periodPathCocycleValue j c γ = periodPathCocycleValue j c
      (D.straightPath ⟨(γ 0).val.1,(hγ 0).1⟩ ⟨(γ 1).val.1,(hγ 1).1⟩) := by
  let B := TopCat.of (disk D)
  let P : TopCat.I ⟶ B := TopCat.ofHom ⟨fun s => ⟨(γ s).val.1,(hγ s).1⟩,
    (continuous_subtype_val.fst.comp γ.hom.continuous).subtype_mk _⟩
  let Q := straightBasePath D (P 0) (P 1)
  have hP : P ≫ sheetPointMap D = γ := by
    apply TopCat.ext
    intro s
    apply Subtype.ext
    exact Prod.ext rfl (hγ s).2.symm
  have h₀ : P 0 = Q 0 := by
    apply Subtype.ext
    change _ = (1-0:ℝ) • (P 0).val + (0:ℝ) • (P 1).val
    simp
  have h₁ : P 1 = Q 1 := by
    apply Subtype.ext
    change _ = (1-1:ℝ) • (P 0).val + (1:ℝ) • (P 1).val
    simp
  let _ : ContractibleSpace B := (convex_ball D.center D.radius).contractibleSpace
    ⟨D.center,Metric.mem_ball_self D.radius_pos⟩
  obtain ⟨z,hz⟩ := edge_sub_isBoundary_of_contractible (R := R) P Q h₀ h₁
  let f := sheetPointMap D ≫ j
  let F := singularScalarChainMap (R := R) f
  have h := ConcreteCategory.congr_hom (F.comm 2 1) z
  change (Evaluation.singularScalarChains (R := R) X).d 2 1 (F.f 2 z) =
    (F.f 1) ((Evaluation.singularScalarChains (R := R) B).d 2 1 z) at h
  rw [hz,map_sub] at h
  change _ = (singularScalarChainMap (R := R) f).f 1 (edge P) -
    (singularScalarChainMap (R := R) f).f 1 (edge Q) at h
  rw [edge_map_eq,edge_map_eq,← Category.assoc,← Category.assoc,hP] at h
  let L := ChainDual.singularDegreewiseChainDualEquiv (ModuleCat.of R ℂ) X 1 c.val
  have hKill := Evaluation.cocycle_evaluation_boundary (TopCat.toSSet.obj X) (ModuleCat.of R ℂ) 1 2 c (F.f 2 z)
  change L ((Evaluation.singularScalarChains (R := R) X).d 2 1 (F.f 2 z)) = 0 at hKill
  rw [h,map_sub,sub_eq_zero] at hKill
  exact hKill

#print axioms periodPathCocycleValue_eq_straightPath

end

end Mumford.CyclicPeriodField

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Opposite Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.DeRham.Comparison
open OAI.Analysis.DifferentialForms.Manifold
open scoped Simplicial

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {b : CoverType} {p : IncidenceIndex → ℂ}

/-- If the lifted straight segments are actual smooth simplices of the
projective curve and integration there is the local primitive difference,
the canonical Betti class has a representative satisfying the full local
restriction identity required by the closed-word comparison. -/
theorem exists_projectiveBettiCocycle_restrictingToPeriodPrimitives (V : IntegralProjectiveVariety)
    (ω : ManifoldDeRham.manifoldClosedForms V.analyticModel V.analyticSpace 1)
    (j : TopCat.of (unbranchedCover b p) ⟶ schemePointSpace V.toOver) (q : ℂ → ℂ)
    (hStraight : ∀ (D : UnbranchedAnalyticDisk b p) (x y : ↥(Metric.ball D.center D.radius)),
      ∃ σ : (ManifoldSmooth.manifoldSmoothSingularSubcomplex V.analyticModel V.analyticSpace).toSSet _⦋1⦌,
        (ManifoldSmooth.manifoldSmoothInclusion V.analyticModel V.analyticSpace).app (op ⦋1⦌) σ =
          TopCat.toSSetObj₁Equiv.symm (D.straightPath x y ≫ j) ∧
        ∀ F : ℂ → ℂ, (∀ z ∈ Metric.ball D.center D.radius, HasDerivAt F (q z/D.root z) z) →
          SmoothSimplexIntegration.smoothSimplexIntegration σ ω.val = F y - F x) :
    ∃ c : Representatives.singularCocycles (ModuleCat.of ℂ ℂ) (schemePointSpace V.toOver) 1,
      Representatives.singularClass (ModuleCat.of ℂ ℂ) (schemePointSpace V.toOver) 1 c =
        (V.deRhamBettiIso 1).hom (V.deRhamClass 1 ω) ∧ RestrictsToPeriodPrimitives j c q := by
  obtain ⟨c,hClass,hRestriction⟩ := exists_projectiveBettiCocycle_restrictingToIntegration V 0 ω
  refine ⟨c,hClass,?_⟩
  intro D F hF γ hγ
  rw [periodPathCocycleValue_eq_straightPath D j c γ hγ]
  let x : ↥(Metric.ball D.center D.radius) := ⟨(γ 0).val.1,(hγ 0).1⟩
  let y : ↥(Metric.ball D.center D.radius) := ⟨(γ 1).val.1,(hγ 1).1⟩
  obtain ⟨σ,hσ,hI⟩ := hStraight D x y
  change periodPathCocycleValue j c (D.straightPath x y) = F y - F x
  unfold periodPathCocycleValue
  change ChainDual.degreewiseChainDualEquiv _ _ 1 c.val (ChainDual.simplexChain _ _) = _
  rw [ChainDual.degreewiseChainDualEquiv_simplex,← hσ]
  have hPull := Formulas.evaluation_pullback_apply (ModuleCat.of ℂ ℂ)
    (ManifoldSmooth.manifoldSmoothInclusion V.analyticModel V.analyticSpace) (n := 1)
    (show (Basic.singularCochains (ModuleCat.of ℂ ℂ) (TopCat.of V.analyticSpace)).X 1 from c.val) σ
  refine hPull.symm.trans ?_
  have hRestr := congrArg (Coefficients.simplicialEvaluation
    (ManifoldSmooth.manifoldSmoothSingularSubcomplex V.analyticModel V.analyticSpace).toSSet
    (ModuleCat.of ℂ ℂ) σ) hRestriction
  exact hRestr.trans ((SmoothSimplexClass.smoothSimplexIntegrationCocycle_evaluation
    V.analyticModel V.analyticSpace 1 ω σ).trans (hI F hF))

#print axioms exists_projectiveBettiCocycle_restrictingToPeriodPrimitives

end

end MumfordUpstream.CyclicPeriodCompactCurve
