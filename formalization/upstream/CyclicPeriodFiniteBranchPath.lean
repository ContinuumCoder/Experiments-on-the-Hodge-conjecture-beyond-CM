import MumfordUpstream.CyclicPeriodFinitePrimitiveSingular
import Mumford.CyclicPeriodCoveringMap
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Paths in the finite ramification charts of the cyclic curve -/

namespace Mumford.CyclicPeriodField

open CategoryTheory Filter HomologicalComplex Metric Mumford.Cubic Set Topology TopologicalSpace
open OAI.Analysis.DifferentialForms.Manifold
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.DeRham.Comparison
open scoped ContDiff Manifold Simplicial unitInterval

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

def finitePuncturedDisk (r : ℝ) : Opens ℂ :=
  ⟨Metric.ball 0 r \ {0}, isOpen_ball.sdiff isClosed_singleton⟩

private def branchCircleValue (r t : ℝ) : ℂ :=
  (↑(r / 2) : ℂ) * Complex.exp ((↑(2 * Real.pi * t) : ℂ) * Complex.I)

private theorem branchCircleValue_mem {r : ℝ} (hr : 0 < r) (t : ℝ) :
    branchCircleValue r t ∈ finitePuncturedDisk r := by
  constructor
  · rw [mem_ball_zero_iff, branchCircleValue, norm_mul, Complex.norm_exp_ofReal_mul_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  · simpa only [mem_singleton_iff, branchCircleValue] using
      mul_ne_zero (by exact_mod_cast (show r / 2 ≠ 0 by positivity)) (Complex.exp_ne_zero _)

/-- The positively oriented circle of radius `r/2` in the complex branch coordinate. -/
def finiteBranchCircle (r : ℝ) (hr : 0 < r) :
    let x : finitePuncturedDisk r := ⟨branchCircleValue r 0, branchCircleValue_mem hr 0⟩
    Path x x where
  toFun t := ⟨branchCircleValue r t.val, branchCircleValue_mem hr t.val⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (by
      unfold branchCircleValue
      fun_prop : Continuous (fun t : I => branchCircleValue r t.val))
  source' := rfl
  target' := by
    apply Subtype.ext
    simp [branchCircleValue, Complex.exp_two_pi_mul_I]

/-- The circle itself, viewed as an ordinary singular path. -/
def finiteBranchCirclePath (r : ℝ) (hr : 0 < r) :
    let x : finitePuncturedDisk r := ⟨branchCircleValue r 0, branchCircleValue_mem hr 0⟩
    (TopCat.of (finitePuncturedDisk r)).Path x x :=
  TopCat.pathEquiv.symm (finiteBranchCircle r hr)

/-- The ordinary branch circle is a genuine smooth singular simplex. -/
def finiteBranchCircleSimplex (r : ℝ) (hr : 0 < r) :
    (ManifoldSmooth.manifoldSmoothSingularSubcomplex ℂ (finitePuncturedDisk r)).toSSet _⦋1⦌ := by
  let U := finitePuncturedDisk r
  let γ := finiteBranchCirclePath r hr
  refine ⟨TopCat.toSSetObj₁Equiv.symm γ.hom, ?_⟩
  let F (x : Fin 2 → ℝ) : U := ⟨branchCircleValue r (x 1), branchCircleValue_mem hr (x 1)⟩
  have hF : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ℂ) ∞ F := by
    apply (ContMDiff.subtypeVal_comp_iff U F).mp
    apply ContDiff.contMDiff
    have hExp : ContDiff ℝ ∞ Complex.exp := contDiff_iff_contDiffAt.mpr fun z =>
      (analyticAt_cexp (z := z)).restrictScalars.contDiffAt
    have hParameter : ContDiff ℝ ∞ (fun x : Fin 2 → ℝ => x 1) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).contDiff
    exact contDiff_const.mul (hExp.comp
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hParameter)).mul contDiff_const))
  refine ⟨F, univ, isOpen_univ, subset_univ _, hF.contMDiffOn, fun x => ?_⟩
  apply Subtype.ext
  rfl

/-- An injective finite puncture parametrization with its original primitive. -/
theorem finiteBranchChart_equation (b : CoverType) (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (i : IncidenceIndex) :
    ∃ (r : ℝ) (_hr : 0 < r) (u P : ℂ → ℂ),
      let U := finitePuncturedDisk r
      ∃ chart : C(U, unbranchedCover b p), Function.Injective chart ∧
        ContDiffOn ℝ ∞ P U ∧
        ∀ s : U, (chart s).val = (branchParameter b p i s.val, s.val * u (branchParameter b p i s.val)) ∧
          HasDerivAt P (((ramificationIndex b i : ℂ) * s.val ^ (ramificationIndex b i - 1)) /
            (chart s).val.2) s.val := by
  obtain ⟨u, P, hu, hu₀, hP, hD⟩ := finite_firstEigenform_primitive b p hp i
  let t := branchParameter b p i
  have hT : AnalyticAt ℂ t 0 := analyticAt_const.add (analyticAt_id.pow _)
  have hT₀ : t 0 = p i := branchParameter_at_zero b p i
  have huT : AnalyticAt ℂ (u ∘ t) 0 := (show AnalyticAt ℂ u (t 0) from hT₀.symm ▸ hu).comp hT
  have huT₀ : u (t 0) ≠ 0 := by rwa [hT₀]
  have huN : ∀ᶠ s in 𝓝 (0 : ℂ), u (t s) ≠ 0 :=
    huT.continuousAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds huT₀)
  rw [eventually_nhdsWithin_iff] at hD
  obtain ⟨r, hr, hR⟩ := Metric.eventually_nhds_iff.mp
    (hP.eventually_analyticAt.and (huT.eventually_analyticAt.and (huN.and hD)))
  let U := finitePuncturedDisk r
  have hs (s : U) := hR (Metric.mem_ball.mp s.property.1)
  have huC : Continuous (fun s : U => u (t s.val)) := by
    exact continuousOn_iff_continuous_domRestrict.mp (fun (s : ℂ) (h : s ∈ U) =>
      (hR (Metric.mem_ball.mp h.1)).2.1.continuousAt.continuousWithinAt)
  have htC : Continuous (fun s : U => t s.val) := by
    change Continuous (fun s : U => p i + s.val ^ ramificationIndex b i)
    exact continuous_const.add (continuous_subtype_val.pow _)
  let chart : C(U, unbranchedCover b p) :=
    ⟨fun s => ⟨(t s.val, s.val * u (t s.val)),
      ((hs s).2.2.2 s.property.2).1, ((hs s).2.2.2 s.property.2).2.1⟩,
      (htC.prodMk (continuous_subtype_val.mul huC)).subtype_mk _⟩
  refine ⟨r, hr, u, P, chart, ?_, ?_, fun s => ⟨rfl, ((hs s).2.2.2 s.property.2).2.2⟩⟩
  · intro s₁ s₂ e
    have h₁ := congrArg (fun x : unbranchedCover b p => x.val.1) e
    have h₂ := congrArg (fun x : unbranchedCover b p => x.val.2) e
    change t s₁.val = t s₂.val at h₁
    change s₁.val * u (t s₁.val) = s₂.val * u (t s₂.val) at h₂
    rw [h₁] at h₂
    exact Subtype.ext (mul_right_cancel₀ ((hs s₂).2.2.1) h₂)
  · intro s h
    have hA : AnalyticAt ℝ P s := (hR (Metric.mem_ball.mp h.1)).1.restrictScalars
    exact hA.contDiffAt.contDiffWithinAt

/-- The branch parametrization is an open embedding. Both projections to
the punctured base are local homeomorphisms, and the root distinguishes sheets. -/
theorem finiteBranchChart_isOpenEmbedding (b : CoverType) (p : IncidenceIndex → ℂ)
    (i : IncidenceIndex) {r : ℝ} (chart : C(finitePuncturedDisk r, unbranchedCover b p))
    (hι : Function.Injective chart)
    (ht : ∀ s, (chart s).val.1 = branchParameter b p i s.val) :
    Topology.IsOpenEmbedding chart := by
  let U := finitePuncturedDisk r
  let m := ramificationIndex b i
  let N := {s : ℂ // s ≠ 0}
  let a (s : U) : N := ⟨s.val, fun h => s.property.2 (mem_singleton_iff.mpr h)⟩
  have hN : Topology.IsOpenEmbedding ((↑) : N → ℂ) :=
    (show IsOpen (({0} : Set ℂ)ᶜ) from isOpen_compl_singleton).isOpenEmbedding_subtypeVal
  have ha : Topology.IsOpenEmbedding a := hN.of_comp a U.isOpen.isOpenEmbedding_subtypeVal
  have hm : (m : ℂ) ≠ 0 := by
    have hm' : m ≠ 0 := by
      have := ramificationIndex_ge_two b i
      dsimp [m]
      omega
    exact_mod_cast hm'
  let q (s : N) : N := ⟨s.val ^ m, pow_ne_zero m s.property⟩
  have hq : IsLocalHomeomorph q := (isCoveringMap_npow m hm).isLocalHomeomorph
  have hT : IsLocalHomeomorph (fun s : U => branchParameter b p i s.val) :=
    ((Homeomorph.addLeft (p i)).isLocalHomeomorph.comp
      (hN.isLocalHomeomorph.comp (hq.comp ha.isLocalHomeomorph)))
  have hbase : IsOpen ((range p)ᶜ) := (Set.finite_range p).isClosed.isOpen_compl
  let f := unbranchedProjection b p
  have hfc : IsLocalHomeomorph (f ∘ chart) := by
    apply IsLocalHomeomorph.of_comp (g := ((↑) : unbranchedBase p → ℂ))
    · convert hT using 1
      ext s
      exact ht s
    · exact hbase.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    · exact (continuous_unbranchedProjection b p).comp chart.continuous
  exact (hfc.of_comp (isCoveringMap_unbranchedProjection b p).isLocalHomeomorph
    chart.continuous).isOpenEmbedding_of_injective hι

/-- The smooth integral of the exact one-form evaluates to zero on the
same geometrically specified circle as the ordinary singular path. -/
theorem finiteBranchCircleSimplex_integral_exact (r : ℝ) (hr : 0 < r)
    (A : Algebra.SmoothManifoldForm ℂ (finitePuncturedDisk r) 0) :
    SmoothSimplexIntegration.smoothSimplexIntegration (finiteBranchCircleSimplex r hr) A.d = 0 := by
  let U := finitePuncturedDisk r
  let X := TopCat.of U
  let x : X := ⟨branchCircleValue r 0, branchCircleValue_mem hr 0⟩
  let γ : X.Path x x := finiteBranchCirclePath r hr
  let simplex := TopCat.toSSetObj₁Equiv.symm γ.hom
  have h₀ : TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj X).δ 0 simplex) = x := by
    dsimp only [simplex]
    rw [TopCat.δ_zero_toSSetObj₁Equiv.symm, Equiv.apply_symm_apply, γ.hom₁]
  have h₁ : TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj X).δ 1 simplex) = x := by
    dsimp only [simplex]
    rw [TopCat.δ_one_toSSetObj₁Equiv.symm, Equiv.apply_symm_apply, γ.hom₀]
  rw [finiteChartPrimitive_simplex]
  change A (TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj X).δ 0 simplex)) 0 -
    A (TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj X).δ 1 simplex)) 0 = 0
  rw [h₀, h₁, sub_self]

/-- The normalized first eigenform on one finite branch sheet has zero
integration cochain value on the genuine lifted coordinate circle. -/
theorem finite_firstEigenform_circle (b : CoverType) (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (i : IncidenceIndex) :
    ∃ (r : ℝ) (hr : 0 < r) (u : ℂ → ℂ),
      let U := finitePuncturedDisk r
      ∃ (chart : C(U, unbranchedCover b p)) (form : Algebra.SmoothManifoldForm ℂ U 1),
        Topology.IsOpenEmbedding chart ∧
        (∀ (s : U) (v : Fin 1 → ℂ),
          (chart s).val = (branchParameter b p i s.val, s.val * u (branchParameter b p i s.val)) ∧
          ((OpenEquivalence.smoothOpenManifoldEquiv U 1).symm form) s v =
            (((ramificationIndex b i : ℂ) * s.val ^ (ramificationIndex b i - 1)) /
              (chart s).val.2) * v 0) ∧
        SmoothSimplexIntegration.smoothSimplexIntegration (finiteBranchCircleSimplex r hr) form = 0 := by
  obtain ⟨r, hr, u, P, chart, hi, hP, hD⟩ := finiteBranchChart_equation b p hp i
  let U := finitePuncturedDisk r
  let F := finiteChartPrimitiveForm U P hP
  let A := OpenEquivalence.smoothOpenManifoldEquiv U 0 F
  refine ⟨r, hr, u, chart, A.d,
    finiteBranchChart_isOpenEmbedding b p i chart hi (fun s => congrArg Prod.fst (hD s).1),
    ?_, finiteBranchCircleSimplex_integral_exact r hr A⟩
  intro s v
  refine ⟨(hD s).1, ?_⟩
  change ((OpenEquivalence.smoothOpenManifoldEquiv U 1).symm A.d) s v = _
  rw [OpenEquivalence.smoothOpenManifoldEquiv_d F, LinearEquiv.symm_apply_apply]
  exact finiteChartPrimitiveForm_d_apply U P hP s v _ (hD s).2

#print axioms finiteBranchCircle
#print axioms finiteBranchCircleSimplex
#print axioms finiteBranchChart_equation
#print axioms finiteBranchChart_isOpenEmbedding
#print axioms finite_firstEigenform_circle

end

end Mumford.CyclicPeriodField
