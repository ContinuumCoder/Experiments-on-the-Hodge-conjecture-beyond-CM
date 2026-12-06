import MumfordUpstream.CyclicPeriodDimension
import MumfordUpstream.CyclicPeriodHodge
import MumfordUpstream.CyclicGaussianRegularDifferential
import OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.HolomorphicForms
import OAI.AlgebraicGeometry.Comparison.Betti.KaehlerEquivalence
import OAI.AlgebraicGeometry.Comparison.Betti.Open.IntrinsicPurity
import OAI.AlgebraicTopology.DeRham.Comparison.ProjectiveHodgeNaturality
import OAI.Analysis.DifferentialForms.Manifold.ManifoldSheaf
import OAI.Analysis.DifferentialForms.Manifold.PurePullback

/-! Regular one-forms on the actual period curves give closed analytic forms. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory TopologicalSpace
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective
open OAI.Analysis.DifferentialForms.Manifold
open scoped Manifold ContDiff KaehlerDifferential

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem kaehlerToOneForm_pullback {A B : Type} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B] (f : A →ₐ[ℂ] B) (a : Ω[A⁄ℂ]) :
    KaehlerEquivalence.kaehlerToOneForm B (kaehlerChartPullback f a) =
      Algebraic.Forms.pullback f 1 (KaehlerEquivalence.kaehlerToOneForm A a) := by
  let : Algebra A B := f.toRingHom.toAlgebra
  let : IsScalarTower ℂ A B := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  obtain ⟨v, rfl⟩ := KaehlerDifferential.linearCombination_surjective ℂ A a
  induction v using Finsupp.induction_linear with
  | zero => simp [kaehlerChartPullback]
  | add v w hv hw =>
      simp only [map_add, kaehlerChartPullback] at hv hw ⊢
      rw [hv, hw]
  | single t c =>
      simp only [Finsupp.linearCombination_single, kaehlerChartPullback_smul,
        kaehlerChartPullback_D, KaehlerEquivalence.kaehlerToOneForm_smul_D,
        KaehlerEquivalence.oneSymbol, Algebraic.Forms.pullback_symbol]
      congr 1
      ext j
      fin_cases j <;> rfl

variable (X : Over Foundations.Scheme.ProjectiveSpace.complexBase)
  [IsIntegral X.left] [Smooth X.hom]

local notation "E" => RegularSmoothness.NativeModel X
local notation "M" => ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPoints X

attribute [local instance] Algebraic.Sheaves.sectionAlgebra

/-- The analytic realization of every regular one-form is closed, including on
the affine charts meeting the branch locus. -/
theorem openSmoothFormMap_one_closed (hdim : Module.finrank ℂ E = 1) (U : X.left.Opens)
    (a : Algebraic.Forms.Form Γ(X.left, U) 1) :
    Open.SmoothOpenManifoldForm.d (Open.SmoothForms.openSmoothFormMap X U 1 a) = 0 := by
  rw [← Open.SmoothForms.openSmoothFormMap_d]
  let W := Open.AffineIsoEvaluation.analyticOpen X U
  let e := IntrinsicOpenEquivalence.intrinsicOpenFormEquiv E W 2
  apply e.injective
  rw [e.map_zero]
  apply Subtype.ext
  have h := Algebraic.HolomorphicForms.openSmoothFormMap_intrinsic_pure X U 2
    (Algebraic.Forms.differential Γ(X.left, U) 1 a)
  apply PurePullback.pureManifoldForm_eq_zero_of_offDiagonal_top h
  · rw [hdim]
  · decide

/-- Compatible algebraic one-forms on a cover of a smooth complex curve give
one closed pure `(1,0)` form on the native analytic manifold. -/
theorem exists_closedPure_of_openOneForms (hdim : Module.finrank ℂ E = 1)
    {I : Type} (U : I → X.left.Opens) (hcover : ∀ x : X.left, ∃ i, x ∈ U i)
    (a : ∀ i, Algebraic.Forms.Form Γ(X.left, U i) 1)
    (hcompat : Open.SmoothOpenManifoldForm.Compatible
      (fun i => Open.SmoothForms.openSmoothFormMap X (U i) 1 (a i))) :
    ∃ η : ManifoldDeRham.manifoldClosedForms E M 1,
      ManifoldBidegree.HasManifoldBidegree E M 1 0 η.val.val ∧
      ∀ i, Algebra.SmoothManifoldForm.onOpen (Open.AffineIsoEvaluation.analyticOpen X (U i)) η.val =
        Open.SmoothForms.openSmoothFormMap X (U i) 1 (a i) := by
  let W := fun i => Open.AffineIsoEvaluation.analyticOpen X (U i)
  let form := fun i => Open.SmoothForms.openSmoothFormMap X (U i) 1 (a i)
  have hw : ∀ x : M, ∃ i, x ∈ W i := fun x => hcover (ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPoints.underlying x)
  have hW : ((⊤ : Opens M) : Set M) ⊆ ⋃ i, (W i : Set M) :=
    fun x _ => Set.mem_iUnion.mpr (hw x)
  have hform : Open.SmoothOpenManifoldForm.Compatible form := hcompat
  let topForm := Open.SmoothOpenManifoldForm.glue (fun _ => le_top) hW form hform
  let globalForm := Open.SmoothOpenManifoldForm.toGlobal topForm
  have hlocal (i : I) : Algebra.SmoothManifoldForm.onOpen (W i) globalForm = form i := by
    apply Open.SmoothOpenManifoldForm.ext
    intro x
    exact (Open.SmoothOpenManifoldForm.toGlobal_apply topForm x).trans
      (Open.SmoothOpenManifoldForm.glue_apply (fun _ => le_top) hW form hform _ i x.property)
  have hclosed : Algebra.SmoothManifoldForm.d globalForm = 0 := by
    apply Algebra.SmoothManifoldForm.ext
    intro x
    obtain ⟨i, hi⟩ := hw x
    have h : Algebra.SmoothManifoldForm.onOpen (W i) (Algebra.SmoothManifoldForm.d globalForm) = 0 := by
      rw [← Algebra.SmoothManifoldForm.onOpen_d, hlocal]
      exact openSmoothFormMap_one_closed X hdim (U i) (a i)
    exact congrArg (fun f : Open.SmoothOpenManifoldForm E (W i) 2 => f ⟨x, hi⟩) h
  refine ⟨⟨globalForm, hclosed⟩, ?_, hlocal⟩
  intro e he y hy
  obtain ⟨i, hi⟩ := hw (e.symm y)
  have hp := (Open.IntrinsicPurity.Holomorphic.intrinsicOpenFormEquiv_pure_iff
    (p := 1) (q := 0) (form i)).mp
    (Algebraic.HolomorphicForms.openSmoothFormMap_intrinsic_pure X (U i) 1 (a i)) e he y hy hi
  have hEq : (form i).extension.inChart e y = globalForm.val.inChart e y := by
    change ((form i).extension (e.symm y)).compContinuousLinearMap _ =
      (globalForm.val (e.symm y)).compContinuousLinearMap _
    rw [Open.SmoothOpenManifoldForm.extension_apply _ ⟨e.symm y, hi⟩, ← hlocal i]
    rfl
  rwa [hEq] at hp

#print axioms openSmoothFormMap_one_closed
#print axioms exists_closedPure_of_openOneForms

variable (b : Mumford.CyclicPeriodField.CoverType)
  (p : Mumford.Cubic.IncidenceIndex → ℂ) (hp : Function.Injective p)

local notation "C" => compactPeriodVariety b p hp

/-- The canonical Betti class of a closed holomorphic form on the actual
normalization belongs to its native first Hodge filtration. -/
theorem compactPeriod_pureOne_deRhamBetti_mem_F1
    (η : ManifoldDeRham.manifoldClosedForms (C).analyticModel (C).analyticSpace 1)
    (hη : ManifoldBidegree.HasManifoldBidegree (C).analyticModel (C).analyticSpace 1 0 η.val.val) :
    ((C).deRhamBettiIso 1).hom ((C).deRhamClass 1 η) ∈
      Target.projectiveBettiHodgeFiltration (compactPeriodSmoothProjectivePresentation b p hp) 1 1 := by
  rw [compactPeriodBetti_F1_eq_holomorphic]
  let c : (C).complexCohomology 1 := ((C).deRhamBettiIso 1).hom ((C).deRhamClass 1 η)
  have hc : c ∈ (C).pureBettiSubspace 1 0 :=
    ((C).mem_pureBettiSubspace_iff 1 0 c).mpr
      ⟨η, (CovectorAction.hasManifoldBidegree_iff_tangentBidegree _).mp hη, rfl⟩
  change c ∈ (C).presentation.pureBettiSubspace 1 0
  apply ((C).presentation.mem_pureBettiSubspace_iff 1 0 c).mpr
  intro Z
  rw [(C).presentation.componentBettiEquiv_apply]
  exact IntegralProjectiveVariety.complexBettiPullback_mem_pureBettiSubspace
    ((C).presentation.componentInclusionOver Z) 1 0 hc

#print axioms compactPeriod_pureOne_deRhamBetti_mem_F1

end

end MumfordUpstream.CyclicPeriodCompactCurve
