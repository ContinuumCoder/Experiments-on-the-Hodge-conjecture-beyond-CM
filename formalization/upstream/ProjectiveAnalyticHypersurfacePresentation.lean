import MumfordUpstream.CubicWitnessLineClosedFamily
import MumfordUpstream.CubicAmbientScrollPresentation
import MumfordUpstream.CubicCompactAmbientPointHomeomorph

/-! The actual closed projective ambient space and the jointly
holomorphic equations on its affine projective charts. -/

namespace MumfordUpstream.ProjectiveAnalyticHypersurfacePresentation

open CategoryTheory Set Topology
open AlgebraicGeometry
open Mumford.Cubic Mumford.CubicPlaneConfiguration
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicRelativePurity
open MumfordUpstream.CubicAmbientScroll MumfordUpstream.CubicAlgebraicAmbient
open MumfordUpstream.CubicAlgebraicFormsModel
open MumfordUpstream.CubicWitnessFiniteAffineAmbient (cubicAmbient_structure_eq)
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- A closed analytic hypersurface family given in the actual
complex-coordinate atlas of its ambient manifold. -/
structure AnalyticLineHypersurface {M : Type} [TopologicalSpace M] (m : ℕ)
    [ChartedSpace (Fin m → ℂ) M] (S : Set ℂ) (X : Set (S × M)) : Prop where
  closed : IsClosed X
  hypersurfaceCharts (s : S) (z : M) (hz : (s,z) ∈ X) :
    ∃ (c : OpenPartialHomeomorph M (Fin m → ℂ)),
      c ∈ atlas (Fin m → ℂ) M ∧ z ∈ c.source ∧
      ∃ F : ℂ × (Fin m → ℂ) → ℂ,
        (∀ (t : S) (y : Fin m → ℂ), AnalyticAt ℂ F (t.val,y)) ∧
        ∀ (t : S) (y : Fin m → ℂ), y ∈ c.target →
          (F (t.val,y) = 0 ↔ (t,c.symm y) ∈ X)

theorem cubicWitnessLine_isAnalyticHypersurface {S : Set ℂ} (q : CubicBranchParameter)
    (hGood : ∀ s ∈ S, Function.Injective (branchLineFromWitness q s).points ∧
      (branchLineFromWitness q s).toPlaneParameter ∈ certifiedCubicPlaneParameters) :
    AnalyticLineHypersurface 5 S (cubicWitnessLineTotal q S) := by
  obtain ⟨F,hF⟩ := branchLine_has_joint_analytic_projective_equations q hGood
  refine ⟨cubicWitnessLineTotal_isClosed q hGood,?_⟩
  intro s z _
  obtain ⟨a,ha⟩ := ambientAnalyticCharts_cover z
  let G (w : ℂ × AmbientModel) := F a.1 a.2 (w.1,modelToPatch a.2 w.2)
  refine ⟨ambientAnalyticChart a,mem_range_self a,ha,G,?_,?_⟩
  · intro t y
    exact AnalyticAt.comp (g := F a.1 a.2) (f := fun w : ℂ × AmbientModel => (w.1,modelToPatch a.2 w.2))
      (hF a.1 a.2 t (modelToPatch a.2 y)).1
      (analyticAt_fst.prod (((modelToPatch a.2).toContinuousLinearMap.analyticAt y).comp analyticAt_snd))
  · intro t y _
    rw [ambientAnalyticChart_symm_apply]
    change F a.1 a.2 (t.val,modelToPatch a.2 y) = 0 ↔
      ambientChartParametrization a y ∈
        cubicAnalyticLocus (coefficients (branchLineFromWitness q t.val).rows (branchLineFromWitness q t.val).gamma)
    rw [(hF a.1 a.2 t (modelToPatch a.2 y)).2,cubicAnalyticLocus_chart]
    rfl

/-- The analytification is presented by a projective ambient scheme;
the analytic zero sets are those of the native family in this same
ambient space. -/
theorem cubicWitnessLine_ambient_projectivePresentation {S : Set ℂ} (q : CubicBranchParameter)
    (hGood : ∀ s ∈ S, Function.Injective (branchLineFromWitness q s).points ∧
      (branchLineFromWitness q s).toPlaneParameter ∈ certifiedCubicPlaneParameters) :
    AnalyticLineHypersurface 5 S (cubicWitnessLineTotal q S) ∧
      Nonempty (SmoothProjective.ProjectivePresentation compactAmbientSchemeOver.left compactAmbientSchemeOver.hom) := by
  refine ⟨cubicWitnessLine_isAnalyticHypersurface q hGood,?_⟩
  have h : compactAmbientSchemeOver.hom = cubicAmbientToComplex := cubicAmbient_structure_eq.symm
  rw [h]
  exact cubicAmbient_projectivePresentation

#print axioms cubicWitnessLine_isAnalyticHypersurface
#print axioms cubicWitnessLine_ambient_projectivePresentation

end
end MumfordUpstream.ProjectiveAnalyticHypersurfacePresentation
