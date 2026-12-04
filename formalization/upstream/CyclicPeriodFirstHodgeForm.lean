import MumfordUpstream.CyclicPeriodClosedAnalyticForms
import MumfordUpstream.CyclicPeriodGlobalDifferential

/-! The first period differential on the two actual compact Kummer curves. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory TopologicalSpace Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.Comparison.Betti
open OAI.Analysis.DifferentialForms.Manifold
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

local notation "X" => (compactPeriodOver b p hp)
local notation "F" => (periodFiniteChart b p hp)
local notation "C" => (compactPeriodVariety b p hp)

local instance : IsIntegral (X).left := compactPeriodCurve_isIntegral b p hp
local instance : Smooth (X).hom := (F).structureSmooth

attribute [local instance] Algebraic.Sheaves.sectionAlgebra

/-- The native one-form presentation used by smooth de Rham realization. -/
abbrev localFirstOneForm (i : Bool) :
    Algebraic.Forms.Form Γ((X).left, (F).firstDifferentialOpen i) 1 :=
  KaehlerEquivalence.kaehlerToOneForm ((F).sectionAlgebra i)
    (periodLocalFirstDifferential p hp b i)

private theorem localFirstOneForm_compat :
    Open.SmoothOpenManifoldForm.Compatible (fun i =>
      Open.SmoothForms.openSmoothFormMap X ((F).firstDifferentialOpen i) 1
        (localFirstOneForm b p hp i)) := by
  let U := (F).firstDifferentialOpen false
  let V := (F).firstDifferentialOpen true
  let W := (F).overlap
  have hU : W ≤ U := inf_le_left
  have hV : W ≤ V := inf_le_right
  have h := congrArg (KaehlerEquivalence.kaehlerToOneForm (F).overlapAlgebra)
    (periodLocalFirstDifferentials_agree p hp b)
  simp only [kaehlerToOneForm_pullback] at h
  change Algebraic.Forms.pullback (Algebraic.Sheaves.sectionRestriction X (homOfLE hU).op)
      1 (localFirstOneForm b p hp false) =
    Algebraic.Forms.pullback (Algebraic.Sheaves.sectionRestriction X (homOfLE hV).op)
      1 (localFirstOneForm b p hp true) at h
  have hs := congrArg (Open.SmoothForms.openSmoothFormMap X W 1) h
  rw [Open.SmoothForms.openSmoothFormMap_restrict, Open.SmoothForms.openSmoothFormMap_restrict] at hs
  intro i j x hi hj
  cases i <;> cases j
  · rfl
  · exact congrArg (fun g => g ⟨x, ⟨hi, hj⟩⟩) hs
  · exact (congrArg (fun g => g ⟨x, ⟨hj, hi⟩⟩) hs).symm
  · rfl

private theorem nativeModel_finrank_one :
    Module.finrank ℂ (RegularSmoothness.NativeModel X) = 1 := by
  change Module.finrank ℂ (Fin (Betti.AffineDimension.Realization.functionFieldDifferentialDimension
    (compactPeriodStructureMap b p hp)) → ℂ) = 1
  rw [Module.finrank_pi, Fintype.card_fin, compactPeriod_functionFieldDifferentialDimension]

/-- The actual analytic realization of the finite and reciprocal forms is a
single closed form of type `(1,0)` on the compact normalization. -/
theorem exists_closedPure_firstPeriodForm :
    ∃ η : ManifoldDeRham.manifoldClosedForms
        (RegularSmoothness.NativeModel X)
        (ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPoints X) 1,
      ManifoldBidegree.HasManifoldBidegree _ _ 1 0 η.val.val ∧
      ∀ i, Algebra.SmoothManifoldForm.onOpen
          (Open.AffineIsoEvaluation.analyticOpen X ((F).firstDifferentialOpen i)) η.val =
        Open.SmoothForms.openSmoothFormMap X ((F).firstDifferentialOpen i) 1 (localFirstOneForm b p hp i) :=
  exists_closedPure_of_openOneForms X (nativeModel_finrank_one b p hp)
    (F).firstDifferentialOpen (F).firstDifferentialOpen_covers
    (localFirstOneForm b p hp) (localFirstOneForm_compat b p hp)

#print axioms exists_closedPure_firstPeriodForm

end

end MumfordUpstream.CyclicPeriodCompactCurve
