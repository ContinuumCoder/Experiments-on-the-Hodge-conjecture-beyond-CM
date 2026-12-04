import MumfordUpstream.CyclicPeriodFirstFormUnbranched
import MumfordUpstream.CyclicPeriodHolomorphicSheet
import OAI.AlgebraicGeometry.Comparison.Betti.Affine.OpenSectionEvaluation

/-! Evaluation on the actual finite chart along a compact Kummer sheet. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option Elab.async false

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

local notation "X" => (compactPeriodOver b p hp)
local notation "F" => (periodFiniteChart b p hp)
local notation "U" => (PeriodFiniteChart.firstDifferentialOpen (periodFiniteChart b p hp) false)
local notation "A" => (CommAlgCat.of ℂ (UnbranchedCoverRing b p))
local notation "B" => (PeriodFiniteChart.sectionAlgebra (periodFiniteChart b p hp) false)

private theorem finiteRange_affine : IsAffineOpen U := by
  let := (F).immersion
  have h := (Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion (F).inclusion.left).mpr
    (isAffineOpen_top (Spec (.of (F).algebra)))
  rw [Scheme.Hom.image_top_eq_opensRange] at h
  exact h

private theorem sectionInclusion_isOpen :
    IsOpenImmersion ((F).sectionInclusion false).left := by
  change IsOpenImmersion (finiteRange_affine b p hp).fromSpec
  infer_instance

private theorem unbranched_range_in_section :
    Set.range (compactPeriodUnbranchedOpenOver b p hp).left ⊆ Set.range ((F).sectionInclusion false).left := by
  intro x hx
  obtain ⟨y, hy⟩ := hx
  have h := congrArg (fun f : Spec (.of (UnbranchedCoverRing b p)) ⟶ compactPeriodCurve b p hp => f y)
    (finitePeriodToUnbranched_spec b p hp)
  have hx' : x ∈ Set.range (F).inclusion.left :=
    ⟨Spec.map (CommRingCat.ofHom (finitePeriodToUnbranched b p hp).toRingHom) y, h.trans hy⟩
  change x ∈ Set.range (finiteRange_affine b p hp).fromSpec
  rw [(finiteRange_affine b p hp).range_fromSpec]
  exact hx'

/-- Restrict regular functions on the actual finite range to the actual unbranched cover. -/
def finiteSectionToUnbranched : B →ₐ[ℂ] A :=
  PeriodFiniteChart.affineChartRestriction ((F).sectionInclusion false)
    (compactPeriodUnbranchedOpenOver b p hp) (sectionInclusion_isOpen b p hp)
    (unbranched_range_in_section b p hp)

theorem finiteSectionToUnbranched_spec :
    Spec.map (CommRingCat.ofHom (finiteSectionToUnbranched b p hp).toRingHom) ≫
      ((F).sectionInclusion false).left = compactPeriodUnbranchedOpen b p hp :=
  PeriodFiniteChart.affineChartRestriction_spec _ _ _ _

/-- The section-ring restriction agrees with the finite scheme restriction
when precomposed with the actual finite coordinate-ring map. -/
theorem finiteSectionToUnbranched_comp_finiteToSection :
    (finiteSectionToUnbranched b p hp).comp (F).finiteToSection = finitePeriodToUnbranched b p hp := by
  let := (F).immersion
  have h :
      Spec.map (CommRingCat.ofHom ((finiteSectionToUnbranched b p hp).toRingHom.comp
        (F).finiteToSection.toRingHom)) ≫ (F).inclusion.left =
      Spec.map (CommRingCat.ofHom (finitePeriodToUnbranched b p hp).toRingHom) ≫ (F).inclusion.left := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, (F).finiteToSection_spec,
      finiteSectionToUnbranched_spec, finitePeriodToUnbranched_spec]
  have he := congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono (F).inclusion.left).mp h))
  exact AlgHom.ext (fun x => RingHom.congr_fun he x)

/-- The disk point written as a point of the open range of the finite chart. -/
def compactPeriodFiniteDiskPoint (D : UnbranchedAnalyticDisk b p) (t : ℂ) :
    Open.AffineIsoEvaluation.analyticOpen X U :=
  Affine.OpenSectionEvaluation.affineOpenPointInOpen X U (finiteRange_affine b p hp)
    ((diskAffineEval D t).comp (finiteSectionToUnbranched b p hp))

theorem compactPeriodFiniteDiskPoint_val (D : UnbranchedAnalyticDisk b p) (t : ℂ) :
    (compactPeriodFiniteDiskPoint b p hp D t).val = compactPeriodDiskPoint b p hp D t := by
  let θ := finiteSectionToUnbranched b p hp
  let z := diskAffineEval D t
  let j := (F).sectionInclusion false
  let f := affineAlgHomOverSpecEquiv ℂ B A θ
  refine (Affine.OpenSectionEvaluation.affineOpenPointInOpen_val X U (finiteRange_affine b p hp)
    (z.comp θ)).trans ?_
  have h : f ≫ j = compactPeriodUnbranchedOpenOver b p hp := by
    apply Over.OverMorphism.ext
    exact finiteSectionToUnbranched_spec b p hp
  exact (schemeComplexPoints.affinePointMap_comap B A θ j z).symm.trans
    (congrArg (fun k : affineSchemeOver ℂ A ⟶ X => schemeComplexPoints.affinePointMap A k z) h)

/-- Native evaluation of an arbitrary regular finite coordinate at the compact sheet point. -/
theorem finiteSection_evaluate_on_disk (D : UnbranchedAnalyticDisk b p) (t : ℂ)
    (s : (F).algebra) :
    Open.AffineIsoEvaluation.sectionEvaluationOn X U ((F).finiteToSection s)
        (compactPeriodFiniteDiskPoint b p hp D t) =
      diskAffineEval D t (finitePeriodToUnbranched b p hp s) := by
  refine (Affine.OpenSectionEvaluation.sectionEvaluationOn_affineOpen X U (finiteRange_affine b p hp)
    ((diskAffineEval D t).comp (finiteSectionToUnbranched b p hp)) ((F).finiteToSection s)).trans ?_
  exact congrArg (fun f : (F).algebra →ₐ[ℂ] A => diskAffineEval D t (f s))
    (finiteSectionToUnbranched_comp_finiteToSection b p hp)

/-- On its disk, the unbranched affine point evaluates the coordinate pair to the actual parameter and root. -/
theorem diskAffineEval_parameter_and_root (D : UnbranchedAnalyticDisk b p)
    {t : ℂ} (ht : t ∈ Metric.ball D.center D.radius) :
    (diskAffineEval D t (unbranchedParameterCoordinate b p),
      diskAffineEval D t (unbranchedCoveringCoordinate b p)) = (t, D.root t) := by
  have h := unbranchedCoverAffineHomeomorph_coordinates b p (diskAffineEval D t)
  have hpoint : unbranchedCoverAffineHomeomorph b p (diskAffineEval D t) = D.point t ht := by
    rw [diskAffineEval_eq_homeomorph_symm D ht, Homeomorph.apply_symm_apply]
  rw [hpoint] at h
  exact h.symm

#print axioms finiteSectionToUnbranched_comp_finiteToSection
#print axioms finiteSection_evaluate_on_disk
#print axioms diskAffineEval_parameter_and_root

end

end MumfordUpstream.CyclicPeriodCompactCurve
