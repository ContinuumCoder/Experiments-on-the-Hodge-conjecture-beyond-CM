import MumfordUpstream.CyclicPeriodGlobalDifferential
import MumfordUpstream.CyclicPeriodCompactAnalytic

/-! Restriction of the first regular differential to the actual unbranched model. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Polynomial Mumford.Cubic Mumford.CyclicPeriodField
open Mumford.CyclicGaussianAffineNormalization Mumford.CyclicEisensteinAffineNormalization
open OAI.AlgebraicGeometry.AbelianScheme.TateComparison.FormConstants
open OAI.PiExponent
open scoped KaehlerDifferential

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

local notation "F" => (periodFiniteChart b p hp)
local notation "A" => (UnbranchedCoverRing b p)

private theorem unbranched_in_finite :
    Set.range (compactPeriodUnbranchedOpenOver b p hp).left ⊆ Set.range (F).inclusion.left := by
  change Set.range (compactPeriodUnbranchedOpen b p hp) ⊆ _
  rw [compactPeriodUnbranchedOpen_range]
  have hRange : Set.range (F).inclusion.left =
      (compactPeriodProjection b p hp) ⁻¹' Set.range (ProjectiveLine.chartMap ℂ false) := by
    cases b
    · exact compactGaussianAffineOpen_range p hp
    · exact compactEisensteinAffineOpen_range p hp
  rw [hRange]
  intro x hx
  exact Set.image_subset_range _ _ hx

def finitePeriodToUnbranched : (F).algebra →ₐ[ℂ] A :=
  PeriodFiniteChart.affineChartRestriction (F).inclusion (compactPeriodUnbranchedOpenOver b p hp)
    (F).immersion (unbranched_in_finite b p hp)

theorem finitePeriodToUnbranched_spec :
    Spec.map (CommRingCat.ofHom (finitePeriodToUnbranched b p hp).toRingHom) ≫ (F).inclusion.left =
      compactPeriodUnbranchedOpen b p hp :=
  PeriodFiniteChart.affineChartRestriction_spec _ _ _ _

private def unbranchedComplexToField : A →ₐ[ℂ] CurveField b p := by
  let f := (unbranchedToPeriodField b p).restrictScalars ℂ[X]
  refine ⟨f.toRingHom, fun c => ?_⟩
  change f (algebraMap ℂ A c) = algebraMap ℂ (CurveField b p) c
  rw [IsScalarTower.algebraMap_apply ℂ ℂ[X] A, AlgHom.commutes,
    ← IsScalarTower.algebraMap_apply]

private theorem finitePeriodToUnbranched_generic :
    (unbranchedComplexToField b p).comp (finitePeriodToUnbranched b p hp) =
      (F).generic := by
  let : IsOpenImmersion (F).inclusion.left := (F).immersion
  have h : Spec.map (CommRingCat.ofHom
      (((unbranchedComplexToField b p).comp
        (finitePeriodToUnbranched b p hp)).toRingHom)) ≫ (F).inclusion.left =
      Spec.map (CommRingCat.ofHom (F).generic.toRingHom) ≫ (F).inclusion.left := by
    change Spec.map (CommRingCat.ofHom ((unbranchedToPeriodField b p).toRingHom.comp
      (finitePeriodToUnbranched b p hp).toRingHom)) ≫ (F).inclusion.left = _
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, finitePeriodToUnbranched_spec,
      unbranchedGeneric_comp_open, (F).generic_spec]
  have he := congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono (F).inclusion.left).mp h))
  exact AlgHom.ext (fun x => RingHom.congr_fun he x)

def finitePeriodParameter : (F).algebra := by
  cases b
  · exact gaussianAffineParameter p
  · exact chartT p

def finitePeriodRoot : (F).algebra := by
  cases b
  · exact gaussianAffineCoveringCoordinate p
  · exact chartY p

private theorem finiteParameter_generic :
    (F).generic (finitePeriodParameter b p hp) = algebraMap ℂ[X] (CurveField b p) X := by
  cases b
  · exact (affineToField p).commutes X
  · let : Fact (Irreducible (coverPolynomial .eisenstein p)) := ⟨coverPolynomial_irreducible .eisenstein p hp⟩
    exact (eisensteinAffineToField p).commutes X

private theorem finiteRoot_generic :
    (F).generic (finitePeriodRoot b p hp) = coveringCoordinate b p := by
  cases b
  · apply AdjoinRoot.map_root
    apply dvd_of_eq
    simp [gaussianAffinePolynomial, coverPolynomial, CoverType.coverDegree]
  · let : Fact (Irreducible (coverPolynomial .eisenstein p)) := ⟨coverPolynomial_irreducible .eisenstein p hp⟩
    exact eisensteinAffineToField_y p

theorem finitePeriodRoot_smul_first :
    finitePeriodRoot b p hp • finitePeriodFirstForm p hp b =
      KaehlerDifferential.D ℂ (F).algebra (finitePeriodParameter b p hp) := by
  cases b
  · exact gaussianFiniteFirstEigenform_mul_root p hp
  · exact eisensteinFiniteFirstEigenform_mul_root p hp

theorem finitePeriodParameter_to_unbranched :
    finitePeriodToUnbranched b p hp (finitePeriodParameter b p hp) = unbranchedParameterCoordinate b p := by
  apply unbranchedToPeriodField_injective
  have h := congrArg (fun f : (F).algebra →ₐ[ℂ] CurveField b p => f (finitePeriodParameter b p hp))
    (finitePeriodToUnbranched_generic b p hp)
  change unbranchedToPeriodField b p (finitePeriodToUnbranched b p hp (finitePeriodParameter b p hp)) = _ at h
  rw [h, finiteParameter_generic]
  exact ((unbranchedToPeriodField b p).restrictScalars ℂ[X] |>.commutes X).symm

theorem finitePeriodRoot_to_unbranched :
    finitePeriodToUnbranched b p hp (finitePeriodRoot b p hp) = unbranchedCoveringCoordinate b p := by
  apply unbranchedToPeriodField_injective
  have h := congrArg (fun f : (F).algebra →ₐ[ℂ] CurveField b p => f (finitePeriodRoot b p hp))
    (finitePeriodToUnbranched_generic b p hp)
  change unbranchedToPeriodField b p (finitePeriodToUnbranched b p hp (finitePeriodRoot b p hp)) = _ at h
  rw [h, finiteRoot_generic]
  exact (unbranchedToPeriodField_root b p).symm

theorem finitePeriodFirstForm_restricts_unbranched :
    kaehlerChartPullback (finitePeriodToUnbranched b p hp) (finitePeriodFirstForm p hp b) =
      unbranchedFirstEigenform b p := by
  have h := congrArg (kaehlerChartPullback (finitePeriodToUnbranched b p hp))
    (finitePeriodRoot_smul_first b p hp)
  rw [kaehlerChartPullback_smul, kaehlerChartPullback_D,
    finitePeriodRoot_to_unbranched, finitePeriodParameter_to_unbranched] at h
  have he := congrArg (fun x : Ω[A⁄ℂ] => (↑(unbranchedCoveringUnit b p)⁻¹ : A) • x) h
  simpa [smul_smul, ← unbranchedCoveringUnit_val, unbranchedFirstEigenform] using he

#print axioms finitePeriodToUnbranched_spec
#print axioms finitePeriodFirstForm_restricts_unbranched

end

end MumfordUpstream.CyclicPeriodCompactCurve
