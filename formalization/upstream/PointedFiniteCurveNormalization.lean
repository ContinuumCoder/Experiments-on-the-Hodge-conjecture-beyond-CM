import MumfordUpstream.PointedHilbertMultisection
import OAI.AlgebraicGeometry.Divisors.LineBundles.Finite.PointSupport

/-! Smooth normalizations of finite dominant complex curves and their
specified complex points. -/

namespace MumfordUpstream.PointedFiniteCurveNormalization

open AlgebraicGeometry CategoryTheory TopologicalSpace
open OAI.AlgebraicGeometry.CycleClass.Geometric.GenericPoint
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula
open OAI.AlgebraicGeometry.Divisors.LineBundles
open MumfordUpstream.CurveProjectiveHilbertFamilies
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

private abbrev A := Spec (.of ℂ[X])
private abbrev scalar : A ⟶ ProjectiveSpace.complexBase :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[X]))

theorem normalization_finite_curve_geometry {R : Scheme} [IsIntegral R]
    (p : R ⟶ A) [IsFinite p] (hη : genericPoint A ∈ Set.range p) :
    let n := Normalization.Scheme.normalizationMap R
    IsFinite n ∧ SmoothOfRelativeDimension 1 (n ≫ p ≫ scalar) ∧
      TranscendenceDimension.schemeTranscendenceDimension (n ≫ p ≫ scalar) = 1 := by
  let N := Normalization.Scheme.normalization R
  let n := Normalization.Scheme.normalizationMap R
  let : LocallyOfFiniteType scalar := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType ℂ ℂ[X]))
  let : IsLocallyNoetherian R := LocallyOfFiniteType.isLocallyNoetherian p
  let : CompactSpace R := QuasiCompact.compactSpace_of_compactSpace p
  let : IsNoetherian R := ⟨⟩
  let : IsFinite n := Normalization.Scheme.normalizationMap_isFinite R (p ≫ scalar)
  let : IsFinite (n ≫ p) := inferInstance
  let g := n ≫ p
  have hgη : genericPoint A ∈ Set.range g := by
    obtain ⟨x, hx⟩ := hη
    obtain ⟨y, hy⟩ := Normalization.Scheme.normalizationMap_surjective R x
    exact ⟨y, (congrArg p hy).trans hx⟩
  have hη' : g (genericPoint N) = genericPoint A := by
    have hd : DenseRange g := by
      rw [denseRange_iff_closure_range]
      apply Set.eq_univ_of_univ_subset
      rw [← genericPoint_spec A]
      exact closure_mono (Set.singleton_subset_iff.mpr hgη)
    have h := (genericPoint_spec N).image g.continuous
    rw [Set.image_univ, hd.closure_range] at h
    exact h.eq (genericPoint_spec A)
  have hdA : TranscendenceDimension.schemeTranscendenceDimension scalar = 1 := by
    rw [Affine.DimensionBridge.BundleCycles.schemeTranscendenceDimension_spec_algebra,
      Polynomial.trdeg_of_isDomain]
    simp
  have hd : TranscendenceDimension.schemeTranscendenceDimension (n ≫ p ≫ scalar) = 1 := by
    rw [← Category.assoc, ← Finite.PointSupport.BundleCycles.schemeDimension_eq_of_finite g hη' scalar]
    exact hdA
  have hcod (x : N) : Order.coheight x ≤ 1 := by
    have h := Point.DimensionBound.BundleCycles.coheight_add_pointDimension_le (n ≫ p ≫ scalar) x
    rw [hd, Nat.cast_one] at h
    exact le_trans le_self_add h
  let : IsDominant g := by
    refine ⟨?_⟩
    rw [denseRange_iff_closure_range]
    apply Set.eq_univ_of_univ_subset
    rw [← genericPoint_spec A]
    exact closure_mono (Set.singleton_subset_iff.mpr hgη)
  let : Nontrivial A := ⟨⟨genericPoint A, Affine.ParameterFiber.point ℂ 0, by
    intro he
    have h := (Affine.ParameterFiber.mem_iff ℂ (genericPoint A) 0).mpr he
    rw [genericPoint_eq_bot_of_affine] at h
    exact Polynomial.X_sub_C_ne_zero 0 (Ideal.mem_bot.mp h)⟩⟩
  let : Nontrivial N := g.surjective.nontrivial
  have hs := OAI.NumericalDimensionOne.smooth_dimension_one_of_normal_curve (n ≫ p ≫ scalar)
    (Normalization.Scheme.normalization_stalk_integrallyClosed R) hcod
  exact ⟨inferInstance, hs, hd⟩

theorem normalization_lift_complex_point {R : Scheme} [IsIntegral R]
    (p : R ⟶ A) [IsFinite p] (hη : genericPoint A ∈ Set.range p)
    (x : Spec (.of ℂ) ⟶ R) :
    ∃ s : Spec (.of ℂ) ⟶ Normalization.Scheme.normalization R,
      s ≫ Normalization.Scheme.normalizationMap R = x := by
  let n := Normalization.Scheme.normalizationMap R
  let : IsFinite n := (normalization_finite_curve_geometry p hη).1
  exact lift_complex_point_over_range x n
    (Normalization.Scheme.normalizationMap_surjective R _)

#print axioms normalization_finite_curve_geometry
#print axioms normalization_lift_complex_point

end
end MumfordUpstream.PointedFiniteCurveNormalization
