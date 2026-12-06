import MumfordUpstream.PointedHorizontalCurve
import OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.BirationalPrincipalDivisor
import OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.Normalization.Fields
import OAI.AlgebraicGeometry.Divisors.LineBundles.Point.DimensionBound
import OAI.AlgebraicGeometry.NumericalDimension.SmoothParameters

/-! A prescribed point on a proper dominating parameter component is
the image of a point on a smooth integral finite multisection. -/

namespace MumfordUpstream.PointedSmoothHorizontalCurve

open AlgebraicGeometry CategoryTheory Order TopologicalSpace
open OAI.AlgebraicGeometry.CycleClass.Geometric.GenericPoint
open OAI.AlgebraicGeometry.Cycles.Functoriality.FunctionFields.Construction
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

private abbrev Line := Spec (.of ℂ[X])

/-- The morphism from the normalized pointed multisection is finite.
No smoothness condition is imposed on the original parameter component. -/
theorem exists_pointed_smooth_finite_horizontal_curve {X : Scheme} [IsIntegral X] [IsNoetherian X]
    (g : X ⟶ ProjectiveSpace.complexBase) [LocallyOfFiniteType g]
    (f : X ⟶ Line) [IsProper f] (hη : f (genericPoint X) = genericPoint Line)
    (x : X) (hx : IsClosed {x}) (c : ℂ) (hc : f x = Affine.ParameterFiber.point ℂ c) :
    ∃ (C : Scheme) (j : C ⟶ X), ∃ (_ : IsIntegral C),
      x ∈ Set.range j ∧ IsFinite j ∧ SmoothOfRelativeDimension 1 (j ≫ g) ∧
      IsFinite (j ≫ f) ∧ Function.Surjective (j ≫ f) := by
  obtain ⟨W, hxW, _, hWdim, hfinite, hsurj⟩ :=
    PointedHorizontalCurve.exists_pointed_finite_horizontal_curve g f hη x hx c hc
  let Y := reducedSupportScheme W
  let i := reducedSupportι W
  let C := Normalization.Scheme.normalization Y
  let n := Normalization.Scheme.normalizationMap Y
  let j := n ≫ i
  let : IsFinite n := Normalization.Scheme.normalizationMap_isFinite Y (i ≫ g)
  let : IsFinite (i ≫ f) := hfinite
  let : IsFinite j := inferInstanceAs (IsFinite (n ≫ i))
  let : IsFinite (j ≫ f) := by
    change IsFinite ((n ≫ i) ≫ f)
    rw [Category.assoc]
    infer_instance
  have hn := Normalization.Scheme.normalizationMap_surjective Y
  have hj : Function.Surjective (j ≫ f) := by
    rw [show j ≫ f = n ≫ (i ≫ f) from Category.assoc _ _ _]
    exact hsurj.comp hn
  have hne : genericPoint Line ≠ Affine.ParameterFiber.point ℂ c := by
    intro he
    have hm := (Affine.ParameterFiber.mem_iff ℂ (genericPoint Line) c).mpr he
    rw [genericPoint_eq_bot_of_affine] at hm
    exact Polynomial.X_sub_C_ne_zero c hm
  obtain ⟨a, ha⟩ := hj (genericPoint Line)
  obtain ⟨b, hb⟩ := hj (Affine.ParameterFiber.point ℂ c)
  let : Nontrivial C := ⟨⟨a, b, fun he => hne (ha.symm.trans ((congrArg (j ≫ f) he).trans hb))⟩⟩
  have hxj : x ∈ Set.range j := by
    have hmem : x ∈ Set.range i := (range_reducedSupportι W).symm ▸ hxW
    obtain ⟨y, hy⟩ := hmem
    obtain ⟨z, hz⟩ := hn y
    exact ⟨z, (congrArg i hz).trans hy⟩
  let : IsIntegral C := inferInstanceAs (IsIntegral (Normalization.Scheme.normalization Y))
  have hng := Normalization.Fields.normalizationMap_genericPoint Y
  let : IsIso (genericFieldMap n hng) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (Normalization.Fields.normalizationFieldMap_bijective Y)
  have hd : TranscendenceDimension.schemeTranscendenceDimension (j ≫ g) = 1 := by
    change TranscendenceDimension.schemeTranscendenceDimension ((n ≫ i) ≫ g) = 1
    rw [Category.assoc, ← BirationalPrincipalDivisor.dimension_eq_of_birational n hng, hWdim]
  have hcod (z : C) : coheight z ≤ 1 := by
    have h := OAI.AlgebraicGeometry.Divisors.LineBundles.Point.DimensionBound.BundleCycles.coheight_add_pointDimension_le
      (j ≫ g) z
    rw [hd, Nat.cast_one] at h
    exact le_trans le_self_add h
  have hs : SmoothOfRelativeDimension 1 (j ≫ g) :=
    OAI.NumericalDimensionOne.smooth_dimension_one_of_normal_curve (j ≫ g)
      (Normalization.Scheme.normalization_stalk_integrallyClosed Y) hcod
  exact ⟨C, j, inferInstance, hxj, inferInstance, hs, inferInstance, hj⟩

#print axioms exists_pointed_smooth_finite_horizontal_curve

end
end MumfordUpstream.PointedSmoothHorizontalCurve
