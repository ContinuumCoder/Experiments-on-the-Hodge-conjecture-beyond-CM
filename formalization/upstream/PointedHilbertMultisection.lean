import MumfordUpstream.PointedSmoothHorizontalCurve
import MumfordUpstream.HilbertComponentPaths
import MumfordUpstream.PolynomialFibrePrincipalOpen
import OAI.AlgebraicGeometry.Foundations.Scheme.ComplexPointExistence
import OAI.AlgebraicGeometry.Cycles.Functoriality.GenericEtale
import OAI.AlgebraicGeometry.Divisors.LineBundles.Affine.DimensionBridge

/-! A smooth finite multisection of a dominating Hilbert component can
retain a prescribed classifying point, including points over a branch
value of the resulting map to the affine parameter line. -/

namespace MumfordUpstream.CurveProjectiveHilbertFamilies

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open MumfordUpstream.PointedSmoothHorizontalCurve
open MumfordUpstream.PolynomialFibrePrincipalOpen
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.HilbertScheme.Presentations
open OAI.AlgebraicGeometry.CycleClass.Geometric.GenericPoint
open OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

private abbrev Line := Spec (.of ℂ[X])
private abbrev scalar : Line ⟶ ProjectiveSpace.complexBase :=
  Spec.map (CommRingCat.ofHom Polynomial.C)

private theorem evalPoint_over (c : ℂ) : evalPoint c ≫ scalar = 𝟙 _ := by
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext a
  exact Polynomial.eval_C

theorem lift_complex_point_over_range {X : Scheme}
    (z : Spec (.of ℂ) ⟶ X) {Y : Scheme} (j : Y ⟶ X) [LocallyOfFiniteType j]
    (hz : z (IsLocalRing.closedPoint ℂ) ∈ Set.range j) :
    ∃ y : Spec (.of ℂ) ⟶ Y, y ≫ j = z := by
  let T := pullback j z
  let p := pullback.fst j z
  let q := pullback.snd j z
  have hm : IsLocalRing.closedPoint ℂ ∈ Set.range q := by
    rw [Scheme.Pullback.range_snd]
    exact hz
  obtain ⟨w, _⟩ := hm
  let : Nonempty T := ⟨w⟩
  let : LocallyOfFiniteType q := inferInstanceAs (LocallyOfFiniteType (pullback.snd j z))
  let : JacobsonSpace T := LocallyOfFiniteType.jacobsonSpace q
  obtain ⟨t, ht⟩ := (dense_iff_closure_eq.mpr (closure_closedPoints (X := T))).nonempty
  let a := pointOfClosedPoint q t ht
  refine ⟨a ≫ p, ?_⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc, pointOfClosedPoint_comp q t ht, Category.id_comp]

private theorem lift_classifying_point_to_component {X : Over Line}
    {B : Has.Core.ProjectivePresentation X} {P : Polynomial ℚ} (H : ProjectiveHilbertFamily B P)
    (D : H.Components)
    (c : ℂ) (a : Over.mk (evalPoint c) ⟶ H.parameter)
    (ha : a.left (⊥ : PrimeSpectrum ℂ) ∈ D.val) :
    ∃ x : schemeComplexPoints (H.componentOverComplex (S := Over.mk scalar) D),
      x.left ≫ reducedSupportι (H.componentSupport D) = a.left ∧
      IsClosed ({schemeComplexPoints.underlying x} :
        Set (reducedSupportScheme (H.componentSupport D))) ∧
      H.componentMap D (schemeComplexPoints.underlying x) = Affine.ParameterFiber.point ℂ c := by
  let X₀ := reducedSupportScheme (H.componentSupport D)
  let f := H.componentMap D
  let g := f ≫ scalar
  let : LocallyOfFiniteType scalar := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType ℂ ℂ[X]))
  let : LocallyOfFiniteType g := inferInstanceAs (LocallyOfFiniteType (H.componentMap D ≫ scalar))
  let a₀ : schemeComplexPoints (H.parameterOverComplex (S := Over.mk scalar)) :=
    Over.homMk a.left (by
      change a.left ≫ H.parameter.hom ≫ scalar = 𝟙 _
      rw [← Category.assoc, a.w]
      exact evalPoint_over c)
  have hp : a₀ ∈ Set.range (schemeComplexPoints.map (H.componentInclusion (S := Over.mk scalar) D)) := by
    rw [ProjectiveHilbertFamily.componentInclusion_pointRange (S := Over.mk scalar) H D]
    change a.left (⊥ : PrimeSpectrum ℂ) ∈ D.val
    exact ha
  obtain ⟨x, hx⟩ := hp
  have hx' : x.left ≫ (reducedSupportι (H.componentSupport D)) = a.left :=
    congrArg Over.Hom.left hx
  have hxc : IsClosed ({schemeComplexPoints.underlying x} : Set X₀) :=
    by
      have h := ((ComplexPointExistence.complexOverPointsEquivClosedPoints g) x).property
      change IsClosed ({x.left (IsLocalRing.closedPoint ℂ)} : Set X₀) at h
      change IsClosed ({x.left (⊥ : PrimeSpectrum ℂ)} : Set X₀)
      rw [show (⊥ : PrimeSpectrum ℂ) = IsLocalRing.closedPoint ℂ from Subsingleton.elim _ _]
      exact h
  have hxf : f (schemeComplexPoints.underlying x) = Affine.ParameterFiber.point ℂ c := by
    have hk : x.left ≫ f = evalPoint c := by
      rw [show f = reducedSupportι (H.componentSupport D) ≫ H.parameter.hom from rfl,
        ← Category.assoc, hx']
      exact a.w
    change (x.left ≫ f) (⊥ : PrimeSpectrum ℂ) = _
    rw [hk, ← Affine.ParameterFiber.point_spec]
    rw [show (⊥ : PrimeSpectrum ℂ) = IsLocalRing.closedPoint ℂ from Subsingleton.elim _ _]
    rfl
  exact ⟨x, hx', hxc, hxf⟩

private theorem genericPoint_componentMap {X : Over Line}
    {B : Has.Core.ProjectivePresentation X} {P : Polynomial ℚ} (H : ProjectiveHilbertFamily B P)
    (D : H.Components) (hDom : genericPoint Line ∈ Set.range (H.componentMap D)) :
    H.componentMap D (genericPoint (reducedSupportScheme (H.componentSupport D))) = genericPoint Line := by
  let f := H.componentMap D
  have hD : DenseRange f := by
    rw [denseRange_iff_closure_range]
    apply Set.eq_univ_of_univ_subset
    rw [← genericPoint_spec Line]
    exact closure_mono (Set.singleton_subset_iff.mpr hDom)
  have hh := (genericPoint_spec (reducedSupportScheme (H.componentSupport D))).image f.continuous
  rw [Set.image_univ, hD.closure_range] at hh
  exact hh.eq (genericPoint_spec Line)

private theorem scalar_locallyOfFiniteType : LocallyOfFiniteType scalar :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType ℂ ℂ[X]))

private theorem scalar_dimension :
    TranscendenceDimension.schemeTranscendenceDimension scalar = 1 := by
  change TranscendenceDimension.schemeTranscendenceDimension
    (Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[X]))) = _
  rw [OAI.AlgebraicGeometry.Divisors.LineBundles.Affine.DimensionBridge.BundleCycles.schemeTranscendenceDimension_spec_algebra,
    Polynomial.trdeg_of_isDomain]
  simp

/-- The finite multisection is the reduced support of an integral
curve and contains the prescribed classifying morphism on the full
affine chart. Its restriction is finite étale over a generic open. -/
theorem exists_pointed_finiteEtale_Hilbert_multisection {X : Over Line}
    {B : Has.Core.ProjectivePresentation X} {P : Polynomial ℚ} (H : ProjectiveHilbertFamily B P)
    (D : H.Components) (hDom : genericPoint Line ∈ Set.range (H.componentMap D))
    (c : ℂ) (a : Over.mk (evalPoint c) ⟶ H.parameter)
    (ha : a.left (⊥ : PrimeSpectrum ℂ) ∈ D.val) :
    ∃ (R : IrreducibleCloseds (reducedSupportScheme (H.componentSupport D))) (U : Line.Opens),
      let p := reducedSupportι R ≫ H.componentMap D
      genericPoint Line ∈ U ∧ IsFinite (p ∣_ U) ∧ Etale (p ∣_ U) ∧
        Function.Surjective (p ∣_ U) ∧ IsFinite p ∧
        ∃ s : Spec (.of ℂ) ⟶ reducedSupportScheme R,
          s ≫ reducedSupportι R ≫ reducedSupportι (H.componentSupport D) = a.left := by
  let X₀ := reducedSupportScheme (H.componentSupport D)
  let f := H.componentMap D
  let g := f ≫ scalar
  let : LocallyOfFiniteType scalar := scalar_locallyOfFiniteType
  let : LocallyOfFiniteType g := inferInstanceAs (LocallyOfFiniteType (H.componentMap D ≫ scalar))
  let : IsLocallyNoetherian X₀ := LocallyOfFiniteType.isLocallyNoetherian g
  let : CompactSpace X₀ := QuasiCompact.compactSpace_of_compactSpace f
  let : IsNoetherian X₀ := ⟨⟩
  obtain ⟨x, hx', hxc, hxf⟩ := lift_classifying_point_to_component H D c a ha
  obtain ⟨R, hR, hη, hdim, hFin, hSurj⟩ :=
    PointedHorizontalCurve.exists_pointed_finite_horizontal_curve g f (genericPoint_componentMap H D hDom)
      (schemeComplexPoints.underlying x) hxc c hxf
  let p := reducedSupportι R ≫ f
  let : IsFinite p := hFin
  have hd : TranscendenceDimension.schemeTranscendenceDimension scalar =
      TranscendenceDimension.schemeTranscendenceDimension (p ≫ scalar) := by
    rw [scalar_dimension, Category.assoc]
    exact hdim.symm
  obtain ⟨U, hU, hFinU, hEtU⟩ :=
    OAI.AlgebraicGeometry.Cycles.Functoriality.GenericEtale.Construction.exists_generic_finiteEtale_open
      p scalar hη hd
  have hSurjU : Function.Surjective (p ∣_ U) := by
    intro t
    obtain ⟨z, hz⟩ := hSurj (U.ι t)
    refine ⟨⟨z, ?_⟩, ?_⟩
    · change p z ∈ U
      rw [hz]
      exact t.property
    · apply U.ι.injective
      rw [← Scheme.Hom.comp_apply, morphismRestrict_ι]
      exact hz
  have hX : x.left (IsLocalRing.closedPoint ℂ) ∈ Set.range (reducedSupportι R) := by
    rw [range_reducedSupportι,
      ← show (⊥ : PrimeSpectrum ℂ) = IsLocalRing.closedPoint ℂ from Subsingleton.elim _ _]
    exact hR
  obtain ⟨s, hs⟩ := lift_complex_point_over_range x.left (reducedSupportι R) hX
  refine ⟨R, U, hU, hFinU, hEtU, hSurjU, hFin, s, ?_⟩
  rw [← Category.assoc, hs, hx']

/-- The actual complex classifying morphism factors through the
constructed smooth curve. Its finite map to the affine line retains
the original parameter map of the Hilbert component. -/
theorem exists_pointed_smooth_Hilbert_multisection {X : Over Line}
    {B : Has.Core.ProjectivePresentation X} {P : Polynomial ℚ} (H : ProjectiveHilbertFamily B P)
    (D : H.Components) (hDom : genericPoint Line ∈ Set.range (H.componentMap D))
    (c : ℂ) (a : Over.mk (evalPoint c) ⟶ H.parameter)
    (ha : a.left (⊥ : PrimeSpectrum ℂ) ∈ D.val) :
    ∃ (C : Scheme) (j : C ⟶ H.parameter.left) (s : Spec (.of ℂ) ⟶ C),
      ∃ (_ : IsIntegral C), IsFinite j ∧ SmoothOfRelativeDimension 1 (j ≫ H.parameter.hom ≫ scalar) ∧
        IsFinite (j ≫ H.parameter.hom) ∧ Function.Surjective (j ≫ H.parameter.hom) ∧ s ≫ j = a.left := by
  let X₀ := reducedSupportScheme (H.componentSupport D)
  let f := H.componentMap D
  let g := f ≫ scalar
  let : LocallyOfFiniteType scalar := scalar_locallyOfFiniteType
  let : LocallyOfFiniteType g := inferInstanceAs (LocallyOfFiniteType (H.componentMap D ≫ scalar))
  let : IsLocallyNoetherian X₀ := LocallyOfFiniteType.isLocallyNoetherian g
  let : CompactSpace X₀ := QuasiCompact.compactSpace_of_compactSpace f
  let : IsNoetherian X₀ := ⟨⟩
  obtain ⟨x, hx', hxc, hxf⟩ := lift_classifying_point_to_component H D c a ha
  obtain ⟨C, k, hC, hLift, hFin, hSmooth, hFinMap, hSurj⟩ :=
    exists_pointed_smooth_finite_horizontal_curve g f (genericPoint_componentMap H D hDom)
      (schemeComplexPoints.underlying x) hxc c hxf
  let : IsIntegral C := hC
  let : IsFinite k := hFin
  let j := k ≫ reducedSupportι (H.componentSupport D)
  have hLift' : x.left (IsLocalRing.closedPoint ℂ) ∈ Set.range k := by
    rw [← show (⊥ : PrimeSpectrum ℂ) = IsLocalRing.closedPoint ℂ from Subsingleton.elim _ _]
    exact hLift
  obtain ⟨s, hs⟩ := lift_complex_point_over_range x.left k hLift'
  refine ⟨C, j, s, hC, inferInstanceAs (IsFinite (k ≫ reducedSupportι (H.componentSupport D))), ?_, ?_, ?_, ?_⟩
  · simpa only [j, g, f, ProjectiveHilbertFamily.componentMap, Category.assoc] using hSmooth
  · simpa only [j, f, ProjectiveHilbertFamily.componentMap, Category.assoc] using hFinMap
  · simpa only [j, f, ProjectiveHilbertFamily.componentMap, Category.assoc] using hSurj
  · rw [← Category.assoc, hs, hx']

#print axioms exists_pointed_smooth_Hilbert_multisection
#print axioms exists_pointed_finiteEtale_Hilbert_multisection

end
end MumfordUpstream.CurveProjectiveHilbertFamilies
