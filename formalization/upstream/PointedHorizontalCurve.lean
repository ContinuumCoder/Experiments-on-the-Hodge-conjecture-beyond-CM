import MumfordUpstream.PointedHorizontalCurvePrime
import Mathlib.RingTheory.KrullDimension.PID
import OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.Closed.PointDimension
import OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.Stalk.ParameterGerm
import OAI.AlgebraicGeometry.SheafCohomology.DimensionBound
import OAI.NumberTheory.PiExponent.Geometry.CurveMorphismFinite

/-! A flat Hilbert family on an integral parameter component over the
affine line can be pulled back to a horizontal integral curve through a
prescribed closed point of the component. -/

namespace MumfordUpstream.PointedHorizontalCurve

open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace Order
open OAI.AlgebraicGeometry.CycleClass.Geometric.GenericPoint
open OAI.AlgebraicGeometry.CycleClass.Thom.IntersectionGeometry
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula
open OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.Stalk.DivisorSupport
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

private abbrev Line := Spec (.of ℂ[X])

private theorem generic_ne_scalar (c : ℂ) :
    genericPoint Line ≠ Affine.ParameterFiber.point ℂ c := by
  intro h
  have hm := (Affine.ParameterFiber.mem_iff ℂ (genericPoint Line) c).mpr h
  rw [genericPoint_eq_bot_of_affine] at hm
  exact Polynomial.X_sub_C_ne_zero c hm

private theorem affineParameter_germ_nonzero {X : Scheme} [IsIntegral X]
    (f : X ⟶ Line) (h : f (genericPoint X) = genericPoint Line) (x : X) (c : ℂ) :
    Affine.ParameterFiber.germ ℂ f x c ≠ 0 := by
  have hη : IsUnit (Affine.ParameterFiber.germ ℂ f (genericPoint X) c) := by
    by_contra hn
    apply generic_ne_scalar c
    rw [← h, ← Affine.ParameterFiber.germ_mem_maximalIdeal]
    exact hn
  have hs : Stalk.ParameterGerm.globalSection f c ≠ 0 := by
    intro he
    apply hη.ne_zero
    rw [← Stalk.ParameterGerm.global_germ, he, map_zero]
  rw [← Stalk.ParameterGerm.global_germ]
  exact (map_ne_zero_iff _ (germ_injective_of_isIntegral X x (by trivial))).mpr hs

private theorem at_generalization_not_scalar {X : Scheme} (f : X ⟶ Line) (x : X) (c : ℂ)
    (q : PrimeSpectrum (X.presheaf.stalk x)) (hq : Affine.ParameterFiber.germ ℂ f x c ∉ q.asIdeal) :
    f (X.fromSpecStalk x q) ≠ Affine.ParameterFiber.point ℂ c := by
  let R := X.presheaf.stalk x
  let r := Affine.ParameterFiber.germ ℂ f x c
  have hu : IsUnit (algebraMap R (Localization.AtPrime q.asIdeal) r) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime q.asIdeal) q.asIdeal r).mpr hq
  have he : (StructureSheaf.stalkIso R q) (algebraMap R (Localization.AtPrime q.asIdeal) r) =
      StructureSheaf.toStalk R q r :=
    (StructureSheaf.stalkIso R q).commutes r
  have hu' : IsUnit ((X.fromSpecStalk x).stalkMap q
      (Affine.ParameterFiber.germ ℂ f (X.fromSpecStalk x q) c)) := by
    rw [Stalk.ParameterGerm.localization]
    exact he ▸ hu.map (StructureSheaf.stalkIso R q)
  have hu'' := (isUnit_map_iff ((X.fromSpecStalk x).stalkMap q).hom _).mp hu'
  intro hh
  exact ((Affine.ParameterFiber.germ_mem_maximalIdeal ℂ f (X.fromSpecStalk x q) c).mpr hh) hu''

private theorem eq_generic_of_specializes_at_other_scalar (z : PrimeSpectrum ℂ[X]) (c : ℂ)
    (hs : z ⤳ Affine.ParameterFiber.point ℂ c) (hne : z ≠ Affine.ParameterFiber.point ℂ c) :
    z = genericPoint Line := by
  let : EuclideanDomain ℂ[X] := Polynomial.instEuclideanDomain
  let : IsPrincipalIdealRing ℂ[X] := EuclideanDomain.instIsPrincipalIdealRing
  let : Ring.KrullDimLE 1 ℂ[X] := IsPrincipalIdealRing.krullDimLE_one ℂ[X]
  let : z.asIdeal.IsPrime := z.isPrime
  have hzero : z.asIdeal = ⊥ := by
    by_contra hn
    have hm : z.asIdeal.IsMaximal := Ideal.isMaximal_of_isPrime_of_ne_bot z.asIdeal hn
    have hle : z.asIdeal ≤ (Affine.ParameterFiber.point ℂ c).asIdeal :=
      (PrimeSpectrum.le_iff_specializes _ _).mpr hs
    exact hne (PrimeSpectrum.ext (hm.eq_of_le (Affine.ParameterFiber.point ℂ c).isPrime.ne_top hle))
  rw [genericPoint_eq_bot_of_affine]
  exact PrimeSpectrum.ext hzero

private theorem dimension_one_of_closed_point_coheight_one {X : Scheme} [IsIntegral X]
    (g : X ⟶ ProjectiveSpace.complexBase) [LocallyOfFiniteType g]
    (x : X) (hx : IsClosed {x}) (hcod : coheight x = 1) :
    TranscendenceDimension.schemeTranscendenceDimension g = 1 := by
  have hdim := OAI.AlgebraicGeometry.DivisorClass.Chern.SupportCodimension.Construction.pointClosure_dimension_add_one
    g x hcod
  rw [Closed.PointDimension.support_dimension g x hx, zero_add] at hdim
  exact hdim.symm

theorem exists_pointed_horizontal_curve {X : Scheme} [IsIntegral X] [IsNoetherian X]
    (g : X ⟶ ProjectiveSpace.complexBase) [LocallyOfFiniteType g]
    (f : X ⟶ Line) (hη : f (genericPoint X) = genericPoint Line)
    (x : X) (hx : IsClosed {x}) (c : ℂ) (hc : f x = Affine.ParameterFiber.point ℂ c) :
    ∃ W : IrreducibleCloseds X,
      x ∈ (W : Set X) ∧
      (reducedSupportι W ≫ f) (genericPoint (reducedSupportScheme W)) = genericPoint Line ∧
      TranscendenceDimension.schemeTranscendenceDimension (reducedSupportι W ≫ g) = 1 := by
  let R := X.presheaf.stalk x
  let r := Affine.ParameterFiber.germ ℂ f x c
  have hr := affineParameter_germ_nonzero f hη x c
  have hrm := (Affine.ParameterFiber.germ_mem_maximalIdeal ℂ f x c).mpr hc
  obtain ⟨q, hqr, hqD⟩ := PointedHorizontalCurvePrime.exists_prime_quotient_dimension_one R r hr hrm
  let W := primeClosure X x q
  have hxW : x ∈ (W : Set X) := point_mem_primeClosure X x q
  have hqne : q ≠ closedPoint R := by
    intro he
    exact hqr (he.symm ▸ hrm)
  let y := supportPreimage W x hxW
  have hy : reducedSupportι W y = x := supportPreimage_spec W x hxW
  have hcod : coheight y = 1 := Parameter.GeometricOrder.coheight_one X x q hqne hqD.le
  have hpre : (reducedSupportι W) ⁻¹' ({x} : Set X) = {y} := by
    ext a
    exact ⟨fun ha => Set.mem_singleton_iff.mpr
      ((reducedSupportι W).isClosedEmbedding.injective (ha.trans hy.symm)),
      fun ha => (Set.mem_singleton_iff.mp ha).symm ▸ hy⟩
  have hyClosed : IsClosed {y} := hpre ▸ (hx.preimage (reducedSupportι W).continuous)
  refine ⟨W, hxW, ?_, dimension_one_of_closed_point_coheight_one _ y hyClosed hcod⟩
  change f (reducedSupportι W (genericPoint (reducedSupportScheme W))) = _
  rw [reducedSupport_genericPoint_eq]
  change f (supportPoint (primeClosure X x q)) = _
  rw [primeClosure_point]
  let z : PrimeSpectrum ℂ[X] := f (X.fromSpecStalk x q)
  have hs : X.fromSpecStalk x q ⤳ x := by
    have hmem : X.fromSpecStalk x q ∈ Set.range (X.fromSpecStalk x) := ⟨q, rfl⟩
    rwa [Scheme.range_fromSpecStalk] at hmem
  have hsz := hs.map f.continuous
  rw [hc] at hsz
  exact eq_generic_of_specializes_at_other_scalar z c hsz (at_generalization_not_scalar f x c q hqr)

/-- For a proper parameter family the selected horizontal curve is
finite and surjective over the affine line. -/
theorem exists_pointed_finite_horizontal_curve {X : Scheme} [IsIntegral X] [IsNoetherian X]
    (g : X ⟶ ProjectiveSpace.complexBase) [LocallyOfFiniteType g]
    (f : X ⟶ Line) [IsProper f] (hη : f (genericPoint X) = genericPoint Line)
    (x : X) (hx : IsClosed {x}) (c : ℂ) (hc : f x = Affine.ParameterFiber.point ℂ c) :
    ∃ W : IrreducibleCloseds X,
      x ∈ (W : Set X) ∧
      (reducedSupportι W ≫ f) (genericPoint (reducedSupportScheme W)) = genericPoint Line ∧
      TranscendenceDimension.schemeTranscendenceDimension (reducedSupportι W ≫ g) = 1 ∧
      IsFinite (reducedSupportι W ≫ f) ∧ Function.Surjective (reducedSupportι W ≫ f) := by
  obtain ⟨W, hxW, hfη, hd⟩ := exists_pointed_horizontal_curve g f hη x hx c hc
  let C := reducedSupportScheme W
  let π := reducedSupportι W ≫ f
  let : IsProper π := inferInstanceAs (IsProper (reducedSupportι W ≫ f))
  let : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian (reducedSupportι W)
  let : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace (reducedSupportι W)
  let : IsNoetherian C := ⟨⟩
  let : Nontrivial Line := ⟨⟨genericPoint Line, Affine.ParameterFiber.point ℂ c, generic_ne_scalar c⟩⟩
  let : IsDominant π := by
    refine ⟨?_⟩
    rw [denseRange_iff_closure_range]
    apply Set.eq_univ_of_univ_subset
    rw [← genericPoint_spec Line]
    apply closure_mono
    exact Set.singleton_subset_iff.mpr ⟨genericPoint C, hfη⟩
  have hu := OAI.AlgebraicGeometry.SheafCohomology.DimensionBound.Projective.topologicalKrullDim_le_schemeTranscendenceDimension
    (reducedSupportι W ≫ g)
  rw [hd] at hu
  have hfin := OAI.PiExponent.CurveMorphismFinite.isFinite_of_proper_dominant π hu
  exact ⟨W, hxW, hfη, hd, hfin, π.surjective⟩

#print axioms exists_pointed_horizontal_curve
#print axioms exists_pointed_finite_horizontal_curve

end
end MumfordUpstream.PointedHorizontalCurve
