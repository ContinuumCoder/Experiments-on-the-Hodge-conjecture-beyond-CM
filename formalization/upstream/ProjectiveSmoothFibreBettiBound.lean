import MumfordUpstream.CurveFibreComponentCodimension
import MumfordUpstream.ProjectiveFibreInvolution
import MumfordUpstream.FiberBettiStalk
import MumfordUpstream.RationalDirectImageOpenBaseChange
import OAI.AlgebraicGeometry.Betti.ProjectiveComponents
import OAI.AlgebraicTopology.DeRham.Comparison.ProjectiveDegreeBounds

/-! Dimension and Betti vanishing on the actual smooth scalar fibre,
including disconnected or empty fibres. -/

namespace MumfordUpstream.PrincipalCurveFibre

open AlgebraicGeometry CategoryTheory Limits Set TopologicalSpace
open Mumford.Betti Mumford.FiberBettiStalk
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjective
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Divisors.LineBundles.FiberFundamentalCycle.BundleCycles
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.PiExponent

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev CS := Over ProjectiveSpace.complexBase
private abbrev B : CS := Over.mk (ProjectiveLine.structureMap ℂ)
private abbrev top := schemeComplexPointsFunctor.obj
private abbrev map {X S : CS} (f : X ⟶ S) := schemeComplexPointsFunctor.map f

/-- A smooth scalar fibre retains its actual projective embedding and
structure morphism, without an integrality assumption. -/
def smoothScalarFibrePresentation (W : Variety) {S : CS} [IsSeparated S.hom]
    (f : W.toOver ⟶ S) (s : schemeComplexPoints S)
    (h : Smooth (actualComplexFibre f s).hom) : SmoothProjectivePresentation :=
  ⟨(actualComplexFibre f s).left, (actualComplexFibre f s).hom, complexProjectiveFibre_presentation f s, h⟩

private theorem genericPointSupport_dimension {X : Scheme.{0}} [IsIntegral X]
    (f : X ⟶ ProjectiveSpace.complexBase) :
    SupportDimension.supportTranscendenceDimension (irreducibleSetEquivPoints.symm (genericPoint X)) f =
      TranscendenceDimension.schemeTranscendenceDimension f := by
  have hp : CycleClass.Geometric.StratumClosure.integralImageClosure (𝟙 X) =
      irreducibleSetEquivPoints.symm (genericPoint X) := by
    apply irreducibleSetEquivPoints.injective
    rw [Divisors.LineBundles.Integral.ClosedImage.BundleCycles.integralClosedImage_genericPoint,
      irreducibleSetEquivPoints.apply_symm_apply]
    rfl
  have h := CycleClass.Geometric.StratumClosure.schemeTranscendenceDimension_eq_imageClosure (𝟙 X) f
  rw [Category.id_comp, hp] at h
  exact h.symm

private theorem componentInclusion_genericPoint (P : SmoothProjectivePresentation)
    (C : irreducibleComponents P.carrier) :
    P.componentInclusion C (genericPoint (P.componentVariety C).carrier) =
      componentGenericPoint P.carrier C := by
  have hClosed := isClosed_of_mem_irreducibleComponents C.val C.property
  apply IsGenericPoint.eq _ (C.property.1.isGenericPoint_genericPoint hClosed)
  have h := (genericPoint_spec (P.componentVariety C).carrier).image (P.componentInclusion C).continuous
  simpa only [Set.image_univ, P.componentInclusion_range, hClosed.closure_eq] using h

local instance : IsSeparated B.hom := inferInstanceAs (IsSeparated (ProjectiveLine.structureMap ℂ))

/-- Each actual irreducible component of a smooth fibre has dimension
one less than the dimension of the smooth compact total space. -/
theorem smoothScalarFibre_component_dimension (W : Variety)
    (f : W.toOver ⟶ B) (hf : IsDominant f.left) (s : schemeComplexPoints B)
    (h : Smooth (actualComplexFibre f s).hom)
    (C : irreducibleComponents (smoothScalarFibrePresentation W f s h).carrier) :
    ((smoothScalarFibrePresentation W f s h).componentVariety C).complexDimension + 1 =
      W.complexDimension := by
  let P := smoothScalarFibrePresentation W f s h
  let Y := P.componentVariety C
  let j := complexFibreProjection f s
  let i : Y.carrier ⟶ W.carrier := P.componentInclusion C ≫ j.left
  let _ : IsClosedImmersion s.left := schemeComplexPoint_isClosedImmersion s
  let _ : IsClosedImmersion j.left := inferInstanceAs (IsClosedImmersion (pullback.fst f.left s.left))
  let _ : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion (P.componentInclusion C ≫ j.left))
  let _ : IsIntegral W.toOver.left := W.property
  let _ : IsLocallyNoetherian W.toOver.left := LocallyOfFiniteType.isLocallyNoetherian W.structureMap
  let _ : IsDominant f.left := hf
  have hi : i ≫ W.structureMap = Y.structureMap := by
    change (P.componentInclusion C ≫ j.left) ≫ W.toOver.hom = Y.structureMap
    rw [Category.assoc, j.w]
    exact P.componentInclusion_over C
  have hCo : Order.coheight (i (genericPoint Y.carrier)) = 1 := by
    change Order.coheight (pullback.fst f.left s.left
      (P.componentInclusion C (genericPoint (P.componentVariety C).carrier))) = 1
    rw [componentInclusion_genericPoint]
    exact coheight_fibreComponent_of_dominant_projectiveLine f.left s C
  have hd := DivisorClass.Chern.SupportCodimension.Construction.pointClosure_dimension_add_one
    W.structureMap (i (genericPoint Y.carrier)) hCo
  have hY := IntersectionTheory.ProjectionFormula.Closed.PointClosureDimension.dimension
    i W.structureMap (genericPoint Y.carrier)
  rw [hi, genericPointSupport_dimension] at hY
  change Y.complexDimension + 1 = W.complexDimension
  rw [Y.complexDimension_eq_transcendenceDimension, W.complexDimension_eq_transcendenceDimension, hY]
  exact hd

/-- The ordinary rational cohomology of the whole scalar fibre vanishes
in degrees larger than twice the dimension of its components. -/
theorem smoothScalarFibre_betti_isZero (W : Variety)
    (f : W.toOver ⟶ B) (hf : IsDominant f.left) (s : schemeComplexPoints B)
    (h : Smooth (actualComplexFibre f s).hom)
    (n : ℕ) (hn : 2 * W.complexDimension < n + 2) :
    IsZero (Basic.singularCohomology Q (top (actualComplexFibre f s)) n) := by
  let P := smoothScalarFibrePresentation W f s h
  apply ModuleCat.isZero_iff_subsingleton.mpr
  refine ⟨fun a b => (P.componentBettiEquiv Q n).injective (funext fun C => ?_)⟩
  have hC : (P.componentVariety C).complexDimension + 1 = W.complexDimension :=
    smoothScalarFibre_component_dimension W f hf s h C
  let _ := ModuleCat.subsingleton_of_isZero
    ((P.componentVariety C).rationalCohomology_isZero_of_dimension_lt n (by omega))
  exact Subsingleton.elim _ _

open MumfordUpstream.RationalDirectImageOpenBaseChange in
/-- The actual topological fibre after restricting the base is the
analytic space of the same scalar scheme fibre. -/
def scalarFibreHomeomorph {W : Variety} {S : CS} [IsSeparated S.hom]
    (f : W.toOver ⟶ S) (V : Opens (top S)) (s : V) :
    schemeComplexPoints (actualComplexFibre f s.val) ≃ₜ fiberSpace (restrictedMap (map f) V) s := by
  let F := actualComplexFibre f s.val
  let j := complexFibreProjection f s.val
  let R := restrictedMap (map f) V
  let Z := fiberSpace R s
  have hImage (y : schemeComplexPoints F) : map f (map j y) = s.val := complexFibreProjection_image f s.val y
  let u : schemeComplexPoints F → Z := fun y =>
    ⟨⟨map j y, by change map f (map j y) ∈ V; rw [hImage y]; exact s.property⟩, Subtype.ext (hImage y)⟩
  have hu : Function.Bijective u := by
    constructor
    · intro x y h
      exact complexFibreProjection_points_injective f s.val (congrArg (fun v : Z => v.val.val) h)
    · intro x
      have hx : map f x.val.val = s.val := congrArg Subtype.val x.property
      obtain ⟨y,hy⟩ := exists_complexFibrePoint_of_image f s.val x.val.val hx
      exact ⟨y, Subtype.ext (Subtype.ext hy)⟩
  let _ : CompactSpace (schemeComplexPoints F) := (complexProjectiveFibre_presentation f s.val).compactSpace_complexPoints
  let _ : T2Space (top W.toOver) := inferInstanceAs (T2Space W.analyticSpace)
  let _ : T2Space Z := inferInstanceAs (T2Space {y : ((Opens.map (map f)).obj V) // R y = s})
  apply Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective u hu)
  exact ((map j).hom.continuous.subtype_mk _).subtype_mk _

#print axioms smoothScalarFibre_component_dimension
#print axioms smoothScalarFibre_betti_isZero
#print axioms scalarFibreHomeomorph

end
end MumfordUpstream.PrincipalCurveFibre

